#!/usr/bin/env python3
"""Write envelope files (Trjitt/SlotSpecEnvelope.lean) from a recorded block.

    python3 -I mkenv.py RECORDS OUT [--any-user]

RECORDS holds `order.txt` (program, run file per line) and the run files of the block-replay format.
Calls of one program with the same first eight instruction bytes, accounts, flags and layout form one
envelope. The mask marks lamports, instruction bytes after the discriminator, and every byte that
differs between two calls or that a call or an invocation changed; everything else is frozen. The
invocation mask marks owner, lamports, data length, data and growth area of every writable account.
The slot's clock and rent are read off the getters the recorded calls made. OUT/index.tsv lists the
files: program, discriminator, calls, accounts, instruction length, input length, unknown bytes,
compute units, statuses, invocations, first run.

Such an envelope holds for one wallet: every address in the input is frozen. `--any-user` marks what belongs to the
signers as well: their addresses, those of their token accounts, of accounts that name them and of accounts still to be
created, wherever these addresses stand in the input, and what those accounts hold.
"""
import collections
import os
import struct
import sys

P = struct.pack
def parse(path):
    b=open(path,'rb').read(); p=[0]
    def take(n):
        v=b[p[0]:p[0]+n]; p[0]+=n; return v
    def word(): return struct.unpack('<Q',take(8))[0]
    def blob(): return take(word())
    assert take(8)==b'SVMRUN04'
    word(); take(24); word(); version=word(); entry=word(); take(16); word(); assert word()==1
    blob(); assert word()==16
    regs=[word() for _ in range(11)]; take(40); cu=word(); heap=word(); stack=word()
    regs_=[]
    for _ in range(word()):
        off=word(); res=word(); w=word()==1; word(); regs_.append([off,res,w,blob()])
    ev=[]
    for _ in range(word()):
        key=word()&0xffffffff; word(); args=[word() for _ in range(5)]; before=word(); after=word(); r0=word(); failed=word(); word()
        ed=[]
        for _ in range(word()): a=word(); ed.append((a,blob()))
        assert word()==len(regs_)
        for _ in regs_: word()
        ev.append((key,args,before,after,r0,failed,ed))
    status=word(); word(); r0=word(); left=word(); exp={}
    for _ in range(word()): i=word(); exp[i]=blob()
    n=max(o+max(r,len(i)) for o,r,_,i in regs_)
    buf=bytearray(n); fin=bytearray(n)
    for k,(o,r,w,i) in enumerate(regs_):
        buf[o:o+len(i)]=i; fin[o:o+len(i)]=i
    # a region that ends the run read-only has no recorded final bytes: what the system calls wrote stands
    for e in ev:
        for a,v in e[6]:
            a-=4<<32
            if a>=0: fin[a:a+len(v)]=v
    for k,e in exp.items(): o=regs_[k][0]; fin[o:o+len(e)]=e
    return dict(regs=regs,cu=cu,heap=heap,stack=stack,ev=ev,status=status,r0=r0,left=left,buf=bytes(buf),fin=bytes(fin))
def accts(b):
    n=struct.unpack_from('<Q',b,0)[0]; c=8; out=[]
    for _ in range(n):
        if b[c]!=0xff: out.append((c,b[c],0,b'')); c+=8; continue
        dl=struct.unpack_from('<Q',b,c+80)[0]; out.append((c,255,dl,bytes(b[c+1:c+4]))); c+=88+dl+10240+(-dl%8)+8
    l=struct.unpack_from('<Q',b,c)[0]; return out,c+8,l
TOKEN={bytes.fromhex('06ddf6e1d765a193d9cbe146ceeb79ac1cb485ed5f5b37913a8cf5857eff00a9'),bytes.fromhex('06ddf6e1ee758fde18425dbce46ccddab61afc4d83b90d27febdf928d8a18bfc')}
def any_user(b,m):
    a=[(c,dl) for c,mk,dl,_ in accts(b)[0] if mk==255]; key=lambda c:b[c+8:c+40]; own=lambda c:b[c+40:c+72]
    users={key(c) for c,_ in a if b[c+1]}; grew=True
    while grew:
        grew=False
        for c,dl in a:
            if key(c) in users or b[c+3]: continue
            data=b[c+88:c+88+dl]
            if own(c) in TOKEN: mine=dl>=165 and data[32:64] in users
            elif dl==0: mine=own(c)==bytes(32) and b[c+2] and b[c+72:c+80]==bytes(8)   # an account this call creates
            else: mine=any(u in data for u in users)
            if mine: users.add(key(c)); grew=True
    for c,dl in a:
        if key(c) in users:
            lo,hi=(32,72) if own(c) in TOKEN else (min(8,dl),dl)   # owner and amount; or all behind a discriminator
            m[c+88+lo:c+88+hi]=b'\1'*(hi-lo)
    for u in users:
        i=b.find(u)
        while i>=0: m[i:i+32]=b'\1'*32; i=b.find(u,i+1)
def bl(x): return P('<Q',len(x))+x
if __name__=='__main__':
    args=[x for x in sys.argv[1:] if x!='--any-user']; rec,out=args; any_=len(args)<len(sys.argv)-1; os.makedirs(out,exist_ok=True)
    G=collections.OrderedDict(); sysv={}
    default=dict(rent=bytes([0x98,0x0d]+[0]*13+[0x40,0x32]))   # clock, epoch schedule and restart slot: zeros
    names={0xd56b5fe9:('clock',40),0xbf7188f6:('rent',17),0x23a29a61:('epoch',40),0x188a0031:('restart',8)}
    for l in open(rec+'/order.txt'):
        prog,path=l.split()
        if not os.path.exists(f'{rec}/{path}'): continue
        r=parse(f'{rec}/{path}')
        for e in r['ev']:
            if e[0] in names and not e[5]:
                # an edit lists only bytes that changed: a buffer that held `Rent::default()` shows no edit where the sysvar has
                # the default. So a byte is taken from any call that shows it, and is the default when none does.
                nm,sz=names[e[0]]; d=sysv.setdefault(nm,{})
                for ad,v in e[6]:
                    for j,x in enumerate(v):
                        if 0<=ad+j-e[1][0]<sz: assert d.setdefault(ad+j-e[1][0],x)==x,('sysvar changes',nm)
        a,ix,il=accts(r['buf'])
        k=(prog,r['buf'][ix:ix+min(8,il)],il,len(r['buf']),r['stack'],r['heap'],tuple(x[:3]+(r['buf'][x[0]+8:x[0]+40] if x[1]==255 else b'',x[3]) for x in a))
        G.setdefault(k,[]).append((path,r,a,ix,il))
    sysv={k:bytes(v.get(i,default.get(k,bytes(99))[i]) for i in range({n:z for n,z in names.values()}[k])) for k,v in sysv.items()}; print({k:v.hex() for k,v in sysv.items()})
    rent=sysv.get('rent') or default['rent']; ids=dict(clock='06a7d51718c774c928566398691d5eb68b5eb8a39b4b6d5c73555b2100000000',rent='06a7d517192c5c51218cc94c3d4af17f58daee089ba1fd44e3dbd98a00000000')
    tab=[(ids['rent'],rent)]+([(ids['clock'],sysv['clock'])] if 'clock' in sysv else [])
    idx=open(out+'/index.tsv','w'); num=collections.Counter()
    for k,g in sorted(G.items(),key=lambda x:-len(x[1])):
        prog,disc,il=k[:3]; t=g[0][1]; n=len(t['buf']); m=bytearray(n); W=bytearray(n); _,_,a,ix,_=g[0]
        for c,mk,dl,fl in a:
            if mk!=255: continue
            m[c+72:c+80]=b'\1'*8
            if fl[1]:
                W[c+40:c+88+dl+10240]=b'\1'*(48+dl+10240)
        for j in range(ix+min(8 if il>8 else 1,il),ix+il): m[j]=1
        for _,r,*_ in g:
            for x in (r['buf'],r['fin']):
                if x!=t['buf']:
                    for o in range(0,n,4096):
                        if x[o:o+4096]!=t['buf'][o:o+4096]:
                            for j in range(o,min(n,o+4096)):
                                if x[j]!=t['buf'][j]: m[j]=1
        # calls of one envelope have the same layout, so the data length at entry is frozen even if a call changes it
        for c,mk,dl,fl in a:
            if mk==255: m[c+80:c+88]=bytes(8)
        if any_: any_user(t['buf'],m)
        num[prog]+=1; fn=f'{prog[:6]}-{num[prog]:02d}.env'
        with open(f'{out}/{fn}','wb') as f:
            f.write(b'SENV0001'+P('<13Q',*t['regs'],t['stack'],t['heap'])+bl(bytes(m))+bl(bytes(W))+P('<Q',len(tab)))
            for i,d in tab: f.write(bl(bytes.fromhex(i))+bl(d))
            f.write(P('<Q',len(g)))
            for path,r,*_ in g:
                f.write(bl(r['buf'])+bl(r['fin'])+P('<5Q',r['cu'],r['left'],r['r0'],r['status'],len(r['ev'])))
                for key,args,be,af,r0,fa,ed in r['ev']:
                    f.write(P('<10Q',key,*args,be,af,r0,fa)+P('<Q',len(ed)))
                    for ad,v in ed: f.write(P('<Q',ad)+bl(v))
        cu=[r['cu']-r['left'] for _,r,*_ in g]
        idx.write('\t'.join(map(str,[fn,prog,disc.hex(),len(g),len(a),il,n,sum(m),f'{min(cu)}-{max(cu)}',sorted({r['status'] for _,r,*_ in g}),sum(e[0] in(0xd7449092,0xa22b9c85) for e in t['ev']),g[0][0]]))+'\n')
