void runVM(){
#if MASKED
    // A VM dispatch never changes program. Only reduce divergent PCs,
    // and reuse the text descriptor on every iteration.
    bool same=subgroupAllEqual(prog);
    uvec4 info=subgroupBroadcastFirst(program);
#endif
    for(;;){
        if(code!=0)break;
#if MASKED
        uvec4 x;
        if(same){
            uint selected=subgroupBroadcastFirst(pc);
            if(!subgroupAll(selected==pc))selected=subgroupMin(pc);
            x=subgroupBroadcastFirst(cache[info.x+min(selected,info.y-1)]);
            if(pc!=selected)continue;
        }else x=cache[program.x+min(pc,program.y-1)];
#else
        uvec4 x=cache[program.x+min(pc,program.y-1)];
#endif
#ifndef WATCH_PC
        // Run straight-line common operations without returning to the
        // subgroup PC reduction. Branch targets remain raw slot indices.
        for(;;){
            uint op=x.x&255;
            if(pc>=program.y || cu==0)break;
            if(op!=0xbf && op!=0xb7 && op!=0x07 && op!=0x0f &&
               op!=0x18 && op!=0x17 && op!=0x1f && op!=0x57 &&
               op!=0x67 && op!=0x77 && op!=0x47)break;
            uint d=(x.x>>8)&15;
            uint64_t a=reg(d),b=(op&8)!=0?reg((x.x>>12)&15):sext(x.z);
            uint64_t v=b;
            if(op==0x18){v=pair64(x.z,x.w);pc++;}
            else if(op<16)v=a+b;
            else if(op<32)v=version==2 && op==0x17?b-a:a-b;
            else if(op==0x57)v=a&b;
            else if(op==0x47)v=a|b;
            else if(op==0x67)v=a<<(x.z&63);
            else if(op==0x77)v=a>>(x.z&63);
            put(d,v);
            pc++;cu--;
#if MASKED
            if(same)x=subgroupBroadcastFirst(cache[info.x+min(pc,info.y-1)]);
            else
#endif
            x=cache[program.x+min(pc,program.y-1)];
        }
#endif
        if(pc>=program.y){code=6;break;}
        if(cu==0){code=1;break;}
        cu--;
#ifdef WATCH_PC
        if(prog==WATCH_PROGRAM){
            if(pc==WATCH_PC)visits++;
            if(pc==WATCH_SITE && x.w==WATCH_PC)visits+=65536;
        }
#endif
        uint op=x.x&255,k=op>>4,cls=op&7,d=(x.x>>8)&15,s=(x.x>>12)&15;
        bool rr=(op&8)!=0,v2=version==2;
        int off=int(x.y<<16)>>16;
        uint64_t a=reg(d),rs=reg(s),b=rr?rs:sext(x.z);
        pc++;
#ifndef REPLAY
        bool memCall=op==0x85 && d==1 && x.w>=2 && x.w<=5;
        bool moved=v2 && (cls==7 || (cls==4 && rr)) && (k==2 || k==3 || k==8 || k==9);
        if(memCall || moved || (cls>=1 && cls<=3)){
            bool load=moved?cls==4:cls==1;
            uint logSize=moved?((k&1)+((k&8)>>2)):((0xc6u>>((op>>2)&6))&3);
            uint64_t addr=(load?rs:a)+uint64_t(int64_t(off));
            uint64_t val=(moved?rr:cls==3)?rs:sext(x.z);
            uint64_t result=accessMemory(memCall?x.w:uint(!load),addr,1u<<logSize,val);
            if(load && !memCall && code==0)put(d,result);
        }else
#endif
        if(op==0x95){
            if(depth!=0)loadRegs(SAVE+11*(--depth));
            else {
#ifdef REPLAY
                break;
#else
                if(r0!=0ul){code=10;break;}
                reason=28;
                break;
#endif
            }
        }else if(op==0x85 && d==1){
#ifdef REPLAY
            recorded(x.z);
#else
            if(x.w==255 || x.w==1 || x.w==22)R(CONT+13)=x.z;
            if(x.w==255){yieldHost();break;}
            if(x.w==1 || x.w==10 || x.w==11 || x.w==18 || (x.w>=22 && x.w<=24)){
                reason=x.w;break;
            }
            syscall(x.w);
            if(reason!=0)break;
#endif
        }
        else if(op==0x85 || op==0x8d){
            uint target=x.w;
            if(op==0x8d){
                uint64_t ptr=reg(v2?s:version==3?d:x.z);
                uint64_t rel=ptr-0x100000000ul-ro.z;
                if((rel&7ul)!=0ul || (rel>>3)>=program.y || (cache[program.x+uint(rel>>3)].x&255)==0){code=5;break;}
                target=uint(rel>>3);
            }
            if(depth>=63){code=4;break;}
            saveRegs(SAVE+11*depth++);
            if(version==0 || version==3)r10+=4096ul;
            pc=target;
        }else if(op==0x18){
            put(d,pair64(x.z,x.w)); pc++;
        }else if(cls==5 || (cls==6 && version==3)){
            if(jump(k,a,b,cls==6))pc=x.w;
        }else{
#ifdef REPLAY
            bool moved=v2 && (cls==7 || (cls==4 && rr)) && (k==2 || k==3 || k==8 || k==9);
            if(moved || (cls>=1 && cls<=3)){
                bool load=moved?cls==4:cls==1;
                bool fromReg=moved?rr:cls==3;
                uint logSize=moved?((k&1)+((k&8)>>2)):((0xc6u>>((op>>2)&6))&3);
                uint64_t addr=(load?rs:a)+uint64_t(int64_t(off));
                if(load)put(d,readVM(addr,1u<<logSize));
                else writeVM(addr,1u<<logSize,fromReg?rs:sext(x.z));
            }else
#endif
            if(cls==4 || cls==7 || (cls==6 && v2)){
                uint64_t v=alu(cls,k,rr,a,cls==4 && k==13?x.z:b,code);
                if(code==0)put(d,v);
            }else code=5;
        }
    }

}
