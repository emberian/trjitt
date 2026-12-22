import collections, sys
h = open(sys.argv[1]).readline().rstrip("\n").split("\t")
rows = [dict(zip(h, l.rstrip("\n").split("\t"))) for l in open(sys.argv[1]).readlines()[1:]]
progs = collections.OrderedDict()
for r in rows:
    p = progs.setdefault(r["program"], dict(shapes=0, calls=0, cs=0, cc=0, nw=0, ul=0, ua=0, discs=set(), cdiscs=set(), maxcu=0))
    p["shapes"] += 1; p["calls"] += int(r["calls"]); p["discs"].add(r["disc"])
    if r["status"] == "certified":
        p["cs"] += 1; p["cc"] += int(r["calls"]); p["cdiscs"].add(r["disc"]); p["maxcu"] = max(p["maxcu"], int(r["max_cu"]))
        if int(r["never_written_mask"], 16): p["nw"] += int(r["calls"])
        if int(r["unread_lamports_mask"], 16): p["ul"] += int(r["calls"])
        if int(r["unread_amount_mask"], 16): p["ua"] += int(r["calls"])
print("| Program | Calls certified | Shapes certified | Discriminators certified | Calls with a never-written account | Calls with unobserved lamports | Largest max_cu |")
print("|---|---:|---:|---:|---:|---:|---:|")
for k, p in sorted(progs.items(), key=lambda kv: -kv[1]["cc"]):
    if p["cs"]:
        print("| %s | %d / %d | %d / %d | %d / %d | %d | %d | %d |" % (k[:12] + "…", p["cc"], p["calls"], p["cs"], p["shapes"], len(p["cdiscs"]), len(p["discs"]), p["nw"], p["ul"], p["maxcu"]))
tot = lambda f: sum(f(p) for p in progs.values())
print("totals: calls", tot(lambda p: p["cc"]), "/", tot(lambda p: p["calls"]), "shapes", tot(lambda p: p["cs"]), "/", tot(lambda p: p["shapes"]),
      "nw", tot(lambda p: p["nw"]), "ul", tot(lambda p: p["ul"]), "ua", tot(lambda p: p["ua"]),
      "programs", sum(1 for p in progs.values() if p["cs"]), "full", sum(1 for p in progs.values() if p["cs"] == p["shapes"]),
      "discs", tot(lambda p: len(p["cdiscs"])), "/", tot(lambda p: len(p["discs"])))
