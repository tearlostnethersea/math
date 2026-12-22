"""Run with lake env python3 /path/to/verify.py from the Lean 4.36 mathlib project."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib, json, os, re, subprocess, tempfile

audit = Path(__file__).resolve().parent
src = audit.parent / "Complete"
order = (src / "module-order.txt").read_text().split()
units = {n:src/(n+".lean") for n in order}
units["Expanded017"] = audit / "Expanded017.lean"
dependencies = {n:set(re.findall(r"^import\s+(\w+)", f.read_text(), re.M)) & units.keys() for n,f in units.items()}
target = "Review017.bound"
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def run():
    with tempfile.TemporaryDirectory(prefix="review017-") as d:
        build = Path(d)
        env = dict(os.environ, LEAN_PATH=d+":"+os.environ["LEAN_PATH"])
        log = (audit/"compile.log").open("w")
        def note(msg):
            print("\n".join(line.rstrip() for line in msg.splitlines()), file=log, flush=True)
        note(subprocess.check_output(["lean","--version"],text=True).strip())
        note("mathlib "+subprocess.check_output(["git","-C",".lake/packages/mathlib","rev-parse","HEAD"],text=True).strip())
        def compile_one(name):
            path=units[name]
            return subprocess.run(["lean","--root="+str(path.parent),"-o",str(build/(name+".olean")),str(path)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        todo=set(units)
        finished=set()
        active={}
        jobs=int(os.getenv("LEAN_JOBS","4"))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while todo or active:
                for n in units:
                    if len(active) >= jobs: break
                    if n in todo and dependencies[n] <= finished:
                        todo.remove(n)
                        active[pool.submit(compile_one,n)]=n
                if not active: raise RuntimeError("cycle")
                for fut in wait(active,return_when=FIRST_COMPLETED)[0]:
                    n=active.pop(fut)
                    r=fut.result()
                    note(f"== {n} {digest(units[n])} ==\n"+r.stdout.replace(str(src)+"/","").replace(str(audit)+"/",""))
                    if r.returncode or "sorryAx" in r.stdout or "uses `sorry`" in r.stdout:
                        raise RuntimeError("failed: "+n)
                    finished.add(n)
        note(f"PASS {len(finished)} modules")
        log.close()
        cfg = json.loads((src/"checker.json").read_text())
        cfg["pp_declars"]=[target,"Review017.edge_cap","Review017.empty_edge_counterexample","WOW384bSpec.conjecture384b","Audit017.wow384b"]
        (build/"checker.json").write_text(json.dumps(cfg))
        prefix=Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())/"bin"
        with (audit/"nanoda.log").open("w") as out:
            print(json.dumps(cfg,indent=2),file=out,flush=True)
            export=subprocess.Popen([str(prefix/"leanexport"),"Expanded017","--",*cfg["pp_declars"]],env=env,stdout=subprocess.PIPE)
            check=subprocess.run([str(prefix/"nanoda_bin"),str(build/"checker.json")],env=env,stdin=export.stdout,stdout=out,stderr=subprocess.STDOUT)
            export.stdout.close()
            code=export.wait()
            print("leanexport",code,"nanoda",check.returncode,file=out)
            if code or check.returncode: raise RuntimeError("kernel verification failed")
        print("Verified",len(finished),"modules and Nanoda export.")
if __name__=="__main__":
    run()
