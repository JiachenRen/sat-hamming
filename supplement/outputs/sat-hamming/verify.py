"""Fresh build, transitive axiom check and kernel replay for the PUB61 supplement."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KEYS = [
    "sat_gate", "chain_some", "chain_pick", "size_bound", "ortho3", "parseval",
    "distance_id", "distant", "extend", "extract", "exact_projection", "card_extra",
    "count_rows", "polynomial_envelope", "far_spec", "survives", "deletion", "trim_keeps",
    "walk_budget", "walk_keeps", "sound", "solves", "half_distance", "pad_proper",
    "pad_sat", "radius_one", "arithmetic", "project_good", "reduction",
    "masked_and", "majority_spec", "chain_mask", "block_test", "table_exact", "balance",
    "choose_phase", "layout_spec", "layout_charge", "layout_size", "row_realizes",
    "cube_pairs", "column_second", "fourth", "fourth_gain", "conditional_shift",
    "block_bounds", "many_bases", "cube_gain", "address_count", "upper_sound", "excludes",
    "certified_fraction", "uncorrelated", "second_batch", "batch_tail", "maximum_rate",
    "deletion_risk", "adaptive_risk",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = """
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option pp.proofs false
#print Half.Sat
#print Half.gate
#print Half.Var
#print Half.Live
#print Half.query
#print Half.parity
#print Half.code
#print Half.dist
#print Half.Fits
#print Half.Guarantee
#print Half.cut
#print Half.trim
#print Half.walk
#print Half.solve
#print Half.Proper
#print Half.pad
#print Half.Radius
#print Half.Good
#print Half.dim
#print Half.slack
#print Half.project
#print Half.recover
#print Half.Fourier
#print Half.binaryTable
#print Half.Layout
#print Half.wires
#print Half.rowBits
#print Half.tracks
#print Half.Realizes
#print Half.upper
#print Half.marked
#print Half.mult
#print Half.Hit
#print Half.Loses
#print Half.frequency
#print Half.lostPaths
run_cmd do
  let env ← getEnv
  let mut closure : CollectAxioms.State := {}
  let mut total := 0
  let mut compiled := 0
  let mods : Array String := @MODULES@
  for md in mods do
    let some idx := env.getModuleIdx? md.toName | throwError "missing {md}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "missing {md}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing {n}"
      match ci with
      | .axiomInfo _ =>
        if !ci.isUnsafe then throwError "local assumption {n}"
        compiled := compiled + 1
      | .thmInfo _ =>
        let (_, next) := ((CollectAxioms.collect n).run env).run closure
        closure := next
        total := total + 1
      | _ => pure ()
  IO.println ("Compiler-only unsafe placeholders outside proofs " ++ toString compiled)
  IO.println ("Theorem declarations including generated ones " ++ toString total)
  IO.println ("Transitive axioms " ++ (toJson (closure.axioms.toList.map Name.toString)).compress)
"""


def require(p, why):
    if not p:
        raise RuntimeError(why)


def verify(build, lean, mathlib, replay, record=print):
    lake = mathlib.resolve() / ".lake"
    libs = [lake / "build/lib"]
    libs += [p / ".lake/build/lib" for p in sorted((lake / "packages").iterdir()) if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build] + libs)), LEAN_NUM_THREADS="4")

    def run(*args):
        cmd = [str(lean.resolve())] + list(map(str, args))
        p = subprocess.run(cmd, env=env, cwd=build, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = p.stdout.decode("utf8", "replace").strip()
        require(not p.returncode and "sorryAx" not in out and "warning:" not in out, out or cmd)
        return out

    version = run("--version")
    require("version 4.12.0," in version, version)
    record(version)
    files = {p.stem: p for p in sorted(HERE.glob("Pub61*.lean"))}
    require(set(files) == {"Pub61"+s for s in ("CNF", "Walsh", "Query", "Budget", "Cut",
                                                   "Search", "Padding", "Theorem", "Phase", "Layout",
                                                   "Moments", "Characters", "Address", "Certificate",
                                                   "Realization", "Sampling", "Risk")},
            "Unexpected set of proof modules")
    deps, raw = {}, {}
    for name, path in files.items():
        raw[name] = src = path.read_text(encoding="utf8")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", src), name)
        imports = re.findall(r"^import\s+([\w.]+)$", src, re.M)
        require(all(n in files or n.startswith("Mathlib.") for n in imports), name)
        deps[name] = [n for n in imports if n in files]
    done = []
    while len(done) < len(files):
        ready = [n for n in files if n not in done and all(d in done for d in deps[n])]
        require(ready, "cyclic or missing imports")
        for name in ready:
            dest = build / (name + ".olean")
            require(not dest.exists(), "Build directory must be fresh")
            out = run("--root=" + str(HERE), "-o", dest, files[name])
            require(not out, out)
            done.append(name)
            record("Compiled " + name)
    probe = build / "Audit.lean"
    probe.write_text("".join("import " + n + "\n" for n in done)
                     + AUDIT.replace("@MODULES@", "#" + json.dumps(done))
                     + "".join(f"#check Half.{k}\n#print axioms Half.{k}\n" for k in KEYS),
                     encoding="utf8")
    audit = run(probe)
    reports = re.findall(r"^'Half\.([^']+)' (?:depends on axioms|does not depend on any axioms)", audit, re.M)
    require(reports == KEYS, reports)
    axs = json.loads(re.search(r"^Transitive axioms (.+)$", audit, re.M)[1])
    require(set(axs) <= ALLOWED, axs)
    total = int(re.search(r"^Theorem declarations including generated ones (\d+)", audit, re.M)[1])
    record(audit)
    result = run("--run", replay.resolve(), *done)
    require(result == f"Kernel replay passed for {total} theorems from {len(done)} local modules.", result)
    require(all(p.read_text(encoding="utf8") == raw[n] for n, p in files.items()), "Source changed during build")
    record(result)
    record("Checked the finite deterministic reduction and the larger-radius finite lemmas. "
           "The second construction's full CNF assembly, asymptotics, clock and "
           "complexity implications are justified in the paper.")
    return deps


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mathlib", type=Path, default=ROOT/"work/m")
    ap.add_argument("--lean", type=Path, default=ROOT/"work/lean-4.12.0-windows/bin/lean.exe")
    driver = HERE/"Replay.lean"
    if not driver.is_file():
        driver = HERE.parent/"carry-scaling-audit/Replay.lean"
    ap.add_argument("--replay", type=Path, default=driver)
    args = ap.parse_args()
    with TemporaryDirectory(prefix="pub61-") as fresh:
        verify(Path(fresh), args.lean, args.mathlib, args.replay)
