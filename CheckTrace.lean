import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Sat.CNF.Dimacs
open Std.Sat Std.Tactic.BVDecide

/-- Require a byte-identical round trip through Std's DIMACS printer.
In particular the test cannot accidentally change variable numbering. -/
def readFormula (file : String) : IO (CNF Nat) := do
  let txt ← IO.FS.readFile file
  let mut clauses := #[]
  for row in (txt.splitOn "\n").drop 1 do
    if row.isEmpty then continue
    let mut lits := []
    for tok in (row.splitOn " ").dropLast do
      let some z := tok.toInt? | throw (IO.userError "bad literal")
      lits := (z.natAbs-1, decide (0 < z)) :: lits
    clauses := clauses.push (CNF.Clause.ofLiterals lits.reverse)
  let cnf : CNF Nat := ⟨clauses⟩
  unless cnf.dimacs == txt do throw (IO.userError "DIMACS roundtrip failed")
  return cnf

def main (args : List String) : IO Unit := do
  unless args.length > 0 do throw (IO.userError "supply CNF files")
  for file in args do
    let cnf ← readFormula file
    let proof ← LRAT.loadLRATProof ((System.FilePath.mk file).withExtension "lrat")
    unless LRAT.check proof cnf do throw (IO.userError s!"rejected {file}")
    if LRAT.check proof.pop cnf then throw (IO.userError "missing final conflict accepted")
    IO.println s!"{(System.FilePath.mk file).fileName.getD ""} {cnf.clauses.size} clauses {proof.size} LRAT additions checked, truncated proof rejected"
