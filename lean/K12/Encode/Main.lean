import K12.Encode.Formula
import K12.Encode.Data59

/-!
# `lake exe k12-emit`

`k12-emit DIR` writes the 59 base formulas (gauge face 1) as `DIR/map_NN.cnf` in canonical
DIMACS. `k12-emit --check-matrices MATDIR` parses `MATDIR/topology_NN.txt` with
`MapData.ofText` and checks that it equals the generated `maps59` data.
-/

open K12.Encode

def mapName (k : Nat) : String :=
  (if k < 10 then "0" else "") ++ toString k

def emitAll (dir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll dir
  for k in List.range 59 do
    let m := mapList.getD k default
    let F := formula m 1
    IO.FS.writeFile (dir / s!"map_{mapName (k + 1)}.cnf") F.toDimacs
    IO.println s!"map_{mapName (k + 1)}: {F.numVars} variables, {F.clauses.size} clauses"
  return 0

def checkMatrices (dir : System.FilePath) : IO UInt32 := do
  let mut bad := 0
  for k in List.range 59 do
    let text ← IO.FS.readFile (dir / s!"topology_{mapName (k + 1)}.txt")
    if MapData.ofText text != some (mapList.getD k default) then
      IO.eprintln s!"topology_{mapName (k + 1)}.txt differs from maps59"
      bad := bad + 1
  if bad == 0 then IO.println "all 59 matrices agree with maps59"
  return if bad == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check-matrices", dir] => checkMatrices dir
  | [dir] => emitAll dir
  | _ =>
    IO.eprintln "usage: k12-emit DIR | k12-emit --check-matrices MATDIR"
    return 2
