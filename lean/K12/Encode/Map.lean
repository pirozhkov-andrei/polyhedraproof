/-!
# Map data with the conventions of the Python encoder

Port of the queries of `packages/neighbourly/src/neighbourly/maps.py` that the formula
depends on (paper: def:map, sec:geometric). A map is given by `n` and its real vertices, each a
triple of faces in `1..n`; `0` is reserved for the plane at infinity.

Conventions fixed here (they change the formula bytes):
* `endPair m i j` is `Ends(i,j)` as the pair `(z0, z1)` with `z0 ≤ z1`: the third faces of the
  two real vertices containing `i` and `j`.
* `linkCycle m f` is the link of `f` as a list: it starts at the smallest face other than `f`
  and continues to the smaller of that face's two link neighbours (release 1.0.0 convention,
  paper sec:geometric, Layer I).
* `linkSucc m f a` is the successor of `a` in that cyclic list.
* `farEnd m f a b` is the `x` with `Ends(f,a) = {b, x}`.
* `cutPoint m b` is `r_b`, the smallest face other than `b` (paper sec:chirotope, Layer A).

On a map that is not neighbourly these functions return default values instead of raising, as
the Python code would; the 59 maps are neighbourly, and the formula they produce is checked
byte for byte against the release (`lean/scripts/check_hashes.sh`).
-/

namespace K12.Encode

/-- A map on faces `1..n` given by its real vertices (triples of faces). -/
structure MapData where
  /-- The number of faces. -/
  n : Nat
  /-- The real vertices, each a triple of faces (sorted when built from a matrix). -/
  triples : List (Nat × Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

namespace MapData

/-- The faces `1..n` in increasing order. -/
def faces (m : MapData) : List Nat := List.range' 1 m.n

/-- Does the triple contain `a`? -/
def triHas (t : Nat × Nat × Nat) (a : Nat) : Bool :=
  t.1 == a || t.2.1 == a || t.2.2 == a

/-- Is `{a,b,c}` a real vertex of the map? -/
def isReal (m : MapData) (a b c : Nat) : Bool :=
  m.triples.any fun t => triHas t a && triHas t b && triHas t c

/-- The entry of the triple that is neither `i` nor `j` (the first such entry). -/
def thirdOf (t : Nat × Nat × Nat) (i j : Nat) : Nat :=
  if t.1 != i && t.1 != j then t.1 else if t.2.1 != i && t.2.1 != j then t.2.1 else t.2.2

/-- The third faces of the real vertices containing both `i` and `j`, in vertex order. In a
neighbourly map this list has two entries, the two ends of the edge `E(i,j)`; for a face `f`
and `u ≠ f` it is also the list of the two neighbours of `u` in the link of `f`. -/
def thirds (m : MapData) (i j : Nat) : List Nat :=
  m.triples.filterMap fun t => if triHas t i && triHas t j then some (thirdOf t i j) else none

/-- `Ends(i,j)` as the sorted pair `(z0, z1)`, `z0 ≤ z1` (Python `end_pair`). -/
def endPair (m : MapData) (i j : Nat) : Nat × Nat :=
  match m.thirds i j with
  | a :: b :: _ => (min a b, max a b)
  | _ => (0, 0)

/-- The face `x` with `Ends(face, other) = {near, x}` (Python `far_end`). -/
def farEnd (m : MapData) (face other near : Nat) : Nat :=
  let e := m.endPair face other
  if near == e.1 then e.2 else e.1

/-- The smallest face other than `b`: the cut point `r_b` of Layer A, and the start of the
link cycle of `b`. -/
def cutPoint (m : MapData) (b : Nat) : Nat :=
  (m.faces.filter (· != b)).headD 0

/-- The link of `f` in cyclic order (Python `link_cycle`): start at the smallest face other
than `f`, go to the smaller of its two neighbours, then always to the neighbour that is not
the previous face, until `n - 1` faces are listed. -/
def linkCycle (m : MapData) (f : Nat) : List Nat :=
  let start := m.cutPoint f
  let second := match m.thirds f start with
    | a :: l => l.foldl min a
    | [] => 0
  go (m.n - 3) [second, start]
where
  /-- Extend the reversed cycle `acc` by `k` more faces. -/
  go : Nat → List Nat → List Nat
  | 0, acc => acc.reverse
  | k + 1, acc => match acc with
    | last :: prev :: _ => go k ((((m.thirds f last).find? (· != prev)).getD 0) :: acc)
    | _ => acc.reverse

/-- The first face of the link cycle of `f` (the `g` of the orientation equation). -/
def linkStart (m : MapData) (f : Nat) : Nat := (m.linkCycle f).headD 0

/-- The successor of `a` in the link cycle of `f` (cyclically), if `a` occurs in it. -/
def linkSucc (m : MapData) (f a : Nat) : Option Nat :=
  let c := m.linkCycle f
  match c.idxOf? a with
  | some i => c[(i + 1) % c.length]?
  | none => none

/-- The two faces of a corner of `f` written in link-cycle order (paper: lem:sf,
rem:order-matters): `(a, b)` if `b` follows `a` in the link cycle of `f`, otherwise `(b, a)`. -/
def cornerPair (m : MapData) (f a b : Nat) : Nat × Nat :=
  if m.linkSucc f a == some b then (a, b) else (b, a)

/-! ## Reading incidence matrices (Python `CombinatorialMap.from_matrix` / `from_text`) -/

/-- The 1-based positions of the ones of a row, as a triple (in increasing order); `none`
unless the row has exactly three ones. -/
def rowTriple (row : List Nat) : Option (Nat × Nat × Nat) :=
  let ones := ((List.range row.length).zip row).filterMap fun (i, x) =>
    if x == 1 then some (i + 1) else none
  match ones with
  | [a, b, c] => some (a, b, c)
  | _ => none

/-- A map from a vertex-by-face incidence matrix of zeros and ones; `none` if a row does not
have exactly three ones or the rows have different lengths. -/
def ofMatrix (rows : List (List Nat)) : Option MapData :=
  match rows with
  | [] => none
  | r :: _ =>
    if rows.all (·.length == r.length) && rows.all (·.all (· ≤ 1)) then
      (rows.mapM rowTriple).map fun ts => { n := r.length, triples := ts }
    else none

/-- Parse a matrix file: `#` starts a comment, commas count as spaces, blank lines skipped. -/
def ofText (text : String) : Option MapData := do
  let lines := (text.splitOn "\n").map fun raw =>
    ((((raw.splitOn "#").headD "").replace "," " ").replace "\r" " ").replace "\t" " "
  let rows ← lines.filterMapM fun line =>
    let tokens := (line.splitOn " ").filter (· ≠ "")
    if tokens.isEmpty then some none else (tokens.mapM String.toNat?).map some
  ofMatrix rows

end MapData

end K12.Encode
