import K12.Encode.Builder
import K12.Encode.Map

/-!
# The layers `S, H, A, B, I` (paper: sec:chirotope, sec:geometric)

Port of `neighbourly/encoding/{common,chirotope,faces}.py`. Each layer is a function
`St → St`; the order of the calls inside is the emission order of the Python encoder,
including the lazy allocation of `OnB`, `s_f` and turn variables at first use.

Index conventions (they are those of the article and of the Python code):
* elements are `0` (the plane at infinity) and the faces `1..n`;
* a bracket variable is `X_S` for a sorted 4-tuple `S`, true iff `[S] < 0`; an ordered tuple
  denotes `X_{sort t}` negated when the sorting permutation is odd (`bracketLit`);
* `o^{ij}_{kl}` is a variable for `i < j`, `k < l`; another index order denotes a literal of
  it, complemented once per reversed pair (`orderLit`);
* `OnB(i,j;p)` is a variable for the sorted pair `{i,j}` (`boundaryBit`);
* the corner `(a,b)` of `f` is first written in link-cycle order (`MapData.cornerPair`), and
  its corner literal is the negation of its turn variable (`cornerLit`).
-/

namespace K12.Encode

/-! ## Combinations in `itertools.combinations` order -/

/-- `itertools.combinations(l, 2)`. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (a, ·) ++ pairs l

/-- `itertools.combinations(l, 3)`. -/
def triples3 {α : Type} : List α → List (α × α × α)
  | [] => []
  | a :: l => (pairs l).map (fun p => (a, p.1, p.2)) ++ triples3 l

/-- `itertools.combinations(l, 4)`. -/
def quads {α : Type} : List α → List (α × α × α × α)
  | [] => []
  | a :: l => (triples3 l).map (fun p => (a, p.1, p.2.1, p.2.2)) ++ quads l

/-! ## Sorting four labels and the parity of the sorting permutation -/

/-- Insert into a sorted list. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: insertSorted x l

/-- Insertion sort. -/
def isort : List Nat → List Nat
  | [] => []
  | x :: l => insertSorted x (isort l)

/-- The 4-tuple in increasing order (Python `tuple(sorted(elements))`). -/
def sort4 (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  match isort [a, b, c, d] with
  | [p, q, r, t] => (p, q, r, t)
  | _ => (a, b, c, d)

/-- Parity of the permutation that sorts `(a,b,c,d)`: the parity of the number of
inversions (Python `permutation_parity`). `true` = odd. -/
def perm4Parity (a b c d : Nat) : Bool :=
  decide (b < a) ^^ decide (c < a) ^^ decide (d < a) ^^ decide (c < b) ^^ decide (d < b) ^^
    decide (d < c)

/-! ## Named variables -/

namespace St

/-- Create the bracket variable `X_{abcd}` (sorted). -/
def createBracket (a b c d : Nat) (st : St) : Int × St :=
  st.newVar (.bracket a b c d)

/-- The bracket variable of a sorted 4-tuple. -/
def bracketVar (st : St) (a b c d : Nat) : Int × St :=
  st.memoize (.bracket a b c d) (createBracket a b c d)

/-- The literal of `[chi(a,b,c,d) < 0]` for an ordered tuple (Python `bracket_literal`). -/
def bracketLit (st : St) (a b c d : Nat) : Int × St :=
  let s := sort4 a b c d
  let r := st.bracketVar s.1 s.2.1 s.2.2.1 s.2.2.2
  (if perm4Parity a b c d then -r.1 else r.1, r.2)

/-- Layer S body for `o^{ij}_{kl}` (`i < j`, `k < l`): read the three brackets, allocate the
variable, assert `o ⊕ X_{0ijk} ⊕ X_{0ijl} ⊕ X_{ijkl} = 0`. -/
def createOrder (i j k l : Nat) (st : St) : Int × St :=
  let t1 := st.bracketLit 0 i j k
  let t2 := t1.2.bracketLit 0 i j l
  let t3 := t2.2.bracketLit i j k l
  let st := t3.2
  let v := st.newVar (xorExpr [st.litExpr t1.1, st.litExpr t2.1, st.litExpr t3.1])
  (v.1, v.2.assertXor [v.1, t1.1, t2.1, t3.1] false)

/-- The variable `o^{ij}_{kl}` (`i < j`, `k < l`). -/
def orderVar (st : St) (i j k l : Nat) : Int × St :=
  st.memoize (.order i j k l) (createOrder i j k l)

/-- The literal `Order(i,j,k,l)` (Python `order_literal`): reversing `i,j` or `k,l`
complements. -/
def orderLit (st : St) (i j k l : Nat) : Int × St :=
  let p := if j < i then (j, i, true) else (i, j, false)
  let q := if l < k then (l, k, true) else (k, l, false)
  let r := st.orderVar p.1 p.2.1 q.1 q.2.1
  (if p.2.2 != q.2.2 then -r.1 else r.1, r.2)

/-- Layer A body for `d^b_{xy}` with cut point `r`: `X_{0bxy} ⊕ X_{0brx} ⊕ X_{0bry}`. -/
def createCut (b r x y : Nat) (st : St) : Int × St :=
  let t1 := st.bracketLit 0 b x y
  let t2 := t1.2.bracketLit 0 b r x
  let t3 := t2.2.bracketLit 0 b r y
  t3.2.defineXor [t1.1, t2.1, t3.1]

/-- The variable `d^b_{xy}` (`x < y`), cut point `r = r_b`. -/
def cutVar (st : St) (b r x y : Nat) : Int × St :=
  st.memoize (.cut b x y) (createCut b r x y)

/-- Create `OnB(a,b;p)` for `a < b`: the XOR of `Order(a,b,p,z0)` and `Order(a,b,p,z1)`. -/
def createOnb (m : MapData) (a b p : Nat) (st : St) : Int × St :=
  let z := m.endPair a b
  let r1 := st.orderLit a b p z.1
  let r2 := r1.2.orderLit a b p z.2
  r2.2.defineXor [r1.1, r2.1]

/-- `OnB(face,other;point)` (Python `boundary_bit`), keyed on the sorted pair. -/
def boundaryBit (m : MapData) (st : St) (face other point : Nat) : Int × St :=
  let a := min face other
  let b := max face other
  st.memoize (.onb a b point) (createOnb m a b point)

/-- Create `s_f`. -/
def createOrient (f : Nat) (st : St) : Int × St :=
  st.newVar (.orient f)

/-- Create the turn variable of the corner `(a,b)` of `f` (in link-cycle order):
`Order(f,a,x,b) ⊕ Order(f,b,a,y) ⊕ X_{0fab} ⊕ s_f`, `s_f` allocated first if new. -/
def createTurn (m : MapData) (f a b : Nat) (st : St) : Int × St :=
  let sf := st.memoize (.orient f) (createOrient f)
  let t1 := sf.2.orderLit f a (m.farEnd f a b) b
  let t2 := t1.2.orderLit f b a (m.farEnd f b a)
  let t3 := t2.2.bracketLit 0 f a b
  t3.2.defineXor [t1.1, t2.1, t3.1, sf.1]

/-- The corner literal `refl(f; a, b)` (Python `corner_literal`): the pair is put in
link-cycle order, and the literal is the negation of the turn variable. -/
def cornerLit (m : MapData) (st : St) (f a b : Nat) : Int × St :=
  let p := m.cornerPair f a b
  let r := st.memoize (.turn f p.1 p.2) (createTurn m f p.1 p.2)
  (-r.1, r.2)

end St

/-! ## The layers -/

namespace Layers

open St

/-- All `C(n+1,4)` bracket variables, in `itertools.combinations(range(n+1), 4)` order. -/
def brackets (m : MapData) (st : St) : St :=
  (quads (List.range (m.n + 1))).foldl (fun st q => (st.bracketVar q.1 q.2.1 q.2.2.1 q.2.2.2).2) st

/-- The faces other than `i` and `j`. -/
def rest2 (m : MapData) (i j : Nat) : List Nat := m.faces.filter fun x => x != i && x != j

/-- Layer S: `o^{ij}_{kl} = X_{0ijk} ⊕ X_{0ijl} ⊕ X_{ijkl}` (paper: thm:order). -/
def layerS (m : MapData) (st : St) : St :=
  (pairs m.faces).foldl (fun st ij =>
    (pairs (rest2 m ij.1 ij.2)).foldl (fun st kl => (st.orderVar ij.1 ij.2 kl.1 kl.2).2) st) st

/-- The two transitivity clauses of a triple `k, l, m` on the line `L_ij`. -/
def hClauses (st : St) (i j k l mm : Nat) : St :=
  let kl := st.orderLit i j k l
  let lm := kl.2.orderLit i j l mm
  let km := lm.2.orderLit i j k mm
  (km.2.addClause [-kl.1, -lm.1, km.1]).addClause [kl.1, lm.1, -km.1]

/-- Layer H: each of the `C(n,2)` real line orders is transitive. -/
def layerH (m : MapData) (st : St) : St :=
  (pairs m.faces).foldl (fun st ij =>
    (triples3 (rest2 m ij.1 ij.2)).foldl (fun st t => hClauses st ij.1 ij.2 t.1 t.2.1 t.2.2) st) st

/-- The faces other than `b` and its cut point `r_b`, in increasing order. -/
def cutOthers (m : MapData) (b : Nat) : List Nat := (m.faces.filter (· != b)).tail

/-- The two transitivity clauses of a triple on the line at infinity `L_{0b}`. -/
def aClauses (st : St) (b r x y z : Nat) : St :=
  let xy := st.cutVar b r x y
  let yz := xy.2.cutVar b r y z
  let xz := yz.2.cutVar b r x z
  (xz.2.addClause [-xy.1, -yz.1, xz.1]).addClause [xy.1, yz.1, -xz.1]

/-- Layer A: the cut order `d^b` of each line at infinity, cut at `r_b`, is transitive. -/
def layerA (m : MapData) (st : St) : St :=
  m.faces.foldl (fun st b =>
    let r := m.cutPoint b
    let st := (pairs (cutOthers m b)).foldl (fun st xy => (st.cutVar b r xy.1 xy.2).2) st
    (triples3 (cutOthers m b)).foldl (fun st t => aClauses st b r t.1 t.2.1 t.2.2) st) st

/-- The faces other than `f`. -/
def rest1 (m : MapData) (f : Nat) : List Nat := m.faces.filter (· != f)

/-- The Layer B clause of a face `f` and two faces `a, b` (skipped if `{f,a,b}` is real). -/
def bClause (m : MapData) (st : St) (f a b : Nat) : St :=
  if m.isReal f a b then st else
  let p := boundaryBit m st f a b
  let q := boundaryBit m p.2 f b a
  q.2.addClause [-p.1, -q.1]

/-- Layer B: no two non-adjacent edges of a face cross inside both (paper: lem:B). -/
def layerB (m : MapData) (st : St) : St :=
  m.faces.foldl (fun st f =>
    (pairs (rest1 m f)).foldl (fun st ab => bClause m st f ab.1 ab.2) st) st

/-- The consecutive pairs `(c[i], c[i+1 mod len])` of a cyclic list. -/
def cyclicPairs (c : List Nat) : List (Nat × Nat) := c.zip (c.tail ++ c.take 1)

/-- Sort the vertex triples lexicographically (Python `sorted(triples)`). -/
def lexLe (s t : Nat × Nat × Nat) : Bool :=
  decide (s.1 < t.1) ||
    (s.1 == t.1 && (decide (s.2.1 < t.2.1) || (s.2.1 == t.2.1 && decide (s.2.2 ≤ t.2.2))))

/-- Insertion sort by `lexLe`. -/
def insertLex (t : Nat × Nat × Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [t]
  | u :: l => if lexLe t u then t :: u :: l else u :: insertLex t l

/-- The vertex triples in lexicographic order. -/
def sortTriples : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | t :: l => insertLex t (sortTriples l)

/-- The three vertex clauses of `{f,g,h}`: at most one reflex corner (paper: lem:onereflex). -/
def vertexClauses (m : MapData) (st : St) (f g h : Nat) : St :=
  let p1 := cornerLit m st f g h
  let p2 := cornerLit m p1.2 g f h
  let p3 := cornerLit m p2.2 h f g
  ((p3.2.addClause [-p1.1, -p2.1]).addClause [-p1.1, -p3.1]).addClause [-p2.1, -p3.1]

/-- The products `OnB(f,v;g) ∧ Between(f,g;z1;z0,v)` of the orientation equation, for the
faces `v` in `vs` (in order), appended to `acc`. -/
def orientProducts (m : MapData) (f g z0 z1 : Nat) (edge : Int) :
    List Nat → St → List Int → List Int × St
  | [], st, acc => (acc, st)
  | v :: vs, st, acc =>
    if v == f || v == g || v == z0 || v == z1 then orientProducts m f g z0 z1 edge vs st acc
    else
      let o := st.orderLit f g z1 v
      let btw := o.2.defineXor [edge, o.1]
      let bb := boundaryBit m btw.2 f v g
      let pr := bb.2.defineAnd bb.1 btw.1
      orientProducts m f g z0 z1 edge vs pr.2 (acc ++ [pr.1])

/-- The orientation equation of face `f` (paper: lem:parity): with `g` the first face of the
link cycle and `(z0, z1) = Ends(f,g)`, `z0 < z1`,
`refl(f;g,z1) = ⊕_v OnB(f,v;g) ∧ (Order(f,g,z1,z0) ⊕ Order(f,g,z1,v))`. -/
def orientation (m : MapData) (st : St) (f : Nat) : St :=
  let g := m.linkStart f
  let z := m.endPair f g
  let edge := st.orderLit f g z.2 z.1
  let pr := orientProducts m f g z.1 z.2 edge.1 m.faces edge.2 []
  let c := cornerLit m pr.2 f g z.2
  c.2.assertXor (pr.1 ++ [c.1]) false

/-- Layer I: all corner bits (face by face, in link-cycle order), the vertex clauses, then the
orientation equation of every face (paper: lem:I). -/
def layerI (m : MapData) (st : St) : St :=
  let st := m.faces.foldl (fun st f =>
    (cyclicPairs (m.linkCycle f)).foldl (fun st ab => (cornerLit m st f ab.1 ab.2).2) st) st
  let st := (sortTriples m.triples).foldl (fun st t => vertexClauses m st t.1 t.2.1 t.2.2) st
  m.faces.foldl (fun st f => orientation m st f) st

end Layers

end K12.Encode
