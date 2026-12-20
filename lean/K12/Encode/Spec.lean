import K12.Encode.Gauge

/-!
# The specification of the formula (paper: def:formula)

`Spec m φ x s` says that the bracket bits `x` and the face orientation bits `s` satisfy every
condition the formula `formula m φ` imposes, written with the article's derived bits rather
than with variable numbers. `K12.Encode.formula_satisfiable_of_spec` proves that such `x, s`
extend to a satisfying assignment of the emitted CNF; the geometric part of the proof
(paper: thm:necessity) has to provide `x, s` with `Spec` from a realization.

## Conventions (all of them are those of the release encoder, `packages/neighbourly`)

* **Elements.** `0` is the plane at infinity, the faces are `1..n` (`IsFace`).
* **Brackets.** `x a b c d` is the bit `X_{abcd}` for a *sorted* 4-tuple `a < b < c < d` of
  elements: `X_S = 1` iff `[S] < 0` (paper sec:dictionary). Values of `x` at other arguments
  are never used. For an ordered tuple, `X x a b c d = X_{sort} ⊕ par(σ)` with `par(σ)` the
  parity of the sorting permutation (`perm4Parity`, `true` = odd): paper sec:dictionary,
  `X_{σ(S)} = X_S ⊕ par(σ)`; Python `bracket_literal`.
* **Order bits** (paper Layer S, thm:order). `o x i j k l = X_{0ijk} ⊕ X_{0ijl} ⊕ X_{ijkl}`
  with the bracket indices in exactly this order; it is the variable `o^{ij}_{kl}` for
  `i < j`, `k < l`. `ord x i j k l` is the symbol `o^{ij}_{kl}` in any index order: each
  reversed pair complements it (paper, the paragraph after Layer A). By thm:order it is
  `Ord(i,j;k,l)`, "`P_{ijk}` precedes `P_{ijl}` along `n_i × n_j`", for distinct faces.
* **Cut order** (paper Layer A). `d x m b u v = X_{0buv} ⊕ X_{0b r u} ⊕ X_{0b r v}` with
  `r = r_b = m.cutPoint b`, the smallest face other than `b`; it is the variable `d^b_{uv}`
  for `u < v`.
* **Ends.** `m.endPair i j = (z0, z1)` lists `Ends(i,j)` with `z0 ≤ z1`.
* **OnB** (paper def:onb). `onb x m i j u = Ord(i,j;z0,u) ⊕ Ord(i,j;z1,u)` for
  `(z0,z1) = Ends(i,j)`; the formula has one variable per unordered pair `{i,j}`, which is the
  same bit for `u ∉ Ends(i,j)` (see `WellFormed`).
* **Link cycles.** `m.linkCycle f` starts at the smallest face other than `f` and proceeds to
  the smaller of its two neighbours (paper sec:geometric, "In release 1.0.0 …").
  `m.cornerPair f a b` writes a corner pair in the direction of that cycle.
* **Corner bits** (paper lem:turn, lem:sf, rem:order-matters). For `(a,b)` in link-cycle order
  `negTurn x m f a b = 1 ⊕ Ord(f,a;x,b) ⊕ Ord(f,b;a,y) ⊕ X_{0fab}` with
  `Ends(f,a) = {b,x}`, `Ends(f,b) = {a,y}` (`x = m.farEnd f a b`, `y = m.farEnd f b a`); it is
  `[w(f;a,b) < 0]`. `refl x s m f a b = negTurn (cornerPair f a b) ⊕ s f`, for either order
  of `a, b`. `s f` is the orientation bit of face `f` (paper lem:sf).
* **Orientation equation** (paper lem:parity, Layer I). `g = m.linkStart f` (the first face of
  the link cycle), `(z0, z1) = Ends(f,g)` with `z1` the larger label;
  `refl(f;g,z1) = ⊕_{v ∉ {f,g,z0,z1}} OnB(f,v;g) ∧ (Ord(f,g;z1,z0) ⊕ Ord(f,g;z1,v))`.
* **Gauge** (paper sec:gauge). The brackets `gaugeTargets n φ` (for `n = 12`, `φ = 1`:
  `gaugeTargets_12_1`) have bit `0`, i.e. are positive.

`maps59_wellFormed` (`K12/Encode/WellFormed.lean`) gives `WellFormed` for the 59 maps.
-/

namespace K12.Encode

/-- Bracket bits: `x a b c d` is `X_{abcd}` (`1` iff `[a,b,c,d] < 0`) for `a < b < c < d`. -/
abbrev BracketBits := Nat → Nat → Nat → Nat → Bool

/-- `i` is a face of the map: `1 ≤ i ≤ n`. -/
def MapData.IsFace (m : MapData) (i : Nat) : Prop := 1 ≤ i ∧ i ≤ m.n

namespace Spec

variable (x : BracketBits) (s : Nat → Bool) (m : MapData)

/-- `X_{abcd}` for an ordered tuple: the bit of the sorted tuple, complemented when the sorting
permutation is odd (paper sec:dictionary; Python `bracket_literal`). -/
def X (a b c d : Nat) : Bool :=
  let t := sort4 a b c d
  x t.1 t.2.1 t.2.2.1 t.2.2.2 ^^ perm4Parity a b c d

/-- The order bit `o^{ij}_{kl} = X_{0ijk} ⊕ X_{0ijl} ⊕ X_{ijkl}` (paper Layer S, thm:order),
the variable for `i < j`, `k < l`. -/
def o (i j k l : Nat) : Bool := X x 0 i j k ^^ X x 0 i j l ^^ X x i j k l

/-- The symbol `o^{ij}_{kl}` for any index order: reversing `i,j` or `k,l` complements it
(paper, after Layer A). This is `Ord(i,j;k,l)` of thm:order (Python `order_literal`). -/
def ord (i j k l : Nat) : Bool :=
  if j < i then (if l < k then o x j i l k else !o x j i k l)
  else (if l < k then !o x i j l k else o x i j k l)

/-- The cut-order bit `d^b_{uv} = X_{0buv} ⊕ X_{0b r_b u} ⊕ X_{0b r_b v}` (paper Layer A),
the variable for `u < v`; `r_b = m.cutPoint b` is the smallest face other than `b`. -/
def d (b u v : Nat) : Bool :=
  X x 0 b u v ^^ X x 0 b (m.cutPoint b) u ^^ X x 0 b (m.cutPoint b) v

/-- `OnB(i,j;u) = Ord(i,j;z0,u) ⊕ Ord(i,j;z1,u)` with `{z0,z1} = Ends(i,j)` (paper def:onb):
`P_{iju}` lies inside the edge `E(i,j)` (lem:onb). -/
def onb (i j u : Nat) : Bool :=
  let z := m.endPair i j
  ord x i j z.1 u ^^ ord x i j z.2 u

/-- `[w(f;a,b) < 0] = 1 ⊕ Ord(f,a;x,b) ⊕ Ord(f,b;a,y) ⊕ X_{0fab}` (paper lem:turn) for a
corner `(a,b)` of `f` in link-cycle order, `Ends(f,a) = {b,x}`, `Ends(f,b) = {a,y}`. -/
def negTurn (f a b : Nat) : Bool :=
  !(ord x f a (m.farEnd f a b) b ^^ ord x f b a (m.farEnd f b a) ^^ X x 0 f a b)

/-- The corner bit `refl(f;a,b) = [w(f;a,b) < 0] ⊕ s_f` (paper lem:sf), the pair being put in
link-cycle order first (paper rem:order-matters): "the corner of `F^f` at `P_{fab}` is
reflex". -/
def refl (f a b : Nat) : Bool :=
  let p := m.cornerPair f a b
  negTurn x m f p.1 p.2 ^^ s f

/-- One term of the orientation equation: `C_v ∧ B_v` with `C_v = OnB(f,v;g)`,
`B_v = Ord(f,g;z1,z0) ⊕ Ord(f,g;z1,v)` (paper lem:parity). -/
def parityTerm (f g z0 z1 v : Nat) : Bool :=
  onb x m f v g && (ord x f g z1 z0 ^^ ord x f g z1 v)

/-- The right-hand side of the orientation equation of face `f` (paper lem:parity, Layer I):
the XOR of `parityTerm` over the faces `v ∉ {f, g, z0, z1}`, where `g = m.linkStart f` and
`(z0, z1) = Ends(f,g)`, `z0 < z1`. -/
def orientRhs (f : Nat) : Bool :=
  let g := m.linkStart f
  let z := m.endPair f g
  m.faces.foldl (fun acc v =>
    if v = f ∨ v = g ∨ v = z.1 ∨ v = z.2 then acc else acc ^^ parityTerm x m f g z.1 z.2 v)
    false

end Spec

open Spec in
/-- The conditions of the formula `formula m gaugeFace` on the bracket bits `x` and the
orientation bits `s` (paper def:formula; layers S, H, A in sec:chirotope, B and I in
sec:geometric, gauge in sec:gauge). Layer S and the defining clauses of the auxiliary
variables are definitions and impose nothing; what remains is listed here. -/
structure Spec (m : MapData) (gaugeFace : Nat) (x : BracketBits) (s : Nat → Bool) : Prop where
  /-- Layer H: on each real line `L_ij` (`i < j`) the order is transitive, in both
  orientations, for every triple `k < l < p` of the other faces. -/
  H : ∀ i j k l p, m.IsFace i → m.IsFace j → m.IsFace k → m.IsFace l → m.IsFace p →
    i < j → k < l → l < p → k ≠ i → k ≠ j → l ≠ i → l ≠ j → p ≠ i → p ≠ j →
    (o x i j k l = true → o x i j l p = true → o x i j k p = true) ∧
    (o x i j k l = false → o x i j l p = false → o x i j k p = false)
  /-- Layer A: for each face `b`, the cut order `d^b` is transitive, in both orientations, on
  every triple `u < v < w` of faces other than `b` and `r_b`. -/
  A : ∀ b u v w, m.IsFace b → m.IsFace u → m.IsFace v → m.IsFace w →
    u < v → v < w → u ≠ b → v ≠ b → w ≠ b →
    u ≠ m.cutPoint b → v ≠ m.cutPoint b → w ≠ m.cutPoint b →
    (d x m b u v = true → d x m b v w = true → d x m b u w = true) ∧
    (d x m b u v = false → d x m b v w = false → d x m b u w = false)
  /-- Layer B: for a face `f` and faces `a < b` with `{f,a,b}` not a vertex, not both
  `OnB(f,a;b)` and `OnB(f,b;a)` (paper lem:B). -/
  B : ∀ f a b, m.IsFace f → m.IsFace a → m.IsFace b → a ≠ f → b ≠ f → a < b →
    m.isReal f a b = false → ¬ (onb x m f a b = true ∧ onb x m f b a = true)
  /-- Layer I, vertex clauses: at most one of the three corners at a vertex is reflex
  (paper lem:onereflex). -/
  vertex : ∀ f g h, (f, g, h) ∈ m.triples →
    ¬ (refl x s m f g h = true ∧ refl x s m g f h = true) ∧
    ¬ (refl x s m f g h = true ∧ refl x s m h f g = true) ∧
    ¬ (refl x s m g f h = true ∧ refl x s m h f g = true)
  /-- Layer I, orientation equation of every face (paper lem:parity). -/
  orientation : ∀ f, m.IsFace f →
    refl x s m f (m.linkStart f) (m.endPair f (m.linkStart f)).2 = orientRhs x m f
  /-- The gauge: the pinned brackets are positive (paper cor:gauge). -/
  gauge : ∀ S ∈ gaugeTargets m.n gaugeFace, x S.1 S.2.1 S.2.2.1 S.2.2.2 = false

/-- The structural facts about a map that the formula relies on: at least two faces, and for
distinct faces `i, j, u`, `u ∈ Ends(i,j)` exactly when `{i,j,u}` is a real vertex (paper
def:map; true of every neighbourly map, in particular of the 59 maps). -/
structure MapData.WellFormed (m : MapData) : Prop where
  two_le : 2 ≤ m.n
  ends : ∀ i j u, m.IsFace i → m.IsFace j → m.IsFace u → i ≠ j → u ≠ i → u ≠ j →
    (m.isReal i j u = true ↔ u = (m.endPair i j).1 ∨ u = (m.endPair i j).2)

end K12.Encode
