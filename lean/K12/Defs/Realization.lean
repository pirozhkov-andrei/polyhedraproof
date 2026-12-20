module

public import K12.Defs.Map
public import K12.Defs.Polygon
public import Mathlib.Analysis.Convex.Hull
/-!
# Realizations (paper: def:realization) and weak realizations

For a neighbourly map `T` on `n` faces and covectors `q : Fin n → Covec`:

* `E(i,j)` (`NeighbourlyMap.edge`) is the segment of `L_{ij}` between `P_{ijk}` and `P_{ijl}`,
  `{k,l} = Ends(i,j)`; we write it as the convex hull of `{P_{ijk} | k ∈ Ends(i,j)}`, which is
  that segment when `Ends(i,j)` has two elements (M1).
* The face polygon of `f` (`NeighbourlyMap.facePolygon`) has the vertex sequence
  `(P_{f,u,σ_f(u)})` along the link cycle `σ_f` of `f`, starting from `u_0 = linkStart f` in the
  direction of `linkPerm f` (the release convention); it has `n-1` vertices. Another start or
  direction would rotate or reverse the vertex list, which changes neither simplicity nor the
  boundary set.
* `F^f` (`NeighbourlyMap.face`) is the closed region bounded in `h_f` by that polygon
  (`regionIn (plane (q f))`).

`IsRealization T q` is (R1)–(R4) of def:realization. `WeakRealization T q` keeps (R1) and (R2)
and replaces (R3), (R4) by the conclusion of lem:onereflex (at most one reflex corner per
vertex); it is the open condition the rest of the proof works with.
-/

@[expose] public section

noncomputable section

namespace K12

open Finset

namespace NeighbourlyMap

variable {n : ℕ} (T : NeighbourlyMap n) (q : Fin n → Covec)

/-- `E(i,j)`: the segment of `L_{ij}` between the two points `P_{ijk}`, `k ∈ Ends(i,j)`
(paper: def:realization). -/
def edge (i j : Fin n) : Set Pt :=
  convexHull ℝ ((fun k => vertexPt q i j k) '' (T.ends i j : Set (Fin n)))

/-- The polygon of face `f`: vertex `m` is `P_{f, u_m, u_{m+1}}` with `u_m = σ_f^m(u_0)` the
traversal of the link of `f` (paper: def:realization). -/
noncomputable def facePolygon (f : Fin n) : _root_.Polygon Pt (n - 1) :=
  ⟨fun m => vertexPt q f (T.linkSeq f m) (T.linkSeq f ((m : ℕ) + 1))⟩

/-- The boundary `∂F^f` of the face `f` (the union of the edges of its polygon). -/
def faceBoundary (f : Fin n) : Set Pt := (T.facePolygon q f).boundary ℝ

/-- `F^f`: the closed region bounded in `h_f` by the polygon of `f` (paper: def:realization). -/
def face (f : Fin n) : Set Pt := regionIn (plane (q f)) (T.faceBoundary q f)

/-- The corner of `F^f` at the vertex `P_{fab}` is reflex, read along the edge `E(f,a)`: a germ of
the ray of `L_{fa}` from `P_{fab}` opposite to `E(f,a)` lies in the interior of `F^f`
(paper: proof of lem:onereflex). Any point `w ≠ P_{fab}` of `E(f,a)` determines that ray. -/
def IsReflexAt (f a b : Fin n) : Prop :=
  ∃ w ∈ T.edge q f a, w ≠ vertexPt q f a b ∧
    IsReflexAtIn (plane (q f)) (T.faceBoundary q f) (vertexPt q f a b) w

end NeighbourlyMap

variable {n : ℕ}

/-- **Realization** of a neighbourly map (paper: def:realization, (R1)–(R4)). -/
structure IsRealization (T : NeighbourlyMap n) (q : Fin n → Covec) : Prop where
  /-- (R1) at every vertex `{i,j,k} ∈ T` the normals are linearly independent … -/
  indep : ∀ i j k, {i, j, k} ∈ T.triples →
    LinearIndependent ℝ ![normal (q i), normal (q j), normal (q k)]
  /-- (R1) … and the `|T|` points `P_{ijk}` so obtained are pairwise distinct. -/
  distinct : ∀ i j k i' j' k', {i, j, k} ∈ T.triples → {i', j', k'} ∈ T.triples →
    vertexPt q i j k = vertexPt q i' j' k' → ({i, j, k} : Finset (Fin n)) = {i', j', k'}
  /-- (R2) every face polygon is simple. -/
  simple : ∀ f, (T.facePolygon q f).IsSimple ℝ
  /-- (R3) `F^i ∩ F^j = E(i,j)` for `i ≠ j`. -/
  inter : ∀ i j, i ≠ j → T.face q i ∩ T.face q j = T.edge q i j
  /-- (R4) the planes are pairwise distinct. -/
  planes_ne : ∀ i j, i ≠ j → plane (q i) ≠ plane (q j)

/-- **Weak realization**: (R1), (R2), and at every vertex at most one of the three corners is
reflex (the conclusion of lem:onereflex), without (R3) and (R4). The last condition quantifies
over all orderings of the vertex: for faces `f ≠ g` at the vertex `{f,g,h}`, the corners of `F^f`
and `F^g` there, both read along their common edge `E(f,g) = E(g,f)`, are not both reflex. -/
structure WeakRealization (T : NeighbourlyMap n) (q : Fin n → Covec) : Prop where
  indep : ∀ i j k, {i, j, k} ∈ T.triples →
    LinearIndependent ℝ ![normal (q i), normal (q j), normal (q k)]
  distinct : ∀ i j k i' j' k', {i, j, k} ∈ T.triples → {i', j', k'} ∈ T.triples →
    vertexPt q i j k = vertexPt q i' j' k' → ({i, j, k} : Finset (Fin n)) = {i', j', k'}
  simple : ∀ f, (T.facePolygon q f).IsSimple ℝ
  oneReflex : ∀ f g h, {f, g, h} ∈ T.triples → ¬ (T.IsReflexAt q f g h ∧ T.IsReflexAt q g f h)

/-- The 13 brackets pinned positive by the gauge of release 1.0.0 with gauge face `1` (paper:
cor:gauge and the remark after it; `neighbourly.encoding.gauge.gauge_targets(12, 1)`), as 4-subsets
of the labels `0..12` (`0` = plane at infinity, `i+1` = face `q i`). `gaugeBrackets_eq_gaugeTargets`
proves that this list is the encoder's choice. -/
def gaugeBrackets : List (Finset (Fin 13)) :=
  [{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 2, 8},
   {0, 1, 2, 9}, {0, 1, 2, 10}, {0, 1, 2, 11}, {0, 1, 2, 12}, {0, 1, 3, 4}, {1, 2, 3, 4},
   {0, 2, 3, 4}]

/-- The covectors are **in gauge**: the 13 pinned brackets are positive, i.e. their bits `X_S`
are `0` (paper: cor:gauge, unit clauses `¬X_{S_k}`). -/
def Gauged (q : Fin 12 → Covec) : Prop := ∀ S ∈ gaugeBrackets, 0 < bracketSet (ext q) S

/-! ### Small facts pinning the definitions -/

theorem linearIndependent_iff_normalDet_ne_zero (q : Fin n → Covec) (i j k : Fin n) :
    LinearIndependent ℝ ![normal (q i), normal (q j), normal (q k)] ↔ normalDet q i j k ≠ 0 := by
  rw [normalDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit]
  rfl

end K12

end

end
