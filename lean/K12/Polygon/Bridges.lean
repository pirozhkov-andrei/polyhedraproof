module

public import K12.Steps.Polygons
public import K12.Steps.Dictionary
public import K12.Polygon.Local
/-!
# Bridges from the polygon facts to the dictionary and the orientability step

* `planeData_plane`, `R1R2.planeData`: the plane of a covector with non-zero normal is a
  `PlaneData`.
* `NeighbourlyMap.facePolygon_turnAt`: the turn of the face polygon at vertex `m`, with respect to
  `normal (q f)`, is `turnW q f u_m u_{m+1} u_{m-1} u_{m+2}` (paper: lem:turn, the identification
  of `w(f;a,b)` with the polygon turn).
* `Polygon.exists_side`: one side bit per polygon (`PlaneData` form of `exists_side'`).
-/

@[expose] public section

noncomputable section

namespace K12

open Filter Topology Matrix

/-- The plane of a covector with non-zero normal, with that normal. -/
theorem planeData_plane {q : Covec} (h : normal q ≠ 0) : PlaneData (plane q) (normal q) where
  finrank_eq := finrank_direction_plane h
  normal_ne := h
  normal_perp v hv := by
    rw [direction_plane h, LinearMap.mem_ker] at hv
    exact hv

theorem R1R2.planeData {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec} (hr : R1R2 T q)
    (f : Fin n) : PlaneData (plane (q f)) (normal (q f)) :=
  planeData_plane (hr.normal_ne_zero f)

theorem WeakRealization.planeData {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}
    (hw : WeakRealization T q) (f : Fin n) : PlaneData (plane (q f)) (normal (q f)) :=
  hw.toR1R2.planeData f

/-- **The turn of a face polygon is `turnW`** (paper: before lem:turn): at vertex
`m` (`P_{f,u_m,u_{m+1}}`), with `x = u_{m-1}` and `y = u_{m+2}` the far ends of the two edges. -/
theorem NeighbourlyMap.facePolygon_turnAt {n : ℕ} (T : NeighbourlyMap n) (q : Fin n → Covec)
    (f : Fin n) (m : Fin (n - 1)) :
    (T.facePolygon q f).turnAt (normal (q f)) m =
      turnW q f (T.linkSeq f m) (T.linkSeq f ((m : ℕ) + 1)) (T.linkSeq f (prevIdx m))
        (T.linkSeq f ((m : ℕ) + 2)) := by
  rw [Polygon.turnAt, turnW, T.facePolygon_prev, T.facePolygon_next, T.facePolygon_apply',
    T.linkSeq_prevIdx, show (m : ℕ) + 2 = (m : ℕ) + 1 + 1 by ring, T.linkSeq_succ f ((m : ℕ) + 1),
    T.linkSeq_succ f m, vertexPt_swap23 q f (T.linkSeq f m)]

section Statements

variable {m : ℕ} {p : Polygon Pt m} {H : AffineSubspace ℝ Pt} {N : Fin 3 → ℝ}

/-- **One side bit per polygon**: there is `ℓ = ±1` such that, at every point `x` of an edge `i`
that is not a vertex, the germ `x + ℓ δ (N × d)` (`d = p (i+1) - p i`) lies in the open interior
and the germ `x - ℓ δ (N × d)` lies outside the region. -/
theorem _root_.Polygon.exists_side (hHN : PlaneData H N) (hmem : ∀ i, p i ∈ H)
    (hs : p.IsSimple ℝ) (hns : p.HasNoStraightAngles) :
    ∃ ℓ : ℝ, (ℓ = 1 ∨ ℓ = -1) ∧ ∀ i, ∀ x ∈ p.edgeSet ℝ i, (∀ j, x ≠ p j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        x + (ℓ * δ) • leftNormal N (p (nextIdx i) - p i) ∈ p.regionIn H \ p.boundary ℝ ∧
        x - (ℓ * δ) • leftNormal N (p (nextIdx i) - p i) ∉ p.regionIn H :=
  exists_side' hHN.finrank_eq hHN.normal_ne hHN.normal_perp hmem hs hns

end Statements

end K12

end

end
