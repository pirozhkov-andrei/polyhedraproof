module

public import K12.Defs.Realization
public import K12.Polygon.Transfer
public import K12.Polygon.Face
public import K12.Polygon.Parity
public import K12.Polygon.Stable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Polygons in a plane of `ℝ³` (paper: lem:sf, lem:parity, lem:adjacency, used by lem:B,
lem:I, lem:onereflex) and the transfer to Tau Ceti's Jordan-curve API

Proofs in `K12/Polygon/`. Throughout, a polygon `p : Polygon Pt m` lies in an affine
plane `H` (`finrank H.direction = 2`), its region is `regionIn H (p.boundary ℝ)`, and an
orientation of `H` is given by a non-zero normal vector `N`.
-/

@[expose] public section

noncomputable section

namespace K12

open Filter Topology Matrix

/-- A plane of `ℝ³`: an affine subspace of dimension 2 together with a unit-free normal. -/
structure PlaneData (H : AffineSubspace ℝ Pt) (N : Fin 3 → ℝ) : Prop where
  finrank_eq : Module.finrank ℝ H.direction = 2
  normal_ne : N ≠ 0
  normal_perp : ∀ v ∈ H.direction, N ⬝ᵥ WithLp.ofLp v = 0

/-- **Chart independence of the region.** For any affine chart `φ : ℂ → ℝ³` onto `H`, the region
bounded in `H` by `φ '' K` is the image of Tau Ceti's `filledHull K`. (Follows from
`Homeomorph.image_filledHull`.) -/
theorem regionIn_chart {H : AffineSubspace ℝ Pt} (φ : ℂ →ᵃ[ℝ] Pt) (hφ : Function.Injective φ)
    (hrange : Set.range φ = H) (K : Set ℂ) :
    regionIn H (φ '' K) = φ '' TauCeti.filledHull K :=
  regionIn_chart' φ hφ hrange K

/-- The region is natural under affine automorphisms of `ℝ³` (used for the reflection of the gauge).
-/
theorem regionIn_map (e : Pt ≃ᵃ[ℝ] Pt) (H : AffineSubspace ℝ Pt) (C : Set Pt) :
    regionIn (H.map (e : Pt →ᵃ[ℝ] Pt)) (e '' C) = e '' regionIn H C :=
  regionIn_map' e H C

/-- A simple polygon in `H` determines `H`: the region in `H` equals the region in the affine
span of its vertices. -/
theorem _root_.Polygon.regionIn_eq_affineSpan {m : ℕ} {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}
    (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H) (hs : p.IsSimple ℝ) :
    p.regionIn H = p.regionIn (affineSpan ℝ (Set.range p)) :=
  regionIn_eq_affineSpan' hH hmem hs

/-- At a non-straight corner of a simple polygon in `H`, reading reflexness along the incoming
edge gives the same answer as along the outgoing edge (both say: interior angle `> π`). -/
theorem _root_.Polygon.isReflexCorner_iff_prev {m : ℕ} {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}
    (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H) (hs : p.IsSimple ℝ)
    (hns : p.HasNoStraightAngles) (i : Fin m) :
    p.IsReflexCorner H i ↔ IsReflexAtIn H (p.boundary ℝ) (p i) (p (prevIdx i)) :=
  isReflexCorner_iff_prev' hH hmem hs hns i

/-- **lem:sf** (one orientation bit per polygon): for a simple polygon in the oriented plane
`(H, N)` with no straight angles there is a bit `s` (`s = 1` iff the traversal is negative) such
that every corner is reflex iff `[turn < 0] ⊕ s`. -/
theorem _root_.Polygon.exists_reflex_iff_turn {m : ℕ} {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}
    {N : Fin 3 → ℝ} (hHN : PlaneData H N) (hmem : ∀ i, p i ∈ H) (hs : p.IsSimple ℝ)
    (hns : p.HasNoStraightAngles) :
    ∃ s : Bool, ∀ i, p.IsReflexCorner H i ↔ (negBit (p.turnAt N i) ^^ s) = true := by
  obtain ⟨s, hs'⟩ :=
    exists_reflex_iff_turn' hHN.finrank_eq hHN.normal_ne hHN.normal_perp hmem hs hns
  exact ⟨s, fun i => (hs' i).2⟩

open Classical in
/-- **lem:parity** (ray parity): for a simple polygon in `H`, a point `x ∈ H` off the polygon and
a direction `d ∈ H.direction`, `d ≠ 0`, such that the open ray `{x + t d | t > 0}` contains no
vertex, the number of edges met by the ray is odd iff `x` lies in the region. -/
theorem _root_.Polygon.odd_card_crossed_iff {m : ℕ} {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}
    (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H) (hs : p.IsSimple ℝ)
    {x d : Pt} (hx : x ∈ H) (hxC : x ∉ p.boundary ℝ) (hd : d ∈ H.direction) (hd0 : d ≠ 0)
    (hvert : ∀ i, ∀ t : ℝ, 0 < t → x + t • d ≠ p i) :
    Odd (Finset.univ.filter (fun i => ∃ t : ℝ, 0 < t ∧ x + t • d ∈ p.edgeSet ℝ i)).card ↔
      x ∈ p.regionIn H :=
  odd_card_crossed_iff' hH hmem hs hx hxC hd hd0 hvert

/-- **Stability** (used for general position): if the vertices of a polygon move continuously, stay
in planes `H x`, and at `x₀` the polygon is simple without straight angles, then nearby it stays
simple without straight angles and every corner keeps its reflexness. -/
theorem _root_.Polygon.eventually_stable {X : Type*} [TopologicalSpace X] {x₀ : X} {m : ℕ}
    (p : X → Polygon Pt m) (hp : ∀ i, ContinuousAt (fun x => p x i) x₀)
    (H : X → AffineSubspace ℝ Pt) (hH : ∀ x, Module.finrank ℝ (H x).direction = 2)
    (hmem : ∀ x i, p x i ∈ H x) (hs : (p x₀).IsSimple ℝ) (hns : (p x₀).HasNoStraightAngles) :
    ∀ᶠ x in 𝓝 x₀, (p x).IsSimple ℝ ∧ (p x).HasNoStraightAngles ∧
      ∀ i, ((p x).IsReflexCorner (H x) i ↔ (p x₀).IsReflexCorner (H x₀) i) :=
  eventually_stable' p hp H hH hmem hs hns

/-! ### Face polygons of a weak realization -/

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

/-- The face polygons of a weak realization lie in their planes, which are planes, and have no
straight angles (paper: lem:step2, which only needs (R1)). -/
theorem WeakRealization.facePolygon_planar (hw : WeakRealization T q) (f : Fin n) :
    Module.finrank ℝ (plane (q f)).direction = 2 ∧ (∀ i, T.facePolygon q f i ∈ plane (q f)) ∧
      (T.facePolygon q f).HasNoStraightAngles :=
  hw.facePolygon_planar' f

/-- The corner of `F^f` at `P_{fab}` is reflex along `E(f,a)` iff it is reflex along `E(f,b)`.
-/
theorem WeakRealization.isReflexAt_comm (hw : WeakRealization T q) {f a b : Fin n}
    (h : {f, a, b} ∈ T.triples) : T.IsReflexAt q f a b ↔ T.IsReflexAt q f b a :=
  hw.isReflexAt_comm' h

/-- Reflexness at `P_{f,u_m,u_{m+1}}` (vertex `m` of the face polygon) read along the outgoing
edge `E(f,u_{m+1})` is the polygon-level corner reflexness. -/
theorem WeakRealization.isReflexAt_iff_isReflexCorner (hw : WeakRealization T q) (f : Fin n)
    (m : Fin (n - 1)) :
    T.IsReflexAt q f (T.linkSeq f ((m : ℕ) + 1)) (T.linkSeq f m) ↔
      (T.facePolygon q f).IsReflexCorner (plane (q f)) m :=
  hw.isReflexAt_iff_isReflexCorner' f m

end K12

end

end
