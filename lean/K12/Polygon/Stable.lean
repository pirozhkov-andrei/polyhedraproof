module

public import K12.Polygon.Transfer
public import TauCeti.Analysis.Convex.Between
/-!
# Stability of simplicity and of the reflex pattern

If the vertices of a polygon move continuously in planes `H x`, and at `x₀` the polygon is simple
with no straight angles, then nearby it stays simple with no straight angles and keeps the
reflexness of every corner (`eventually_stable'`).

* No straight angles: the corner vectors `cvec P i = (P i - P prev) × (P next - P i)` are non-zero
  (`cross3_ne_zero_iff`), an open condition.
* Simplicity: two non-adjacent edges stay disjoint (the set of quadruples of end points of meeting
  segments is closed, `isClosed_segMeet`), and two adjacent edges meet only at their common
  vertex while the corner is not straight (Tau Ceti `affineSegment_inter_eq_endpoint`).
* Reflex pattern: by lem:sf with the normal `cvec P k`, corners `i` and `k` have the same
  reflexness iff `cvec P i ⬝ cvec P k > 0` (`reflex_iff_iff_dot`), a stable condition; and a
  vertex of maximal norm is never reflex (`not_isReflexCorner_of_max`), while the vertices of
  maximal norm nearby are among those of maximal norm at `x₀`.
-/

@[expose] public section

noncomputable section

namespace K12

open Set Metric Filter Topology Matrix

namespace Stable

/-! ### Three points -/

theorem pair_eq_zero_of_not_collinear {u v w : Pt} (h : ¬ Collinear ℝ ({u, v, w} : Set Pt))
    (s t : ℝ) (hst : s • (v - u) + t • (w - v) = 0) : s = 0 ∧ t = 0 := by
  by_contra hne
  apply h
  rw [collinear_iff_of_mem (p₀ := v) (by simp)]
  by_cases ht : t = 0
  · have hs : s ≠ 0 := fun hs => hne ⟨hs, ht⟩
    rw [ht, zero_smul, add_zero, smul_eq_zero] at hst
    have huv : u = v := (sub_eq_zero.mp (hst.resolve_left hs)).symm
    refine ⟨w - v, fun p hp => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by rw [huv, zero_smul, zero_vadd]⟩
    · exact ⟨0, by rw [zero_smul, zero_vadd]⟩
    · exact ⟨1, by rw [one_smul, vadd_eq_add, sub_add_cancel]⟩
  · refine ⟨v - u, fun p hp => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨-1, by rw [vadd_eq_add]; module⟩
    · exact ⟨0, by rw [zero_smul, zero_vadd]⟩
    · refine ⟨-(s / t), ?_⟩
      have h1 : t • (p - v) = -(s • (v - u)) := eq_neg_of_add_eq_zero_right hst
      have h2 : p - v = -(s / t) • (v - u) := by
        calc p - v = t⁻¹ • (t • (p - v)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = -(s / t) • (v - u) := by rw [h1, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      rw [vadd_eq_add, ← h2, sub_add_cancel]

theorem linearIndependent_of_not_collinear {u v w : Pt} (h : ¬ Collinear ℝ ({u, v, w} : Set Pt)) :
    LinearIndependent ℝ ![v - u, w - v] :=
  LinearIndependent.pair_iff.mpr (pair_eq_zero_of_not_collinear h)

theorem linearIndependent_ofLp_of_not_collinear {u v w : Pt}
    (h : ¬ Collinear ℝ ({u, v, w} : Set Pt)) :
    LinearIndependent ℝ ![WithLp.ofLp (v - u), WithLp.ofLp (w - v)] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => pair_eq_zero_of_not_collinear h s t ?_
  apply WithLp.ofLp_injective 2
  simpa using hst

/-- The corner vector of three points. -/
def cross3 (u v w : Pt) : Fin 3 → ℝ := WithLp.ofLp (v - u) ⨯₃ WithLp.ofLp (w - v)

theorem cross3_ne_zero_iff {u v w : Pt} :
    cross3 u v w ≠ 0 ↔ ¬ Collinear ℝ ({u, v, w} : Set Pt) := by
  constructor
  · intro h hcol
    apply h
    rw [collinear_iff_of_mem (p₀ := v) (by simp)] at hcol
    obtain ⟨d, hd⟩ := hcol
    obtain ⟨r₁, hr₁⟩ := hd u (by simp)
    obtain ⟨r₂, hr₂⟩ := hd w (by simp)
    rw [vadd_eq_add] at hr₁ hr₂
    have e1 : v - u = (-r₁) • d := by rw [hr₁]; module
    have e2 : w - v = r₂ • d := by rw [hr₂]; module
    rw [cross3, e1, e2, WithLp.ofLp_smul, WithLp.ofLp_smul, LinearMap.map_smul₂, map_smul,
      cross_self, smul_zero, smul_zero]
  · intro h
    exact (crossProduct_ne_zero_iff_linearIndependent).mpr
      (linearIndependent_ofLp_of_not_collinear h)

theorem continuous_cross3 :
    Continuous (fun q : Pt × Pt × Pt => cross3 q.1 q.2.1 q.2.2) := by
  simp only [cross3, cross_apply]
  fun_prop

/-- In a plane, the corner vector of three non-collinear points is a normal. -/
theorem cross3_perp {H : AffineSubspace ℝ Pt} (hH : Module.finrank ℝ H.direction = 2)
    {u v w : Pt} (hu : u ∈ H) (hv : v ∈ H) (hw : w ∈ H)
    (h : ¬ Collinear ℝ ({u, v, w} : Set Pt)) :
    ∀ z ∈ H.direction, cross3 u v w ⬝ᵥ WithLp.ofLp z = 0 := by
  have hli := linearIndependent_of_not_collinear h
  have ha : v - u ∈ H.direction := AffineSubspace.vsub_mem_direction hv hu
  have hb : w - v ∈ H.direction := AffineSubspace.vsub_mem_direction hw hv
  have hle : Submodule.span ℝ (Set.range ![v - u, w - v]) ≤ H.direction := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ha
    · exact hb
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hH])
  intro z hz
  rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, rfl⟩ := hz
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, cross3]
  rw [dotProduct_comm, dot_self_cross, dotProduct_comm, dot_cross_self]
  simp

/-! ### Corner vectors of a polygon -/

variable {m : ℕ}

/-- The corner vector at vertex `i`; `turnAt N i = cvec P i ⬝ᵥ N`. -/
def cvec (P : Polygon Pt m) (i : Fin m) : Fin 3 → ℝ :=
  cross3 (P (prevIdx i)) (P i) (P (nextIdx i))

theorem turnAt_eq (P : Polygon Pt m) (N : Fin 3 → ℝ) (i : Fin m) :
    P.turnAt N i = cvec P i ⬝ᵥ N := rfl

theorem dotProduct_self_pos {N : Fin 3 → ℝ} (h : N ≠ 0) : 0 < N ⬝ᵥ N := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (N i)) fun h0 => h ?_
  exact dotProduct_self_eq_zero.mp h0.symm

/-- **Pairwise form of lem:sf**: corners `i` and `k` have the same reflexness iff their corner
vectors point to the same side. -/
theorem reflex_iff_iff_dot {P : Polygon Pt m} {H : AffineSubspace ℝ Pt}
    (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, P i ∈ H) (hs : P.IsSimple ℝ)
    (hns : P.HasNoStraightAngles) (i k : Fin m) :
    cvec P i ⬝ᵥ cvec P k ≠ 0 ∧
      ((P.IsReflexCorner H i ↔ P.IsReflexCorner H k) ↔ 0 < cvec P i ⬝ᵥ cvec P k) := by
  have hN : cvec P k ≠ 0 := cross3_ne_zero_iff.mpr (hns k)
  have hperp := cross3_perp hH (hmem _) (hmem k) (hmem _) (hns k)
  obtain ⟨s, hs'⟩ := exists_reflex_iff_turn' hH hN hperp hmem hs hns
  have hk := hs' k
  have hi := hs' i
  rw [turnAt_eq] at hk hi
  have hkk := dotProduct_self_pos hN
  refine ⟨hi.1, ?_⟩
  rw [hi.2, hk.2]
  have hne := hi.1
  simp only [negBit, not_lt.mpr hkk.le, decide_false, Bool.false_xor]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt, decide_true, not_lt.mpr hlt.le, iff_false]
    cases s <;> simp
  · simp only [not_lt.mpr hgt.le, decide_false, Bool.false_xor, hgt]

/-! ### The vertex of maximal norm is not reflex -/

theorem not_isReflexCorner_of_max {P : Polygon Pt m} {H : AffineSubspace ℝ Pt}
    (hmem : ∀ i, P i ∈ H) {k : Fin m} (hne : P (nextIdx k) ≠ P k)
    (hmax : ∀ j, ‖P j‖ ≤ ‖P k‖) : ¬ P.IsReflexCorner H k := by
  set v := P k
  set w := P (nextIdx k)
  set R := ‖v‖
  have hC : P.boundary ℝ ⊆ closedBall 0 R := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hj
    exact (convex_closedBall 0 R).segment_subset (mem_closedBall_zero_iff.mpr (hmax j))
      (mem_closedBall_zero_iff.mpr (hmax _)) hj
  set d := v - w
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdH : d ∈ H.direction := AffineSubspace.vsub_mem_direction (hmem k) (hmem _)
  have hfar : ∀ r : ℝ, 0 < r → R < ‖v + r • d‖ := by
    intro r hr
    have hinner : 0 ≤ inner ℝ v d := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have := real_inner_le_norm v w
      have := hmax (nextIdx k)
      nlinarith [norm_nonneg v, norm_nonneg w]
    have hd : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hsq : R ^ 2 < ‖v + r • d‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have : 0 < (r * ‖d‖) ^ 2 := by positivity
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  intro hreflex
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • (v - w) ∈ regionIn H (P.boundary ℝ) \ P.boundary ℝ :=
    hreflex
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hy : v + t • d ∈ H := by
    have := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hdH) (hmem k)
    rwa [vadd_eq_add, add_comm] at this
  refine notMem_regionIn_of_ray hy hdH hd0 (fun s hs hsC => ?_) ht.1
  have := hfar (t + s) (by have : (0 : ℝ) < t := ht0; linarith)
  rw [add_smul, ← add_assoc] at this
  have := mem_closedBall_zero_iff.mp (hC hsC)
  linarith

/-! ### Meeting segments form a closed set -/

/-- Quadruples `((a, b), (c, d))` such that the segments `[a, b]` and `[c, d]` meet. -/
def SegMeet : Set ((Pt × Pt) × (Pt × Pt)) :=
  {q | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
    AffineMap.lineMap q.1.1 q.1.2 s = AffineMap.lineMap q.2.1 q.2.2 t}

theorem isClosed_segMeet : IsClosed SegMeet := by
  have hS : IsClosed {z : ((Pt × Pt) × (Pt × Pt)) × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) |
      AffineMap.lineMap z.1.1.1 z.1.1.2 (z.2.1 : ℝ) =
        AffineMap.lineMap z.1.2.1 z.1.2.2 (z.2.2 : ℝ)} := by
    simp only [AffineMap.lineMap_apply_module]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hc := isClosedMap_fst_of_compactSpace _ hS
  convert hc using 1
  ext q
  constructor
  · rintro ⟨s, hs, t, ht, h⟩
    exact ⟨(q, (⟨s, hs⟩, ⟨t, ht⟩)), h, rfl⟩
  · rintro ⟨⟨q', ⟨s, hs⟩, ⟨t, ht⟩⟩, h, rfl⟩
    exact ⟨s, hs, t, ht, h⟩

theorem edges_meet_iff (P : Polygon Pt m) (i j : Fin m) :
    (∃ z, z ∈ P.edgeSet ℝ i ∧ z ∈ P.edgeSet ℝ j) ↔
      ((P i, P (nextIdx i)), (P j, P (nextIdx j))) ∈ SegMeet := by
  simp only [Polygon.edgeSet, affineSegment, mem_image, SegMeet, mem_ofPred_eq, nextIdx]
  constructor
  · rintro ⟨z, ⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    exact ⟨s, hs, t, ht, h.symm⟩
  · rintro ⟨s, hs, t, ht, h⟩
    exact ⟨_, ⟨s, hs, rfl⟩, ⟨t, ht, h.symm⟩⟩

/-! ### Simplicity from the local data -/

/-- A polygon without straight angles whose non-adjacent edges are disjoint is simple. -/
theorem isSimple_of {P : Polygon Pt m} (hns : P.HasNoStraightAngles)
    (hdisj : ∀ i j, i ≠ j → j ≠ nextIdx i → i ≠ nextIdx j →
      ((P i, P (nextIdx i)), (P j, P (nextIdx j))) ∉ SegMeet) : P.IsSimple ℝ := by
  have hind : ∀ i : Fin m, AffineIndependent ℝ
      ![P i, P (nextIdx i), P (nextIdx (nextIdx i))] := by
    intro i
    rw [affineIndependent_iff_not_collinear_set]
    have := hns (nextIdx i)
    rwa [nextIdx, Planar.prevIdx_finRotate] at this
  refine ⟨fun i => ?_, fun i j z hij hi hj => ?_⟩
  · intro he
    apply (hind i).injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact he
  · by_cases h1 : j = nextIdx i
    · left
      refine ⟨h1, ?_⟩
      have hz : z ∈ affineSegment ℝ (P i) (P (nextIdx i)) ∩
          affineSegment ℝ (P (nextIdx i)) (P (nextIdx (nextIdx i))) := by
        refine ⟨hi, ?_⟩
        rw [h1] at hj; exact hj
      rw [(hind i).affineSegment_inter_eq_endpoint, mem_singleton_iff] at hz
      rw [hz, h1]
    · by_cases h2 : i = nextIdx j
      · right
        refine ⟨h2, ?_⟩
        have hz : z ∈ affineSegment ℝ (P j) (P (nextIdx j)) ∩
            affineSegment ℝ (P (nextIdx j)) (P (nextIdx (nextIdx j))) := by
          refine ⟨hj, ?_⟩
          rw [h2] at hi; exact hi
        rw [(hind j).affineSegment_inter_eq_endpoint, mem_singleton_iff] at hz
        rw [hz, h2]
      · exact absurd ((edges_meet_iff P i j).mp ⟨z, hi, hj⟩) (hdisj i j hij h1 h2)

end Stable

open Stable in
/-- **Stability** of simplicity, of the absence of straight angles and of the reflex pattern,
with the planes only required near `x₀`. -/
theorem _root_.Polygon.eventually_stable_of_eventually {X : Type*} [TopologicalSpace X] {x₀ : X}
    {m : ℕ}
    (p : X → Polygon Pt m) (hp : ∀ i, ContinuousAt (fun x => p x i) x₀)
    (H : X → AffineSubspace ℝ Pt)
    (hloc : ∀ᶠ x in 𝓝 x₀, Module.finrank ℝ (H x).direction = 2 ∧ ∀ i, p x i ∈ H x)
    (hs : (p x₀).IsSimple ℝ) (hns : (p x₀).HasNoStraightAngles) :
    ∀ᶠ x in 𝓝 x₀, (p x).IsSimple ℝ ∧ (p x).HasNoStraightAngles ∧
      ∀ i, ((p x).IsReflexCorner (H x) i ↔ (p x₀).IsReflexCorner (H x₀) i) := by
  obtain ⟨hH₀, hmem₀⟩ := hloc.self_of_nhds
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Eventually.of_forall fun x =>
      ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  have : NeZero m := ⟨hm.ne'⟩
  -- continuity of the corner vectors
  have hcv : ∀ i, ContinuousAt (fun x => cvec (p x) i) x₀ := by
    intro i
    have h3 : ContinuousAt (fun x => (p x (prevIdx i), p x i, p x (nextIdx i))) x₀ :=
      (hp _).prodMk ((hp i).prodMk (hp _))
    exact continuous_cross3.continuousAt.comp (f := fun x => (p x (prevIdx i), p x i,
      p x (nextIdx i))) h3
  -- (a) no straight angles
  have hA : ∀ᶠ x in 𝓝 x₀, (p x).HasNoStraightAngles := by
    have : ∀ᶠ x in 𝓝 x₀, ∀ i, cvec (p x) i ≠ 0 :=
      eventually_all.mpr fun i => (hcv i).eventually_ne (cross3_ne_zero_iff.mpr (hns i))
    exact this.mono fun x hx i => cross3_ne_zero_iff.mp (hx i)
  -- (b) non-adjacent edges stay disjoint
  have hB : ∀ᶠ x in 𝓝 x₀, ∀ i j, i ≠ j → j ≠ nextIdx i → i ≠ nextIdx j →
      ((p x i, p x (nextIdx i)), (p x j, p x (nextIdx j))) ∉ SegMeet := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hc : i ≠ j ∧ j ≠ nextIdx i ∧ i ≠ nextIdx j
    · have h0 : ((p x₀ i, p x₀ (nextIdx i)), (p x₀ j, p x₀ (nextIdx j))) ∉ SegMeet := by
        rw [← edges_meet_iff]
        rintro ⟨z, hi, hj⟩
        rcases hs.eq_vertex_of_mem_edgeSet hc.1 hi hj with ⟨h, -⟩ | ⟨h, -⟩
        · exact hc.2.1 h
        · exact hc.2.2 h
      have hcont : ContinuousAt (fun x => ((p x i, p x (nextIdx i)), (p x j, p x (nextIdx j))))
          x₀ := ((hp i).prodMk (hp _)).prodMk ((hp j).prodMk (hp _))
      exact (hcont.eventually (isClosed_segMeet.isOpen_compl.mem_nhds h0)).mono
        fun x hx _ _ _ => hx
    · exact Eventually.of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  -- (c) the pairwise signs
  have hD0 : ∀ i k, cvec (p x₀) i ⬝ᵥ cvec (p x₀) k ≠ 0 := fun i k =>
    (reflex_iff_iff_dot hH₀ hmem₀ hs hns i k).1
  have hC : ∀ᶠ x in 𝓝 x₀, ∀ i k,
      (0 < cvec (p x) i ⬝ᵥ cvec (p x) k ↔ 0 < cvec (p x₀) i ⬝ᵥ cvec (p x₀) k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    have hdot : Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => q.1 ⬝ᵥ q.2) :=
      continuous_fst.dotProduct continuous_snd
    have hcont : ContinuousAt (fun x => cvec (p x) i ⬝ᵥ cvec (p x) k) x₀ :=
      hdot.continuousAt.comp (f := fun x => (cvec (p x) i, cvec (p x) k))
        ((hcv i).prodMk (hcv k))
    rcases lt_or_gt_of_ne (hD0 i k) with hlt | hgt
    · exact (hcont.eventually_lt continuousAt_const hlt).mono fun x hx =>
        ⟨fun h => absurd hx (not_lt.mpr h.le), fun h => absurd h (not_lt.mpr hlt.le)⟩
    · exact (continuousAt_const.eventually_lt hcont hgt).mono fun x hx =>
        ⟨fun _ => hgt, fun _ => hx⟩
  -- (d) the vertices of maximal norm
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun j => ‖p x₀ j‖)
    Finset.univ_nonempty
  have hE : ∀ᶠ x in 𝓝 x₀, ∀ j, (∃ j', ‖p x₀ j‖ < ‖p x₀ j'‖) → ‖p x j‖ < ‖p x k₀‖ := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : ∃ j', ‖p x₀ j‖ < ‖p x₀ j'‖
    · obtain ⟨j', hj'⟩ := hj
      have hlt : ‖p x₀ j‖ < ‖p x₀ k₀‖ := lt_of_lt_of_le hj' (hk₀ j' (Finset.mem_univ _))
      exact ((hp j).norm.eventually_lt (hp k₀).norm hlt).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => absurd h hj
  filter_upwards [hA, hB, hC, hE, hloc] with x hxA hxB hxC hxE ⟨hHx, hmemx⟩
  have hxs : (p x).IsSimple ℝ := isSimple_of hxA hxB
  refine ⟨hxs, hxA, fun i => ?_⟩
  -- a vertex of maximal norm at `x`
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => ‖p x j‖)
    Finset.univ_nonempty
  have hkx : ¬ (p x).IsReflexCorner (H x) k :=
    not_isReflexCorner_of_max hmemx ((hxs.hasNondegenerateEdges k).symm)
      fun j => hk j (Finset.mem_univ _)
  have hk0 : ¬ (p x₀).IsReflexCorner (H x₀) k := by
    refine not_isReflexCorner_of_max hmem₀ ((hs.hasNondegenerateEdges k).symm) fun j => ?_
    by_contra hlt
    push Not at hlt
    have := hxE k ⟨j, hlt⟩
    have := hk k₀ (Finset.mem_univ _)
    linarith
  have e1 := (reflex_iff_iff_dot hHx hmemx hxs hxA i k).2
  have e0 := (reflex_iff_iff_dot hH₀ hmem₀ hs hns i k).2
  have := hxC i k
  tauto

/-- **Stability** of simplicity, of the absence of straight angles and of the reflex pattern. -/
theorem eventually_stable' {X : Type*} [TopologicalSpace X] {x₀ : X} {m : ℕ}
    (p : X → Polygon Pt m) (hp : ∀ i, ContinuousAt (fun x => p x i) x₀)
    (H : X → AffineSubspace ℝ Pt) (hH : ∀ x, Module.finrank ℝ (H x).direction = 2)
    (hmem : ∀ x i, p x i ∈ H x) (hs : (p x₀).IsSimple ℝ) (hns : (p x₀).HasNoStraightAngles) :
    ∀ᶠ x in 𝓝 x₀, (p x).IsSimple ℝ ∧ (p x).HasNoStraightAngles ∧
      ∀ i, ((p x).IsReflexCorner (H x) i ↔ (p x₀).IsReflexCorner (H x₀) i) :=
  Polygon.eventually_stable_of_eventually p hp H
    (Eventually.of_forall fun x => ⟨hH x, hmem x⟩) hs hns

end K12

end

end
