module

public import K12.Polyhedron.Basic
/-!
# Segments, straight pieces and corners of simple polygons

Elementary facts used to identify the edges of a surface of Theorem A with the sides of
minimal polygons:

* `Seg.*`: segments in `ℝ³` in the parametrization `p + s • (q - p)`; the germ of a segment at
  one of its points (`Seg.exists_germ`); a segment lying near one of its points in an affine
  subspace lies in it (`Seg.segment_subset_of_nhds`); among three non-degenerate segments on a
  line through a common point, two have intersecting open parts (`Seg.exists_two_openSegment`).
* `Polygon.IsSimple.exists_nhds_inter_boundary_subset_edgeSet`: inside a side, a simple polygon
  is locally that side.
* `Polygon.IsSimple.notMem_openSegment` (corner lemma): no segment of a polygon without straight
  angles passes straight through one of its vertices.
-/

@[expose] public section

noncomputable section

namespace K12

open Set Filter Topology

namespace Seg

theorem mem_segment_iff {p q x : Pt} :
    x ∈ segment ℝ p q ↔ ∃ s ∈ Icc (0 : ℝ) 1, x = p + s • (q - p) := by
  rw [segment_eq_image']
  constructor <;> rintro ⟨s, hs, h⟩ <;> exact ⟨s, hs, h.symm⟩

theorem mem_openSegment_iff {p q x : Pt} :
    x ∈ openSegment ℝ p q ↔ ∃ s ∈ Ioo (0 : ℝ) 1, x = p + s • (q - p) := by
  rw [openSegment_eq_image']
  constructor <;> rintro ⟨s, hs, h⟩ <;> exact ⟨s, hs, h.symm⟩

theorem isClosed_segment (p q : Pt) : IsClosed (segment ℝ p q) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- The germ of a segment at one of its points, along the segment, inside the open segment. -/
theorem exists_germ {p q w : Pt} (hw : w ∈ segment ℝ p q) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, w + (t * c) • (q - p) ∈ openSegment ℝ p q := by
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := mem_segment_iff.mp hw
  rcases hs1.lt_or_eq with hs1 | rfl
  · refine ⟨1 - s, by linarith, fun t ht => mem_openSegment_iff.mpr
      ⟨s + t * (1 - s), ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, ?_⟩⟩
    rw [add_assoc, ← add_smul]
  · refine ⟨-1, by norm_num, fun t ht => mem_openSegment_iff.mpr
      ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩
    rw [add_assoc, ← add_smul]
    congr 2
    ring

/-- A segment through `w` whose points near `w` lie in an affine subspace lies in it. -/
theorem segment_subset_of_nhds {p q w : Pt} {ℓ : AffineSubspace ℝ Pt} (hw : w ∈ segment ℝ p q)
    {U : Set Pt} (hU : U ∈ 𝓝 w) (hsub : U ∩ segment ℝ p q ⊆ ℓ) : segment ℝ p q ⊆ ℓ := by
  obtain ⟨c, hc, hgerm⟩ := exists_germ hw
  have hwℓ : w ∈ ℓ := hsub ⟨mem_of_mem_nhds hU, hw⟩
  have hcont : Tendsto (fun t : ℝ => w + (t * c) • (q - p)) (𝓝[>] 0) (𝓝 w) := by
    have hc' : Continuous (fun t : ℝ => w + (t * c) • (q - p)) := by fun_prop
    have h0 := hc'.tendsto 0
    simp only [zero_mul, zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), w + (t * c) • (q - p) ∈ U ∧ t ∈ Ioo (0 : ℝ) 1 :=
    (hcont.eventually hU).and (Ioo_mem_nhdsGT one_pos)
  obtain ⟨t, htU, ht⟩ := hev.exists
  have hy : w + (t * c) • (q - p) ∈ ℓ :=
    hsub ⟨htU, openSegment_subset_segment _ _ _ (hgerm t ht)⟩
  have hdir : (t * c) • (q - p) ∈ ℓ.direction := by
    have := AffineSubspace.vsub_mem_direction hy hwℓ
    rwa [vsub_eq_sub, add_sub_cancel_left] at this
  have hdir' : q - p ∈ ℓ.direction := by
    have htc : t * c ≠ 0 := mul_ne_zero ht.1.ne' hc
    have := ℓ.direction.smul_mem (t * c)⁻¹ hdir
    rwa [smul_smul, inv_mul_cancel₀ htc, one_smul] at this
  obtain ⟨s, -, rfl⟩ := mem_segment_iff.mp hw
  intro x hx
  obtain ⟨r, -, rfl⟩ := mem_segment_iff.mp hx
  have := AffineSubspace.vadd_mem_of_mem_direction (ℓ.direction.smul_mem (r - s) hdir') hwℓ
  have heq : p + r • (q - p) = (r - s) • (q - p) +ᵥ (p + s • (q - p)) := by
    rw [vadd_eq_add, sub_smul]
    abel
  exact heq ▸ this

/-- If `c + t • u` (`t > 0`, `u ≠ 0`) lies on the segment from `c` to `e`, then `u` is a positive
multiple of `e - c`. -/
theorem exists_pos_of_mem_segment {c e u : Pt} {t : ℝ} (ht : 0 < t) (hu : u ≠ 0)
    (h : c + t • u ∈ segment ℝ c e) : ∃ α : ℝ, 0 < α ∧ u = α • (e - c) := by
  obtain ⟨s, ⟨hs0, -⟩, hs⟩ := mem_segment_iff.mp h
  have h1 : t • u = s • (e - c) := add_left_cancel hs
  have hs' : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, smul_eq_zero] at h1
    rcases h1 with h | h
    · exact ht.ne' h
    · exact hu h
  refine ⟨s / t, div_pos (lt_of_le_of_ne hs0 (Ne.symm hs')) ht, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Two germs along the same line on the same side have a common point. -/
theorem exists_common {w v : Pt} {σ τ : ℝ} (h : 0 < σ * τ) {A B : Set Pt}
    (hA : ∀ t ∈ Ioo (0 : ℝ) 1, w + (t * σ) • v ∈ A)
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, w + (t * τ) • v ∈ B) : ∃ y, y ∈ A ∧ y ∈ B := by
  have key : (τ / (σ + τ)) * σ = (σ / (σ + τ)) * τ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  rcases mul_pos_iff.mp h with ⟨hσ, hτ⟩ | ⟨hσ, hτ⟩
  · have hs : 0 < σ + τ := by linarith
    refine ⟨w + ((τ / (σ + τ)) * σ) • v, hA _ ⟨div_pos hτ hs, ?_⟩, ?_⟩
    · rw [div_lt_one hs]; linarith
    · rw [key]
      exact hB _ ⟨div_pos hσ hs, by rw [div_lt_one hs]; linarith⟩
  · have hs : σ + τ < 0 := by linarith
    refine ⟨w + ((τ / (σ + τ)) * σ) • v, hA _ ⟨div_pos_of_neg_of_neg hτ hs, ?_⟩, ?_⟩
    · rw [div_lt_one_of_neg hs]; linarith
    · rw [key]
      exact hB _ ⟨div_pos_of_neg_of_neg hσ hs, by rw [div_lt_one_of_neg hs]; linarith⟩

/-- The germ of a segment of a line `w + ℝ v` at one of its points `w`. -/
theorem exists_germ_dir {p q w v : Pt} (hpq : p ≠ q) (hw : w ∈ segment ℝ p q)
    (hv : ∀ x ∈ segment ℝ p q, ∃ r : ℝ, x = r • v +ᵥ w) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, w + (t * σ) • v ∈ openSegment ℝ p q := by
  obtain ⟨c, hc, hgerm⟩ := exists_germ hw
  obtain ⟨r, hr⟩ := hv p (left_mem_segment _ _ _)
  obtain ⟨r', hr'⟩ := hv q (right_mem_segment _ _ _)
  have hqp : q - p = (r' - r) • v := by rw [hr, hr', vadd_eq_add, vadd_eq_add, sub_smul]; abel
  have hrr : r' - r ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_eq_zero] at hqp
    exact hpq hqp.symm
  refine ⟨c * (r' - r), mul_ne_zero hc hrr, fun t ht => ?_⟩
  have := hgerm t ht
  rwa [hqp, smul_smul, mul_assoc] at this

/-- **Three segments on a line through a common point**: two of them have intersecting open
parts. -/
theorem exists_two_openSegment {s : Set Pt} (hs : Collinear ℝ s) {w : Pt}
    {p₁ q₁ p₂ q₂ p₃ q₃ : Pt} (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) (h₃ : p₃ ≠ q₃)
    (hw₁ : w ∈ segment ℝ p₁ q₁) (hw₂ : w ∈ segment ℝ p₂ q₂) (hw₃ : w ∈ segment ℝ p₃ q₃)
    (hs₁ : segment ℝ p₁ q₁ ⊆ s) (hs₂ : segment ℝ p₂ q₂ ⊆ s) (hs₃ : segment ℝ p₃ q₃ ⊆ s) :
    ∃ y, (y ∈ openSegment ℝ p₁ q₁ ∧ y ∈ openSegment ℝ p₂ q₂) ∨
      (y ∈ openSegment ℝ p₁ q₁ ∧ y ∈ openSegment ℝ p₃ q₃) ∨
      (y ∈ openSegment ℝ p₂ q₂ ∧ y ∈ openSegment ℝ p₃ q₃) := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (hs₁ hw₁)).mp hs
  obtain ⟨σ₁, hσ₁, g₁⟩ := exists_germ_dir h₁ hw₁ fun x hx => hv x (hs₁ hx)
  obtain ⟨σ₂, hσ₂, g₂⟩ := exists_germ_dir h₂ hw₂ fun x hx => hv x (hs₂ hx)
  obtain ⟨σ₃, hσ₃, g₃⟩ := exists_germ_dir h₃ hw₃ fun x hx => hv x (hs₃ hx)
  have key : 0 < σ₁ * σ₂ ∨ 0 < σ₁ * σ₃ ∨ 0 < σ₂ * σ₃ := by
    rcases hσ₁.lt_or_gt with a | a <;> rcases hσ₂.lt_or_gt with b | b <;>
      rcases hσ₃.lt_or_gt with c | c
    all_goals first
      | exact Or.inl (mul_pos_of_neg_of_neg a b) | exact Or.inl (mul_pos a b)
      | exact Or.inr (Or.inl (mul_pos_of_neg_of_neg a c)) | exact Or.inr (Or.inl (mul_pos a c))
      | exact Or.inr (Or.inr (mul_pos_of_neg_of_neg b c)) | exact Or.inr (Or.inr (mul_pos b c))
  rcases key with k | k | k
  · obtain ⟨y, hy⟩ := exists_common k g₁ g₂
    exact ⟨y, Or.inl hy⟩
  · obtain ⟨y, hy⟩ := exists_common k g₁ g₃
    exact ⟨y, Or.inr (Or.inl hy)⟩
  · obtain ⟨y, hy⟩ := exists_common k g₂ g₃
    exact ⟨y, Or.inr (Or.inr hy)⟩

/-- A collinearity criterion: `β (em - c) = -(α (ep - c))` with `β ≠ 0`. -/
theorem collinear_of_smul {c ep em : Pt} {α β : ℝ} (hβ : β ≠ 0)
    (h : β • (em - c) = -(α • (ep - c))) : Collinear ℝ ({em, c, ep} : Set Pt) := by
  rw [collinear_iff_of_mem (p₀ := c) (by simp)]
  refine ⟨ep - c, fun p hp => ?_⟩
  rcases hp with rfl | rfl | rfl
  · refine ⟨-(α / β), ?_⟩
    have h' : p - c = β⁻¹ • (-(α • (ep - c))) := by
      rw [← h, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    rw [vadd_eq_add, ← sub_eq_iff_eq_add, h', smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

end Seg

/-! ### Simple polygons -/

namespace Planar

theorem _root_.Polygon.edgeSet_eq_segment {m : ℕ} (q : _root_.Polygon Pt m) (i : Fin m) :
    q.edgeSet ℝ i = segment ℝ (q i) (q (finRotate m i)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment]

theorem _root_.Polygon.isClosed_edgeSet' {m : ℕ} (q : _root_.Polygon Pt m) (i : Fin m) :
    IsClosed (q.edgeSet ℝ i) := by
  rw [q.edgeSet_eq_segment]
  exact Seg.isClosed_segment _ _

end Planar

variable {m : ℕ} {q : _root_.Polygon Pt m}

/-- **Inside a side, a simple polygon is locally that side.** -/
theorem _root_.Polygon.IsSimple.exists_nhds_inter_boundary_subset_edgeSet (hs : q.IsSimple ℝ)
    (i : Fin m) {x : Pt} (hx : x ∈ openSegment ℝ (q i) (q (finRotate m i))) :
    ∃ U ∈ 𝓝 x, U ∩ q.boundary ℝ ⊆ q.edgeSet ℝ i := by
  have hne := hs.hasNondegenerateEdges i
  have hxi : x ∈ q.edgeSet ℝ i := by
    rw [q.edgeSet_eq_segment]
    exact openSegment_subset_segment _ _ _ hx
  have hx0 : x ≠ q i := fun h => hne (left_mem_openSegment_iff.mp (h ▸ hx))
  have hx1 : x ≠ q (finRotate m i) := fun h => hne (right_mem_openSegment_iff.mp (h ▸ hx))
  set C : Set Pt := ⋃ j, ⋃ (_ : j ≠ i), q.edgeSet ℝ j with hCdef
  have hC : IsClosed C :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => q.isClosed_edgeSet' j
  have hxC : x ∉ C := by
    simp only [hCdef, mem_iUnion]
    rintro ⟨j, hj, hxj⟩
    rcases hs.eq_vertex_of_mem_edgeSet (Ne.symm hj) hxi hxj with ⟨hji, h⟩ | ⟨-, h⟩
    · exact hx1 (hji ▸ h)
    · exact hx0 h
  refine ⟨Cᶜ, hC.isOpen_compl.mem_nhds hxC, ?_⟩
  rintro y ⟨hyC, hy⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  by_contra hyi
  have hji : j ≠ i := by
    rintro rfl
    exact hyi hj
  exact hyC (mem_iUnion₂.mpr ⟨j, hji, hj⟩)

/-- **Corner lemma**: no segment of a polygon without straight angles passes straight through one
of its vertices. -/
theorem _root_.Polygon.IsSimple.notMem_openSegment (hs : q.IsSimple ℝ)
    (hq : q.HasNoStraightAngles) (k : Fin m) {a b : Pt} (hab : a ≠ b)
    (hsub : segment ℝ a b ⊆ q.boundary ℝ) : q k ∉ openSegment ℝ a b := by
  intro hk
  set k' := prevIdx k with hk'def
  have hk'k : finRotate m k' = k := Planar.finRotate_prevIdx k
  set C : Set Pt := ⋃ j, ⋃ (_ : j ≠ k ∧ j ≠ k'), q.edgeSet ℝ j with hCdef
  have hC : IsClosed C :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => q.isClosed_edgeSet' j
  have hcC : q k ∉ C := by
    simp only [hCdef, mem_iUnion]
    rintro ⟨j, ⟨hjk, hjk'⟩, hj⟩
    refine hs.apply_notMem_edgeSet (Ne.symm hjk) (fun h => hjk' ?_) hj
    rw [← hk'k] at h
    exact ((finRotate m).injective h).symm
  -- near the corner, the polygon lies on the two edges at the corner
  have hloc : ∀ y ∈ Cᶜ, y ∈ q.boundary ℝ →
      y ∈ segment ℝ (q k) (q (finRotate m k)) ∨ y ∈ segment ℝ (q k) (q k') := by
    intro y hyC hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    by_cases hjk : j = k
    · subst hjk
      exact Or.inl (by rwa [q.edgeSet_eq_segment] at hj)
    by_cases hjk' : j = k'
    · subst hjk'
      refine Or.inr ?_
      rw [q.edgeSet_eq_segment, hk'k, segment_symm] at hj
      exact hj
    exact absurd (mem_iUnion₂.mpr ⟨j, ⟨hjk, hjk'⟩, hj⟩) hyC
  obtain ⟨s0, ⟨h0, h1⟩, hc⟩ := Seg.mem_openSegment_iff.mp hk
  have hcont : ∀ u : Pt, Tendsto (fun t : ℝ => q k + t • u) (𝓝[>] 0) (𝓝 (q k)) := by
    intro u
    have hc' : Continuous (fun t : ℝ => q k + t • u) := by fun_prop
    have h0 := hc'.tendsto 0
    simp only [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hU := hC.isOpen_compl.mem_nhds hcC
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (q k + t • (b - a) ∈ Cᶜ ∧ q k + t • (a - b) ∈ Cᶜ) ∧
      t ∈ Ioo (0 : ℝ) (min s0 (1 - s0)) :=
    (((hcont _).eventually hU).and ((hcont _).eventually hU)).and
      (Ioo_mem_nhdsGT (lt_min h0 (by linarith)))
  obtain ⟨t, ⟨hp, hm⟩, ht0, ht1⟩ := hev.exists
  have ht1' := lt_min_iff.mp ht1
  have hpS : q k + t • (b - a) ∈ segment ℝ a b := Seg.mem_segment_iff.mpr
    ⟨s0 + t, ⟨by linarith, by linarith⟩, by rw [hc, add_assoc, ← add_smul]⟩
  have hmS : q k + t • (a - b) ∈ segment ℝ a b := Seg.mem_segment_iff.mpr
    ⟨s0 - t, ⟨by linarith, by linarith⟩, by
      rw [hc, add_assoc, show a - b = -(b - a) by abel, smul_neg, ← neg_smul, ← add_smul,
        ← sub_eq_add_neg]⟩
  have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hu' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hneg : a - b = -(b - a) := by abel
  have hnd := hs.hasNondegenerateEdges k
  have hnd' : q k' ≠ q k := by
    have := hs.hasNondegenerateEdges k'
    rwa [hk'k] at this
  have hcol := hq k
  simp only [nextIdx] at hcol
  rcases hloc _ hp (hsub hpS) with hP | hP <;> rcases hloc _ hm (hsub hmS) with hM | hM
  · obtain ⟨α, hα, hα'⟩ := Seg.exists_pos_of_mem_segment ht0 hu hP
    obtain ⟨β, hβ, hβ'⟩ := Seg.exists_pos_of_mem_segment ht0 hu' hM
    have : (α + β) • (q (finRotate m k) - q k) = 0 := by
      rw [add_smul, ← hα', ← hβ', hneg, add_neg_cancel]
    rcases smul_eq_zero.mp this with h | h
    · linarith
    · exact hnd (sub_eq_zero.mp h).symm
  · obtain ⟨α, hα, hα'⟩ := Seg.exists_pos_of_mem_segment ht0 hu hP
    obtain ⟨β, hβ, hβ'⟩ := Seg.exists_pos_of_mem_segment ht0 hu' hM
    exact hcol (Seg.collinear_of_smul (α := α) hβ.ne' (by rw [← hβ', ← hα', hneg]))
  · obtain ⟨α, hα, hα'⟩ := Seg.exists_pos_of_mem_segment ht0 hu hP
    obtain ⟨β, hβ, hβ'⟩ := Seg.exists_pos_of_mem_segment ht0 hu' hM
    exact hcol (Seg.collinear_of_smul (α := β) hα.ne' (by rw [← hβ', ← hα', hneg, neg_neg]))
  · obtain ⟨α, hα, hα'⟩ := Seg.exists_pos_of_mem_segment ht0 hu hP
    obtain ⟨β, hβ, hβ'⟩ := Seg.exists_pos_of_mem_segment ht0 hu' hM
    have : (α + β) • (q k' - q k) = 0 := by
      rw [add_smul, ← hα', ← hβ', hneg, add_neg_cancel]
    rcases smul_eq_zero.mp this with h | h
    · linarith
    · exact hnd' (sub_eq_zero.mp h)

end K12

end

end
