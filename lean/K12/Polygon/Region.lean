module

public import K12.Defs.Polygon
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.LinearAlgebra.Complex.Module
/-!
# Regions in a plane of `ℝ³`: charts and membership tools

`K12.regionIn H C` is Tau Ceti's `filledHull` computed in the subspace `H`. This file shows that
it is transported by boundedness-preserving homeomorphisms (`regionIn_eq_image_of_homeomorph`),
in particular by affine charts `ℂ → H` (`regionIn_chart'`) and by affine automorphisms of `ℝ³`
(`regionIn_map'`), constructs charts of planes (`exists_chart`), computes the dimension of the
plane of a covector (`finrank_direction_plane`), and gives two elementary membership tools:
an unbounded ray avoiding `C` leaves the region (`notMem_regionIn_of_ray`), and a closed bounded
set whose relative frontier lies in `C` is inside the region (`subset_regionIn_of_frontier`).
-/

@[expose] public section

noncomputable section

namespace K12

open Set Bornology Topology Metric TauCeti

/-! ### Lipschitz facts -/

theorem isBounded_image_iff_of_lipschitzWith {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {f : α → β} {K K' : NNReal} (h1 : LipschitzWith K f)
    (h2 : AntilipschitzWith K' f) (s : Set α) : IsBounded (f '' s) ↔ IsBounded s :=
  ⟨fun h => (h2.isBounded_preimage h).subset (subset_preimage_image f s), h1.isBounded_image⟩

section Affine

variable {V W P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q]
  [NormedAddTorsor W Q]

/-- An affine map out of a finite-dimensional normed affine space is Lipschitz. -/
theorem affineMap_exists_lipschitzWith (f : P →ᵃ[ℝ] Q) : ∃ K, LipschitzWith K f := by
  let g : V →L[ℝ] W := LinearMap.toContinuousLinearMap f.linear
  refine ⟨‖g‖₊, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [dist_eq_norm_vsub W (f a), dist_eq_norm_vsub V a, ← f.linear_apply_vsub]
  exact g.le_opNorm _

/-- An injective affine map out of a finite-dimensional normed affine space is antilipschitz. -/
theorem affineMap_exists_antilipschitzWith (f : P →ᵃ[ℝ] Q) (hf : Function.Injective f) :
    ∃ K, AntilipschitzWith K f := by
  have hker : LinearMap.ker f.linear = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((f.linear_injective_iff).mpr hf)
  obtain ⟨K, -, hK⟩ := f.linear.exists_antilipschitzWith hker
  refine ⟨K, AntilipschitzWith.of_le_mul_dist fun a b => ?_⟩
  have := hK.le_mul_dist (a -ᵥ b) 0
  rw [dist_eq_norm_vsub W (f a), dist_eq_norm_vsub V a, ← f.linear_apply_vsub]
  simpa [dist_zero_right] using this

end Affine

/-! ### Transport of regions -/

/-- `regionIn H C` only depends on `C ∩ H`. -/
theorem regionIn_inter (H : AffineSubspace ℝ Pt) (C : Set Pt) :
    regionIn H (C ∩ H) = regionIn H C := by
  have : (Subtype.val ⁻¹' (C ∩ H) : Set H) = Subtype.val ⁻¹' C := by
    ext y; simp
  rw [regionIn, regionIn, this]

theorem regionIn_subset (H : AffineSubspace ℝ Pt) (C : Set Pt) : regionIn H C ⊆ H := by
  rintro _ ⟨y, -, rfl⟩; exact y.2

/-- A boundedness-preserving homeomorphism onto the plane transports regions. -/
theorem regionIn_eq_image_of_homeomorph {H : AffineSubspace ℝ Pt} {E : Type*}
    [TopologicalSpace E] [Bornology E] (ψ : E ≃ₜ H)
    (hψ : ∀ s : Set E, IsBounded (ψ '' s) ↔ IsBounded s) (K : Set E) :
    regionIn H ((fun z => (ψ z : Pt)) '' K) = (fun z => (ψ z : Pt)) '' filledHull K := by
  have h1 : (Subtype.val ⁻¹' ((fun z => (ψ z : Pt)) '' K) : Set H) = ψ '' K := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩; exact ⟨z, hz, Subtype.ext hzy⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  rw [regionIn, h1, ← ψ.image_filledHull hψ, Set.image_image]

theorem isBounded_val_image_iff {H : AffineSubspace ℝ Pt} (s : Set H) :
    IsBounded (Subtype.val '' s) ↔ IsBounded s :=
  isBounded_image_iff_of_lipschitzWith (isometry_subtypeVal).lipschitzWith
    (isometry_subtypeVal).antilipschitzWith s

/-- The homeomorphism `ℂ ≃ₜ H` of an affine chart. -/
def chartHomeomorph {H : AffineSubspace ℝ Pt} (φ : ℂ →ᵃ[ℝ] Pt) (hφ : Function.Injective φ)
    (hrange : Set.range φ = H) : ℂ ≃ₜ H :=
  have hmem : ∀ z, φ z ∈ H := fun z => by rw [← SetLike.mem_coe, ← hrange]; exact mem_range_self z
  let f : ℂ → H := fun z => ⟨φ z, hmem z⟩
  have hinj : Function.Injective f := fun a b h => hφ (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := fun y => by
    have : (y : Pt) ∈ Set.range φ := by rw [hrange]; exact y.2
    obtain ⟨z, hz⟩ := this
    exact ⟨z, Subtype.ext hz⟩
  have hanti : ∃ K, AntilipschitzWith K f := by
    obtain ⟨K, hK⟩ := affineMap_exists_antilipschitzWith φ hφ
    exact ⟨K, AntilipschitzWith.of_le_mul_dist fun a b => hK.le_mul_dist a b⟩
  have hlip : ∃ K, LipschitzWith K f := by
    obtain ⟨K, hK⟩ := affineMap_exists_lipschitzWith φ
    exact ⟨K, LipschitzWith.of_dist_le_mul fun a b => hK.dist_le_mul a b⟩
  (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing
    (hanti.choose_spec.isUniformInducing hlip.choose_spec.uniformContinuous).isInducing

@[simp] theorem chartHomeomorph_apply {H : AffineSubspace ℝ Pt} (φ : ℂ →ᵃ[ℝ] Pt)
    (hφ : Function.Injective φ) (hrange : Set.range φ = H) (z : ℂ) :
    (chartHomeomorph φ hφ hrange z : Pt) = φ z := rfl

theorem chartHomeomorph_isBounded {H : AffineSubspace ℝ Pt} (φ : ℂ →ᵃ[ℝ] Pt)
    (hφ : Function.Injective φ) (hrange : Set.range φ = H) (s : Set ℂ) :
    IsBounded (chartHomeomorph φ hφ hrange '' s) ↔ IsBounded s := by
  rw [← isBounded_val_image_iff, Set.image_image]
  obtain ⟨K, hK⟩ := affineMap_exists_antilipschitzWith φ hφ
  obtain ⟨K', hK'⟩ := affineMap_exists_lipschitzWith φ
  exact isBounded_image_iff_of_lipschitzWith hK' hK s

/-- **Chart independence of the region** (the statement of `K12.regionIn_chart`). -/
theorem regionIn_chart' {H : AffineSubspace ℝ Pt} (φ : ℂ →ᵃ[ℝ] Pt) (hφ : Function.Injective φ)
    (hrange : Set.range φ = H) (K : Set ℂ) :
    regionIn H (φ '' K) = φ '' TauCeti.filledHull K :=
  regionIn_eq_image_of_homeomorph (chartHomeomorph φ hφ hrange)
    (chartHomeomorph_isBounded φ hφ hrange) K

/-- **Naturality of the region under affine automorphisms** (the statement of
`K12.regionIn_map`). -/
theorem regionIn_map' (e : Pt ≃ᵃ[ℝ] Pt) (H : AffineSubspace ℝ Pt) (C : Set Pt) :
    regionIn (H.map (e : Pt →ᵃ[ℝ] Pt)) (e '' C) = e '' regionIn H C := by
  set H' := H.map (e : Pt →ᵃ[ℝ] Pt)
  have hmem : ∀ y : H, e y ∈ H' := fun y => AffineSubspace.mem_map.2 ⟨y, y.2, rfl⟩
  have hmem' : ∀ y : H', e.symm y ∈ H := fun y => by
    obtain ⟨x, hx, hxy⟩ := AffineSubspace.mem_map.1 y.2
    have : e.symm y = x := by rw [← hxy]; simp
    rw [this]; exact hx
  have hc : Continuous e := e.continuous_of_finiteDimensional
  have hc' : Continuous e.symm := e.symm.continuous_of_finiteDimensional
  let ψ : H ≃ₜ H' :=
    { toFun := fun y => ⟨e y, hmem y⟩
      invFun := fun y => ⟨e.symm y, hmem' y⟩
      left_inv := fun y => by ext; simp
      right_inv := fun y => by ext; simp
      continuous_toFun := (hc.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (hc'.comp continuous_subtypeVal).subtype_mk _ }
  have hb : ∀ s : Set H, IsBounded (ψ '' s) ↔ IsBounded s := by
    intro s
    rw [← isBounded_val_image_iff, ← isBounded_val_image_iff, Set.image_image,
      show (fun y : H => ((ψ y : H') : Pt)) = e ∘ Subtype.val from rfl, Set.image_comp]
    obtain ⟨K, hK⟩ := affineMap_exists_antilipschitzWith (e : Pt →ᵃ[ℝ] Pt) e.injective
    obtain ⟨K', hK'⟩ := affineMap_exists_lipschitzWith (e : Pt →ᵃ[ℝ] Pt)
    exact isBounded_image_iff_of_lipschitzWith hK' hK _
  have key := regionIn_eq_image_of_homeomorph ψ hb (Subtype.val ⁻¹' C)
  have h1 : (fun z : H => ((ψ z : H') : Pt)) '' (Subtype.val ⁻¹' C) = e '' C ∩ H' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hmem y⟩
    · rintro ⟨⟨c, hc, rfl⟩, hx⟩
      refine ⟨⟨c, ?_⟩, hc, rfl⟩
      simpa using hmem' ⟨e c, hx⟩
  rw [h1, regionIn_inter] at key
  rw [key, regionIn, Set.image_image]
  rfl

/-! ### Charts -/

/-- Every affine plane of `ℝ³` has an affine chart `ℂ → H`. -/
theorem exists_chart {H : AffineSubspace ℝ Pt} (hH : Module.finrank ℝ H.direction = 2) :
    ∃ φ : ℂ →ᵃ[ℝ] Pt, Function.Injective φ ∧ Set.range φ = H := by
  have hne : (H : Set Pt).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hH
    exact absurd hH (by norm_num)
  obtain ⟨o, ho⟩ := hne
  let b := Module.finBasisOfFinrankEq ℝ H.direction hH
  let E : ℂ ≃ₗ[ℝ] H.direction := Complex.basisOneI.equiv b (Equiv.refl _)
  let L : ℂ →ₗ[ℝ] Pt := H.direction.subtype ∘ₗ E.toLinearMap
  have hL : Function.Injective L := H.direction.subtype_injective.comp E.injective
  let φ : ℂ →ᵃ[ℝ] Pt :=
    { toFun := fun z => L z + o
      linear := L
      map_vadd' := fun p v => by simp [vadd_eq_add, add_assoc] }
  have hφ : ∀ z, φ z = L z + o := fun z => rfl
  refine ⟨φ, ?_, ?_⟩
  · intro a b' h
    rw [hφ, hφ, add_left_inj] at h
    exact hL h
  · ext x
    simp only [Set.mem_range, hφ, SetLike.mem_coe]
    constructor
    · rintro ⟨z, rfl⟩
      have : L z ∈ H.direction := (E z).2
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction this ho
    · intro hx
      have hv : x -ᵥ o ∈ H.direction := AffineSubspace.vsub_mem_direction hx ho
      refine ⟨E.symm ⟨x -ᵥ o, hv⟩, ?_⟩
      simp [L, vsub_eq_sub]

/-! ### The plane of a covector -/

/-- The linear form `v ↦ n(q) · v`. -/
def normalForm (q : Covec) : Pt →ₗ[ℝ] ℝ where
  toFun v := normal q ⬝ᵥ WithLp.ofLp v
  map_add' v w := by simp [dotProduct_add]
  map_smul' c v := by simp [dotProduct_smul]

theorem Covec.eval_sub (q : Covec) (x y : Pt) :
    q.eval x - q.eval y = normalForm q (x - y) := by
  simp [Covec.eval, normalForm, dotProduct_sub]

theorem normal_ne_zero_exists_mem {q : Covec} (hq : normal q ≠ 0) :
    ∃ x, x ∈ plane q := by
  have hn : normal q ⬝ᵥ normal q ≠ 0 := by
    intro h
    exact hq (dotProduct_self_eq_zero.mp h)
  refine ⟨WithLp.toLp 2 ((-(q 3) / (normal q ⬝ᵥ normal q)) • normal q), ?_⟩
  simp only [mem_plane, Covec.eval, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

/-- The direction of the plane of a covector is the kernel of its normal form. -/
theorem direction_plane {q : Covec} (hq : normal q ≠ 0) :
    (plane q).direction = LinearMap.ker (normalForm q) := by
  obtain ⟨x₀, hx₀⟩ := normal_ne_zero_exists_mem hq
  ext v
  rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨x₀, hx₀⟩, LinearMap.mem_ker]
  constructor
  · rintro ⟨p₁, h₁, p₂, h₂, rfl⟩
    rw [mem_plane] at h₁ h₂
    rw [vsub_eq_sub, ← Covec.eval_sub, h₁, h₂, sub_zero]
  · intro hv
    refine ⟨v + x₀, ?_, x₀, hx₀, by simp⟩
    rw [mem_plane] at hx₀ ⊢
    have := Covec.eval_sub q (v + x₀) x₀
    rw [add_sub_cancel_right, hv, hx₀, sub_zero] at this
    exact this

/-- **The plane of a covector with non-zero normal is a plane.** -/
theorem finrank_direction_plane {q : Covec} (hq : normal q ≠ 0) :
    Module.finrank ℝ (plane q).direction = 2 := by
  rw [direction_plane hq]
  have hsurj : Function.Surjective (normalForm q) := by
    obtain ⟨i, hi⟩ : ∃ i, normal q i ≠ 0 := by
      by_contra h
      push Not at h
      exact hq (funext h)
    intro c
    refine ⟨WithLp.toLp 2 (Pi.single i (c / normal q i)), ?_⟩
    simp [normalForm, dotProduct_single]
    field_simp
  have h1 := LinearMap.finrank_range_add_finrank_ker (normalForm q)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace,
    Fintype.card_fin] at h1
  omega

/-! ### Membership tools -/

/-- **An unbounded ray avoiding `C` leaves the region.** -/
theorem notMem_regionIn_of_ray {H : AffineSubspace ℝ Pt} {C : Set Pt} {x v : Pt} (hx : x ∈ H)
    (hv : v ∈ H.direction) (hv0 : v ≠ 0) (hray : ∀ t : ℝ, 0 ≤ t → x + t • v ∉ C) :
    x ∉ regionIn H C := by
  rintro ⟨y, hy, rfl⟩
  have hmem : ∀ t : ℝ, (y : Pt) + t • v ∈ H := fun t => by
    have := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv) y.2
    rwa [vadd_eq_add, add_comm] at this
  let g : ℝ → H := fun t => ⟨y + t • v, hmem t⟩
  have hg : Continuous g := by fun_prop
  have hS : IsPreconnected (g '' Ici 0) := isPreconnected_Ici.image g hg.continuousOn
  have hy0 : y ∈ g '' Ici 0 := ⟨0, self_mem_Ici, by ext; simp [g]⟩
  have hsub : g '' Ici 0 ⊆ (Subtype.val ⁻¹' C)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hray t ht
  have hb : IsBounded (g '' Ici 0) :=
    (mem_filledHull_iff.mp hy).subset (hS.subset_connectedComponentIn hy0 hsub)
  obtain ⟨c, hc⟩ := Metric.isBounded_iff.mp hb
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have ht : 0 ≤ (|c| + 1) / ‖v‖ := by positivity
  have := hc (mem_image_of_mem g (self_mem_Ici)) (mem_image_of_mem g (mem_Ici.mpr ht))
  rw [Subtype.dist_eq] at this
  simp only [g, zero_smul, add_zero, dist_self_add_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht] at this
  rw [div_mul_cancel₀ _ hvn.ne'] at this
  linarith [le_abs_self c]

/-- **A closed bounded set whose relative frontier lies in `C` is inside the region.** If
`S` is closed and bounded, and every point of `H ∩ S` off `C` has a neighbourhood whose trace
on `H` lies in `S`, then `H ∩ S ⊆ regionIn H C`. -/
theorem subset_regionIn_of_frontier {H : AffineSubspace ℝ Pt} {C S : Set Pt} (hS : IsClosed S)
    (hSb : IsBounded S) (hint : ∀ y ∈ S, y ∈ H → y ∉ C → ∃ U ∈ 𝓝 y, U ∩ H ⊆ S) :
    (H : Set Pt) ∩ S ⊆ regionIn H C := by
  set S' : Set H := Subtype.val ⁻¹' S
  have hS'b : IsBounded S' := by
    rw [← isBounded_val_image_iff]
    exact hSb.subset (image_preimage_subset _ _)
  have hS'c : IsClosed S' := hS.preimage continuous_subtypeVal
  have hfr : frontier S' ⊆ Subtype.val ⁻¹' C := by
    intro y hy
    by_contra hyC
    have hyS : y ∈ S' := hS'c.closure_subset hy.1
    obtain ⟨U, hU, hUS⟩ := hint y hyS y.2 hyC
    apply hy.2
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds hU) ?_
    intro z hz
    exact hUS ⟨hz, z.2⟩
  intro x ⟨hxH, hxS⟩
  exact ⟨⟨x, hxH⟩, subset_filledHull_of_frontier_subset hS'b hfr hxS, rfl⟩

end K12

end

end
