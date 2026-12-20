module

public import K12.Orient.Chi
public import K12.Orient.Combinatorics
/-!
# Orientability, Lemma 8: the edge lemma

For `f ≠ a`, the heads of `E(f,a)` agree (`σ_f a = σ_a f`) iff
`(I f ⊕ [ℓ f = -1]) ≠ (I a ⊕ [ℓ a = -1])`, where `I` is the face bit of Lemma 7 and `ℓ` the side
bit of `Polygon.exists_side` (Lemma 8 of the outline in
`K12/Steps/Orientability.lean`).

* `edge_geometry`: near the common midpoint `x` of the edge, the convex chamber
  `W = B(x,ρ) ∩ {c_f h_a > 0} ∩ {c_a h_f > 0}` misses the surface, and two test points read off
  `I f ⊕ [c_a < 0] = I a ⊕ [c_f < 0]`, with `c_f = n_a · m_f`, `c_a = n_f · m_a` for the inward
  vectors `m_f`, `m_a`.
* `edge_bit`: the index glue (both face polygons traverse the same segment, in the same direction
  iff the heads agree) and the sign identity.
-/

@[expose] public section

noncomputable section

namespace K12

open Filter Topology Matrix

namespace Orient

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

theorem triple_swap (nf na d : Fin 3 → ℝ) : nf ⬝ᵥ (na ⨯₃ d) = -(na ⬝ᵥ (nf ⨯₃ d)) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- If `d ⊥ n_f, n_a`, `d ≠ 0` and `n_f, n_a` are independent, then `n_a · (n_f × d) ≠ 0`. -/
theorem triple_ne_zero {nf na d : Fin 3 → ℝ} (hind : LinearIndependent ℝ ![nf, na])
    (hd : d ≠ 0) (hdf : nf ⬝ᵥ d = 0) (hda : na ⬝ᵥ d = 0) : na ⬝ᵥ (nf ⨯₃ d) ≠ 0 := by
  rw [triple_product_eq_det, ← isUnit_iff_ne_zero]
  show IsUnit (Matrix.det (Matrix.of ![na, nf, d]))
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three] at hg
  change g 0 • na + g 1 • nf + g 2 • d = 0 at hg
  have h2 : g 2 = 0 := by
    have := congrArg (fun v => d ⬝ᵥ v) hg
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at this
    rw [dotProduct_comm d na, dotProduct_comm d nf, hda, hdf] at this
    have hdd := Stable.dotProduct_self_pos hd
    nlinarith
  rw [h2, zero_smul, add_zero] at hg
  have := LinearIndependent.pair_iff.mp hind (g 1) (g 0) (by rw [add_comm]; exact hg)
  intro i
  fin_cases i
  · exact this.2
  · exact this.1
  · exact h2

/-- `n_f, n_a` are independent for `f ≠ a` (R1). -/
theorem normals_indep (h : R1R2 T q) {f a : Fin n} (hfa : f ≠ a) :
    LinearIndependent ℝ ![normal (q f), normal (q a)] := by
  have hi := h.indep f a _ (T.mem_triples_linkPerm (Ne.symm hfa))
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have := hi ![g 0, g 1, 0] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_smul, add_zero]
    exact hg)
  intro i
  fin_cases i
  · exact this 0
  · exact this 1

theorem dot_smul_nvec (Q P : Covec) (c : ℝ) :
    normal Q ⬝ᵥ WithLp.ofLp (c • nvec P) = c * (normal Q ⬝ᵥ normal P) := by
  simp [nvec, dotProduct_smul]

/-! ### The geometric part -/

/-- **Edge lemma, geometric part.** -/
theorem edge_geometry (h : IsRealization T q) {e₀ : Pt}
    (he₀ : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0) (I : Fin n → Bool)
    (hI : ∀ f, ∀ x ∈ relint T q f, ∃ r > 0, ∀ z, dist z x < r →
      (0 < (q f).eval z → chi T q e₀ z = I f) ∧ ((q f).eval z < 0 → chi T q e₀ z = !I f))
    {f a : Fin n} {x mf ma : Pt}
    (hxf : (q f).eval x = 0) (hxa : (q a).eval x = 0)
    (hball : ∀ᶠ z in 𝓝 x, ∀ g, g ≠ f → g ≠ a → z ∉ T.face q g)
    (hmf : normal (q f) ⬝ᵥ WithLp.ofLp mf = 0) (hma : normal (q a) ⬝ᵥ WithLp.ofLp ma = 0)
    (hcf : normal (q a) ⬝ᵥ WithLp.ofLp mf ≠ 0) (hca : normal (q f) ⬝ᵥ WithLp.ofLp ma ≠ 0)
    (hinf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + δ • mf ∈ relint T q f)
    (hina : ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + δ • ma ∈ relint T q a) :
    (I f ^^ decide (normal (q f) ⬝ᵥ WithLp.ofLp ma < 0)) =
      (I a ^^ decide (normal (q a) ⬝ᵥ WithLp.ofLp mf < 0)) := by
  set cf := normal (q a) ⬝ᵥ WithLp.ofLp mf with hcfdef
  set ca := normal (q f) ⬝ᵥ WithLp.ofLp ma with hcadef
  set naf := normal (q a) ⬝ᵥ normal (q f)
  set nfa := normal (q f) ⬝ᵥ normal (q a)
  set nff := normal (q f) ⬝ᵥ normal (q f)
  set naa := normal (q a) ⬝ᵥ normal (q a)
  have hnff : 0 < nff := Stable.dotProduct_self_pos (h.toR1R2.normal_ne_zero f)
  have hnaa : 0 < naa := Stable.dotProduct_self_pos (h.toR1R2.normal_ne_zero a)
  -- the chamber `W`
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.mp hball
  set W : Set Pt := {z | dist z x < ρ ∧ 0 < cf * (q a).eval z} ∩ {z | 0 < ca * (q f).eval z}
  have hWc : IsPreconnected W :=
    (((convex_ball x ρ).inter (convex_eval_pos (q a) cf)).inter
      (convex_eval_pos (q f) ca)).isPreconnected
  have hWd : Disjoint W (surface T q) := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨hz, hza⟩, hzf⟩ hs
    have hzf' : 0 < ca * (q f).eval z := hzf
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hs
    have hpl := mem_plane.mp (face_subset_plane g hg)
    by_cases hgf : g = f
    · subst hgf; rw [hpl, mul_zero] at hzf'; exact lt_irrefl 0 hzf'
    by_cases hga : g = a
    · subst hga; rw [hpl, mul_zero] at hza; exact lt_irrefl 0 hza
    exact hρball hz g hgf hga hg
  -- choose `δ`
  obtain ⟨δ, ⟨⟨hxf', hxa'⟩, ⟨hdf, hda⟩⟩, hδ⟩ :=
    ((hinf.and hina).and
      (((eventually_dist_lt x mf hρ).and (eventually_dist_lt x ma hρ)).filter_mono
        nhdsWithin_le_nhds) |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  set xf := x + δ • mf
  set xa := x + δ • ma
  obtain ⟨rf, hrf, hIf⟩ := hI f xf hxf'
  obtain ⟨ra, hra, hIa⟩ := hI a xa hxa'
  -- the test points
  set vf : Pt := ca • nvec (q f)
  set va : Pt := cf • nvec (q a)
  have hevf_f : ∀ τ : ℝ, (q f).eval (xf + τ • vf) = τ * (ca * nff) := by
    intro τ
    rw [Covec.eval_add_smul, Covec.eval_add_smul, hxf, hmf, dot_smul_nvec]; ring
  have hevf_a : ∀ τ : ℝ, (q a).eval (xf + τ • vf) = δ * cf + τ * (ca * naf) := by
    intro τ
    rw [Covec.eval_add_smul, Covec.eval_add_smul, hxa, dot_smul_nvec]
    show _ = δ * (normal (q a) ⬝ᵥ WithLp.ofLp mf) + τ * (ca * (normal (q a) ⬝ᵥ normal (q f)))
    ring
  have heva_a : ∀ τ : ℝ, (q a).eval (xa + τ • va) = τ * (cf * naa) := by
    intro τ
    rw [Covec.eval_add_smul, Covec.eval_add_smul, hxa, hma, dot_smul_nvec]; ring
  have heva_f : ∀ τ : ℝ, (q f).eval (xa + τ • va) = δ * ca + τ * (cf * nfa) := by
    intro τ
    rw [Covec.eval_add_smul, Covec.eval_add_smul, hxf, dot_smul_nvec]
    show _ = δ * (normal (q f) ⬝ᵥ WithLp.ofLp ma) + τ * (cf * (normal (q f) ⬝ᵥ normal (q a)))
    ring
  have hcont : ∀ (c u : ℝ), 0 < c * (δ * u) → ∀ v : ℝ,
      ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < c * (δ * u + τ * v) := by
    intro c u hcu v
    have : Continuous fun τ : ℝ => c * (δ * u + τ * v) := by fun_prop
    have h0 := (this.tendsto 0).eventually (lt_mem_nhds (by simpa using hcu))
    exact h0
  have hball' : ∀ (p v : Pt) (r : ℝ), dist p x < r → ∀ᶠ τ in 𝓝 (0 : ℝ), dist (p + τ • v) x < r :=
    fun p v r hp => (tendsto_add_smul p v) (Metric.isOpen_ball.mem_nhds hp)
  obtain ⟨τ, ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩, hτ⟩ :=
    (((((eventually_dist_lt xf vf hrf).and (eventually_dist_lt xa va hra)).and
      ((hball' xf vf ρ hdf).and (hball' xa va ρ hda))).and
      ((hcont cf cf (by nlinarith [mul_self_pos.mpr hcf]) (ca * naf)).and
        (hcont ca ca (by nlinarith [mul_self_pos.mpr hca]) (cf * nfa)))).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hτ0 : (0 : ℝ) < τ := hτ
  have hpf : 0 < ca * (τ * (ca * nff)) := by
    have := mul_pos (mul_pos hτ0 (mul_self_pos.mpr hca)) hnff
    linarith [show ca * (τ * (ca * nff)) = τ * (ca * ca) * nff by ring]
  have hpa : 0 < cf * (τ * (cf * naa)) := by
    have := mul_pos (mul_pos hτ0 (mul_self_pos.mpr hcf)) hnaa
    linarith [show cf * (τ * (cf * naa)) = τ * (cf * cf) * naa by ring]
  have hyfW : (xf + τ • vf) ∈ W := by
    refine ⟨⟨h3, ?_⟩, ?_⟩
    · show 0 < cf * (q a).eval (xf + τ • vf)
      rw [hevf_a]; exact h5
    · show 0 < ca * (q f).eval (xf + τ • vf)
      rw [hevf_f]; exact hpf
  have hyaW : (xa + τ • va) ∈ W := by
    refine ⟨⟨h4, ?_⟩, ?_⟩
    · show 0 < cf * (q a).eval (xa + τ • va)
      rw [heva_a]; exact hpa
    · show 0 < ca * (q f).eval (xa + τ • va)
      rw [heva_f]; exact h6
  have hchi := chi_const h he₀ hWc hWd hyfW hyaW
  -- read off the bits
  have hf' : chi T q e₀ (xf + τ • vf) = (I f ^^ decide (ca < 0)) := by
    rcases lt_or_gt_of_ne hca with hneg | hpos
    · rw [(hIf (xf + τ • vf) h1).2 (by
        rw [hevf_f]; nlinarith [mul_pos hτ0 hnff])]
      simp [hneg]
    · rw [(hIf (xf + τ • vf) h1).1 (by
        rw [hevf_f]; nlinarith [mul_pos hτ0 hnff])]
      simp [not_lt.mpr hpos.le]
  have ha' : chi T q e₀ (xa + τ • va) = (I a ^^ decide (cf < 0)) := by
    rcases lt_or_gt_of_ne hcf with hneg | hpos
    · rw [(hIa (xa + τ • va) h2).2 (by
        rw [heva_a]; nlinarith [mul_pos hτ0 hnaa])]
      simp [hneg]
    · rw [(hIa (xa + τ • va) h2).1 (by
        rw [heva_a]; nlinarith [mul_pos hτ0 hnaa])]
      simp [not_lt.mpr hpos.le]
  rw [← hf', ← ha', hchi]

/-! ### The index glue and the sign identity -/

theorem ofLp_smul_leftNormal (c : ℝ) (N : Fin 3 → ℝ) (v : Pt) :
    WithLp.ofLp (c • leftNormal N v) = c • (N ⨯₃ WithLp.ofLp v) := rfl

/-- **Edge lemma, core**: with the traversal vector of `p_a` along the edge equal to `η` times that
of `p_f`, and the same midpoint, the face-and-side bits differ iff `η = 1`. -/
theorem edge_bit_core (h : IsRealization T q) {e₀ : Pt}
    (he₀ : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0) (I : Fin n → Bool)
    (hI : ∀ f, ∀ x ∈ relint T q f, ∃ r > 0, ∀ z, dist z x < r →
      (0 < (q f).eval z → chi T q e₀ z = I f) ∧ ((q f).eval z < 0 → chi T q e₀ z = !I f))
    (ℓ : Fin n → ℝ) (hℓ : ∀ f, ℓ f = 1 ∨ ℓ f = -1)
    (hL : ∀ f (i : Fin (n - 1)), ∀ x ∈ (T.facePolygon q f).edgeSet ℝ i,
      (∀ j, x ≠ T.facePolygon q f j) → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        x + (ℓ f * δ) • leftNormal (normal (q f))
          (T.facePolygon q f (nextIdx i) - T.facePolygon q f i) ∈ relint T q f)
    {f a : Fin n} (hfa : f ≠ a) {i j : Fin (n - 1)} (hi : T.linkSeq f ((i : ℕ) + 1) = a)
    {η : ℝ} (hη : η = 1 ∨ η = -1)
    (hd : T.facePolygon q a (nextIdx j) - T.facePolygon q a j =
      η • (T.facePolygon q f (nextIdx i) - T.facePolygon q f i))
    (hmid : midpoint ℝ (T.facePolygon q a j) (T.facePolygon q a (nextIdx j)) =
      midpoint ℝ (T.facePolygon q f i) (T.facePolygon q f (nextIdx i))) :
    ((I f ^^ decide (ℓ f = -1)) ≠ (I a ^^ decide (ℓ a = -1))) ↔ η = 1 := by
  have hr := h.toR1R2
  set pf := T.facePolygon q f
  set pa := T.facePolygon q a
  set x := midpoint ℝ (pf i) (pf (nextIdx i)) with hxdef
  set d := pf (nextIdx i) - pf i with hddef
  set da := pa (nextIdx j) - pa j with hdadef
  -- `x` is a non-vertex point of edge `i` of `p_f` and of edge `j` of `p_a`
  have hxe : x ∈ pf.edgeSet ℝ i := Polygon.midpoint_mem_edgeSet i
  have hxv : ∀ k, x ≠ pf k := Polygon.midpoint_ne_vertex (h.simple f) i
  have hxe' : x ∈ pa.edgeSet ℝ j := hmid ▸ Polygon.midpoint_mem_edgeSet j
  have hxv' : ∀ k, x ≠ pa k := hmid ▸ Polygon.midpoint_ne_vertex (h.simple a) j
  have hxF : x ∈ T.face q f := faceBoundary_subset_face hr f (Polygon.edgeSet_subset_boundary i hxe)
  have hxA : x ∈ T.face q a :=
    faceBoundary_subset_face hr a (Polygon.edgeSet_subset_boundary j hxe')
  have hxf : (q f).eval x = 0 := mem_plane.mp (face_subset_plane f hxF)
  have hxa : (q a).eval x = 0 := mem_plane.mp (face_subset_plane a hxA)
  -- the ball around `x` misses the other faces
  have hball : ∀ᶠ z in 𝓝 x, ∀ g, g ≠ f → g ≠ a → z ∉ T.face q g := by
    rw [Filter.eventually_all]
    intro g
    by_cases hgf : g = f
    · exact Filter.Eventually.of_forall fun _ h1 => absurd hgf h1
    by_cases hga : g = a
    · exact Filter.Eventually.of_forall fun _ _ h2 => absurd hga h2
    have hxg : x ∉ T.face q g := by
      intro hg
      have hxE : x ∈ T.edge q f g := by rw [← h.inter f g (Ne.symm hgf)]; exact ⟨hxF, hg⟩
      obtain ⟨i', hi'⟩ := T.exists_edgeIdx hgf
      rw [← hi', ← T.facePolygon_edgeSet_eq q f i'] at hxE
      have hii' : i ≠ i' := by
        rintro rfl
        exact hga (hi'.symm.trans hi)
      exact Polygon.midpoint_notMem_edgeSet (h.simple f) hii' hxE
    filter_upwards [eventually_notMem_face hr hxg] with z hz _ _
    exact hz
  -- inward vectors
  set mf : Pt := ℓ f • leftNormal (normal (q f)) d
  set ma : Pt := ℓ a • leftNormal (normal (q a)) da
  have hinf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + δ • mf ∈ relint T q f := by
    filter_upwards [hL f i x hxe hxv] with δ hδ
    have e1 : δ • mf = (ℓ f * δ) • leftNormal (normal (q f)) d := by
      simp only [mf]; rw [smul_smul, mul_comm]
    rw [e1]; exact hδ
  have hina : ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + δ • ma ∈ relint T q a := by
    filter_upwards [hL a j x hxe' hxv'] with δ hδ
    have e1 : δ • ma = (ℓ a * δ) • leftNormal (normal (q a)) da := by
      simp only [ma]; rw [smul_smul, mul_comm]
    rw [e1]; exact hδ
  have hmf : normal (q f) ⬝ᵥ WithLp.ofLp mf = 0 := by
    rw [ofLp_smul_leftNormal, dotProduct_smul, dot_self_cross, smul_zero]
  have hma : normal (q a) ⬝ᵥ WithLp.ofLp ma = 0 := by
    rw [ofLp_smul_leftNormal, dotProduct_smul, dot_self_cross, smul_zero]
  -- the edge direction is orthogonal to both normals, and non-zero
  have hdot : ∀ g (u : Fin (n - 1)) (w : Pt), w ∈ plane (q g) →
      normal (q g) ⬝ᵥ WithLp.ofLp (w - T.facePolygon q g u) = 0 := by
    intro g u w hw
    have := Covec.eval_sub (q g) w (T.facePolygon q g u)
    rw [mem_plane.mp (hr.facePolygon_mem g u), mem_plane.mp hw, sub_zero] at this
    exact this.symm
  have hdf : normal (q f) ⬝ᵥ WithLp.ofLp d = 0 := hdot f i _ (hr.facePolygon_mem f _)
  have hdaa : normal (q a) ⬝ᵥ WithLp.ofLp da = 0 := hdot a j _ (hr.facePolygon_mem a _)
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have hdaη : WithLp.ofLp da = η • WithLp.ofLp d := by
    rw [show da = η • d from hd]; rfl
  have hda : normal (q a) ⬝ᵥ WithLp.ofLp d = 0 := by
    rw [hdaη, dotProduct_smul, smul_eq_mul] at hdaa
    exact (mul_eq_zero.mp hdaa).resolve_left hη0
  have hd0 : WithLp.ofLp d ≠ 0 := by
    intro h0
    apply (h.simple f).hasNondegenerateEdges i
    have : d = 0 := WithLp.ofLp_injective 2 (by rw [h0]; rfl)
    exact (sub_eq_zero.mp this).symm
  set D := normal (q a) ⬝ᵥ (normal (q f) ⨯₃ WithLp.ofLp d) with hDdef
  have hD : D ≠ 0 := triple_ne_zero (normals_indep hr hfa) hd0 hdf hda
  have hcf : normal (q a) ⬝ᵥ WithLp.ofLp mf = ℓ f * D := by
    rw [ofLp_smul_leftNormal, dotProduct_smul, smul_eq_mul]
  have hca : normal (q f) ⬝ᵥ WithLp.ofLp ma = (ℓ a * η) * (-D) := by
    rw [ofLp_smul_leftNormal, dotProduct_smul, smul_eq_mul, hdaη,
      show normal (q a) ⨯₃ (η • WithLp.ofLp d) = η • (normal (q a) ⨯₃ WithLp.ofLp d) from
        map_smul _ _ _, dotProduct_smul, smul_eq_mul, triple_swap]
    ring
  have hℓf0 : ℓ f ≠ 0 := by rcases hℓ f with h1 | h1 <;> rw [h1] <;> norm_num
  have hℓa0 : ℓ a ≠ 0 := by rcases hℓ a with h1 | h1 <;> rw [h1] <;> norm_num
  have G := edge_geometry h he₀ I hI hxf hxa hball hmf hma
    (by rw [hcf]; exact mul_ne_zero hℓf0 hD)
    (by rw [hca]; exact mul_ne_zero (mul_ne_zero hℓa0 hη0) (neg_ne_zero.mpr hD)) hinf hina
  rw [hcf, hca] at G
  -- sign bookkeeping
  rcases lt_or_gt_of_ne hD with hs | hs <;>
  rcases hℓ f with h1 | h1 <;> rcases hℓ a with h2 | h2 <;> rcases hη with rfl | rfl <;>
  rw [h1, h2] at G ⊢ <;>
  norm_num [hs, hs.le, not_lt.mpr hs.le] at G ⊢ <;>
  revert G <;> cases I f <;> cases I a <;> decide

/-- **Lemma 8** (edge lemma): the heads of `E(f,a)` agree iff the
face-and-side bits of `f` and `a` differ. -/
theorem edge_bit (h : IsRealization T q) {e₀ : Pt}
    (he₀ : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0) (I : Fin n → Bool)
    (hI : ∀ f, ∀ x ∈ relint T q f, ∃ r > 0, ∀ z, dist z x < r →
      (0 < (q f).eval z → chi T q e₀ z = I f) ∧ ((q f).eval z < 0 → chi T q e₀ z = !I f))
    (ℓ : Fin n → ℝ) (hℓ : ∀ f, ℓ f = 1 ∨ ℓ f = -1)
    (hL : ∀ f (i : Fin (n - 1)), ∀ x ∈ (T.facePolygon q f).edgeSet ℝ i,
      (∀ j, x ≠ T.facePolygon q f j) → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        x + (ℓ f * δ) • leftNormal (normal (q f))
          (T.facePolygon q f (nextIdx i) - T.facePolygon q f i) ∈ relint T q f)
    {f a : Fin n} (hfa : f ≠ a) :
    (T.linkPerm f a = T.linkPerm a f) ↔
      ((I f ^^ decide (ℓ f = -1)) ≠ (I a ^^ decide (ℓ a = -1))) := by
  obtain ⟨i, hi⟩ := T.exists_edgeIdx (Ne.symm hfa)
  obtain ⟨j, hj⟩ := T.exists_edgeIdx hfa
  obtain ⟨hPi, hPi'⟩ := T.facePolygon_of_edgeIdx q hi
  obtain ⟨hQj, hQj'⟩ := T.facePolygon_of_edgeIdx q hj
  rw [vertexPt_swap12 q f a] at hQj hQj'
  have hE := T.ends_iff_ends hfa
  have hf2 : (T.linkPerm f)⁻¹ a ≠ T.linkPerm f a := T.linkPerm_inv_ne_apply (Ne.symm hfa)
  have ha2 : (T.linkPerm a)⁻¹ f ≠ T.linkPerm a f := T.linkPerm_inv_ne_apply hfa
  by_cases hEq : T.linkPerm f a = T.linkPerm a f
  · -- same direction
    have h1 : (T.linkPerm a)⁻¹ f = (T.linkPerm f)⁻¹ a := by
      rcases (hE ((T.linkPerm a)⁻¹ f)).mpr (Or.inr rfl) with h1 | h1
      · exact absurd (h1.trans hEq) ha2
      · exact h1
    rw [h1] at hQj
    rw [← hEq] at hQj'
    have core := edge_bit_core h he₀ I hI ℓ hℓ hL hfa hi (Or.inl rfl)
      (j := j) (by rw [hQj, hQj', hPi, hPi', one_smul]) (by rw [hQj, hQj', hPi, hPi'])
    exact ⟨fun _ => core.mpr rfl, fun _ => hEq⟩
  · -- opposite directions
    have h1 : T.linkPerm a f = (T.linkPerm f)⁻¹ a := by
      rcases (hE (T.linkPerm a f)).mpr (Or.inl rfl) with h1 | h1
      · exact absurd h1.symm hEq
      · exact h1
    have h2 : (T.linkPerm a)⁻¹ f = T.linkPerm f a := by
      rcases (hE ((T.linkPerm a)⁻¹ f)).mpr (Or.inr rfl) with h2 | h2
      · exact h2
      · exact absurd (h2.trans h1.symm) ha2
    rw [h2] at hQj
    rw [h1] at hQj'
    have core := edge_bit_core h he₀ I hI ℓ hℓ hL hfa hi (Or.inr rfl)
      (j := j) (by rw [hQj, hQj', hPi, hPi', neg_one_smul, neg_sub])
      (by rw [hQj, hQj', hPi, hPi', midpoint_comm])
    exact ⟨fun h' => absurd h' hEq, fun hX => absurd (core.mp hX) (by norm_num)⟩

end Orient

end K12

end

end
