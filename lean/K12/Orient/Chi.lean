module

public import K12.Orient.Count
/-!
# Orientability, Lemmas 5–7: the inside parity `χ`

* `chi_eq`: `χ(y)` is the parity of the ray count in any line-good chamber direction
  (Lemmas 4 and 5).
* `count_eventually_eq`, `chi_eventually_eq`, `chi_const` (Lemma 5): `χ` is locally constant off
  the surface, hence constant on preconnected subsets of the complement.
* `chi_flip` (Lemma 6): across a relative-interior point of a face, `χ` takes different values on
  the two open half-balls.
* `exists_faceBit` (Lemma 7): one bit `I f` per face gives the value of `χ` on the positive side of
  every relative-interior point of `F^f` (using that `F°^f` is preconnected).

(Lemmas 5–7 of the outline in `K12/Steps/Orientability.lean`)
-/

@[expose] public section

noncomputable section

namespace K12

open Filter Topology Matrix

namespace Orient

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

/-! ### Small analytic helpers -/

theorem tendsto_add_smul (x v : Pt) :
    Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
  have : Continuous fun s : ℝ => x + s • v := continuous_const.add (continuous_id.smul
    continuous_const)
  simpa using this.tendsto 0

theorem eventually_dist_lt (x v : Pt) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 (0 : ℝ), dist (x + s • v) x < r :=
  (tendsto_add_smul x v) (Metric.ball_mem_nhds x hr)

/-- Small positive parameters with both `x ± s v` in the ball. -/
theorem exists_pos_dist_lt (x v : Pt) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ dist (x + s • v) x < r ∧ dist (x + (-s) • v) x < r := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), dist (x + (-s) • v) x < r := by
    have hneg : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using tendsto_neg (0 : ℝ)
    exact hneg.eventually (eventually_dist_lt x v hr)
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ :=
    (((eventually_dist_lt x v hr).and h1).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨s, hs, hs1, hs2⟩

theorem eval_nvec (Q : Covec) (x : Pt) (s : ℝ) :
    Q.eval (x + s • nvec Q) = Q.eval x + s * (normal Q ⬝ᵥ normal Q) := by
  rw [Covec.eval_add_smul]
  rfl

/-- The half-spaces `{c · h_Q > 0}` are convex. -/
theorem convex_eval_pos (Q : Covec) (c : ℝ) : Convex ℝ {z : Pt | 0 < c * Q.eval z} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have : Q.eval (a • x + b • y) = a * Q.eval x + b * Q.eval y := by
    simp only [Covec.eval, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    linear_combination (-Q 3) * hab
  rw [this]
  rcases ha.lt_or_eq with ha' | rfl
  · nlinarith
  · rw [zero_add] at hab; subst hab; nlinarith

/-! ### Lemma 5 -/

/-- `χ` through any line-good chamber direction. -/
theorem chi_eq (h : IsRealization T q) {e₀ y e : Pt} (hy : y ∉ surface T q)
    (he : e ∈ chamber q e₀) (hg : LineGood T q y e) :
    chi T q e₀ y = decide (Odd (count T q y e)) := by
  have hex : ∃ e ∈ chamber q e₀, LineGood T q y e := ⟨e, he, hg⟩
  unfold chi
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact decide_eq_decide.mpr
    (count_parity_eq h hy hex.choose_spec.1 he hex.choose_spec.2 hg)

/-- Per face, ray hits are locally constant in the base point. -/
theorem hits_eventually_iff (h : R1R2 T q) {y e : Pt} (hy : y ∉ surface T q)
    (he : LineGood T q y e) {g : Fin n} (hA : normal (q g) ⬝ᵥ WithLp.ofLp e ≠ 0) :
    ∀ᶠ y' in 𝓝 y, (Hits T q y' e g ↔ Hits T q y e g) := by
  set A := normal (q g) ⬝ᵥ WithLp.ofLp e
  set t : Pt → ℝ := fun y' => -(q g).eval y' / A with htdef
  set π : Pt → Pt := fun y' => y' + t y' • e with hπdef
  have ht : Continuous t := ((Covec.continuous_eval _).neg).div_const _
  have hπ : Continuous π := continuous_id.add (ht.smul continuous_const)
  have hhits : ∀ y', Hits T q y' e g ↔ 0 < t y' ∧ π y' ∈ T.face q g := fun y' => hits_iff hA
  have hπpl : ∀ y', π y' ∈ plane (q g) := by
    intro y'
    rw [mem_plane, hπdef, Covec.eval_add_smul, htdef]
    field_simp
    ring
  by_cases hin : π y ∈ T.face q g
  · have ht0 : t y ≠ 0 := by
      intro h0
      apply hy
      have : π y = y := by rw [hπdef]; simp [h0]
      exact mem_surface_of_mem_face (this ▸ hin)
    have hnotb : π y ∉ T.faceBoundary q g := fun hb => he (t y) (Set.mem_iUnion.mpr ⟨g, hb⟩)
    obtain ⟨r, hr, hball⟩ := Polygon.exists_ball_regionIn (h.finrank_plane g)
      (h.facePolygon_mem g) (show π y ∈ (T.facePolygon q g).regionIn (plane (q g)) \
        (T.facePolygon q g).boundary ℝ from ⟨hin, hnotb⟩)
    have hnear : ∀ᶠ y' in 𝓝 y, dist (π y') (π y) < r :=
      (hπ.tendsto y) (Metric.ball_mem_nhds _ hr)
    have hsign : ∀ᶠ y' in 𝓝 y, (0 < t y' ↔ 0 < t y) := by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · filter_upwards [(ht.tendsto y).eventually (gt_mem_nhds hneg)] with y' hy'
        exact ⟨fun h' => absurd h' (not_lt.mpr hy'.le), fun h' => absurd h' (not_lt.mpr hneg.le)⟩
      · filter_upwards [(ht.tendsto y).eventually (lt_mem_nhds hpos)] with y' hy'
        exact ⟨fun _ => hpos, fun _ => hy'⟩
    filter_upwards [hnear, hsign] with y' h1 h2
    rw [hhits, hhits, h2]
    exact ⟨fun h' => ⟨h'.1, hin⟩, fun h' => ⟨h'.1, (hball _ (hπpl y') h1).1⟩⟩
  · have hev : ∀ᶠ y' in 𝓝 y, π y' ∉ T.face q g :=
      (hπ.tendsto y) ((face_isClosed h g).isOpen_compl.mem_nhds hin)
    filter_upwards [hev] with y' hy'
    rw [hhits, hhits]
    exact ⟨fun h' => absurd h'.2 hy', fun h' => absurd h'.2 hin⟩

theorem count_eventually_eq (h : IsRealization T q) {y e : Pt} (hy : y ∉ surface T q)
    (he : LineGood T q y e) (hA : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e ≠ 0) :
    ∀ᶠ y' in 𝓝 y, count T q y' e = count T q y e := by
  have hall : ∀ᶠ y' in 𝓝 y, ∀ g, (Hits T q y' e g ↔ Hits T q y e g) :=
    Filter.eventually_all.mpr fun g => hits_eventually_iff h.toR1R2 hy he (hA g)
  filter_upwards [hall] with y' hy'
  unfold count
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy' g]

/-- **Lemma 5**: `χ` is locally constant off the surface. -/
theorem chi_eventually_eq (h : IsRealization T q) {e₀ y : Pt}
    (he₀ : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0) (hy : y ∉ surface T q) :
    ∀ᶠ y' in 𝓝 y, chi T q e₀ y' = chi T q e₀ y := by
  have hyK : y ∉ skeleton T q := fun hK => hy (skeleton_subset_surface h.toR1R2 hK)
  obtain ⟨e, he, hg, -⟩ := exists_lineGood hyK (chamber_isOpen (q := q) e₀)
    ⟨e₀, mem_chamber_self he₀⟩ ∅ (by simp)
  filter_upwards [count_eventually_eq h hy hg (dot_ne_of_mem_chamber he), hg.eventually,
    (surface_isClosed h.toR1R2).isOpen_compl.mem_nhds hy] with y' h1 h2 h3
  rw [chi_eq h h3 he h2, chi_eq h hy he hg, h1]

/-- **Lemma 5**: `χ` is constant on preconnected subsets of the complement of the surface. -/
theorem chi_const (h : IsRealization T q) {e₀ : Pt}
    (he₀ : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0) {S : Set Pt} (hS : IsPreconnected S)
    (hSd : Disjoint S (surface T q)) {y y' : Pt} (hy : y ∈ S) (hy' : y' ∈ S) :
    chi T q e₀ y = chi T q e₀ y' := by
  refine hS.constant (fun x hx => ?_) hy hy'
  have hev := chi_eventually_eq h he₀ (Set.disjoint_left.mp hSd hx)
  exact ContinuousAt.continuousWithinAt
    (tendsto_const_nhds.congr' (hev.mono fun _ h' => h'.symm))

/-! ### Lemma 6 -/

/-- An open half-ball at a point of the plane misses the surface if the ball misses the other
faces. -/
theorem halfBall_disjoint {f : Fin n} {x : Pt} {r c : ℝ}
    (hother : ∀ g, g ≠ f → ∀ z, dist z x < r → z ∉ T.face q g) :
    Disjoint {z | dist z x < r ∧ 0 < c * (q f).eval z} (surface T q) := by
  rw [Set.disjoint_left]
  rintro z ⟨hz, hpos⟩ hs
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hs
  by_cases hgf : g = f
  · subst hgf
    rw [mem_plane.mp (face_subset_plane g hg), mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · exact hother g hgf z hz hg

theorem isPreconnected_halfBall (Q : Covec) (x : Pt) (r c : ℝ) :
    IsPreconnected {z : Pt | dist z x < r ∧ 0 < c * Q.eval z} :=
  ((convex_ball x r).inter (convex_eval_pos Q c)).isPreconnected

/-- **Lemma 6** (flip across a face). -/
theorem chi_flip (h : IsRealization T q) {e₀ : Pt}
    (he₀ : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0) {f : Fin n} {x : Pt}
    (hx : x ∈ relint T q f) :
    ∃ r > 0, ∀ z z', dist z x < r → dist z' x < r → 0 < (q f).eval z → (q f).eval z' < 0 →
      chi T q e₀ z ≠ chi T q e₀ z' := by
  obtain ⟨r, hr, -, hother⟩ := relint_ball h hx
  refine ⟨r, hr, ?_⟩
  have hxpl : (q f).eval x = 0 := mem_plane.mp (face_subset_plane f hx.1)
  obtain ⟨e, he, hg, -⟩ := exists_lineGood (relint_notMem_skeleton h hx)
    (chamber_isOpen (q := q) e₀) ⟨e₀, mem_chamber_self he₀⟩ ∅ (by simp)
  have hA := dot_ne_of_mem_chamber he f
  set A := normal (q f) ⬝ᵥ WithLp.ofLp e
  obtain ⟨τ, hτ, hp, hm⟩ := exists_pos_dist_lt x e hr
  set yp := x + τ • e
  set ym := x + (-τ) • e
  have hevp : (q f).eval yp = τ * A := by rw [Covec.eval_add_smul, hxpl, zero_add]
  have hevm : (q f).eval ym = -τ * A := by rw [Covec.eval_add_smul, hxpl, zero_add]
  -- points `x + s e`, `|s| ≤ τ`, lie in the ball
  have hseg : ∀ s : ℝ, |s| ≤ τ → dist (x + s • e) x < r := by
    intro s hs
    have h1 : dist (x + s • e) x = |s| * ‖e‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h2 : dist (x + τ • e) x = τ * ‖e‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    rw [h1]
    calc |s| * ‖e‖ ≤ τ * ‖e‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg e)
      _ < r := h2 ▸ hp
  -- the two counts differ by one
  have hothers : ∀ g, g ≠ f → (Hits T q ym e g ↔ Hits T q yp e g) := by
    intro g hgf
    constructor
    · rintro ⟨t, ht, hmem⟩
      have hpt : ym + t • e = x + (t - τ) • e := by
        simp only [ym]; module
      rw [hpt] at hmem
      have ht2 : 2 * τ < t := by
        by_contra hc
        apply hother g hgf _ (hseg (t - τ) (abs_le.mpr ⟨by linarith, by linarith⟩)) hmem
      refine ⟨t - 2 * τ, by linarith, ?_⟩
      have : yp + (t - 2 * τ) • e = x + (t - τ) • e := by
        simp only [yp]; module
      rw [this]; exact hmem
    · rintro ⟨t, ht, hmem⟩
      refine ⟨t + 2 * τ, by linarith, ?_⟩
      have : ym + (t + 2 * τ) • e = yp + t • e := by
        simp only [ym, yp]; module
      rw [this]; exact hmem
  have hmf : Hits T q ym e f := ⟨τ, hτ, by
    have : ym + τ • e = x := by simp only [ym]; module
    rw [this]; exact hx.1⟩
  have hpf : ¬ Hits T q yp e f := by
    rintro ⟨t, ht, hmem⟩
    have := mem_plane.mp (face_subset_plane f hmem)
    rw [Covec.eval_add_smul, hevp] at this
    have : (τ + t) * A = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact hA h0
  have hcount : count T q ym e = count T q yp e + 1 := by
    classical
    unfold count
    have hset : Finset.univ.filter (Hits T q ym e) =
        insert f (Finset.univ.filter (Hits T q yp e)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hgf : g = f
      · subst hgf; simp [hmf]
      · rw [hothers g hgf]; simp [hgf]
    rw [hset, Finset.card_insert_of_notMem (by simp [hpf])]
  -- both points are off the surface, on the line of `e`
  have hoff : ∀ z, dist z x < r → (q f).eval z ≠ 0 → z ∉ surface T q := by
    intro z hz hev hs
    obtain ⟨g, hg'⟩ := Set.mem_iUnion.mp hs
    by_cases hgf : g = f
    · subst hgf; exact hev (mem_plane.mp (face_subset_plane g hg'))
    · exact hother g hgf z hz hg'
  have hτA : τ * A ≠ 0 := mul_ne_zero hτ.ne' hA
  have hyp := hoff yp hp (by rw [hevp]; exact hτA)
  have hym := hoff ym hm (by rw [hevm, neg_mul]; exact neg_ne_zero.mpr hτA)
  have hdiff : chi T q e₀ ym ≠ chi T q e₀ yp := by
    rw [chi_eq h hym he (hg.add_smul _), chi_eq h hyp he (hg.add_smul _), hcount]
    simp only [Nat.odd_add_one, ne_eq, decide_eq_decide, ← Nat.not_even_iff_odd, not_not]
    exact iff_not_self
  -- read off on the two half-balls
  intro z z' hz hz' hzpos hz'neg
  have hdisj1 := halfBall_disjoint (c := 1) hother
  have hdisj2 := halfBall_disjoint (c := -1) hother
  have hc1 := isPreconnected_halfBall (q f) x r 1
  have hc2 := isPreconnected_halfBall (q f) x r (-1)
  have mz : z ∈ {z | dist z x < r ∧ 0 < 1 * (q f).eval z} := ⟨hz, by linarith⟩
  have mz' : z' ∈ {z | dist z x < r ∧ 0 < -1 * (q f).eval z} := ⟨hz', by linarith⟩
  rcases lt_or_gt_of_ne hA with hAneg | hApos
  · -- `ym` is on the positive side
    have m1 : ym ∈ {z | dist z x < r ∧ 0 < 1 * (q f).eval z} := ⟨hm, by
      rw [hevm]; nlinarith⟩
    have m2 : yp ∈ {z | dist z x < r ∧ 0 < -1 * (q f).eval z} := ⟨hp, by
      rw [hevp]; nlinarith⟩
    rw [chi_const h he₀ hc1 hdisj1 mz m1, chi_const h he₀ hc2 hdisj2 mz' m2]
    exact hdiff
  · have m1 : yp ∈ {z | dist z x < r ∧ 0 < 1 * (q f).eval z} := ⟨hp, by
      rw [hevp]; nlinarith⟩
    have m2 : ym ∈ {z | dist z x < r ∧ 0 < -1 * (q f).eval z} := ⟨hm, by
      rw [hevm]; nlinarith⟩
    rw [chi_const h he₀ hc1 hdisj1 mz m1, chi_const h he₀ hc2 hdisj2 mz' m2]
    exact hdiff.symm

/-! ### Lemma 7 -/

variable (T) (q) in
/-- `χ = b` on the positive open half-ball at `x` and `χ = !b` on the negative one. -/
def FaceBit (e₀ : Pt) (f : Fin n) (x : Pt) (b : Bool) : Prop :=
  ∃ r > 0, ∀ z, dist z x < r →
    (0 < (q f).eval z → chi T q e₀ z = b) ∧ ((q f).eval z < 0 → chi T q e₀ z = !b)

theorem exists_faceBit_at (h : IsRealization T q) {e₀ : Pt}
    (he₀ : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0) {f : Fin n} {x : Pt}
    (hx : x ∈ relint T q f) : ∃ b, FaceBit T q e₀ f x b := by
  obtain ⟨r, hr, hflip⟩ := chi_flip h he₀ hx
  have hxpl : (q f).eval x = 0 := mem_plane.mp (face_subset_plane f hx.1)
  have hNN := Stable.dotProduct_self_pos (h.toR1R2.normal_ne_zero f)
  obtain ⟨s, hs, hp, hm⟩ := exists_pos_dist_lt x (nvec (q f)) hr
  have hevm : (q f).eval (x + (-s) • nvec (q f)) < 0 := by
    rw [eval_nvec, hxpl]; nlinarith
  have hevp : 0 < (q f).eval (x + s • nvec (q f)) := by
    rw [eval_nvec, hxpl]; nlinarith
  refine ⟨!chi T q e₀ (x + (-s) • nvec (q f)), r, hr, fun z hz => ⟨fun hzp => ?_, fun hzn => ?_⟩⟩
  · have := hflip z _ hz hm hzp hevm
    revert this; cases chi T q e₀ z <;> cases chi T q e₀ (x + (-s) • nvec (q f)) <;> simp
  · have h1 := hflip _ z hp hz hevp hzn
    have h2 := hflip _ _ hp hm hevp hevm
    revert h1 h2
    cases chi T q e₀ z <;> cases chi T q e₀ (x + (-s) • nvec (q f)) <;>
      cases chi T q e₀ (x + s • nvec (q f)) <;> simp

theorem FaceBit.mono {e₀ : Pt} {f : Fin n} {x : Pt} {b : Bool} (hb : FaceBit T q e₀ f x b) :
    ∀ᶠ x' in 𝓝 x, FaceBit T q e₀ f x' b := by
  obtain ⟨r, hr, hball⟩ := hb
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with x' hx'
  refine ⟨r / 2, half_pos hr, fun z hz => hball z ?_⟩
  calc dist z x ≤ dist z x' + dist x' x := dist_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add hz hx'
    _ = r := add_halves r

theorem FaceBit.unique (h : IsRealization T q) {e₀ : Pt} {f : Fin n} {x : Pt}
    (hx : x ∈ relint T q f) {b b' : Bool} (hb : FaceBit T q e₀ f x b)
    (hb' : FaceBit T q e₀ f x b') : b = b' := by
  obtain ⟨r, hr, h1⟩ := hb
  obtain ⟨r', hr', h2⟩ := hb'
  have hxpl : (q f).eval x = 0 := mem_plane.mp (face_subset_plane f hx.1)
  have hNN := Stable.dotProduct_self_pos (h.toR1R2.normal_ne_zero f)
  obtain ⟨s, hs, hp, -⟩ := exists_pos_dist_lt x (nvec (q f)) (lt_min hr hr')
  have hevp : 0 < (q f).eval (x + s • nvec (q f)) := by
    rw [eval_nvec, hxpl]; nlinarith
  rw [← (h1 _ (lt_of_lt_of_le hp (min_le_left _ _))).1 hevp,
    (h2 _ (lt_of_lt_of_le hp (min_le_right _ _))).1 hevp]

/-- **Lemma 7** (one bit per face). -/
theorem exists_faceBit (h : IsRealization T q) {e₀ : Pt}
    (he₀ : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0) :
    ∃ I : Fin n → Bool, ∀ f, ∀ x ∈ relint T q f, ∃ r > 0, ∀ z, dist z x < r →
      (0 < (q f).eval z → chi T q e₀ z = I f) ∧ ((q f).eval z < 0 → chi T q e₀ z = !I f) := by
  classical
  have hr := h.toR1R2
  -- for each face, the bit is constant on the preconnected relative interior
  have key : ∀ f, ∃ b, ∀ x ∈ relint T q f, FaceBit T q e₀ f x b := by
    intro f
    by_cases hne : (relint T q f).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      set v : Pt → Bool := fun x => decide (FaceBit T q e₀ f x true)
      have hv : ∀ x ∈ relint T q f, FaceBit T q e₀ f x (v x) := by
        intro x hx
        obtain ⟨b, hb⟩ := exists_faceBit_at h he₀ hx
        cases b
        · have : ¬ FaceBit T q e₀ f x true := fun ht =>
            absurd (FaceBit.unique h hx hb ht) (by decide)
          simp only [v, this, decide_false]; exact hb
        · simp only [v, hb, decide_true]
      have hloc : ∀ x ∈ relint T q f, ∀ᶠ x' in 𝓝 x, x' ∈ relint T q f → v x' = v x := by
        intro x hx
        filter_upwards [(hv x hx).mono] with x' hx' hmem
        exact FaceBit.unique h hmem (hv x' hmem) hx'
      have hconst : ∀ x ∈ relint T q f, v x = v x₀ := by
        intro x hx
        refine (Polygon.isPreconnected_regionIn_sdiff (hr.finrank_plane f)
          (hr.facePolygon_mem f) (h.simple f)).constant (f := v) (fun y hy => ?_) hx hx₀
        have hev := hloc y hy
        show Tendsto v _ _
        refine tendsto_const_nhds.congr' ?_
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [hev] with x' hx' hmem
        exact (hx' hmem).symm
      exact ⟨v x₀, fun x hx => hconst x hx ▸ hv x hx⟩
    · exact ⟨false, fun x hx => absurd ⟨x, hx⟩ hne⟩
  choose I hI using key
  exact ⟨I, fun f x hx => hI f x hx⟩

end Orient

end K12

end

end
