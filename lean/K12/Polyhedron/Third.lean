module

public import K12.Polyhedron.Minimal
public import K12.Bridge.Planes
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
/-!
# No third face through an open common segment (BLUEPRINT step 3′)

`PolyhedralSurface.inter` only says that `F^f ∩ F^g` is a non-degenerate segment `[a, b]` lying
on both rims. As in the article's proof of Theorem A ("three polygons through a common segment do
not form a surface"), the surface property excludes a third face through the open segment
(`PolyhedralSurface.notMem_third`):

* near a point `y` of `(a, b)`, each of `F^f`, `F^g` contains a closed half-disc bounded by the
  line `L = ab`, spanned by `b - a` and a vector `u_f` (resp. `u_g`) of its plane
  (`PolygonalDisk.exists_halfDisk`, from `Polygon.exists_halfDisk` applied to a minimal
  presentation of the rim, in which `y` is not a vertex);
* `b - a`, `u_f`, `u_g` are linearly independent (the planes differ, (H3)), so
  `σ(s, t) = y + s (b - a) + t⁺ u_f + t⁻ u_g` is a continuous injective map from a neighbourhood
  of `0` in `ℝ²` into `F^f ∪ F^g`;
* composed with a chart of the surface at `y`, invariance of domain (Tau Ceti
  `IsOpen.image_of_continuousOn_of_injOn`) shows that its image is open in the surface: near `y`
  the surface lies in `F^f ∪ F^g`;
* a third face `F^h ∋ y` would then lie near `y` in `(F^h ∩ F^f) ∪ (F^h ∩ F^g)`, two segments on
  its rim; but every rim point is a limit of interior points of the face (Jordan curve theorem,
  `boundary_subset_closure_regionIn_sdiff`).

Consequently no point of `(a, b)` is a vertex (`PolyhedralSurface.exists_inter`).
-/

@[expose] public section

noncomputable section

namespace K12

open Set Filter Topology TauCeti Matrix

/-- **Every point of a simple planar polygon is a limit of interior points of its region**
(Tau Ceti `IsJordanCurve.closure_filledHull_sdiff`, read in a chart of the plane). -/
theorem boundary_subset_closure_regionIn_sdiff {m : ℕ} {p : _root_.Polygon Pt m}
    {H : AffineSubspace ℝ Pt} (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H)
    (hs : p.IsSimple ℝ) : p.boundary ℝ ⊆ closure (p.regionIn H \ p.boundary ℝ) := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro x hx
    simp [Polygon.boundary] at hx
  have : NeZero m := ⟨hm.ne'⟩
  rw [regionIn_sdiff_eq_image hφ hrange heq, PolygonChart.boundary_eq heq]
  rintro _ ⟨x, hx, rfl⟩
  refine image_closure_subset_closure_image (AffineMap.continuous_of_finiteDimensional φ)
    ⟨x, ?_, rfl⟩
  rw [hsP.isJordanCurve_boundary.closure_filledHull_sdiff]
  exact subset_filledHull hx

namespace PolygonalDisk

/-- **Half-disc at a point inside a segment of the rim.** If `[a, b]` lies on the rim of a
polygonal disk and `y ∈ (a, b)`, there are a vector `u` of the plane, transverse to `b - a`
(a linear form kills `b - a` but not `u`), and `δ > 0` such that the half-disc germ
`y + s (b - a) + t u`, `|s| < δ`, `0 ≤ t < δ`, lies in the disk. -/
theorem exists_halfDisk (D : PolygonalDisk) {a b y : Pt} (hab : a ≠ b)
    (hsub : segment ℝ a b ⊆ D.rim) (hy : y ∈ openSegment ℝ a b) :
    ∃ u ∈ D.plane.direction, ∃ μ : Pt →ₗ[ℝ] ℝ, μ (b - a) = 0 ∧ μ u ≠ 0 ∧
      ∃ δ > 0, ∀ s t : ℝ, |s| < δ → 0 ≤ t → t < δ → y + s • (b - a) + t • u ∈ D.carrier := by
  obtain ⟨m', q, hqs, hqn, hqb, hqm⟩ := Polygon.exists_minimal D.simple D.mem_plane
  obtain ⟨c, hc, hc0⟩ := exists_covec_of_plane D.plane D.plane_finrank
  set N := normal c with hNdef
  have hperp : ∀ v ∈ D.plane.direction, N ⬝ᵥ WithLp.ofLp v = 0 := by
    intro v hv
    rw [← hc, direction_plane hc0, LinearMap.mem_ker] at hv
    exact hv
  have hsubq : segment ℝ a b ⊆ q.boundary ℝ := hqb ▸ hsub
  have hyseg : y ∈ segment ℝ a b := openSegment_subset_segment _ _ _ hy
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (hsubq hyseg)
  have hyv : ∀ j, y ≠ q j := fun j h => hqs.notMem_openSegment hqn j hab hsubq (h ▸ hy)
  obtain ⟨ρ, hρ, σ, hσ, hd⟩ :=
    Polygon.exists_halfDisk D.plane_finrank hc0 hperp hqm hqs hyi hyv
  have hreg : q.regionIn D.plane = D.carrier := by
    show K12.regionIn D.plane (q.boundary ℝ) = K12.regionIn D.plane (D.poly.boundary ℝ)
    rw [hqb]
  set v : Pt := q (nextIdx i) - q i with hvdef
  let μ : Pt →ₗ[ℝ] ℝ :=
    { toFun := fun w => (WithLp.ofLp v ⨯₃ WithLp.ofLp w) ⬝ᵥ N
      map_add' := fun w w' => by simp only [WithLp.ofLp_add, map_add, add_dotProduct]
      map_smul' := fun r w => by
        simp only [WithLp.ofLp_smul, map_smul, smul_dotProduct, smul_eq_mul, RingHom.id_apply] }
  have hμ : ∀ w, μ w = (WithLp.ofLp v ⨯₃ WithLp.ofLp w) ⬝ᵥ N := fun _ => rfl
  have hyH : y ∈ D.plane := D.rim_subset_plane (hsub hyseg)
  have haH : a ∈ D.plane := D.rim_subset_plane (hsub (left_mem_segment _ _ _))
  have hbH : b ∈ D.plane := D.rim_subset_plane (hsub (right_mem_segment _ _ _))
  have he : b - a ∈ D.plane.direction := AffineSubspace.vsub_mem_direction hbH haH
  have hvH : v ∈ D.plane.direction := AffineSubspace.vsub_mem_direction (hqm _) (hqm _)
  -- `μ` vanishes along the segment
  have hμe : μ (b - a) = 0 := by
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hyθ⟩ := Seg.mem_openSegment_iff.mp hy
    set K := ‖b - a‖
    have hK : 0 ≤ K := norm_nonneg _
    set t := min (1 - θ) (ρ / (K + 1)) / 2 with htdef
    have hm1 : min (1 - θ) (ρ / (K + 1)) ≤ 1 - θ := min_le_left _ _
    have hm2 : min (1 - θ) (ρ / (K + 1)) ≤ ρ / (K + 1) := min_le_right _ _
    have hmpos : 0 < min (1 - θ) (ρ / (K + 1)) := lt_min (by linarith) (by positivity)
    have ht : 0 < t := by positivity
    have htK : t * (K + 1) ≤ ρ / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < K + 1)).mp hm2
      rw [htdef]; nlinarith
    have hz : y + t • (b - a) ∈ segment ℝ a b := by
      refine Seg.mem_segment_iff.mpr ⟨θ + t, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hyθ]; module
    have hzH : y + t • (b - a) ∈ D.plane := by
      rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ he) hyH
    have hdist : dist (y + t • (b - a)) y < ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      nlinarith
    have h1 := ((hd _ hzH hdist).1).mp (hsubq hz)
    rw [add_sub_cancel_left] at h1
    have h2 : μ (t • (b - a)) = 0 := h1
    rw [map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left ht.ne'
  -- the transverse vector
  set w : Pt := leftNormal N v with hwdef
  have hwH : w ∈ D.plane.direction := by
    rw [mem_direction_iff_dot D.plane_finrank hc0 hperp]
    exact dot_self_cross N (WithLp.ofLp v)
  have hw0 : WithLp.ofLp w ≠ 0 := by
    show N ⨯₃ WithLp.ofLp v ≠ 0
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    intro α β hαβ
    have hvN : N ⬝ᵥ WithLp.ofLp v = 0 := hperp v hvH
    have hv0 : WithLp.ofLp v ≠ 0 := by
      intro h0
      apply hqs.hasNondegenerateEdges i
      have : v = 0 := WithLp.ofLp_injective 2 (by rw [h0]; rfl)
      exact (sub_eq_zero.mp this).symm
    have h1 := congrArg (fun x => N ⬝ᵥ x) hαβ
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hvN, mul_zero, add_zero,
      dotProduct_zero] at h1
    have hNN := Stable.dotProduct_self_pos hc0
    have hα : α = 0 := (mul_eq_zero.mp h1).resolve_right hNN.ne'
    rw [hα, zero_smul, zero_add, smul_eq_zero] at hαβ
    exact ⟨hα, hαβ.resolve_right hv0⟩
  have hμw : 0 < μ w := by
    rw [hμ, dotProduct_comm, triple_product_permutation, triple_product_permutation]
    exact Stable.dotProduct_self_pos hw0
  set u : Pt := σ • w with hudef
  have huH : u ∈ D.plane.direction := Submodule.smul_mem _ _ hwH
  have hμu : μ u = σ * μ w := by rw [hudef, map_smul, smul_eq_mul]
  refine ⟨u, huH, μ, hμe, by rw [hμu]; exact mul_ne_zero hσ hμw.ne', ?_⟩
  set δ := ρ / (‖b - a‖ + ‖u‖ + 1) with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun s t hs ht0 ht => ?_⟩
  have hdir : s • (b - a) + t • u ∈ D.plane.direction :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ he) (Submodule.smul_mem _ _ huH)
  have hzH : y + s • (b - a) + t • u ∈ D.plane := by
    rw [add_assoc, add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction hdir hyH
  have hdist : dist (y + s • (b - a) + t • u) y < ρ := by
    rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
    have h1 : ‖s • (b - a) + t • u‖ ≤ |s| * ‖b - a‖ + t * ‖u‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0]
    have h2 : δ * (‖b - a‖ + ‖u‖ + 1) = ρ := by
      rw [hδdef]; field_simp
    have hn1 := norm_nonneg (b - a)
    have hn2 := norm_nonneg u
    have h3 : |s| * ‖b - a‖ ≤ δ * ‖b - a‖ := mul_le_mul_of_nonneg_right hs.le hn1
    have h4 : t * ‖u‖ ≤ δ * ‖u‖ := mul_le_mul_of_nonneg_right ht.le hn2
    nlinarith
  rw [← hreg, (hd _ hzH hdist).2, add_assoc, add_sub_cancel_left]
  have h5 : (WithLp.ofLp v ⨯₃ WithLp.ofLp (s • (b - a) + t • u)) ⬝ᵥ N = t * (σ * μ w) := by
    rw [← hμ, map_add, map_smul, map_smul, hμe, hμu, smul_eq_mul, smul_eq_mul, mul_zero,
      zero_add]
  rw [h5]
  have : σ * (t * (σ * μ w)) = t * (σ * σ) * μ w := by ring
  rw [this]
  exact mul_nonneg (mul_nonneg ht0 (mul_self_nonneg σ)) hμw.le

end PolygonalDisk

namespace PolyhedralSurface

variable {n : ℕ} (S : PolyhedralSurface n)

/-- **No third face passes through the open common segment of two faces** (paper: proof of
Theorem A, "three polygons through a common segment do not form a surface"). This is where the
surface property replaces the reading of (H1) that no vertex lies inside a common edge. -/
theorem notMem_third {f g h : Fin n} (hfg : f ≠ g) (hhf : h ≠ f) (hhg : h ≠ g) {a b : Pt}
    (hab : a ≠ b) (hf : segment ℝ a b ⊆ (S.face f).rim) (hg : segment ℝ a b ⊆ (S.face g).rim)
    {y : Pt} (hy : y ∈ openSegment ℝ a b) : y ∉ (S.face h).carrier := by
  intro hyh
  set e : Pt := b - a with hedef
  obtain ⟨uf, huf, μf, hμfe, hμfu, δf, hδf, hFf⟩ := (S.face f).exists_halfDisk hab hf hy
  obtain ⟨ug, hug, μg, hμge, hμgu, δg, hδg, hFg⟩ := (S.face g).exists_halfDisk hab hg hy
  have he0 : e ≠ 0 := sub_ne_zero.mpr hab.symm
  have hyseg : y ∈ segment ℝ a b := openSegment_subset_segment _ _ _ hy
  -- `e`, `u_f`, `u_g` are linearly independent
  have hdirf : ∀ k, segment ℝ a b ⊆ (S.face k).rim → y ∈ (S.face k).plane ∧
      e ∈ (S.face k).plane.direction := fun k hk =>
    ⟨(S.face k).rim_subset_plane (hk hyseg),
      AffineSubspace.vsub_mem_direction ((S.face k).rim_subset_plane (hk (right_mem_segment _ _ _)))
        ((S.face k).rim_subset_plane (hk (left_mem_segment _ _ _)))⟩
  obtain ⟨hyf, hef⟩ := hdirf f hf
  obtain ⟨hyg, heg⟩ := hdirf g hg
  have hind : ∀ α β γ : ℝ, α • e + β • uf + γ • ug = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
    intro α β γ hsum
    by_cases hγ : γ = 0
    · rw [hγ, zero_smul, add_zero] at hsum
      have h1 := congrArg μf hsum
      rw [map_add, map_smul, map_smul, hμfe, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
        map_zero] at h1
      have hβ : β = 0 := (mul_eq_zero.mp h1).resolve_right hμfu
      rw [hβ, zero_smul, add_zero, smul_eq_zero] at hsum
      exact ⟨hsum.resolve_right he0, hβ, hγ⟩
    · exfalso
      have hug' : ug = (-γ⁻¹) • (α • e + β • uf) := by
        have h1 : γ • ug = -(α • e + β • uf) :=
          eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hsum)
        calc ug = γ⁻¹ • (γ • ug) := by rw [smul_smul, inv_mul_cancel₀ hγ, one_smul]
          _ = (-γ⁻¹) • (α • e + β • uf) := by rw [h1, smul_neg, neg_smul]
      have hugf : ug ∈ (S.face f).plane.direction := by
        rw [hug']
        exact Submodule.smul_mem _ _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hef) (Submodule.smul_mem _ _ huf))
      have hmem : ∀ k, y ∈ (S.face k).plane → e ∈ (S.face k).plane.direction →
          ug ∈ (S.face k).plane.direction →
          ({y, e + y, ug + y} : Set Pt) ⊆ (S.face k).plane := by
        intro k hy' he' hu'
        rintro x (rfl | rfl | rfl)
        · exact hy'
        · exact AffineSubspace.vadd_mem_of_mem_direction he' hy'
        · exact AffineSubspace.vadd_mem_of_mem_direction hu' hy'
      have hcol := collinear_of_subset_two_planes (S.face f).plane_finrank
        (S.face g).plane_finrank (S.plane_ne f g hfg) (hmem f hyf hef hugf) (hmem g hyg heg hug)
      obtain ⟨d, hd⟩ := (collinear_iff_of_mem (p₀ := y) (by simp)).mp hcol
      obtain ⟨r₁, hr₁⟩ := hd (e + y) (by simp)
      obtain ⟨r₂, hr₂⟩ := hd (ug + y) (by simp)
      rw [vadd_eq_add, add_left_inj] at hr₁ hr₂
      have hr₁0 : r₁ ≠ 0 := by rintro rfl; rw [zero_smul] at hr₁; exact he0 hr₁
      have : ug = (r₂ / r₁) • e := by
        rw [hr₁, hr₂, smul_smul, div_mul_cancel₀ _ hr₁0]
      apply hμgu
      rw [this, map_smul, hμge, smul_zero]
  -- the map `σ` from a neighbourhood of `0` in `ℝ²` onto two half-discs
  let σ : EuclideanSpace ℝ (Fin 2) → Pt := fun p =>
    y + (WithLp.ofLp p 0) • e + (max (WithLp.ofLp p 1) 0) • uf +
      (max (-WithLp.ofLp p 1) 0) • ug
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => WithLp.ofLp p 0 := by fun_prop
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => WithLp.ofLp p 1 := by fun_prop
  have hσc : Continuous σ :=
    ((continuous_const.add (hc0.smul continuous_const)).add
      ((hc1.max continuous_const).smul continuous_const)).add
      ((hc1.neg.max continuous_const).smul continuous_const)
  have hσinj : Function.Injective σ := by
    intro p p' hpp
    have hsum : (WithLp.ofLp p 0 - WithLp.ofLp p' 0) • e +
        (max (WithLp.ofLp p 1) 0 - max (WithLp.ofLp p' 1) 0) • uf +
        (max (-WithLp.ofLp p 1) 0 - max (-WithLp.ofLp p' 1) 0) • ug = 0 := by
      have : σ p - σ p' = 0 := sub_eq_zero.mpr hpp
      rw [← this]; simp only [σ]; module
    obtain ⟨h0, h1, h2⟩ := hind _ _ _ hsum
    rw [WithLp.ext_iff]
    funext k
    fin_cases k
    · exact sub_eq_zero.mp h0
    · have e1 := sub_eq_zero.mp h1
      have e2 := sub_eq_zero.mp h2
      have k1 : ∀ x : ℝ, x = max x 0 - max (-x) 0 := fun x => by
        rcases le_total 0 x with hx | hx
        · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
        · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      show WithLp.ofLp p 1 = WithLp.ofLp p' 1
      rw [k1 (WithLp.ofLp p 1), k1 (WithLp.ofLp p' 1), e1, e2]
  -- a chart of the surface at `y`
  have hyS : y ∈ ⋃ k, (S.face k).carrier := mem_iUnion.mpr ⟨h, hyh⟩
  obtain ⟨U, hU, hyU, ⟨ψ⟩⟩ := S.isSurface y hyS
  set δ := min δf δg with hδdef
  set B : Set (EuclideanSpace ℝ (Fin 2)) :=
    σ ⁻¹' U ∩ {p | |WithLp.ofLp p 0| < δ ∧ |WithLp.ofLp p 1| < δ} with hBdef
  have hB : IsOpen B :=
    (hU.preimage hσc).inter ((isOpen_lt (continuous_abs.comp hc0) continuous_const).inter
      (isOpen_lt (continuous_abs.comp hc1) continuous_const))
  have hσ0 : σ 0 = y := by simp [σ]
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B :=
    ⟨by rw [mem_preimage, hσ0]; exact hyU, by simp [hδdef, hδf, hδg]⟩
  have hσF : ∀ p ∈ B, σ p ∈ (S.face f).carrier ∪ (S.face g).carrier := by
    rintro p ⟨-, h0, h1⟩
    have hδ1 : δ ≤ δf := min_le_left _ _
    have hδ2 : δ ≤ δg := min_le_right _ _
    rcases le_total 0 (WithLp.ofLp p 1) with hp | hp
    · left
      have := hFf (WithLp.ofLp p 0) (WithLp.ofLp p 1) (by linarith) hp
        (lt_of_le_of_lt (le_abs_self _) (by linarith))
      simpa [σ, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)] using this
    · right
      have := hFg (WithLp.ofLp p 0) (-WithLp.ofLp p 1) (by linarith) (neg_nonneg.mpr hp)
        (lt_of_le_of_lt (neg_le_abs _) (by linarith))
      simpa [σ, max_eq_right hp, max_eq_left (neg_nonneg.mpr hp)] using this
  have hσB : ∀ p ∈ B, σ p ∈ U ∩ ⋃ k, (S.face k).carrier := fun p hp =>
    ⟨hp.1, by
      rcases hσF p hp with h' | h'
      · exact mem_iUnion.mpr ⟨f, h'⟩
      · exact mem_iUnion.mpr ⟨g, h'⟩⟩
  classical
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    if hp : p ∈ B then ψ ⟨σ p, hσB p hp⟩ else 0
  have hGB : ∀ p (hp : p ∈ B), G p = ψ ⟨σ p, hσB p hp⟩ := fun p hp => by
    simp only [G, hp, dite_true]
  have hGc : ContinuousOn G B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (fun p : B => G p) = fun p : B => ψ ⟨σ p, hσB p p.2⟩ := by
      funext p; exact hGB p p.2
    change Continuous (fun p : B => G p)
    rw [this]
    exact ψ.continuous.comp ((hσc.comp continuous_subtypeVal).subtype_mk _)
  have hGinj : InjOn G B := by
    intro p hp p' hp' hpp
    rw [hGB p hp, hGB p' hp'] at hpp
    exact hσinj (congrArg Subtype.val (ψ.injective hpp))
  have hopen : IsOpen (G '' B) :=
    hB.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) hGc hGinj rfl
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (ψ.symm.isOpenMap _ hopen)
  -- near `y`, the surface lies in `F^f ∪ F^g`
  have hnear : ∀ z ∈ O ∩ U, z ∈ ⋃ k, (S.face k).carrier →
      z ∈ (S.face f).carrier ∪ (S.face g).carrier := by
    rintro z ⟨hzO, hzU⟩ hzS
    have hz : (⟨z, hzU, hzS⟩ : ↥(U ∩ ⋃ k, (S.face k).carrier)) ∈
        ψ.symm '' (G '' B) := by
      rw [← hOeq]; exact hzO
    obtain ⟨_, ⟨p, hp, rfl⟩, hzp⟩ := hz
    rw [hGB p hp, ψ.symm_apply_apply] at hzp
    have : σ p = z := congrArg Subtype.val hzp
    rw [← this]; exact hσF p hp
  have hyO : y ∈ O := by
    have hyB' : (⟨y, hyU, hyS⟩ : ↥(U ∩ ⋃ k, (S.face k).carrier)) ∈ ψ.symm '' (G '' B) := by
      refine ⟨G 0, ⟨0, h0B, rfl⟩, ?_⟩
      rw [hGB 0 h0B, ψ.symm_apply_apply]
      exact Subtype.ext hσ0
    rw [← hOeq] at hyB'
    exact hyB'
  -- so near `y`, the face `F^h` lies on its rim
  have hrim : ∀ z ∈ O ∩ U, z ∈ (S.face h).carrier → z ∈ (S.face h).rim := by
    intro z hz hzh
    have hzS : z ∈ ⋃ k, (S.face k).carrier := mem_iUnion.mpr ⟨h, hzh⟩
    rcases hnear z hz hzS with hz' | hz'
    · obtain ⟨a', b', -, hh', -, he'⟩ := S.inter h f hhf
      exact hh' (he' ▸ ⟨hzh, hz'⟩)
    · obtain ⟨a', b', -, hh', -, he'⟩ := S.inter h g hhg
      exact hh' (he' ▸ ⟨hzh, hz'⟩)
  have hyr : y ∈ (S.face h).rim := hrim y ⟨hyO, hyU⟩ hyh
  have hcl := boundary_subset_closure_regionIn_sdiff (S.face h).plane_finrank
    (S.face h).mem_plane (S.face h).simple hyr
  obtain ⟨z, hzV, hzh, hzr⟩ :=
    mem_closure_iff.mp hcl (O ∩ U) (hO.inter hU) ⟨hyO, hyU⟩
  exact hzr (hrim z hzV hzh)

/-- **No vertex in an open common segment**: a point of `(a, b)` lies only in `F^f` and `F^g`. -/
theorem not_isVertex_of_mem_openSegment {f g : Fin n} (hfg : f ≠ g) {a b : Pt} (hab : a ≠ b)
    (hf : segment ℝ a b ⊆ (S.face f).rim) (hg : segment ℝ a b ⊆ (S.face g).rim) {y : Pt}
    (hy : y ∈ openSegment ℝ a b) : ¬ IsVertex S.face y := by
  rintro ⟨f₁, f₂, f₃, h12, h13, h23, y1, y2, y3⟩
  have key : ∀ k, y ∈ (S.face k).carrier → k = f ∨ k = g := fun k hk => by
    by_contra hne
    simp only [not_or] at hne
    exact S.notMem_third hfg hne.1 hne.2 hab hf hg hy hk
  rcases key f₁ y1 with r1 | r1 <;> rcases key f₂ y2 with r2 | r2 <;>
    rcases key f₃ y3 with r3 | r3
  all_goals first
    | exact h12 (r1.trans r2.symm)
    | exact h13 (r1.trans r3.symm)
    | exact h23 (r2.trans r3.symm)

/-- `inter`, unpacked, with the open common segment free of vertices (derived from the surface
property, `not_isVertex_of_mem_openSegment`): for `f ≠ g`, `F^f ∩ F^g` is a non-degenerate
segment on both rims, whose open part contains no vertex. -/
theorem exists_inter {f g : Fin n} (h : f ≠ g) : ∃ a b : Pt, a ≠ b ∧
    segment ℝ a b ⊆ (S.face f).rim ∧ segment ℝ a b ⊆ (S.face g).rim ∧
    (∀ x ∈ openSegment ℝ a b, ¬ IsVertex S.face x) ∧
    (S.face f).carrier ∩ (S.face g).carrier = segment ℝ a b := by
  obtain ⟨a, b, hab, hf, hg, he⟩ := S.inter f g h
  exact ⟨a, b, hab, hf, hg, fun x hx => S.not_isVertex_of_mem_openSegment h hab hf hg hx, he⟩

end PolyhedralSurface

end K12

end

end
