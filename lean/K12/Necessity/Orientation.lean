import K12.Necessity.Corners

/-!
# The orientation equation (paper: lem:parity, lem:I)

For a face `f`, let `g = u_0` be the start of its link traversal, `Ends(f,g) = {z₀, z₁}` with
`z₀ < z₁`, `V = P_{fgz₁}`, `W = P_{fgz₀}` and `d = V - W`. The open ray `{V + s d | s > 0}` of
`L_fg` issues from `V` away from the edge `E(f,g)`.

* `ordBit_xor_iff_ray`: `B_v = Ord(f,g;z₁,z₀) ⊕ Ord(f,g;z₁,v)` says that `P_{fgv}` is on that ray;
* `corner_germ`: a germ of the ray at `V` is off the polygon, and in the region iff
  `refl(f;g,z₁) = 1` (corner germs of the polygon + `refl_index`);
* `crossed_iff`: the ray from `x₀ = V + t₀ d` (`t₀ > 0` small) crosses `E(f,v)` iff
  `v ∉ {g, z₀, z₁}`, `P_{fgv} ∈ E(f,v)` and `P_{fgv}` is on the ray;
* `orientation`: the orientation equation, by `Polygon.odd_card_crossed_iff` (lem:parity)
  and `Spec.orientRhs_eq_parity`.
-/

noncomputable section

namespace K12.Necessity

open Encode Filter Topology

/-! ### Points of a line -/

theorem ray_mem {S : AffineSubspace ℝ Pt} {V W : Pt} (hV : V ∈ S) (hW : W ∈ S) (s : ℝ) :
    V + s • (V - W) ∈ S := by
  have := S.smul_vsub_vadd_mem s hV hW hV
  rwa [vsub_eq_sub, vadd_eq_add, add_comm] at this

theorem ray_inj {V d : Pt} (hd : d ≠ 0) {s s' : ℝ} (h : V + s • d = V + s' • d) : s = s' :=
  smul_left_injective ℝ hd (add_left_cancel h)

/-- The algebra of `B_v` on plain vectors: if `B - A` and `U - A` are parallel to `D ≠ 0`
(`α (B - A) = β D`, `α (U - A) = γ D`, `α = D·D`), then `β, γ` have opposite signs iff
`U = A + s (A - B)` for some `s > 0`. -/
theorem ray_vec {A B U D : Fin 3 → ℝ} (hα : 0 < D ⬝ᵥ D)
    (eB : (D ⬝ᵥ D) • (B - A) = ((B - A) ⬝ᵥ D) • D)
    (eU : (D ⬝ᵥ D) • (U - A) = ((U - A) ⬝ᵥ D) • D)
    (hβ : (B - A) ⬝ᵥ D ≠ 0) (hγ : (U - A) ⬝ᵥ D ≠ 0) :
    (negBit ((B - A) ⬝ᵥ D) ^^ negBit ((U - A) ⬝ᵥ D)) = true ↔
      ∃ s : ℝ, 0 < s ∧ U = A + s • (A - B) := by
  set α := D ⬝ᵥ D
  set β := (B - A) ⬝ᵥ D
  set γ := (U - A) ⬝ᵥ D
  constructor
  · intro h
    have hopp : (β < 0 ∧ 0 < γ) ∨ (0 < β ∧ γ < 0) := by
      rcases lt_or_gt_of_ne hβ with h₀ | h₀ <;> rcases lt_or_gt_of_ne hγ with h₁ | h₁
      · rw [negBit, negBit, decide_eq_true h₀, decide_eq_true h₁] at h; exact absurd h (by decide)
      · exact Or.inl ⟨h₀, h₁⟩
      · exact Or.inr ⟨h₀, h₁⟩
      · rw [negBit, negBit, decide_eq_false (not_lt.mpr h₀.le),
          decide_eq_false (not_lt.mpr h₁.le)] at h
        exact absurd h (by decide)
    refine ⟨-γ / β, ?_, ?_⟩
    · rcases hopp with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact div_pos_of_neg_of_neg (by linarith) h₀
      · exact div_pos (by linarith) h₀
    · have key : α • (U - A) = α • ((-γ / β) • (A - B)) := by
        rw [smul_comm, ← neg_sub B A, smul_neg, eB, smul_neg, smul_smul, div_mul_cancel₀ _ hβ,
          neg_smul, neg_neg, eU]
      have := smul_right_injective _ hα.ne' key
      rw [← this, add_sub_cancel]
  · rintro ⟨s, hs, hU⟩
    have hUA : U - A = s • (A - B) := by rw [hU, add_sub_cancel_left]
    have hγβ : γ = -(s * β) := by
      simp only [γ, β, hUA, smul_dotProduct, smul_eq_mul, ← neg_sub B A, neg_dotProduct, mul_neg]
    rw [hγβ, negBit_neg (mul_ne_zero hs.ne' hβ), K12.negBit_mul hs.ne' hβ,
      negBit_of_pos hs]
    cases negBit β <;> rfl

section Ray

variable {n : ℕ} {q : Fin n → Covec} (hG : GeneralPosition q)
include hG

/-- `B_v` (paper lem:parity): `Ord(i,j;a,b) ⊕ Ord(i,j;a,v) = 1` iff `P_{ijv}` lies on the open ray
of `L_ij` from `P_{ija}` away from `P_{ijb}`. -/
theorem ordBit_xor_iff_ray {i j a b v : Fin n} (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j)
    (hbi : b ≠ i) (hbj : b ≠ j) (hvi : v ≠ i) (hvj : v ≠ j) (hab : a ≠ b) (hav : a ≠ v) :
    (ordBit q i j a b ^^ ordBit q i j a v) = true ↔
      ∃ s : ℝ, 0 < s ∧
        vertexPt q i j v = vertexPt q i j a + s • (vertexPt q i j a - vertexPt q i j b) := by
  have hDa := hG.normalDet_ne_zero hij hai.symm haj.symm
  have hDb := hG.normalDet_ne_zero hij hbi.symm hbj.symm
  have hDv := hG.normalDet_ne_zero hij hvi.symm hvj.symm
  rw [hG.ordBit_eq hij hai.symm hbi.symm haj.symm hbj.symm hab,
    hG.ordBit_eq hij hai.symm hvi.symm haj.symm hvj.symm hav]
  have hβ := hG.ordCoord_ne_zero hij hai.symm hbi.symm haj.symm hbj.symm hab
  have hγ := hG.ordCoord_ne_zero hij hai.symm hvi.symm haj.symm hvj.symm hav
  have eB := line_sub_smul hDa hDb
  have eU := line_sub_smul hDa hDv
  rw [WithLp.ofLp_sub] at eB eU hβ hγ
  have hx : ∀ x y : Bool, (!x ^^ !y) = (x ^^ y) := by decide
  rw [hx, WithLp.ofLp_sub, WithLp.ofLp_sub,
    ray_vec (dotProduct_self_pos (lineDir_ne_zero hDa)) eB eU hβ hγ]
  have hiff : ∀ s : ℝ,
      vertexPt q i j v = vertexPt q i j a + s • (vertexPt q i j a - vertexPt q i j b) ↔
      WithLp.ofLp (vertexPt q i j v) =
        WithLp.ofLp (vertexPt q i j a) + s • (WithLp.ofLp (vertexPt q i j a) -
          WithLp.ofLp (vertexPt q i j b)) := by
    intro s
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub]
  simp only [hiff]

end Ray

/-- `E(f,v)` lies in the plane of `v`. -/
theorem edge_subset_plane {T : NeighbourlyMap 12} {q : Fin 12 → Covec} (hG : GeneralPosition q)
    {f v : Fin 12} (hv : v ≠ f) : T.edge q f v ⊆ plane (q v) := by
  have h1 : T.linkPerm f v ≠ f := T.linkPerm_ne hv
  have h2 : (T.linkPerm f)⁻¹ v ≠ f := T.linkPerm_inv_ne hv
  have h1' : v ≠ T.linkPerm f v := (T.linkPerm_apply_ne hv).symm
  have h2' : v ≠ (T.linkPerm f)⁻¹ v := by
    intro e
    apply T.linkPerm_apply_ne hv
    conv_lhs => rw [e]
    simp
  rw [edge_eq_segment T q (T.ends_eq hv)]
  exact (plane (q v)).convex.segment_subset
    (vertexPt_mem_planes hG (Ne.symm hv) (Ne.symm h1) h1').2.1
    (vertexPt_mem_planes hG (Ne.symm hv) (Ne.symm h2) h2').2.1

/-- The count of the orientation equation over the faces `1..12` is a count over labels. -/
theorem countP_range (P : ℕ → Bool) : (List.range' 1 12).countP P =
    (Finset.univ.filter fun v : Fin 12 => P ((v : ℕ) + 1) = true).card := by
  simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, List.range',
    List.countP_cons, List.countP_nil]
  simp
  omega

section Crossing

variable {T : NeighbourlyMap 12} {q : Fin 12 → Covec} (hG : GeneralPosition q)
include hG

/-- **Crossings of the ray** (paper lem:parity, last two paragraphs): the ray from
`x₀ = V + t₀ d` in direction `d = V - W` meets `E(f,v)` iff `v ∉ {g, z₀, z₁}`, `P_{fgv}` lies on
`E(f,v)`, and `P_{fgv}` lies on the open ray from `V` (provided `t₀ > 0` is smaller than every
ray parameter of such a `P_{fgv}`). -/
theorem crossed_iff {f g z₀ z₁ : Fin 12} (hends : T.ends f g = {z₀, z₁}) (hfg : f ≠ g)
    (hz : z₀ ≠ z₁) (hfz₀ : f ≠ z₀) (hgz₀ : g ≠ z₀) (hfz₁ : f ≠ z₁) (hgz₁ : g ≠ z₁)
    {V W : Pt} (hV : vertexPt q f g z₁ = V) (hW : vertexPt q f g z₀ = W) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hsm : ∀ v : Fin 12, ∀ s : ℝ, 0 < s → vertexPt q f g v = V + s • (V - W) → t₀ < s)
    {v : Fin 12} (hv : v ≠ f) :
    (∃ t : ℝ, 0 < t ∧ V + t₀ • (V - W) + t • (V - W) ∈ T.edge q f v) ↔
      (v ≠ g ∧ v ≠ z₀ ∧ v ≠ z₁ ∧ vertexPt q f g v ∈ T.edge q f v ∧
        ∃ s : ℝ, 0 < s ∧ vertexPt q f g v = V + s • (V - W)) := by
  have hd : V - W ≠ 0 := sub_ne_zero.mpr (by
    rw [← hV, ← hW]; exact vertexPt_ne hG hfg hfz₁ hfz₀ hgz₁ hgz₀ hz.symm)
  have hVp := vertexPt_mem_planes hG hfg hfz₁ hgz₁
  have hWp := vertexPt_mem_planes hG hfg hfz₀ hgz₀
  rw [hV] at hVp
  rw [hW] at hWp
  have hlin : ∀ t : ℝ, V + t₀ • (V - W) + t • (V - W) = V + (t₀ + t) • (V - W) := by
    intro t; rw [add_smul]; abel
  have hVray : V + (0 : ℝ) • (V - W) = V := by simp
  have hWray : V + (-1 : ℝ) • (V - W) = W := by rw [neg_one_smul]; abel
  constructor
  · rintro ⟨t, ht, hy⟩
    rw [hlin] at hy
    have hs : 0 < t₀ + t := by linarith
    have hyf := ray_mem hVp.1 hWp.1 (t₀ + t)
    have hyg := ray_mem hVp.2.1 hWp.2.1 (t₀ + t)
    by_cases hvg : v = g
    · exfalso
      rw [hvg, edge_eq_segment T q hends, hV, hW, segment_eq_image_lineMap] at hy
      obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩ := hy
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hθ
      have : V + (θ - 1) • (V - W) = V + (t₀ + t) • (V - W) := by
        rw [← hθ, sub_smul, one_smul]; abel
      have := ray_inj hd this
      linarith
    · have hyv := edge_subset_plane hG hv hy
      have hP : V + (t₀ + t) • (V - W) = vertexPt q f g v :=
        eq_vertexPt_of_mem_plane (hG.normalDet_ne_zero hfg (Ne.symm hv) (Ne.symm hvg)) hyf hyg hyv
      have hvz₁ : v ≠ z₁ := by
        rintro rfl
        rw [hV] at hP
        have := ray_inj hd (hP.trans hVray.symm)
        linarith
      have hvz₀ : v ≠ z₀ := by
        rintro rfl
        rw [hW] at hP
        have := ray_inj hd (hP.trans hWray.symm)
        linarith
      exact ⟨hvg, hvz₀, hvz₁, by rw [← hP]; exact hy, t₀ + t, hs, hP.symm⟩
  · rintro ⟨-, -, -, hmem, s, hs, hP⟩
    have := hsm v s hs hP
    refine ⟨s - t₀, by linarith, ?_⟩
    rw [hlin, show t₀ + (s - t₀) = s by ring, ← hP]
    exact hmem

end Crossing

section Face

variable {T : NeighbourlyMap 12} {m : MapData} (hg : Glue T m)
variable {q : Fin 12 → Covec} (hG : GeneralPosition q) (hw : WeakRealization T q)
include hg hG hw

/-- **The corner germ at `V = P_{f,g,z₁}`** (paper lem:parity, second paragraph): a germ of the
ray from `V` away from `W = P_{f,g,z₀}` is off the polygon, and lies in the region iff the
corner bit `refl(f;g,z₁)` is `1`. -/
theorem corner_germ (f : Fin 12) {z₀ z₁ : Fin 12}
    (hends : T.ends f (T.linkStart f) = {z₀, z₁}) (hz : z₀ ≠ z₁) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      vertexPt q f (T.linkStart f) z₁ + t • (vertexPt q f (T.linkStart f) z₁ -
          vertexPt q f (T.linkStart f) z₀) ∉ (T.facePolygon q f).boundary ℝ ∧
      (vertexPt q f (T.linkStart f) z₁ + t • (vertexPt q f (T.linkStart f) z₁ -
          vertexPt q f (T.linkStart f) z₀) ∈
          regionIn (plane (q f)) ((T.facePolygon q f).boundary ℝ) ↔
        Spec.refl (bits q) (sv T q) m ((f : ℕ) + 1) ((T.linkStart f : ℕ) + 1) ((z₁ : ℕ) + 1)
          = true) := by
  set g := T.linkStart f with hg_def
  set σ := T.linkPerm f
  have hgf : g ≠ f := T.linkStart_ne f
  obtain ⟨hH, hmem, hns⟩ := hw.facePolygon_planar f
  have hE := T.ends_eq hgf
  rw [hends] at hE
  have hz₁ : z₁ ∈ ({σ g, σ⁻¹ g} : Finset (Fin 12)) := by rw [← hE]; simp
  have hz₀ : z₀ ∈ ({σ g, σ⁻¹ g} : Finset (Fin 12)) := by rw [← hE]; simp
  have hσσ : σ g ≠ σ⁻¹ g := (T.linkPerm_inv_ne_apply hgf).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀ hz₁
  have h0 : T.linkSeq f 0 = g := by simp [NeighbourlyMap.linkSeq, g]
  set i0 : Fin (12 - 1) := ⟨0, by norm_num⟩
  have hi0 : ((i0 : ℕ)) = 0 := rfl
  have hmemT : {f, g, z₁} ∈ T.triples := by
    have : z₁ ∈ T.ends f g := by rw [hends]; simp
    simpa [NeighbourlyMap.ends] using this
  obtain ⟨hfg, hfz₁, hgz₁⟩ := ne_of_mem_triples hmemT
  rcases hz₁ with e1 | e1
  · -- `z₁ = u_1`: the corner is vertex `0`, read along the incoming edge
    have e0 : z₀ = σ⁻¹ g := by
      rcases hz₀ with h | h
      · exact absurd (h.trans e1.symm) hz
      · exact h
    have hp0 : T.facePolygon q f i0 = vertexPt q f g z₁ := by
      rw [NeighbourlyMap.facePolygon_apply, hi0, h0, T.linkSeq_succ, h0, e1]
    have hpp : T.facePolygon q f (prevIdx i0) = vertexPt q f g z₀ := by
      rw [NeighbourlyMap.facePolygon_prev, hi0, h0, e0, vertexPt_swap23]
    have hr := refl_index hg hG hw f i0
    rw [hi0, T.linkSeq_succ, h0, ← e1] at hr
    filter_upwards [Polygon.eventually_mem_regionIn_iff_isReflexCorner_prev hH hmem (hw.simple f)
      hns i0] with t ht
    rw [hp0, hpp] at ht
    exact ⟨ht.1, ht.2.trans hr.symm⟩
  · -- `z₁ = u_10`: the corner is vertex `10`, read along the outgoing edge
    have e0 : z₀ = σ g := by
      rcases hz₀ with h | h
      · exact h
      · exact absurd (h.trans e1.symm) hz
    set k := prevIdx i0
    have hk : T.linkSeq f k = z₁ := by rw [T.linkSeq_prevIdx, hi0, h0, e1]
    have hk1 : T.linkSeq f ((k : ℕ) + 1) = g := by
      rw [T.linkSeq_succ, hk, e1]; simp [σ]
    have hpk : T.facePolygon q f k = vertexPt q f g z₁ := by
      rw [NeighbourlyMap.facePolygon_apply, hk, hk1, vertexPt_swap23]
    have hnk : nextIdx k = i0 := (finRotate (12 - 1)).apply_symm_apply i0
    have hpn : T.facePolygon q f (nextIdx k) = vertexPt q f g z₀ := by
      rw [hnk, NeighbourlyMap.facePolygon_apply, hi0, h0, T.linkSeq_succ, h0, e0]
    have hr := refl_index hg hG hw f k
    rw [hk, hk1] at hr
    have hreal : m.isReal ((f : ℕ) + 1) ((g : ℕ) + 1) ((z₁ : ℕ) + 1) = true :=
      (hg.isReal_iff hfg hfz₁ hgz₁).mpr hmemT
    rw [Spec.refl_comm hg.link _ _ (hg.isFace f) (hg.isFace g) (hg.isFace z₁) (succ_ne hgz₁)
      (succ_ne (Ne.symm hfg)) (succ_ne (Ne.symm hfz₁)) hreal] at hr
    filter_upwards [Polygon.eventually_mem_regionIn_iff_isReflexCorner hH hmem (hw.simple f)
      hns k] with t ht
    rw [hpk, hpn] at ht
    exact ⟨ht.1, ht.2.trans hr.symm⟩

/-- **The orientation equation** (paper lem:parity, lem:I): with `g` the start of the link of `f`
and `(z₀, z₁) = Ends(f,g)`, `refl(f;g,z₁) = ⊕_{v ∉ {f,g,z₀,z₁}} C_v ∧ B_v`. -/
theorem orientation : ∀ f, m.IsFace f →
    Spec.refl (bits q) (sv T q) m f (m.linkStart f) (m.endPair f (m.linkStart f)).2 =
      Spec.orientRhs (bits q) m f := by
  classical
  intro f hf
  obtain ⟨f, rfl⟩ := hg.exists_of_isFace hf
  rw [Spec.orientRhs_eq_parity, hg.linkStart_eq f]
  have hgf : T.linkStart f ≠ f := T.linkStart_ne f
  obtain ⟨z₀, z₁, hz, hlt, hends⟩ := hg.endPair_eq (Ne.symm hgf)
  rw [hz]
  dsimp only
  have germ := corner_germ hg hG hw f hends hlt.ne
  set g := T.linkStart f with hg_def
  have hm₀ : {f, g, z₀} ∈ T.triples := by
    have : z₀ ∈ T.ends f g := by rw [hends]; simp
    simpa [NeighbourlyMap.ends] using this
  have hm₁ : {f, g, z₁} ∈ T.triples := by
    have : z₁ ∈ T.ends f g := by rw [hends]; simp
    simpa [NeighbourlyMap.ends] using this
  obtain ⟨hfg, hfz₀, hgz₀⟩ := ne_of_mem_triples hm₀
  obtain ⟨-, hfz₁, hgz₁⟩ := ne_of_mem_triples hm₁
  have hz01 : z₀ ≠ z₁ := hlt.ne
  set V := vertexPt q f g z₁ with hV
  set W := vertexPt q f g z₀ with hW
  have hd : V - W ≠ 0 := sub_ne_zero.mpr (vertexPt_ne hG hfg hfz₁ hfz₀ hgz₁ hgz₀ hz01.symm)
  obtain ⟨hH, hmem, -⟩ := hw.facePolygon_planar f
  have hVp := vertexPt_mem_planes hG hfg hfz₁ hgz₁
  have hWp := vertexPt_mem_planes hG hfg hfz₀ hgz₀
  -- the choice of `t₀`
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v : Fin 12, ∀ s : ℝ, 0 < s →
      vertexPt q f g v = V + s • (V - W) → t < s := by
    rw [eventually_all]
    intro v
    by_cases h : ∃ s : ℝ, 0 < s ∧ vertexPt q f g v = V + s • (V - W)
    · obtain ⟨s₀, hs₀, he₀⟩ := h
      filter_upwards [(eventually_lt_nhds hs₀).filter_mono nhdsWithin_le_nhds] with t ht s _ he
      rwa [← ray_inj hd (he₀.symm.trans he)]
    · exact Eventually.of_forall fun t s hs he => absurd ⟨s, hs, he⟩ h
  obtain ⟨t₀, ⟨⟨hb, hreg⟩, hsm⟩, ht₀⟩ :=
    ((germ.and hsmall).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have ht₀ : (0 : ℝ) < t₀ := ht₀
  -- lem:parity for the ray from `x₀ = V + t₀ d`
  have hx₀ : V + t₀ • (V - W) ∈ plane (q f) := ray_mem hVp.1 hWp.1 t₀
  have hdH : V - W ∈ (plane (q f)).direction := by
    have := AffineSubspace.vsub_mem_direction hVp.1 hWp.1
    rwa [vsub_eq_sub] at this
  have hlin : ∀ t : ℝ, V + t₀ • (V - W) + t • (V - W) = V + (t₀ + t) • (V - W) := by
    intro t; rw [add_smul]; abel
  have hVray : V + (0 : ℝ) • (V - W) = V := by simp
  have hWray : V + (-1 : ℝ) • (V - W) = W := by rw [neg_one_smul]; abel
  have hendsσ := T.ends_eq hgf
  rw [hends] at hendsσ
  have hvert : ∀ i, ∀ t : ℝ, 0 < t → V + t₀ • (V - W) + t • (V - W) ≠ T.facePolygon q f i := by
    intro i t ht he
    rw [hlin] at he
    have hpg : T.facePolygon q f i ∈ plane (q g) := he ▸ ray_mem hVp.2.1 hWp.2.1 _
    have hVW : T.facePolygon q f i = V ∨ T.facePolygon q f i = W := by
      set a := T.linkSeq f i
      have ha : a ≠ f := T.linkSeq_ne f _
      have hpi : T.facePolygon q f i = vertexPt q f a (T.linkPerm f a) :=
        NeighbourlyMap.facePolygon_apply' _ _ _ _
      have hb : T.linkPerm f a ≠ f := T.linkPerm_ne ha
      have hab : a ≠ T.linkPerm f a := (T.linkPerm_apply_ne ha).symm
      by_cases hag : a = g
      · have : T.linkPerm f g ∈ ({z₀, z₁} : Finset (Fin 12)) := by rw [hendsσ]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rw [hpi, hag]
        rcases this with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl rfl
      · by_cases hbg : T.linkPerm f a = g
        · have ha' : a = (T.linkPerm f)⁻¹ g := by rw [← hbg]; simp
          have : a ∈ ({z₀, z₁} : Finset (Fin 12)) := by rw [hendsσ, ha']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rw [hpi, hbg, vertexPt_swap23]
          rcases this with h | h <;> rw [h]
          · exact Or.inr rfl
          · exact Or.inl rfl
        · exfalso
          rw [hpi] at hpg
          exact vertexPt_not_mem_plane hG (Ne.symm ha) (Ne.symm hb) hfg hab hag hbg hpg
    have hs : 0 < t₀ + t := by linarith
    rcases hVW with h | h
    · rw [h] at he
      have := ray_inj hd (he.trans hVray.symm)
      linarith
    · rw [h] at he
      have := ray_inj hd (he.trans hWray.symm)
      linarith
  have hpar := Polygon.odd_card_crossed_iff hH hmem (hw.simple f) hx₀ hb hdH hd hvert
  -- the crossed edges are the faces counted by the orientation equation
  set P : ℕ → Bool := fun v => !decide (v = (f : ℕ) + 1 ∨ v = (g : ℕ) + 1 ∨ v = (z₀ : ℕ) + 1 ∨
      v = (z₁ : ℕ) + 1) &&
    Spec.parityTerm (bits q) m ((f : ℕ) + 1) ((g : ℕ) + 1) ((z₀ : ℕ) + 1) ((z₁ : ℕ) + 1) v
    with hP_def
  have hPf : P ((f : ℕ) + 1) ≠ true := by simp [hP_def]
  have hP : ∀ v : Fin 12, v ≠ f →
      ((∃ t : ℝ, 0 < t ∧ V + t₀ • (V - W) + t • (V - W) ∈ T.edge q f v) ↔
        P ((v : ℕ) + 1) = true) := by
    intro v hv
    rw [crossed_iff hG hends hfg hz01 hfz₀ hgz₀ hfz₁ hgz₁ hV.symm hW.symm ht₀ hsm hv]
    by_cases hvx : v = g ∨ v = z₀ ∨ v = z₁
    · have : P ((v : ℕ) + 1) = false := by
        simp only [hP_def, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_iff]
        left
        rcases hvx with h | h | h <;> rw [h] <;> simp
      rw [this]
      simp only [Bool.false_eq_true, iff_false, not_and]
      intro h1 h2 h3
      rcases hvx with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
    · simp only [not_or] at hvx
      obtain ⟨hvg, hvz₀, hvz₁⟩ := hvx
      have hnot : {f, v, g} ∉ T.triples := by
        intro h
        have : v ∈ T.ends f g := by
          simp only [NeighbourlyMap.ends, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [Finset.pair_comm]
        rw [hends] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hvz₀ h'
        · exact hvz₁ h'
      have hdec : decide ((v : ℕ) + 1 = (f : ℕ) + 1 ∨ (v : ℕ) + 1 = (g : ℕ) + 1 ∨
          (v : ℕ) + 1 = (z₀ : ℕ) + 1 ∨ (v : ℕ) + 1 = (z₁ : ℕ) + 1) = false := by
        simp only [decide_eq_false_iff_not, not_or]
        exact ⟨succ_ne hv, succ_ne hvg, succ_ne hvz₀, succ_ne hvz₁⟩
      simp only [hP_def, hdec, Bool.not_false, Bool.true_and, Spec.parityTerm, Bool.and_eq_true]
      rw [onb_iff hG hg (Ne.symm hv) hfg.symm.symm (by exact hvg) hnot,
        ord_bits hG hfg hfz₁ hfz₀ hgz₁ hgz₀ hz01.symm,
        ord_bits hG hfg hfz₁ (Ne.symm hv) hgz₁ (Ne.symm hvg) (Ne.symm hvz₁),
        ordBit_xor_iff_ray hG hfg hfz₁.symm hgz₁.symm hfz₀.symm hgz₀.symm hv (hvg) hz01.symm
          (Ne.symm hvz₁), vertexPt_swap23]
      simp only [hvg, hvz₀, hvz₁, ne_eq, not_false_eq_true, true_and]
      exact Iff.rfl
  have hcount : (Finset.univ.filter fun i => ∃ t : ℝ, 0 < t ∧
      V + t₀ • (V - W) + t • (V - W) ∈ (T.facePolygon q f).edgeSet ℝ i).card =
      m.faces.countP P := by
    rw [MapData.faces, hg.n_eq, countP_range]
    apply Finset.card_bij (fun (i : Fin (12 - 1)) _ => T.linkSeq f ((i : ℕ) + 1))
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [T.facePolygon_edgeSet_eq q f i] at hi
      exact (hP _ (T.linkSeq_ne f _)).mp hi
    · intro i _ j _ h
      exact T.linkSeq_add_injective f 1 h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hvf : v ≠ f := by rintro rfl; exact hPf hv
      obtain ⟨i, hi⟩ := edge_index T hvf
      refine ⟨i, ?_, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [T.facePolygon_edgeSet_eq q f i, hi]
      exact (hP v hvf).mpr hv
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hreg, ← Nat.odd_iff, ← hcount]
  exact hpar.symm

end Face

end K12.Necessity
