module

public import K12.Orient.Generic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
/-!
# Orientability, Lemmas 3–4: the parity of the ray count does not depend on the direction

* `hits_iff`: the open ray from `y` meets the face `F^g` iff its unique hitting parameter with the
  plane is positive and the hitting point lies in `F^g`.
* `sector_count`, `hits_xor_iff` (Lemma 3, one face): for two directions with opposite signs
  against `n_g`, the face's slice of the open sector between them is one open ray, so ray
  parity (`Polygon.odd_card_crossed_iff`) applies.
* `even_count_add` (Lemma 3): summing over the faces, `E(g,b) = E(b,g)` makes the total a
  handshake count (`SimpleGraph.even_card_odd_degree_vertices`).
* `count_parity_eq` (Lemma 4): any two line-good directions of one chamber give the same parity,
  through a third generic direction negated.

(Lemmas 3 and 4 of the outline in `K12/Steps/Orientability.lean`)
-/

@[expose] public section

noncomputable section

namespace K12

open Filter Topology Matrix

namespace Orient

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

/-! ### The hitting parameter -/

theorem eval_add_smul_add_smul (Q : Covec) (y e e' : Pt) (α β : ℝ) :
    Q.eval (y + α • e + β • e') =
      Q.eval y + α * (normal Q ⬝ᵥ WithLp.ofLp e) + β * (normal Q ⬝ᵥ WithLp.ofLp e') := by
  rw [Covec.eval_add_smul, Covec.eval_add_smul]

theorem param_eq {g : Fin n} {y e : Pt} {t : ℝ} (hA : normal (q g) ⬝ᵥ WithLp.ofLp e ≠ 0)
    (h : y + t • e ∈ plane (q g)) :
    t = -(q g).eval y / (normal (q g) ⬝ᵥ WithLp.ofLp e) := by
  rw [mem_plane, Covec.eval_add_smul] at h
  field_simp
  linarith

/-- The open ray meets `F^g` iff the hitting parameter is positive and the hitting point lies in
`F^g`. -/
theorem hits_iff {y e : Pt} {g : Fin n} (hA : normal (q g) ⬝ᵥ WithLp.ofLp e ≠ 0) :
    Hits T q y e g ↔ 0 < -(q g).eval y / (normal (q g) ⬝ᵥ WithLp.ofLp e) ∧
      y + (-(q g).eval y / (normal (q g) ⬝ᵥ WithLp.ofLp e)) • e ∈ T.face q g := by
  constructor
  · rintro ⟨t, ht, hmem⟩
    have := param_eq hA (face_subset_plane g hmem)
    subst this
    exact ⟨ht, hmem⟩
  · rintro ⟨ht, hmem⟩
    exact ⟨_, ht, hmem⟩

/-! ### The sector lemma for one face -/

/-- Parameter algebra of step (ii): a point `y + α e + β e'` of the plane (with `α, β > 0`) lies
on the open ray from `z = y + α₀ e + β₀ e'` in direction `|B| e + |A| e'`. -/
theorem sector_param {A B C α₀ β₀ α β : ℝ} (hAB : A * B < 0)
    (h0 : α₀ = 0 ∨ β₀ = 0) (hz : A * α₀ + B * β₀ = C) (hα : 0 < α) (hβ : 0 < β)
    (h : A * α + B * β = C) : ∃ t, 0 < t ∧ α = α₀ + t * |B| ∧ β = β₀ + t * |A| := by
  have hB0 : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact lt_irrefl 0 hAB
  have hBa : 0 < |B| := abs_pos.mpr hB0
  refine ⟨(α - α₀) / |B|, ?_, by field_simp; ring, ?_⟩
  · apply div_pos _ hBa
    rcases h0 with h0 | h0
    · rw [h0]; linarith
    · rw [h0] at hz
      rcases lt_or_gt_of_ne hB0 with hB | hB
      · have hA : 0 < A := by nlinarith
        rw [abs_of_neg hB] at hBa
        nlinarith
      · have hA : A < 0 := by nlinarith
        nlinarith
  · rcases lt_or_gt_of_ne hB0 with hB | hB
    · have hA : 0 < A := by nlinarith
      rw [abs_of_neg hB, abs_of_pos hA]
      field_simp
      nlinarith
    · have hA : A < 0 := by nlinarith
      rw [abs_of_pos hB, abs_of_neg hA]
      field_simp
      nlinarith

theorem edge_subset_plane (h : R1R2 T q) {g b : Fin n} (hbg : b ≠ g) :
    T.edge q g b ⊆ plane (q g) :=
  (T.edge_subset_faceBoundary q hbg).trans
    ((faceBoundary_subset_face h g).trans (face_subset_plane g))

open Classical in
/-- **Steps (ii)–(iii) of Lemma 3**: at the base point `z = y + α₀ e + β₀ e'` of the slice of the
open sector, ray parity counts the edges `E(g,b)` meeting the sector. -/
theorem sector_count (h : IsRealization T q) {y e e' : Pt} (hind : LinearIndependent ℝ ![e, e'])
    (hvf : VertexFree T q y e e') {g : Fin n}
    (hopp : (normal (q g) ⬝ᵥ WithLp.ofLp e) * (normal (q g) ⬝ᵥ WithLp.ofLp e') < 0)
    {α₀ β₀ : ℝ} (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀) (h0 : α₀ = 0 ∨ β₀ = 0)
    (hz : (q g).eval (y + α₀ • e + β₀ • e') = 0)
    (hzC : y + α₀ • e + β₀ • e' ∉ T.faceBoundary q g) :
    (y + α₀ • e + β₀ • e' ∈ T.face q g ↔
      Odd ((Finset.univ.erase g).filter (SectorMeets T q y e e' g)).card) := by
  have hr := h.toR1R2
  set A := normal (q g) ⬝ᵥ WithLp.ofLp e with hAdef
  set B := normal (q g) ⬝ᵥ WithLp.ofLp e' with hBdef
  set C := -(q g).eval y with hCdef
  have hzC' : A * α₀ + B * β₀ = C := by
    rw [eval_add_smul_add_smul] at hz; rw [hCdef]; linarith
  set z := y + α₀ • e + β₀ • e' with hzdef
  set w : Pt := |B| • e + |A| • e' with hwdef
  have hA0 : A ≠ 0 := by rintro h'; rw [h', zero_mul] at hopp; exact lt_irrefl 0 hopp
  have hB0 : B ≠ 0 := by rintro h'; rw [h', mul_zero] at hopp; exact lt_irrefl 0 hopp
  -- `w` is a non-zero direction of the plane
  have hwdir : w ∈ (plane (q g)).direction := by
    rw [direction_plane (hr.normal_ne_zero g), LinearMap.mem_ker]
    show normal (q g) ⬝ᵥ WithLp.ofLp w = 0
    simp only [hwdef, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    rw [← hAdef, ← hBdef]
    rcases lt_or_gt_of_ne hA0 with hA | hA
    · have hB : 0 < B := by nlinarith
      rw [abs_of_neg hA, abs_of_pos hB]; ring
    · have hB : B < 0 := by nlinarith
      rw [abs_of_pos hA, abs_of_neg hB]; ring
  have hw0 : w ≠ 0 := by
    intro hw
    have := (LinearIndependent.pair_iff.mp hind) |B| |A| hw
    exact (abs_pos.mpr hB0).ne' this.1
  have hzw : ∀ t : ℝ, z + t • w = y + (α₀ + t * |B|) • e + (β₀ + t * |A|) • e' := by
    intro t
    simp only [hzdef, hwdef, smul_add, smul_smul, add_smul]
    abel
  have hvert : ∀ i, ∀ t : ℝ, 0 < t → z + t • w ≠ T.facePolygon q g i := by
    intro i t _
    rw [hzw]
    exact hvf g i _ _
  have hpar := Polygon.odd_card_crossed_iff (hr.finrank_plane g) (hr.facePolygon_mem g)
    (h.simple g) (x := z) (by rw [mem_plane]; exact hz) hzC hwdir hw0 hvert
  rw [← show T.face q g = (T.facePolygon q g).regionIn (plane (q g)) from rfl] at hpar
  rw [← hpar]
  -- translate the crossing set into the sector set
  have hcross : ∀ b, b ≠ g → ((∃ t : ℝ, 0 < t ∧ z + t • w ∈ T.edge q g b) ↔
      SectorMeets T q y e e' g b) := by
    intro b hbg
    constructor
    · rintro ⟨t, ht, hmem⟩
      rw [hzw] at hmem
      refine ⟨_, _, ?_, ?_, hmem⟩
      · have := abs_pos.mpr hB0; positivity
      · have := abs_pos.mpr hA0; positivity
    · rintro ⟨α, β, hα, hβ, hmem⟩
      have hpl : y + α • e + β • e' ∈ plane (q g) := edge_subset_plane hr hbg hmem
      rw [mem_plane, eval_add_smul_add_smul] at hpl
      obtain ⟨t, ht, rfl, rfl⟩ := sector_param hopp h0 hzC' hα hβ
        (by rw [hCdef]; linarith)
      exact ⟨t, ht, by rw [hzw]; exact hmem⟩
  apply iff_of_eq
  congr 1
  apply Finset.card_bij (fun (i : Fin (n - 1)) _ => T.linkSeq g ((i : ℕ) + 1))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨T.linkSeq_ne g _, (hcross _ (T.linkSeq_ne g _)).mp ?_⟩
    rw [← T.facePolygon_edgeSet_eq q g i]
    exact hi
  · intro i _ j _ hij
    exact T.edgeIdx_injective g hij
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb
    obtain ⟨i, hi⟩ := T.exists_edgeIdx hb.1
    refine ⟨i, ?_, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [T.facePolygon_edgeSet_eq q g i, hi]
    exact (hcross b hb.1).mpr hb.2

theorem div_neg_of_div_pos {A B C : ℝ} (hAB : A * B < 0) (h : 0 < C / A) : C / B < 0 := by
  have hA : A ≠ 0 := by rintro rfl; rw [zero_mul] at hAB; exact lt_irrefl 0 hAB
  have hB : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact lt_irrefl 0 hAB
  have h1 : C / B = (C / A) * (A * B) / (B * B) := by field_simp
  rw [h1]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h hAB) (mul_self_pos.mpr hB)

theorem div_pos_of_div_neg {A B C : ℝ} (hAB : A * B < 0) (h : C / A < 0) : 0 < C / B := by
  have hA : A ≠ 0 := by rintro rfl; rw [zero_mul] at hAB; exact lt_irrefl 0 hAB
  have hB : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact lt_irrefl 0 hAB
  have h1 : C / B = (C / A) * (A * B) / (B * B) := by field_simp
  rw [h1]
  exact div_pos (mul_pos_of_neg_of_neg h hAB) (mul_self_pos.mpr hB)

open Classical in
/-- **Lemma 3 for one face**: exactly one of the two rays meets `F^g` iff an odd number of edges
`E(g,b)` meet the open sector. -/
theorem hits_xor_iff (h : IsRealization T q) {y e e' : Pt} (hy : y ∉ surface T q)
    (he : LineGood T q y e) (he' : LineGood T q y e') (hind : LinearIndependent ℝ ![e, e'])
    (hvf : VertexFree T q y e e') (g : Fin n)
    (hopp : (normal (q g) ⬝ᵥ WithLp.ofLp e) * (normal (q g) ⬝ᵥ WithLp.ofLp e') < 0) :
    (Hits T q y e g ↔ ¬ Hits T q y e' g) ↔
      Odd ((Finset.univ.erase g).filter (SectorMeets T q y e e' g)).card := by
  set A := normal (q g) ⬝ᵥ WithLp.ofLp e with hAdef
  set B := normal (q g) ⬝ᵥ WithLp.ofLp e' with hBdef
  set C := -(q g).eval y with hCdef
  have hA0 : A ≠ 0 := by rintro h'; rw [h', zero_mul] at hopp; exact lt_irrefl 0 hopp
  have hB0 : B ≠ 0 := by rintro h'; rw [h', mul_zero] at hopp; exact lt_irrefl 0 hopp
  have hBA : B * A < 0 := by rw [mul_comm]; exact hopp
  have notK : ∀ x, x ∈ T.faceBoundary q g → x ∈ skeleton T q :=
    fun x hx => Set.mem_iUnion.mpr ⟨g, hx⟩
  have h1 := hits_iff (T := T) (y := y) hA0
  have h2 := hits_iff (T := T) (y := y) hB0
  rw [← hCdef, ← hAdef] at h1
  rw [← hCdef, ← hBdef] at h2
  rcases lt_trichotomy (C / A) 0 with hneg | hzero | hpos
  · -- the ray in direction `e'` is the one that meets the plane
    have hpos' : 0 < C / B := div_pos_of_div_neg hopp hneg
    have hnot : ¬ Hits T q y e g := fun hh => lt_asymm (h1.mp hh).1 hneg
    have key := sector_count h hind hvf hopp (α₀ := 0) (β₀ := C / B) le_rfl hpos'.le (Or.inl rfl)
      (by
        rw [eval_add_smul_add_smul, ← hAdef, ← hBdef]
        field_simp
        rw [hCdef]; ring)
      (by
        rw [zero_smul, add_zero]
        exact fun hx => he' _ (notK _ hx))
    rw [zero_smul, add_zero] at key
    rw [← key, h2]
    simp only [hnot, false_iff, not_not, hpos', true_and]
  · -- `C = 0`: neither ray meets the face
    have hC : C = 0 := by
      rcases div_eq_zero_iff.mp hzero with h0 | h0
      · exact h0
      · exact absurd h0 hA0
    have hnot : ¬ Hits T q y e g := fun hh => by
      have := (h1.mp hh).1; rw [hC, zero_div] at this; exact lt_irrefl 0 this
    have hnot' : ¬ Hits T q y e' g := fun hh => by
      have := (h2.mp hh).1; rw [hC, zero_div] at this; exact lt_irrefl 0 this
    have key := sector_count h hind hvf hopp (α₀ := 0) (β₀ := 0) le_rfl le_rfl (Or.inl rfl)
      (by
        rw [eval_add_smul_add_smul]
        have : (q g).eval y = 0 := by rw [hCdef] at hC; linarith
        rw [this]; ring)
      (by
        rw [zero_smul, zero_smul, add_zero, add_zero]
        exact fun hx => he.notMem (notK _ hx))
    rw [zero_smul, zero_smul, add_zero, add_zero] at key
    rw [← key]
    simp only [hnot, hnot', not_false_eq_true, iff_true, false_iff]
    exact fun hy' => hy (mem_surface_of_mem_face hy')
  · -- the ray in direction `e` is the one that meets the plane
    have hneg' : C / B < 0 := div_neg_of_div_pos hopp hpos
    have hnot' : ¬ Hits T q y e' g := fun hh => lt_asymm (h2.mp hh).1 hneg'
    have key := sector_count h hind hvf hopp (α₀ := C / A) (β₀ := 0) hpos.le le_rfl (Or.inr rfl)
      (by
        rw [eval_add_smul_add_smul, ← hAdef, ← hBdef]
        field_simp
        rw [hCdef]; ring)
      (by
        rw [zero_smul, add_zero]
        exact fun hx => he _ (notK _ hx))
    rw [zero_smul, add_zero] at key
    rw [← key, h1]
    simp only [hnot', not_false_eq_true, iff_true, hpos, true_and]

/-! ### Summing over the faces -/

variable (T) (q) in
/-- The graph on the faces: `g ∼ b` iff the edge `E(g,b)` meets the open sector. -/
def sectorGraph (y e e' : Pt) : SimpleGraph (Fin n) where
  Adj g b := g ≠ b ∧ SectorMeets T q y e e' g b
  symm := ⟨fun g b hgb => ⟨hgb.1.symm, by
    obtain ⟨α, β, hα, hβ, hm⟩ := hgb.2
    exact ⟨α, β, hα, hβ, by rw [T.edge_comm' q]; exact hm⟩⟩⟩
  loopless := ⟨fun g hg => hg.1 rfl⟩

open Classical in
/-- **Lemma 3** (opposite-chamber sector lemma). -/
theorem even_count_add (h : IsRealization T q) {y e e' : Pt} (hy : y ∉ surface T q)
    (he : LineGood T q y e) (he' : LineGood T q y e') (hind : LinearIndependent ℝ ![e, e'])
    (hvf : VertexFree T q y e e')
    (hopp : ∀ g, (normal (q g) ⬝ᵥ WithLp.ofLp e) * (normal (q g) ⬝ᵥ WithLp.ofLp e') < 0) :
    Even (count T q y e + count T q y e') := by
  set G := sectorGraph T q y e e'
  have hdeg : ∀ g, G.degree g = ((Finset.univ.erase g).filter (SectorMeets T q y e e' g)).card := by
    intro g
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, G,
      sectorGraph]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h1, h2⟩
  have hhs := G.even_card_odd_degree_vertices
  set Ae := Finset.univ.filter (Hits T q y e)
  set Ae' := Finset.univ.filter (Hits T q y e')
  have hX : (Finset.univ.filter fun v => Odd (G.degree v)) = (Ae ∪ Ae') \ (Ae ∩ Ae') := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_inter, Ae, Ae', hdeg]
    rw [← hits_xor_iff h hy he he' hind hvf g (hopp g)]
    tauto
  have hcard : (Finset.univ.filter fun v => Odd (G.degree v)).card + 2 * (Ae ∩ Ae').card =
      Ae.card + Ae'.card := by
    rw [hX, ← Finset.card_union_add_card_inter, two_mul, ← add_assoc,
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_union]
  unfold count
  rw [← hcard]
  convert hhs.add (even_two_mul (Ae ∩ Ae').card) using 3

/-! ### Lemma 4: all chamber directions agree -/

theorem linIndep_pair {a b : Pt} (ha : a ≠ 0) (hb : b ∉ Submodule.span ℝ ({a} : Set Pt)) :
    LinearIndependent ℝ ![a, b] ∧ LinearIndependent ℝ ![b, a] := by
  have key : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    by_cases ht : t = 0
    · rw [ht, zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right ha, ht⟩
    · exfalso
      apply hb
      have : b = (-(s / t)) • a := by
        have h2 : t • b = -(s • a) := eq_neg_of_add_eq_zero_right hst
        have h3 : b = t⁻¹ • (t • b) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [h3, h2, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine ⟨LinearIndependent.pair_iff.mpr key, LinearIndependent.pair_iff.mpr fun s t hst => ?_⟩
  have := key t s (by rw [add_comm]; exact hst)
  exact ⟨this.2, this.1⟩

theorem VertexFree.swap {y e e' : Pt} (h : VertexFree T q y e e') : VertexFree T q y e' e := by
  intro g i α β hv
  apply h g i β α
  rw [← hv, add_assoc, add_assoc, add_comm (β • e)]

/-- Vertex-freeness of the plane through `y` spanned by `e` and a generic `e''`. -/
theorem vertexFree_of_avoid {y e e'' : Pt} (hg : LineGood T q y e)
    (h : ∀ g (i : Fin (n - 1)), e'' ∉ Submodule.span ℝ ({e, T.facePolygon q g i - y} : Set Pt)) :
    VertexFree T q y e e'' := by
  intro g i α β hv
  by_cases hβ : β = 0
  · rw [hβ, zero_smul, add_zero] at hv
    exact hg α (hv ▸ vertex_mem_skeleton g i)
  · apply h g i
    refine mem_span_pair_of_eq (a := -α) (b := 1) hβ ?_
    rw [← hv]
    simp only [neg_smul, one_smul]
    abel

variable (T) (q) in
/-- The extra subspaces avoided by the auxiliary direction in Lemma 4. -/
def auxSubspaces (y e e' : Pt) : Finset (Submodule ℝ Pt) :=
  {Submodule.span ℝ ({e} : Set Pt), Submodule.span ℝ ({e'} : Set Pt)} ∪
    (Finset.univ.image fun gi : Fin n × Fin (n - 1) =>
      Submodule.span ℝ ({e, T.facePolygon q gi.1 gi.2 - y} : Set Pt)) ∪
    (Finset.univ.image fun gi : Fin n × Fin (n - 1) =>
      Submodule.span ℝ ({e', T.facePolygon q gi.1 gi.2 - y} : Set Pt))

theorem auxSubspaces_ne_top (y e e' : Pt) : ∀ V ∈ auxSubspaces T q y e e', V ≠ ⊤ := by
  intro V hV
  simp only [auxSubspaces, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hV
  rcases hV with ((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · exact span_singleton_ne_top _
  · exact span_singleton_ne_top _
  · exact span_pair_ne_top _ _
  · exact span_pair_ne_top _ _

theorem even_add_iff_odd {a b c : ℕ} (h1 : Even (a + b)) (h2 : Even (b + c)) :
    (Odd a ↔ Odd c) := by
  rw [Nat.even_add] at h1 h2
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, h1, h2]

/-- **Lemma 4**: all line-good directions of the chamber give the same parity. -/
theorem count_parity_eq (h : IsRealization T q) {e₀ y e e' : Pt} (hy : y ∉ surface T q)
    (he : e ∈ chamber q e₀) (he' : e' ∈ chamber q e₀)
    (hg : LineGood T q y e) (hg' : LineGood T q y e') :
    (Odd (count T q y e) ↔ Odd (count T q y e')) := by
  classical
  have : NeZero n := ⟨by have := T.four_le; omega⟩
  obtain ⟨e'', he'', hg'', hav⟩ := exists_lineGood hg.notMem (chamber_isOpen (q := q) e₀)
    ⟨e, he⟩ (auxSubspaces T q y e e') (auxSubspaces_ne_top y e e')
  have hmem : ∀ V, V ∈ auxSubspaces T q y e e' → e'' ∉ V := hav
  simp only [auxSubspaces, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hmem
  have hne : e'' ∉ Submodule.span ℝ ({e} : Set Pt) := hmem _ (Or.inl (Or.inl (Or.inl rfl)))
  have hne' : e'' ∉ Submodule.span ℝ ({e'} : Set Pt) := hmem _ (Or.inl (Or.inl (Or.inr rfl)))
  have hv : ∀ g (i : Fin (n - 1)),
      e'' ∉ Submodule.span ℝ ({e, T.facePolygon q g i - y} : Set Pt) :=
    fun g i => hmem _ (Or.inl (Or.inr ⟨(g, i), rfl⟩))
  have hv' : ∀ g (i : Fin (n - 1)),
      e'' ∉ Submodule.span ℝ ({e', T.facePolygon q g i - y} : Set Pt) :=
    fun g i => hmem _ (Or.inr ⟨(g, i), rfl⟩)
  have hneg : ∀ V : Submodule ℝ Pt, e'' ∉ V → -e'' ∉ V := fun V h' h'' => h' (by
    simpa using V.neg_mem h'')
  -- the pair `(e, -e'')`
  have h1 : Even (count T q y e + count T q y (-e'')) := by
    refine even_count_add h hy hg hg''.neg (linIndep_pair (ne_zero_of_mem_chamber he)
      (hneg _ hne)).1 ?_ fun g => ?_
    · refine vertexFree_of_avoid hg fun g i hmem' => hv g i ?_
      simpa using (Submodule.span ℝ _).neg_mem hmem'
    · have := mul_pos_of_mem_chamber he he'' g
      rw [WithLp.ofLp_neg, dotProduct_neg]
      linarith
  -- the pair `(-e'', e')`
  have h2 : Even (count T q y (-e'') + count T q y e') := by
    refine even_count_add h hy hg''.neg hg' (linIndep_pair (ne_zero_of_mem_chamber he')
      (hneg _ hne')).2 ?_ fun g => ?_
    · refine VertexFree.swap (vertexFree_of_avoid hg' fun g i hmem' => hv' g i ?_)
      simpa using (Submodule.span ℝ _).neg_mem hmem'
    · have := mul_pos_of_mem_chamber he' he'' g
      rw [WithLp.ofLp_neg, dotProduct_neg]
      linarith
  exact even_add_iff_odd h1 h2

end Orient

end K12

end

end
