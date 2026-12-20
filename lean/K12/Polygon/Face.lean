module

public import K12.Polygon.Transfer
public import K12.Map.LinkSeq
public import K12.Defs.Realization
/-!
# Face polygons of a weak realization

The face polygons of a realization and their basic geometry under (R1), (R2): the identification
of the edge `E(f, u_{m+1})` with the `m`-th edge of the face polygon (paper: lem:adjacency), and the
geometry of lem:step2 (no straight angles). These give the face-polygon statements of
`K12/Steps/Polygons.lean`.
-/

@[expose] public section

noncomputable section

namespace K12

open Set Filter Topology Matrix

/-! ### Germs along a segment -/

theorem germAwayIn_rescale {S : Set Pt} {v w w' : Pt} {c : ℝ} (hc : 0 < c)
    (h : v - w = c • (v - w')) : GermAwayIn S v w ↔ GermAwayIn S v w' := by
  have ht : ∀ {c : ℝ}, 0 < c → Tendsto (fun t : ℝ => t * c) (𝓝[>] 0) (𝓝[>] 0) := by
    intro c hc
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => t * c) (𝓝 0) (𝓝 (0 * c)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
      exact mul_pos htp hc
  constructor
  · intro hg
    have := (ht (inv_pos.mpr hc)).eventually hg
    refine this.mono fun t ht' => ?_
    rw [h, smul_smul, inv_mul_cancel_right₀ hc.ne'] at ht'
    exact ht'
  · intro hg
    have := (ht hc).eventually hg
    refine this.mono fun t ht' => ?_
    rw [h, smul_smul]
    exact ht'

/-- A germ away from some point `w ≠ v` of the segment `[v, v']` is a germ away from `v'`. -/
theorem exists_segment_germ_iff {S : Set Pt} {v v' : Pt} (hne : v' ≠ v) :
    (∃ w ∈ segment ℝ v v', w ≠ v ∧ GermAwayIn S v w) ↔ GermAwayIn S v v' := by
  constructor
  · rintro ⟨w, hw, hwv, hg⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    have hb0 : 0 < b := by
      rcases hb.lt_or_eq with hb' | hb'
      · exact hb'
      · exfalso; apply hwv; rw [← hb', zero_smul, add_zero]
        rw [show a = 1 by linarith, one_smul]
    refine (germAwayIn_rescale hb0 ?_).mp hg
    rw [show a = 1 - b by linarith]
    module
  · intro hg
    exact ⟨v', right_mem_segment ℝ v v', hne, hg⟩

namespace NeighbourlyMap

variable {n : ℕ} (T : NeighbourlyMap n) (q : Fin n → Covec)

/-! ### Edges of a face -/

theorem edge_eq {f a : Fin n} (ha : a ≠ f) :
    T.edge q f a = segment ℝ (vertexPt q f a (T.linkPerm f a))
      (vertexPt q f a ((T.linkPerm f)⁻¹ a)) := by
  rw [edge, T.coe_ends ha, Set.image_pair, convexHull_pair]

/-! ### Vertices and edges of the face polygon -/

theorem facePolygon_apply (f : Fin n) (j : Fin (n - 1)) :
    T.facePolygon q f j = vertexPt q f (T.linkSeq f j) (T.linkSeq f ((j : ℕ) + 1)) := rfl

theorem facePolygon_apply' (f : Fin n) (j : Fin (n - 1)) :
    T.facePolygon q f j = vertexPt q f (T.linkSeq f j) (T.linkPerm f (T.linkSeq f j)) := by
  rw [facePolygon_apply, linkSeq_succ]

theorem facePolygon_next (f : Fin n) (j : Fin (n - 1)) :
    T.facePolygon q f (nextIdx j) = vertexPt q f (T.linkPerm f (T.linkSeq f j))
      (T.linkPerm f (T.linkPerm f (T.linkSeq f j))) := by
  rw [facePolygon_apply', nextIdx, linkSeq_finRotate]

theorem facePolygon_prev (f : Fin n) (j : Fin (n - 1)) :
    T.facePolygon q f (prevIdx j) = vertexPt q f ((T.linkPerm f)⁻¹ (T.linkSeq f j))
      (T.linkSeq f j) := by
  rw [facePolygon_apply', linkSeq_prevIdx]
  simp

end NeighbourlyMap

/-! ### Face polygons under (R1), (R2) and simplicity -/

/-- The hypotheses of a weak realization used for its face polygons: (R1) independent normals
at every vertex, (R2) distinct vertices, and simple face polygons (no `oneReflex`). -/
structure R1R2 {n : ℕ} (T : NeighbourlyMap n) (q : Fin n → Covec) : Prop where
  indep : ∀ i j k, {i, j, k} ∈ T.triples →
    LinearIndependent ℝ ![normal (q i), normal (q j), normal (q k)]
  distinct : ∀ i j k i' j' k', {i, j, k} ∈ T.triples → {i', j', k'} ∈ T.triples →
    vertexPt q i j k = vertexPt q i' j' k' → ({i, j, k} : Finset (Fin n)) = {i', j', k'}
  simple : ∀ f, (T.facePolygon q f).IsSimple ℝ

theorem WeakRealization.toR1R2 {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}
    (hw : WeakRealization T q) : R1R2 T q :=
  ⟨hw.indep, hw.distinct, hw.simple⟩

namespace R1R2

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

theorem normalDet_ne (hw : R1R2 T q) {i j k : Fin n} (h : {i, j, k} ∈ T.triples) :
    normalDet q i j k ≠ 0 :=
  (linearIndependent_iff_normalDet_ne_zero q i j k).mp (hw.indep i j k h)

theorem normal_ne_zero (hw : R1R2 T q) (f : Fin n) : normal (q f) ≠ 0 := by
  have h := hw.indep f (T.linkStart f) _ (T.mem_triples_linkPerm (T.linkStart_ne f))
  simpa using h.ne_zero 0

theorem finrank_plane (hw : R1R2 T q) (f : Fin n) :
    Module.finrank ℝ (plane (q f)).direction = 2 :=
  finrank_direction_plane (hw.normal_ne_zero f)

/-- A vertex `P_{f,a,σ a}` lies on the three planes. -/
theorem vertex_mem (hw : R1R2 T q) {f a : Fin n} (ha : a ≠ f) :
    vertexPt q f a (T.linkPerm f a) ∈ plane (q f) ∧
      vertexPt q f a (T.linkPerm f a) ∈ plane (q a) ∧
      vertexPt q f a (T.linkPerm f a) ∈ plane (q (T.linkPerm f a)) :=
  vertexPt_mem_plane (hw.normalDet_ne (T.mem_triples_linkPerm ha))

theorem facePolygon_mem (hw : R1R2 T q) (f : Fin n) (j : Fin (n - 1)) :
    T.facePolygon q f j ∈ plane (q f) := by
  rw [T.facePolygon_apply']
  exact (hw.vertex_mem (T.linkSeq_ne f j)).1

/-- Distinct vertex triples give distinct vertices. -/
theorem vertexPt_ne (hw : R1R2 T q) {f a b : Fin n} (ha : a ≠ f) (hb : b ≠ f)
    (hab : ({f, a, T.linkPerm f a} : Finset (Fin n)) ≠ {f, b, T.linkPerm f b}) :
    vertexPt q f a (T.linkPerm f a) ≠ vertexPt q f b (T.linkPerm f b) :=
  fun h => hab (hw.distinct _ _ _ _ _ _ (T.mem_triples_linkPerm ha) (T.mem_triples_linkPerm hb) h)

/-- Two consecutive vertices of the face polygon are distinct. -/
theorem vertex_ne_next (hw : R1R2 T q) {f a : Fin n} (ha : a ≠ f) :
    vertexPt q f a (T.linkPerm f a) ≠
      vertexPt q f (T.linkPerm f a) (T.linkPerm f (T.linkPerm f a)) := by
  apply hw.vertexPt_ne ha (T.linkPerm_ne ha)
  intro h
  have : T.linkPerm f (T.linkPerm f a) ∈ ({f, a, T.linkPerm f a} : Finset (Fin n)) := by
    rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h1 | h1 | h1
  · exact T.linkPerm_ne (T.linkPerm_ne ha) h1
  · exact T.linkPerm_apply_apply_ne ha h1
  · exact T.linkPerm_apply_ne (T.linkPerm_ne ha) h1

/-- **lem:step2** for one corner: the vertices `P_{f,σ⁻¹a,a}`, `P_{f,a,σa}`, `P_{f,σa,σ²a}` are
not collinear. -/
theorem not_collinear_corner (hw : R1R2 T q) {f a : Fin n} (ha : a ≠ f) :
    ¬ Collinear ℝ ({vertexPt q f ((T.linkPerm f)⁻¹ a) a, vertexPt q f a (T.linkPerm f a),
      vertexPt q f (T.linkPerm f a) (T.linkPerm f (T.linkPerm f a))} : Set Pt) := by
  set σ := T.linkPerm f
  set b := σ⁻¹ a
  have hb : b ≠ f := T.linkPerm_inv_ne ha
  have hσb : σ b = a := by simp [b]
  set X := vertexPt q f b a
  set Y := vertexPt q f a (σ a)
  set Z := vertexPt q f (σ a) (σ (σ a))
  have hX : X = vertexPt q f b (σ b) := by rw [hσb]
  have hXY : X ≠ Y := by
    have := hw.vertex_ne_next hb; rwa [hσb] at this
  have hYZ : Y ≠ Z := hw.vertex_ne_next ha
  have mX := hw.vertex_mem hb
  rw [← hX, hσb] at mX
  have mY := hw.vertex_mem ha
  have mZ := hw.vertex_mem (T.linkPerm_ne ha)
  intro hcol
  rw [collinear_iff_of_mem (p₀ := Y) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv X (by simp)
  obtain ⟨r₂, hr₂⟩ := hv Z (by simp)
  rw [vadd_eq_add] at hr₁ hr₂
  have hr₁0 : r₁ ≠ 0 := by rintro rfl; apply hXY; rw [hr₁]; simp
  have hr₂0 : r₂ ≠ 0 := by rintro rfl; apply hYZ; rw [hr₂]; simp
  have hv0 : v ≠ 0 := by rintro rfl; apply hXY; rw [hr₁]; simp
  -- `v` is orthogonal to the three normals
  have hXYv : X - Y = r₁ • v := by rw [hr₁]; abel
  have hZYv : Z - Y = r₂ • v := by rw [hr₂]; abel
  have hf : normalForm (q f) v = 0 := by
    have := Covec.eval_sub (q f) X Y
    rw [(mem_plane.mp mX.1), (mem_plane.mp mY.1), sub_zero, hXYv, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hr₁0
  have ha' : normalForm (q a) v = 0 := by
    have := Covec.eval_sub (q a) X Y
    rw [(mem_plane.mp mX.2.2), (mem_plane.mp mY.2.1), sub_zero, hXYv, map_smul, smul_eq_mul]
      at this
    exact (mul_eq_zero.mp this.symm).resolve_left hr₁0
  have hσa : normalForm (q (σ a)) v = 0 := by
    have := Covec.eval_sub (q (σ a)) Z Y
    rw [(mem_plane.mp mZ.2.1), (mem_plane.mp mY.2.2), sub_zero, hZYv, map_smul, smul_eq_mul]
      at this
    exact (mul_eq_zero.mp this.symm).resolve_left hr₂0
  apply hw.normalDet_ne (T.mem_triples_linkPerm ha)
  rw [normalDet, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨WithLp.ofLp v, fun h => hv0 (by simpa using congrArg (WithLp.toLp 2) h), ?_⟩
  rw [normalMatrix_mulVec]
  ext r
  fin_cases r
  · exact hf
  · exact ha'
  · exact hσa

theorem facePolygon_planar' (hw : R1R2 T q) (f : Fin n) :
    Module.finrank ℝ (plane (q f)).direction = 2 ∧ (∀ i, T.facePolygon q f i ∈ plane (q f)) ∧
      (T.facePolygon q f).HasNoStraightAngles := by
  refine ⟨hw.finrank_plane f, hw.facePolygon_mem f, fun j => ?_⟩
  rw [T.facePolygon_prev, T.facePolygon_apply', T.facePolygon_next]
  exact hw.not_collinear_corner (T.linkSeq_ne f j)

/-- The reflexness `T.IsReflexAt q f a b` read through a vertex of the face polygon: if
`P_{fab}` is vertex `j` and `E(f,a)` is the edge from vertex `j` to the vertex `j'`, it is
`IsReflexAtIn … (p j) (p j')`. -/
theorem isReflexAt_iff_germ {f a b : Fin n}
    {j j' : Fin (n - 1)} (hj : T.facePolygon q f j = vertexPt q f a b)
    (hseg : T.edge q f a = segment ℝ (T.facePolygon q f j) (T.facePolygon q f j'))
    (hne : T.facePolygon q f j' ≠ T.facePolygon q f j) :
    T.IsReflexAt q f a b ↔ IsReflexAtIn (plane (q f)) (T.faceBoundary q f)
      (T.facePolygon q f j) (T.facePolygon q f j') := by
  rw [NeighbourlyMap.IsReflexAt, hseg, ← hj]
  exact exists_segment_germ_iff hne

theorem isReflexAt_iff_isReflexCorner' (hw : R1R2 T q) (f : Fin n)
    (m : Fin (n - 1)) :
    T.IsReflexAt q f (T.linkSeq f ((m : ℕ) + 1)) (T.linkSeq f m) ↔
      (T.facePolygon q f).IsReflexCorner (plane (q f)) m := by
  set u := T.linkSeq f m
  have hu : u ≠ f := T.linkSeq_ne f m
  rw [T.linkSeq_succ]
  have hne : T.facePolygon q f (nextIdx m) ≠ T.facePolygon q f m :=
    ((hw.simple f).hasNondegenerateEdges m).symm
  rw [isReflexAt_iff_germ (j := m) (j' := nextIdx m) ?_ ?_ hne]
  · rfl
  · rw [T.facePolygon_apply', vertexPt_swap23]
  · rw [T.edge_eq q (T.linkPerm_ne hu), segment_symm, T.facePolygon_next, T.facePolygon_apply',
      vertexPt_swap23]
    simp [u]

/-- The two readings of reflexness at `P_{f,u,σu}`. -/
theorem isReflexAt_succ_iff (hw : R1R2 T q) {f u : Fin n} (hu : u ≠ f) :
    T.IsReflexAt q f (T.linkPerm f u) u ↔ T.IsReflexAt q f u (T.linkPerm f u) := by
  obtain ⟨j, rfl⟩ := T.exists_linkSeq_eq hu
  have h1 := hw.isReflexAt_iff_isReflexCorner' f j
  rw [T.linkSeq_succ] at h1
  rw [h1]
  obtain ⟨hH, hmem, hns⟩ := hw.facePolygon_planar' f
  rw [isReflexCorner_iff_prev' hH hmem (hw.simple f) hns j]
  have hne : T.facePolygon q f (prevIdx j) ≠ T.facePolygon q f j := by
    have := (hw.simple f).hasNondegenerateEdges (prevIdx j)
    rwa [Planar.finRotate_prevIdx] at this
  rw [isReflexAt_iff_germ (j := j) (j' := prevIdx j) (T.facePolygon_apply' q f j) ?_ hne]
  · rfl
  · rw [T.edge_eq q hu, T.facePolygon_prev, T.facePolygon_apply',
      vertexPt_swap23 q f (T.linkSeq f j) ((T.linkPerm f)⁻¹ (T.linkSeq f j))]

theorem isReflexAt_comm' (hw : R1R2 T q) {f a b : Fin n}
    (h : {f, a, b} ∈ T.triples) : T.IsReflexAt q f a b ↔ T.IsReflexAt q f b a := by
  obtain ⟨ha, hb⟩ := T.ne_of_mem_triples h
  rcases (T.mem_triples_iff_linkPerm f a b ha hb).mp h with hab | hba
  · subst hab
    exact (hw.isReflexAt_succ_iff ha).symm
  · subst hba
    exact hw.isReflexAt_succ_iff hb

end R1R2

/-! ### The same for a weak realization -/

namespace WeakRealization

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

theorem normalDet_ne (hw : WeakRealization T q) {i j k : Fin n} (h : {i, j, k} ∈ T.triples) :
    normalDet q i j k ≠ 0 :=
  hw.toR1R2.normalDet_ne h

theorem normal_ne_zero (hw : WeakRealization T q) (f : Fin n) : normal (q f) ≠ 0 :=
  hw.toR1R2.normal_ne_zero f

theorem finrank_plane (hw : WeakRealization T q) (f : Fin n) :
    Module.finrank ℝ (plane (q f)).direction = 2 :=
  hw.toR1R2.finrank_plane f

theorem vertex_mem (hw : WeakRealization T q) {f a : Fin n} (ha : a ≠ f) :
    vertexPt q f a (T.linkPerm f a) ∈ plane (q f) ∧
      vertexPt q f a (T.linkPerm f a) ∈ plane (q a) ∧
      vertexPt q f a (T.linkPerm f a) ∈ plane (q (T.linkPerm f a)) :=
  hw.toR1R2.vertex_mem ha

theorem facePolygon_mem (hw : WeakRealization T q) (f : Fin n) (j : Fin (n - 1)) :
    T.facePolygon q f j ∈ plane (q f) :=
  hw.toR1R2.facePolygon_mem f j

theorem vertexPt_ne (hw : WeakRealization T q) {f a b : Fin n} (ha : a ≠ f) (hb : b ≠ f)
    (hab : ({f, a, T.linkPerm f a} : Finset (Fin n)) ≠ {f, b, T.linkPerm f b}) :
    vertexPt q f a (T.linkPerm f a) ≠ vertexPt q f b (T.linkPerm f b) :=
  hw.toR1R2.vertexPt_ne ha hb hab

theorem vertex_ne_next (hw : WeakRealization T q) {f a : Fin n} (ha : a ≠ f) :
    vertexPt q f a (T.linkPerm f a) ≠
      vertexPt q f (T.linkPerm f a) (T.linkPerm f (T.linkPerm f a)) :=
  hw.toR1R2.vertex_ne_next ha

theorem not_collinear_corner (hw : WeakRealization T q) {f a : Fin n} (ha : a ≠ f) :
    ¬ Collinear ℝ ({vertexPt q f ((T.linkPerm f)⁻¹ a) a, vertexPt q f a (T.linkPerm f a),
      vertexPt q f (T.linkPerm f a) (T.linkPerm f (T.linkPerm f a))} : Set Pt) :=
  hw.toR1R2.not_collinear_corner ha

theorem facePolygon_planar' (hw : WeakRealization T q) (f : Fin n) :
    Module.finrank ℝ (plane (q f)).direction = 2 ∧ (∀ i, T.facePolygon q f i ∈ plane (q f)) ∧
      (T.facePolygon q f).HasNoStraightAngles :=
  hw.toR1R2.facePolygon_planar' f

theorem isReflexAt_iff_isReflexCorner' (hw : WeakRealization T q) (f : Fin n)
    (m : Fin (n - 1)) :
    T.IsReflexAt q f (T.linkSeq f ((m : ℕ) + 1)) (T.linkSeq f m) ↔
      (T.facePolygon q f).IsReflexCorner (plane (q f)) m :=
  hw.toR1R2.isReflexAt_iff_isReflexCorner' f m

theorem isReflexAt_succ_iff (hw : WeakRealization T q) {f u : Fin n} (hu : u ≠ f) :
    T.IsReflexAt q f (T.linkPerm f u) u ↔ T.IsReflexAt q f u (T.linkPerm f u) :=
  hw.toR1R2.isReflexAt_succ_iff hu

theorem isReflexAt_comm' (hw : WeakRealization T q) {f a b : Fin n}
    (h : {f, a, b} ∈ T.triples) : T.IsReflexAt q f a b ↔ T.IsReflexAt q f b a :=
  hw.toR1R2.isReflexAt_comm' h

end WeakRealization

end K12

end

end
