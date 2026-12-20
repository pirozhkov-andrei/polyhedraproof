module

public import K12.Polygon.Bridges
public import K12.Bridge.Adjacency
public import K12.Bridge.LinkSeq
/-!
# Orientability: definitions and realization glue for the ray-parity argument

Definitions (the surface `Σ`, the skeleton `K`, relative interiors, line-good directions, ray hits
and counts, the chamber of directions and the inside parity `χ`), and the glue to realizations:
closedness, `K ⊆ Σ`, the ball around a relative-interior point, edges of a face polygon through the
link, midpoints of edges of a simple polygon.
-/

@[expose] public section

noncomputable section

namespace K12

open Filter Topology Matrix

/-- `h_q(x + t v) = h_q(x) + t (n_q · v)`. -/
theorem Covec.eval_add_smul (q : Covec) (x v : Pt) (t : ℝ) :
    q.eval (x + t • v) = q.eval x + t * (normal q ⬝ᵥ WithLp.ofLp v) := by
  simp only [Covec.eval, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  ring

theorem Covec.continuous_eval (q : Covec) : Continuous q.eval := by
  unfold Covec.eval
  simp only [dotProduct]
  fun_prop

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

/-- The (R1), (R2) part of a realization. -/
theorem IsRealization.toR1R2 (h : IsRealization T q) : R1R2 T q :=
  ⟨h.indep, h.distinct, h.simple⟩

/-! ### Simple polygons: midpoints of edges -/

section Midpoint

variable {m : ℕ} {p : Polygon Pt m}

theorem _root_.Polygon.midpoint_mem_edgeSet (i : Fin m) :
    midpoint ℝ (p i) (p (nextIdx i)) ∈ p.edgeSet ℝ i := by
  rw [Polygon.edgeSet, affineSegment_eq_segment]
  exact midpoint_mem_segment _ _

/-- The midpoint of an edge of a simple polygon lies on no other edge. -/
theorem _root_.Polygon.midpoint_notMem_edgeSet (hs : p.IsSimple ℝ) {i j : Fin m} (hij : i ≠ j) :
    midpoint ℝ (p i) (p (nextIdx i)) ∉ p.edgeSet ℝ j := by
  intro hj
  rcases hs.eq_vertex_of_mem_edgeSet hij (Polygon.midpoint_mem_edgeSet i) hj with
    ⟨rfl, h⟩ | ⟨-, h⟩
  · exact hs.hasNondegenerateEdges i ((midpoint_eq_right_iff ℝ).mp h)
  · exact hs.hasNondegenerateEdges i ((midpoint_eq_left_iff ℝ).mp h)

/-- The midpoint of an edge of a simple polygon is not a vertex. -/
theorem _root_.Polygon.midpoint_ne_vertex (hs : p.IsSimple ℝ) (i j : Fin m) :
    midpoint ℝ (p i) (p (nextIdx i)) ≠ p j := by
  intro h
  by_cases hij : i = j
  · subst hij
    exact hs.hasNondegenerateEdges i ((midpoint_eq_left_iff ℝ).mp h)
  · apply Polygon.midpoint_notMem_edgeSet hs hij
    rw [h, Polygon.edgeSet, affineSegment_eq_segment]
    exact left_mem_segment _ _ _

theorem _root_.Polygon.isCompact_edgeSet (i : Fin m) : IsCompact (p.edgeSet ℝ i) := by
  rw [Polygon.edgeSet_eq_image_edgePath]
  exact isCompact_Icc.image (AffineMap.continuous_of_finiteDimensional _)

theorem _root_.Polygon.isCompact_boundary : IsCompact (p.boundary ℝ) :=
  isCompact_iUnion fun i => Polygon.isCompact_edgeSet i

theorem _root_.Polygon.edgeSet_subset_boundary (i : Fin m) : p.edgeSet ℝ i ⊆ p.boundary ℝ :=
  Set.subset_iUnion (fun j => p.edgeSet ℝ j) i

theorem _root_.Polygon.vertex_mem_boundary (i : Fin m) : p i ∈ p.boundary ℝ := by
  apply Polygon.edgeSet_subset_boundary i
  rw [Polygon.edgeSet, affineSegment_eq_segment]
  exact left_mem_segment _ _ _

end Midpoint

/-! ### Edges of a face polygon through the link -/

namespace NeighbourlyMap

variable (T) (q)

theorem edge_comm' (i j : Fin n) : T.edge q i j = T.edge q j i := by
  have he : T.ends i j = T.ends j i := by
    unfold ends
    congr 1
    funext k
    rw [Finset.insert_comm]
  unfold edge
  rw [he]
  congr 2
  funext k
  exact vertexPt_swap12 q j i k

/-- Every other label `g` is `u_{i+1}` for some edge index `i` of the face polygon of `f`. -/
theorem exists_edgeIdx {f g : Fin n} (hgf : g ≠ f) :
    ∃ i : Fin (n - 1), T.linkSeq f ((i : ℕ) + 1) = g := by
  obtain ⟨j, hj⟩ := T.exists_linkSeq_eq hgf
  refine ⟨prevIdx j, ?_⟩
  rw [T.linkSeq_succ, T.linkSeq_prevIdx, hj]
  simp

theorem edgeIdx_injective (f : Fin n) :
    Function.Injective (fun i : Fin (n - 1) => T.linkSeq f ((i : ℕ) + 1)) :=
  T.linkSeq_add_injective f 1

/-- The edge `E(f,g)`, `g ≠ f`, lies on the boundary of `F^f`. -/
theorem edge_subset_faceBoundary {f g : Fin n} (hgf : g ≠ f) :
    T.edge q f g ⊆ T.faceBoundary q f := by
  obtain ⟨i, hi⟩ := T.exists_edgeIdx hgf
  rw [← hi, ← T.facePolygon_edgeSet_eq q f i]
  exact Polygon.edgeSet_subset_boundary i

/-- Edge `i` of the face polygon of `f`, with `u_{i+1} = a`, runs from `tail_f(a) = P_{f,a,σ⁻¹a}`
to `head_f(a) = P_{f,a,σ a}`. -/
theorem facePolygon_of_edgeIdx {f a : Fin n} {i : Fin (n - 1)}
    (hi : T.linkSeq f ((i : ℕ) + 1) = a) :
    T.facePolygon q f i = vertexPt q f a ((T.linkPerm f)⁻¹ a) ∧
      T.facePolygon q f (nextIdx i) = vertexPt q f a (T.linkPerm f a) := by
  have h0 : T.linkSeq f i = (T.linkPerm f)⁻¹ a := by
    rw [← hi, T.linkSeq_succ]; simp
  constructor
  · rw [T.facePolygon_apply, hi, h0, vertexPt_swap23]
  · rw [T.facePolygon_next, h0]
    simp

end NeighbourlyMap

/-! ### The objects of the ray-parity argument -/

namespace Orient

variable (T) (q)

/-- The normal of a covector as a point of `ℝ³`. -/
def nvec (q : Covec) : Pt := WithLp.toLp 2 (normal q)

/-- The surface `Σ = ⋃ F^f`. -/
def surface : Set Pt := ⋃ f, T.face q f

/-- The skeleton `K = ⋃ ∂F^f`, the union of all polygon edges. -/
def skeleton : Set Pt := ⋃ f, T.faceBoundary q f

/-- The relative interior `F^f \ ∂F^f` of a face. -/
def relint (f : Fin n) : Set Pt := T.face q f \ T.faceBoundary q f

/-- The whole line `y + ℝ e` misses the skeleton. -/
def LineGood (y e : Pt) : Prop := ∀ s : ℝ, y + s • e ∉ skeleton T q

/-- The open ray `y + ℝ_{>0} e` meets the face `F^g`. -/
def Hits (y e : Pt) (g : Fin n) : Prop := ∃ t : ℝ, 0 < t ∧ y + t • e ∈ T.face q g

open Classical in
/-- The number of faces met by the open ray `y + ℝ_{>0} e`. -/
def count (y e : Pt) : ℕ := (Finset.univ.filter (Hits T q y e)).card

/-- The edge `E(g,b)` meets the open sector `{y + α e + β e' | α, β > 0}`. -/
def SectorMeets (y e e' : Pt) (g b : Fin n) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ y + α • e + β • e' ∈ T.edge q g b

/-- The plane `y + span{e, e'}` contains no polygon vertex. -/
def VertexFree (y e e' : Pt) : Prop :=
  ∀ g (i : Fin (n - 1)) (α β : ℝ), y + α • e + β • e' ≠ T.facePolygon q g i

/-- The open cone of directions with the same sign pattern as `e₀` against every normal. -/
def chamber (e₀ : Pt) : Set Pt :=
  {e | ∀ g, 0 < (normal (q g) ⬝ᵥ WithLp.ofLp e) * (normal (q g) ⬝ᵥ WithLp.ofLp e₀)}

open Classical in
/-- The inside parity `χ(y)`: the parity of the number of faces met by the ray from `y` in any
line-good direction of the chamber of `e₀` (`false` if there is none). -/
def chi (e₀ y : Pt) : Bool :=
  if hy : ∃ e ∈ chamber q e₀, LineGood T q y e then decide (Odd (count T q y hy.choose)) else false

variable {T} {q}

theorem face_subset_plane (f : Fin n) : T.face q f ⊆ plane (q f) :=
  regionIn_subset _ _

theorem faceBoundary_subset_face (h : R1R2 T q) (f : Fin n) :
    T.faceBoundary q f ⊆ T.face q f :=
  Polygon.boundary_subset_regionIn (h.facePolygon_mem f)

theorem face_isClosed (h : R1R2 T q) (f : Fin n) : IsClosed (T.face q f) :=
  Polygon.isClosed_regionIn (h.finrank_plane f) (h.facePolygon_mem f)

theorem surface_isClosed (h : R1R2 T q) : IsClosed (surface T q) :=
  isClosed_iUnion_of_finite fun f => face_isClosed h f

theorem skeleton_isCompact : IsCompact (skeleton T q) :=
  isCompact_iUnion fun _ => Polygon.isCompact_boundary

theorem skeleton_subset_surface (h : R1R2 T q) : skeleton T q ⊆ surface T q :=
  Set.iUnion_mono fun f => faceBoundary_subset_face h f

theorem vertex_mem_skeleton (f : Fin n) (i : Fin (n - 1)) :
    T.facePolygon q f i ∈ skeleton T q :=
  Set.mem_iUnion.mpr ⟨f, Polygon.vertex_mem_boundary i⟩

theorem mem_surface_of_mem_face {f : Fin n} {x : Pt} (hx : x ∈ T.face q f) : x ∈ surface T q :=
  Set.mem_iUnion.mpr ⟨f, hx⟩

/-- (R3): a point of `F°^f` lies in no other face. -/
theorem relint_notMem_face (h : IsRealization T q) {f g : Fin n} {x : Pt}
    (hx : x ∈ relint T q f) (hgf : g ≠ f) : x ∉ T.face q g := by
  intro hg
  have : x ∈ T.edge q f g := by rw [← h.inter f g (Ne.symm hgf)]; exact ⟨hx.1, hg⟩
  exact hx.2 (T.edge_subset_faceBoundary q hgf this)

theorem relint_notMem_skeleton (h : IsRealization T q) {f : Fin n} {x : Pt}
    (hx : x ∈ relint T q f) : x ∉ skeleton T q := by
  intro hK
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hK
  by_cases hgf : g = f
  · subst hgf; exact hx.2 hg
  · exact relint_notMem_face h hx hgf (faceBoundary_subset_face h.toR1R2 g hg)

/-- Near a closed set's complement point, eventually off the closed set. -/
theorem eventually_notMem_face (h : R1R2 T q) {g : Fin n} {x : Pt} (hx : x ∉ T.face q g) :
    ∀ᶠ z in 𝓝 x, z ∉ T.face q g :=
  (face_isClosed h g).isOpen_compl.mem_nhds hx

/-- **The ball around a relative-interior point** (the relative interior is open in the plane, and
(R3)): its trace on the plane lies in `F°^f`, and it misses every other face. -/
theorem relint_ball (h : IsRealization T q) {f : Fin n} {x : Pt} (hx : x ∈ relint T q f) :
    ∃ r > 0, (∀ z ∈ plane (q f), dist z x < r → z ∈ relint T q f) ∧
      ∀ g, g ≠ f → ∀ z, dist z x < r → z ∉ T.face q g := by
  have hr := h.toR1R2
  obtain ⟨r₁, hr₁, hball⟩ :=
    Polygon.exists_ball_regionIn (hr.finrank_plane f) (hr.facePolygon_mem f) hx
  have hev : ∀ᶠ z in 𝓝 x, ∀ g, g ≠ f → z ∉ T.face q g := by
    rw [Filter.eventually_all]
    intro g
    by_cases hgf : g = f
    · exact Filter.Eventually.of_forall fun _ h' => absurd hgf h'
    · filter_upwards [eventually_notMem_face hr (relint_notMem_face h hx hgf)] with z hz _
      exact hz
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz hzx => hball z hz (lt_of_lt_of_le hzx
    (min_le_left _ _)), fun g hgf z hzx => hball₂ (lt_of_lt_of_le hzx (min_le_right _ _)) g hgf⟩

end Orient

end K12

end

end
