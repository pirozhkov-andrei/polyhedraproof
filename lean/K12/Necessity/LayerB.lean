import K12.Necessity.Bits
import K12.Bridge.Adjacency
import K12.Polygon.Bridges

/-!
# The `OnB` bits and layer B (paper: def:onb, lem:onb, lem:B)

* `vertexPt_not_mem_plane`, `vertexPt_ne`: under (G) no four planes are concurrent;
* `edge_eq_segment`: `E(f,a)` is the segment between its two ends;
* `onb_iff`: the encoder's `OnB(f,a;u)` (for `{f,a,u}` not a vertex) says that `P_{fau}` lies on the
  closed edge `E(f,a)` (paper lem:onb; under (G) closed and open edge agree here);
* `edge_index`: every `E(f,a)` is an edge of the face polygon of `f`;
* `layerB` (paper lem:B): two non-consecutive edges of a simple face polygon do not meet.
-/

noncomputable section

namespace K12.Necessity

open Encode

section Geometry

variable {n : ℕ} {q : Fin n → Covec} (hG : GeneralPosition q)
include hG

/-- Under (G), `P_{ijk}` is on the three planes. -/
theorem vertexPt_mem_planes {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    vertexPt q i j k ∈ plane (q i) ∧ vertexPt q i j k ∈ plane (q j) ∧
      vertexPt q i j k ∈ plane (q k) :=
  vertexPt_mem_plane (hG.normalDet_ne_zero hij hik hjk)

/-- Under (G), no four planes are concurrent: `P_{ijk} ∉ h_l`. -/
theorem vertexPt_not_mem_plane {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : vertexPt q i j k ∉ plane (q l) := by
  intro h
  apply hG.bracket4_succ_ne_zero hij hik hil hjk hjl hkl
  rw [bracket4_succ_eq q i j k l (hG.normalDet_ne_zero hij hik hjk), mem_plane.mp h, mul_zero]

/-- Under (G), `P_{ijk} ≠ P_{ijl}` for distinct `i, j, k, l`. -/
theorem vertexPt_ne {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : vertexPt q i j k ≠ vertexPt q i j l := by
  intro h
  apply vertexPt_not_mem_plane hG hij hik hil hjk hjl hkl
  rw [h]; exact (vertexPt_mem_planes hG hij hil hjl).2.2

end Geometry

/-- `E(f,a)` is the segment between the vertices at its two ends. -/
theorem edge_eq_segment {n : ℕ} (T : NeighbourlyMap n) (q : Fin n → Covec) {f a z₀ z₁ : Fin n}
    (h : T.ends f a = {z₀, z₁}) :
    T.edge q f a = segment ℝ (vertexPt q f a z₀) (vertexPt q f a z₁) := by
  rw [NeighbourlyMap.edge, h, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, convexHull_pair]

/-- Every `E(f,a)`, `a ≠ f`, is an edge of the face polygon of `f` (with index `i`, where
`u_{i+1} = a`). -/
theorem edge_index {n : ℕ} (T : NeighbourlyMap n) {f a : Fin n} (ha : a ≠ f) :
    ∃ i : Fin (n - 1), T.linkSeq f ((i : ℕ) + 1) = a := by
  obtain ⟨j, hj⟩ := T.exists_linkSeq_eq ha
  refine ⟨prevIdx j, ?_⟩
  rw [T.linkSeq_succ, T.linkSeq_prevIdx, hj]
  simp

/-- The label after the next edge: `u_{(i+1)+1} = σ_f u_{i+1}`. -/
theorem linkSeq_finRotate_succ {n : ℕ} (T : NeighbourlyMap n) (f : Fin n) (i : Fin (n - 1)) :
    T.linkSeq f ((finRotate (n - 1) i : ℕ) + 1) = T.linkPerm f (T.linkSeq f ((i : ℕ) + 1)) := by
  rw [T.linkSeq_succ, T.linkSeq_finRotate, T.linkSeq_succ]

variable {q : Fin 12 → Covec} (hG : GeneralPosition q)
variable {T : NeighbourlyMap 12} {m : MapData} (hg : Glue T m)
include hG hg

/-- **lem:onb** in the encoder's form: for `f ≠ a` and `u ∉ {f, a}` with `{f,a,u}` not a vertex,
`OnB(f,a;u) = 1` iff `P_{fau}` lies on the edge `E(f,a)`. -/
theorem onb_iff {f a u : Fin 12} (hfa : f ≠ a) (hfu : f ≠ u) (hau : a ≠ u)
    (hnot : {f, a, u} ∉ T.triples) :
    Spec.onb (bits q) m ((f : ℕ) + 1) ((a : ℕ) + 1) ((u : ℕ) + 1) = true ↔
      vertexPt q f a u ∈ T.edge q f a := by
  obtain ⟨z₀, z₁, hz, hlt, hends⟩ := hg.endPair_eq hfa
  have hz₀ : {f, a, z₀} ∈ T.triples := by
    have : z₀ ∈ T.ends f a := by rw [hends]; exact Finset.mem_insert_self _ _
    simpa [NeighbourlyMap.ends] using this
  have hz₁ : {f, a, z₁} ∈ T.triples := by
    have : z₁ ∈ T.ends f a := by
      rw [hends]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa [NeighbourlyMap.ends] using this
  obtain ⟨-, hfz₀, haz₀⟩ := ne_of_mem_triples hz₀
  obtain ⟨-, hfz₁, haz₁⟩ := ne_of_mem_triples hz₁
  have huz₀ : u ≠ z₀ := by rintro rfl; exact hnot hz₀
  have huz₁ : u ≠ z₁ := by rintro rfl; exact hnot hz₁
  have hz01 : z₀ ≠ z₁ := hlt.ne
  unfold Spec.onb
  rw [hz]
  dsimp only
  rw [ord_bits hG hfa hfz₀ hfu haz₀ hau (Ne.symm huz₀),
    ord_bits hG hfa hfz₁ hfu haz₁ hau (Ne.symm huz₁),
    onB_iff hG hfa ⟨Ne.symm hfz₀, Ne.symm haz₀⟩ ⟨Ne.symm hfz₁, Ne.symm haz₁⟩
      ⟨Ne.symm hfu, Ne.symm hau⟩ hz01 huz₀ huz₁, edge_eq_segment T q hends]
  have n0 := (vertexPt_ne hG hfa hfz₀ hfu haz₀ hau (Ne.symm huz₀))
  have n1 := (vertexPt_ne hG hfa hfz₁ hfu haz₁ hau (Ne.symm huz₁))
  constructor
  · exact fun h => openSegment_subset_segment ℝ _ _ h
  · intro h
    exact mem_openSegment_of_ne_left_right n0 n1 h

/-- **Layer B** (paper lem:B). -/
theorem layerB (hw : WeakRealization T q) : ∀ f a b, m.IsFace f → m.IsFace a → m.IsFace b →
    a ≠ f → b ≠ f → a < b → m.isReal f a b = false →
    ¬ (Spec.onb (bits q) m f a b = true ∧ Spec.onb (bits q) m f b a = true) := by
  intro f a b hf ha hb haf hbf hab hr
  obtain ⟨f, rfl⟩ := hg.exists_of_isFace hf
  obtain ⟨a, rfl⟩ := hg.exists_of_isFace ha
  obtain ⟨b, rfl⟩ := hg.exists_of_isFace hb
  have hfa : f ≠ a := fun e => haf (by rw [e])
  have hfb : f ≠ b := fun e => hbf (by rw [e])
  have hab' : a ≠ b := fun e => by rw [e] at hab; omega
  have hnot : {f, a, b} ∉ T.triples := by
    rw [← hg.isReal_iff hfa hfb hab', hr]; simp
  have hnot' : {f, b, a} ∉ T.triples := by
    rwa [Finset.pair_comm]
  rintro ⟨h1, h2⟩
  rw [onb_iff hG hg hfa hfb hab' hnot] at h1
  rw [onb_iff hG hg hfb hfa (Ne.symm hab') hnot', vertexPt_swap23] at h2
  obtain ⟨i, hi⟩ := edge_index T (Ne.symm hfa)
  obtain ⟨j, hj⟩ := edge_index T (Ne.symm hfb)
  have e1 := T.facePolygon_edgeSet_eq q f i
  have e2 := T.facePolygon_edgeSet_eq q f j
  rw [hi] at e1
  rw [hj] at e2
  have hij : i ≠ j := by rintro rfl; exact hab' (hi.symm.trans hj)
  rw [← e1] at h1
  rw [← e2] at h2
  rcases (hw.simple f).adj_of_mem hij h1 h2 with ⟨hji, -⟩ | ⟨hij', -⟩
  · apply hnot
    have := linkSeq_finRotate_succ T f i
    rw [← hji, hj, hi] at this
    rw [this]; exact T.mem_triples_linkPerm (Ne.symm hfa)
  · apply hnot'
    have := linkSeq_finRotate_succ T f j
    rw [← hij', hj, hi] at this
    rw [this]; exact T.mem_triples_linkPerm (Ne.symm hfb)

end K12.Necessity
