module

public import K12.Polyhedron.Straight
public import K12.Bridge.PolygonFacts
/-!
# Minimal vertex lists (BLUEPRINT step 2)

Every simple polygon of `ℝ³` has a presentation without straight angles with the same point set
(`Polygon.exists_minimal`): delete a vertex whose neighbours are collinear with it and repeat.

* At a straight angle of a simple polygon the vertex lies between its neighbours
  (`Polygon.IsSimple.wbtw_of_collinear`), so the polygon is obtained from the polygon without
  that vertex by subdividing an edge (Tau Ceti `Polygon.insertVertex`,
  `Polygon.boundary_insertVertex_edgePath`).
* Undoing a subdivision keeps a polygon simple (`Polygon.IsSimple.of_insertVertex`).
-/

@[expose] public section

noncomputable section

namespace K12

open Set

namespace Minimal

variable {n : ℕ}

/-- **Undoing a subdivision keeps a polygon simple.** -/
theorem _root_.Polygon.IsSimple.of_insertVertex {P' : _root_.Polygon Pt n} {i : Fin n} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hp : (P'.insertVertex i (P'.edgePath ℝ i s)).IsSimple ℝ) :
    P'.IsSimple ℝ := by
  set c := P'.edgePath ℝ i s with hcdef
  set Q := P'.insertVertex i c with hQdef
  have hvert : ∀ j, Q (i.succ.succAbove j) = P' j := fun j =>
    Polygon.insertVertex_apply_succAbove P' i c j
  have hrot : ∀ j, j ≠ i →
      finRotate (n + 1) (i.succ.succAbove j) = i.succ.succAbove (finRotate n j) :=
    fun j hj => Fin.finRotate_succ_succAbove_of_ne hj
  have hE : ∀ j, j ≠ i → P'.edgeSet ℝ j = Q.edgeSet ℝ (i.succ.succAbove j) := fun j hj =>
    (Polygon.edgeSet_insertVertex_succAbove P' i c hj).symm
  have hEi : P'.edgeSet ℝ i = Q.edgeSet ℝ i.castSucc ∪ Q.edgeSet ℝ i.succ := by
    rw [hQdef, Polygon.edgeSet_insertVertex_castSucc_self, Polygon.edgeSet_insertVertex_succ_self]
    exact Polygon.edgeSet_eq_affineSegment_union P' i hs
  have hcs : i.succ.succAbove i = i.castSucc := Fin.succAbove_succ_self i
  have hrc : finRotate (n + 1) i.castSucc = i.succ := Fin.finRotate_castSucc i
  have hrs : finRotate (n + 1) i.succ = i.succ.succAbove (finRotate n i) :=
    Fin.finRotate_succ_eq_succ_succAbove i
  have hQc : Q i.castSucc = P' i := Polygon.insertVertex_apply_castSucc_self P' i c
  have hQs : Q i.succ = c := Polygon.insertVertex_apply_succ_self P' i c
  have hnd := hp.hasNondegenerateEdges
  have hinj : Function.Injective (i.succ.succAbove) := Fin.succAbove_right_injective
  -- the case of the subdivided edge and another edge
  have key : ∀ j', j' ≠ i → ∀ {x : Pt}, x ∈ P'.edgeSet ℝ i → x ∈ P'.edgeSet ℝ j' →
      (j' = finRotate n i ∧ x = P' j') ∨ (i = finRotate n j' ∧ x = P' i) := by
    intro j' hj' x hx hx'
    rw [hE j' hj'] at hx'
    rw [hEi] at hx
    have hne1 : i.succ.succAbove j' ≠ i.castSucc := by
      rw [← hcs]; exact hinj.ne hj'
    have hne2 : i.succ.succAbove j' ≠ i.succ := Fin.succAbove_ne _ _
    rcases hx with hx | hx
    · rcases hp.eq_vertex_of_mem_edgeSet hne1.symm hx hx' with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [hrc] at h1; exact absurd h1 hne2
      · rw [hrot j' hj', ← hcs] at h1
        exact Or.inr ⟨hinj h1, by rw [h2, hQc]⟩
    · rcases hp.eq_vertex_of_mem_edgeSet hne2.symm hx hx' with ⟨h1, h2⟩ | ⟨h1, -⟩
      · rw [hrs] at h1
        have := hinj h1
        exact Or.inl ⟨this, by rw [h2, hvert]⟩
      · rw [hrot j' hj'] at h1
        exact absurd h1.symm (Fin.succAbove_ne _ _)
  refine ⟨fun j => ?_, fun j j' x hjj' hx hx' => ?_⟩
  · by_cases hj : j = i
    · subst hj
      intro h
      have hc : c = P' j := by
        rw [hcdef, Polygon.edgePath, h, AffineMap.lineMap_same, AffineMap.const_apply]
      apply hnd j.castSucc
      rw [hrc, hQc, hQs, hc]
    · have := hnd (i.succ.succAbove j)
      rwa [hrot j hj, hvert, hvert] at this
  · by_cases hj : j = i
    · subst hj
      have hj' : j' ≠ j := Ne.symm hjj'
      exact key j' hj' hx hx'
    by_cases hj' : j' = i
    · subst hj'
      exact (key j hj hx' hx).symm
    rw [hE j hj] at hx
    rw [hE j' hj'] at hx'
    rcases hp.eq_vertex_of_mem_edgeSet (hinj.ne hjj') hx hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hrot j hj] at h1
      exact Or.inl ⟨hinj h1, by rw [h2, hvert]⟩
    · rw [hrot j' hj'] at h1
      exact Or.inr ⟨hinj h1, by rw [h2, hvert]⟩

variable {m : ℕ} {p : _root_.Polygon Pt m}

/-- At a straight angle of a simple polygon, the vertex lies between its two neighbours. -/
theorem _root_.Polygon.IsSimple.wbtw_of_collinear (hs : p.IsSimple ℝ) (k : Fin m)
    (hcol : Collinear ℝ ({p (prevIdx k), p k, p (nextIdx k)} : Set Pt)) :
    Wbtw ℝ (p (prevIdx k)) (p k) (p (nextIdx k)) := by
  have h3 := hs.three_le_of_fin k
  set k' := prevIdx k with hk'def
  have hk'k : finRotate m k' = k := Planar.finRotate_prevIdx k
  have hne : k' ≠ k := by
    intro h
    exact Bridge.finRotate_ne_self (by omega) k' (hk'k.trans h.symm)
  have hne' : k' ≠ finRotate m k := by
    intro h
    exact Bridge.finRotate_finRotate_ne h3 k' (by rw [hk'k]; exact h.symm)
  have hE1 : p.edgeSet ℝ k' = affineSegment ℝ (p k') (p k) := by
    rw [Polygon.edgeSet, hk'k]
  have hE2 : p.edgeSet ℝ k = affineSegment ℝ (p k) (p (finRotate m k)) := rfl
  have hnd1 : p k' ≠ p k := by
    have := hs.hasNondegenerateEdges k'
    rwa [hk'k] at this
  have hnd2 : p k ≠ p (finRotate m k) := hs.hasNondegenerateEdges k
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact h
  · -- `p (next k)` would lie on the edge before `k`
    have hb1 : p (finRotate m k) ∈ p.edgeSet ℝ k' := by
      rw [hE1, affineSegment_comm]; exact h
    have hb2 : p (finRotate m k) ∈ p.edgeSet ℝ k := by
      rw [hE2]; exact right_mem_affineSegment _ _ _
    rcases hs.eq_vertex_of_mem_edgeSet hne hb1 hb2 with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2.symm hnd2
    · exact absurd h1 hne'
  · -- `p (prev k)` would lie on the edge after `k`
    have ha1 : p k' ∈ p.edgeSet ℝ k' := by
      rw [hE1]; exact left_mem_affineSegment _ _ _
    have ha2 : p k' ∈ p.edgeSet ℝ k := by
      rw [hE2, affineSegment_comm]; exact h
    rcases hs.eq_vertex_of_mem_edgeSet hne ha1 ha2 with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2 hnd1
    · exact absurd h1 hne'

theorem polygon_ext {a b : _root_.Polygon Pt m} (h : a.vertices = b.vertices) : a = b := by
  cases a; cases b; cases h; rfl

/-- Deleting a straight vertex other than vertex `0`. -/
theorem exists_delete_of_ne_zero {p : _root_.Polygon Pt (n + 1)} (hs : p.IsSimple ℝ)
    {k : Fin (n + 1)} (hk0 : k ≠ 0)
    (hcol : Collinear ℝ ({p (prevIdx k), p k, p (nextIdx k)} : Set Pt)) :
    ∃ p' : _root_.Polygon Pt n, p'.IsSimple ℝ ∧ p'.boundary ℝ = p.boundary ℝ ∧
      ∀ j, ∃ j', p' j = p j' := by
  set i := k.pred hk0 with hidef
  have hki : k = i.succ := (Fin.succ_pred k hk0).symm
  set P' : _root_.Polygon Pt n := ⟨Fin.removeNth k p.vertices⟩ with hP'def
  have hP : P'.insertVertex i (p k) = p := by
    apply polygon_ext
    rw [Polygon.insertVertex_vertices, ← hki, hP'def]
    exact Fin.insertNth_self_removeNth k p.vertices
  have hwb := hs.wbtw_of_collinear k hcol
  have hprev : prevIdx k = i.castSucc := by
    rw [hki]; exact Fin.finRotate_symm_succ i
  have ha : P' i = p (prevIdx k) := by
    rw [hprev, ← Polygon.insertVertex_apply_castSucc_self P' i (p k), hP]
  have hb : P' (finRotate n i) = p (nextIdx k) := by
    rw [nextIdx, hki, ← Polygon.insertVertex_apply_finRotate_succ_self P' i (p k), hP, ← hki]
  obtain ⟨s, hs01, hsk⟩ : p k ∈ affineSegment ℝ (P' i) (P' (finRotate n i)) := by
    rw [ha, hb]; exact hwb
  have hc : P'.edgePath ℝ i s = p k := hsk
  rw [← hc] at hP
  refine ⟨P', ?_, ?_, fun j => ⟨k.succAbove j, rfl⟩⟩
  · exact Polygon.IsSimple.of_insertVertex hs01 (hP ▸ hs)
  · rw [← Polygon.boundary_insertVertex_edgePath P' i hs01]
    exact congrArg (fun r : _root_.Polygon Pt (n + 1) => r.boundary ℝ) hP

/-- Deleting a straight vertex. -/
theorem exists_delete (hs : p.IsSimple ℝ) (k : Fin m)
    (hcol : Collinear ℝ ({p (prevIdx k), p k, p (nextIdx k)} : Set Pt)) :
    ∃ m' < m, ∃ p' : _root_.Polygon Pt m', p'.IsSimple ℝ ∧ p'.boundary ℝ = p.boundary ℝ ∧
      ∀ j, ∃ j', p' j = p j' := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := k.pos; omega⟩
  by_cases hk0 : k = 0
  swap
  · obtain ⟨p', h1, h2, h3⟩ := exists_delete_of_ne_zero hs hk0 hcol
    exact ⟨n, by omega, p', h1, h2, h3⟩
  · -- rotate so that the straight vertex is not vertex `0`
    have h3 := hs.three_le_of_fin k
    set j := prevIdx k with hjdef
    have hjk : finRotate (n + 1) j = k := Planar.finRotate_prevIdx k
    have hj0 : j ≠ 0 := by
      intro h
      exact Bridge.finRotate_ne_self (by omega) j (hjk.trans (hk0.trans h.symm))
    have hcol' : Collinear ℝ
        ({p.rotate (prevIdx j), p.rotate j, p.rotate (nextIdx j)} : Set Pt) := by
      rw [Polygon.rotate_apply, Polygon.rotate_apply, Polygon.rotate_apply,
        Planar.finRotate_prevIdx, show nextIdx j = k from hjk, hjk]
      exact hcol
    obtain ⟨p', h1, h2, h3⟩ :=
      exists_delete_of_ne_zero ((Polygon.isSimple_rotate_iff p).mpr hs) hj0 hcol'
    refine ⟨n, by omega, p', h1, h2.trans (Polygon.boundary_rotate p), fun i => ?_⟩
    obtain ⟨i', hi'⟩ := h3 i
    exact ⟨finRotate (n + 1) i', by rw [hi', Polygon.rotate_apply]⟩

end Minimal

/-- **Minimal vertex lists** (BLUEPRINT step 2): every simple polygon lying in an affine subspace
`H` has a presentation without straight angles, with the same point set, also in `H`. -/
theorem _root_.Polygon.exists_minimal {m : ℕ} {p : _root_.Polygon Pt m}
    {H : AffineSubspace ℝ Pt} (hs : p.IsSimple ℝ) (hmem : ∀ i, p i ∈ H) :
    ∃ (m' : ℕ) (q : _root_.Polygon Pt m'), q.IsSimple ℝ ∧ q.HasNoStraightAngles ∧
      q.boundary ℝ = p.boundary ℝ ∧ ∀ i, q i ∈ H := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hns : p.HasNoStraightAngles
    · exact ⟨m, p, hs, hns, rfl, hmem⟩
    · simp only [Polygon.HasNoStraightAngles, not_forall, not_not] at hns
      obtain ⟨k, hk⟩ := hns
      obtain ⟨m', hm', p', hs', hb, hv⟩ := Minimal.exists_delete hs k hk
      obtain ⟨m'', q, h1, h2, h3, h4⟩ := ih m' hm' hs' (fun j => by
        obtain ⟨j', h⟩ := hv j
        rw [h]; exact hmem j')
      exact ⟨m'', q, h1, h2, h3.trans hb, h4⟩

end K12

end

end
