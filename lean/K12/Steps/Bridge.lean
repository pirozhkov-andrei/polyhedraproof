module

public import K12.Defs.Realization
public import K12.Defs.Surface
public import K12.Bridge.Realization

/-!
# From the polygons of Theorem A to a realization (paper: lem:trivalent,
lem:inducedmap, converse part of lem:bridge)

Route (see `K12/Defs/Surface.lean`): every corner of a face lies on two sides shared with two
different faces, so it lies in at least three faces; it lies in no fourth face (it would lie on
three sides of that face); hence the corner triples. A side of `f` is a side of exactly one other
face (if a side were shared by `f, g, h`, the other side of `f` at one of its ends, shared with some
`k`, would force three sides of `k` through that end). So each face has exactly `n - 1` sides, one
per other face, and the corner triples form a neighbourly map. At a corner the three normals are
independent (otherwise the three planes share a line through the corner, the two sides of `f` there
lie on it, and minimality or simplicity of `f` fails). The covectors of the `n` planes then satisfy
(R1)–(R4).
-/

@[expose] public section

noncomputable section

namespace K12

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

/-- **Surface → realization** (paper: lem:trivalent, lem:inducedmap, lem:bridge converse): the
supporting covectors of the `n ≥ 4` faces realize the map of corner triples. -/
theorem SurfaceN.exists_realization (S : SurfaceN n) (hn : 4 ≤ n) :
    ∃ (T : NeighbourlyMap n) (q : Fin n → Covec), IsRealization T q :=
  ⟨S.toMap hn, S.cov, S.isRealization_toMap hn⟩

/-- `Ends(i,j)` has exactly two elements for `i ≠ j` (paper: def:map (M1)). -/
theorem NeighbourlyMap.card_ends (T : NeighbourlyMap n) {i j : Fin n} (hij : i ≠ j) :
    (T.ends i j).card = 2 := by
  have h : T.ends i j = {T.linkPerm i j, (T.linkPerm i)⁻¹ j} := by
    rw [← Finset.coe_inj, T.coe_ends (Ne.symm hij)]
    simp
  rw [h, Finset.card_pair (T.linkPerm_inv_ne_apply (Ne.symm hij)).symm]

/-- The link traversal closes up after `n-1` steps and visits every other label once. -/
theorem NeighbourlyMap.linkSeq_bijOn (T : NeighbourlyMap n) (f : Fin n) :
    T.linkSeq f (n - 1) = T.linkSeq f 0 ∧
      Set.BijOn (fun m : Fin (n - 1) => T.linkSeq f m) Set.univ {x | x ≠ f} := by
  have hσ := T.linkPerm_isCycleOn f
  rw [NeighbourlyMap.setOf_ne_eq_coe] at hσ
  have hs : T.linkStart f ∈ Finset.univ.erase f := by simp [T.linkStart_ne f]
  have hcard : (Finset.univ.erase f).card = n - 1 := by simp
  have hmem : ∀ m : ℕ, T.linkSeq f m ≠ f := by
    intro m
    have := (hσ.1.mapsTo.iterate m) (Finset.mem_coe.mpr hs)
    unfold NeighbourlyMap.linkSeq
    rw [Equiv.Perm.iterate_eq_pow] at this
    simpa using this
  refine ⟨?_, fun m _ => hmem m, fun m₁ _ m₂ _ h => ?_, fun x hx => ?_⟩
  · unfold NeighbourlyMap.linkSeq
    rw [pow_zero, Equiv.Perm.one_apply]
    exact (hσ.pow_apply_eq hs).mpr (by rw [hcard])
  · have := (hσ.pow_apply_eq_pow_apply hs).mp h
    rw [hcard] at this
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this m₁.2 m₂.2)
  · obtain ⟨k, hk, hkx⟩ := hσ.exists_pow_eq hs (by simpa using hx)
    rw [hcard] at hk
    exact ⟨⟨k, hk⟩, Set.mem_univ _, hkx⟩

/-- **lem:adjacency**: edge `m` of the face polygon of `f` (from `P_{f,u_m,u_{m+1}}` to
`P_{f,u_{m+1},u_{m+2}}`) is `E(f,u_{m+1})`. -/
theorem NeighbourlyMap.facePolygon_edgeSet (f : Fin n) (m : Fin (n - 1)) :
    (T.facePolygon q f).edgeSet ℝ m = T.edge q f (T.linkSeq f ((m : ℕ) + 1)) :=
  T.facePolygon_edgeSet_eq q f m

end K12

end

end
