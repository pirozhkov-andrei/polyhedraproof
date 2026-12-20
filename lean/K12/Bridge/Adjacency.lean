module

public import K12.Bridge.LinkSeq
/-!
# Cyclic adjacency (paper: lem:adjacency)

For any neighbourly map `T` and covectors `q`: edge `m` of the face polygon of `f` is
`E(f, u_{m+1})` (`facePolygon_edgeSet_eq`). Nothing about realizations is assumed; the link
facts used are in `K12/Bridge/LinkSeq.lean`.
-/

@[expose] public section

noncomputable section

namespace K12

open Polygon Set

namespace NeighbourlyMap

variable {n : ℕ} (T : NeighbourlyMap n)

/-- **lem:adjacency**: edge `m` of the face polygon of `f` is `E(f, u_{m+1})`. -/
theorem facePolygon_edgeSet_eq (q : Fin n → Covec) (f : Fin n) (m : Fin (n - 1)) :
    (T.facePolygon q f).edgeSet ℝ m = T.edge q f (T.linkSeq f ((m : ℕ) + 1)) := by
  have hx : T.linkSeq f (m + 1) ≠ f := T.linkSeq_ne f _
  have h1 : T.linkPerm f (T.linkSeq f (m + 1)) = T.linkSeq f (m + 1 + 1) :=
    (T.linkSeq_succ f _).symm
  have h2 : (T.linkPerm f)⁻¹ (T.linkSeq f (m + 1)) = T.linkSeq f m := by
    rw [T.linkSeq_succ]
    simp
  have hr1 : T.linkSeq f (finRotate (n - 1) m) = T.linkSeq f (m + 1) := by
    rw [Bridge.val_finRotate, T.linkSeq_mod]
  have hr2 : T.linkSeq f ((finRotate (n - 1) m : ℕ) + 1) = T.linkSeq f (m + 1 + 1) := by
    rw [Bridge.val_finRotate, ← T.linkSeq_mod f ((m + 1) % (n - 1) + 1), Nat.mod_add_mod,
      T.linkSeq_mod]
  rw [edge, T.ends_eq hx, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, convexHull_pair, edgeSet, affineSegment_eq_segment, h1, h2]
  change segment ℝ (vertexPt q f (T.linkSeq f m) (T.linkSeq f (m + 1)))
    (vertexPt q f (T.linkSeq f (finRotate (n - 1) m))
      (T.linkSeq f ((finRotate (n - 1) m : ℕ) + 1))) = _
  rw [hr1, hr2, vertexPt_swap23 q f (T.linkSeq f m) (T.linkSeq f (m + 1)), segment_symm]

end NeighbourlyMap

end K12

end

end
