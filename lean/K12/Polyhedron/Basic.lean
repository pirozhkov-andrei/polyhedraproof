module

public import K12.Defs.Polyhedron
public import K12.Polygon.Local
/-!
# Basic facts about the surfaces of Theorem A

Faces are compact subsets of their planes containing their rims; the surface is compact
(`PolyhedralSurface.isCompact_carrier`); the reading of (H1) through `IsEdgeOf` implies `inter`
(`PolyhedralSurface.inter_of_isEdgeOf`).
-/

@[expose] public section

noncomputable section

namespace K12

open Set

namespace PolygonalDisk

variable (D : PolygonalDisk)

theorem carrier_eq : D.carrier = D.poly.regionIn D.plane := rfl

theorem isCompact_carrier : IsCompact D.carrier :=
  Polygon.isCompact_regionIn D.plane_finrank D.mem_plane

theorem isClosed_carrier : IsClosed D.carrier := D.isCompact_carrier.isClosed

theorem carrier_subset_plane : D.carrier ⊆ D.plane := regionIn_subset _ _

theorem rim_subset_carrier : D.rim ⊆ D.carrier :=
  Polygon.boundary_subset_regionIn D.mem_plane

theorem rim_subset_plane : D.rim ⊆ D.plane :=
  D.rim_subset_carrier.trans D.carrier_subset_plane

end PolygonalDisk

namespace PolyhedralSurface

variable {n : ℕ} (S : PolyhedralSurface n)

/-- The surface is compact (so `IsSurface` makes it a closed surface). -/
theorem isCompact_carrier : IsCompact S.carrier :=
  isCompact_iUnion fun f => (S.face f).isCompact_carrier

theorem isClosed_carrier : IsClosed S.carrier := S.isCompact_carrier.isClosed

/-- **The reading of "a single common edge of both" through def:polyhedron's edges implies
`inter`**: if `F^f ∩ F^g = [a, b]` is an edge of `f` and of `g` (`IsEdgeOf`: vertex ends, no
vertex inside), then it is a non-degenerate segment on both rims. -/
theorem inter_of_isEdgeOf {F : Fin n → PolygonalDisk} {f g : Fin n} {a b : Pt}
    (hf : IsEdgeOf F f a b) (hg : IsEdgeOf F g a b)
    (he : (F f).carrier ∩ (F g).carrier = segment ℝ a b) :
    a ≠ b ∧ segment ℝ a b ⊆ (F f).rim ∧ segment ℝ a b ⊆ (F g).rim ∧
      (F f).carrier ∩ (F g).carrier = segment ℝ a b :=
  ⟨hf.1, hf.2.2.2.1, hg.2.2.2.1, he⟩

/-- A point in three distinct faces is a vertex. -/
theorem isVertex_of_mem {f g h : Fin n} (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) {x : Pt}
    (hf : x ∈ (S.face f).carrier) (hg : x ∈ (S.face g).carrier) (hh : x ∈ (S.face h).carrier) :
    IsVertex S.face x :=
  ⟨f, g, h, hfg, hfh, hgh, hf, hg, hh⟩

end PolyhedralSurface

end K12

end

end
