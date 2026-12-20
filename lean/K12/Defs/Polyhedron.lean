module

public import K12.Defs.Surface
/-!
# Theorem A in the article's terms

Theorem A (paper): *there is no closed embedded polyhedral surface in `ℝ³` consisting of twelve
simple planar polygonal disks with pairwise distinct supporting planes such that the
intersection of any two of them is a single common edge of both.*

This file transcribes the statement with the notions of def:polyhedron:

* a face is a **closed simple polygonal disk** (`PolygonalDisk`): the closed region bounded, in
  a plane, by a simple closed polygon of that plane, whose vertex list is arbitrary
  (consecutive collinear vertices are allowed);
* (documentation; not hypotheses) a **vertex** is a point lying in at least three faces
  (`IsVertex`);
* (documentation; not hypotheses) an **edge** of a face is a straight segment of the face
  boundary between successive vertices (`IsEdgeOf`): a segment `[a, b]`, `a ≠ b`, with vertices
  as ends, contained in the boundary of the face, with no vertex strictly between `a` and `b`;
* the union of the faces is a **surface without boundary** (`IsSurface`): every point has a
  neighbourhood in it homeomorphic to the plane. The union is automatically compact
  (`PolyhedralSurface.isCompact_carrier`), so it is a closed surface;
* (H3) the supporting planes are pairwise distinct, and (H1) for a neighbourly surface: any two
  faces meet in a single common edge of both. This is transcribed in its weakest form
  (`PolyhedralSurface.inter`): for `f ≠ g`, `F^f ∩ F^g` is a non-degenerate segment `[a, b]` lying
  on the boundaries of both faces. Nothing is assumed about vertices: neither that `a` and `b`
  are vertices nor that no vertex lies strictly between them. Both readings of "a single common
  edge of both" imply this form — the article's proof of Theorem A ("a single common edge, that
  is, a side of both") and the reading through def:polyhedron's edges
  (`PolyhedralSurface.inter_of_isEdgeOf`). As in the article, that no third face passes through
  the open common segment is derived from the surface property
  (`PolyhedralSurface.notMem_third`).

The maximality of faces and the regular cell decomposition of def:polyhedron are not assumed
(the article's proof of Theorem A shows that they are automatic; omitting them only strengthens
the statement), nor are connectedness and orientability.

`K12.theoremA_article` (`K12/TheoremAArticle.lean`) proves `¬ Nonempty PolyhedralSurface12` from
Proposition B, through `PolyhedralSurface.toSurfaceN` and `K12.theoremA`.
-/

@[expose] public section

noncomputable section

namespace K12

/-- **A closed simple polygonal disk in a plane** (paper: Theorem A, "simple planar polygonal
disk"; def:polyhedron, "a closed simple polygonal disk"; (H2) "a simple polygon: one boundary
cycle, no holes"). It is given by a plane `H` of `ℝ³` and a simple closed polygon in `H`; the disk
is the closed region the polygon bounds in `H`. The vertex list is arbitrary: consecutive
collinear vertices (straight angles) are allowed. -/
structure PolygonalDisk where
  /-- Number of listed vertices. -/
  nv : ℕ
  /-- The boundary polygon, as a cyclic vertex list (not necessarily minimal). -/
  poly : _root_.Polygon Pt nv
  /-- The supporting plane. -/
  plane : AffineSubspace ℝ Pt
  plane_finrank : Module.finrank ℝ plane.direction = 2
  mem_plane : ∀ i, poly i ∈ plane
  /-- The boundary polygon is simple (Tau Ceti `Polygon.IsSimple`). -/
  simple : poly.IsSimple ℝ

namespace PolygonalDisk

/-- The disk as a point set: the closed region bounded by the polygon in the plane. -/
def carrier (D : PolygonalDisk) : Set Pt := regionIn D.plane (D.poly.boundary ℝ)

/-- The boundary of the disk as a point set (the union of the polygon's segments). -/
def rim (D : PolygonalDisk) : Set Pt := D.poly.boundary ℝ

end PolygonalDisk

/-- **A surface without boundary** (paper: def:polyhedron "closed surface"; Theorem A "closed
embedded … surface"): a subset of `ℝ³` in which every point has a neighbourhood homeomorphic to
the plane. (Compactness, the other half of "closed", is automatic for a finite union of
polygonal disks: `PolyhedralSurface.isCompact_carrier`.) -/
def IsSurface (S : Set Pt) : Prop :=
  ∀ x ∈ S, ∃ U : Set Pt, IsOpen U ∧ x ∈ U ∧ Nonempty (↥(U ∩ S) ≃ₜ EuclideanSpace ℝ (Fin 2))

section VertexEdge

variable {n : ℕ} (F : Fin n → PolygonalDisk)

/-- **Vertex** (paper: def:polyhedron): a point lying in at least three faces. Not used in the
hypotheses of `PolyhedralSurface`. -/
def IsVertex (x : Pt) : Prop :=
  ∃ f g h : Fin n, f ≠ g ∧ f ≠ h ∧ g ≠ h ∧
    x ∈ (F f).carrier ∧ x ∈ (F g).carrier ∧ x ∈ (F h).carrier

/-- **Edge of a face** (paper: def:polyhedron, "the edges are the straight segments of the face
boundaries between successive vertices"): the segment `[a, b]` is an edge of face `f` when
`a ≠ b` are vertices, the segment lies on the boundary of `F^f`, and no point strictly between
`a` and `b` is a vertex. Kept for documentation: this reading of "a single common edge of both"
implies `PolyhedralSurface.inter` (`PolyhedralSurface.inter_of_isEdgeOf`). -/
def IsEdgeOf (f : Fin n) (a b : Pt) : Prop :=
  a ≠ b ∧ IsVertex F a ∧ IsVertex F b ∧ segment ℝ a b ⊆ (F f).rim ∧
    ∀ x ∈ openSegment ℝ a b, ¬ IsVertex F x

end VertexEdge

/-- **The surfaces of Theorem A with `n` faces** (paper: Theorem A; def:polyhedron; (H1)–(H3)):
`n` closed simple polygonal disks with pairwise distinct supporting planes, whose union is a
closed surface, such that any two of them meet in a single common edge of both — in the weak
form: a non-degenerate segment on the boundaries of both (see the module docstring). -/
structure PolyhedralSurface (n : ℕ) where
  /-- The faces. -/
  face : Fin n → PolygonalDisk
  /-- (H3) pairwise distinct supporting planes. -/
  plane_ne : ∀ f g, f ≠ g → (face f).plane ≠ (face g).plane
  /-- The union of the faces is a surface without boundary. -/
  isSurface : IsSurface (⋃ f, (face f).carrier)
  /-- (H1), neighbourly: the intersection of any two faces is a single common edge of both,
  read weakly: a non-degenerate segment lying on the boundaries of both faces. -/
  inter : ∀ f g, f ≠ g → ∃ a b, a ≠ b ∧ segment ℝ a b ⊆ (face f).rim ∧
    segment ℝ a b ⊆ (face g).rim ∧ (face f).carrier ∩ (face g).carrier = segment ℝ a b

/-- The surfaces of Theorem A: twelve faces. -/
abbrev PolyhedralSurface12 := PolyhedralSurface 12

namespace PolyhedralSurface

variable {n : ℕ} (S : PolyhedralSurface n)

/-- The union of the faces. -/
def carrier : Set Pt := ⋃ f, (S.face f).carrier

end PolyhedralSurface

end K12

end

end
