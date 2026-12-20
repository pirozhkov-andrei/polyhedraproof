module

public import K12.Defs.Polygon
/-!
# The objects of Theorem A

Theorem A (paper): *there is no closed embedded polyhedral surface in `ℝ³` consisting of twelve
simple planar polygonal disks with pairwise distinct supporting planes such that the
intersection of any two of them is a single common edge of both.*

`SurfaceN n` (with `Surface12 := SurfaceN 12`) transcribes the hypotheses as conditions on
`n` polygons, with no 2-manifold hypothesis:

* each face is a simple polygon (Tau Ceti `Polygon.IsSimple`) lying in a plane (an affine
  subspace of dimension 2), and the face itself is the closed region the polygon bounds in that
  plane (`regionIn`);
* vertex lists are minimal: no three consecutive vertices are collinear, so the *sides* (edges
  of the polygon between consecutive listed vertices) are the maximal straight pieces of the
  boundary;
* the supporting planes are pairwise distinct (H3);
* for `f ≠ g` the intersection of the two closed regions is a single segment that is a side of
  both (H1 for a neighbourly surface);
* every side of every polygon is a side of another polygon (the surface is closed, without
  boundary).

## From the article's statement to `Surface12` (formal)

The article's Theorem A is transcribed literally by `K12.PolyhedralSurface12`
(`K12/Defs/Polyhedron.lean`): twelve closed simple polygonal disks with arbitrary vertex lists,
pairwise distinct supporting planes, union a surface without boundary, any two meeting in a single
common edge of both, read weakly as a non-degenerate segment on both rims (no condition on
vertices). `PolyhedralSurface.toSurfaceN` (`K12/TheoremAArticle.lean`) builds a `SurfaceN` from
it, so `K12.theoremA_article` derives the article's statement from `K12.theoremA`. The derivation
(`lean/BLUEPRINT.md`, "From the article's statement to `Surface12`") replaces each polygon by a
minimal presentation of the same point set, uses the 2-manifold property to show that every rim
point lies in a second face and that no third face passes through the open common segment of two
faces, and identifies the common segments with the sides of the minimal polygons.

Conversely, the conditions of `SurfaceN` suffice for lem:inducedmap and for the converse part of
lem:bridge (`SurfaceN.exists_realization`). In particular, the fact that a side is shared
by *exactly* one other polygon is derived there, not assumed. No 2-manifold hypothesis is needed
here; it enters only in `PolyhedralSurface`.
-/

@[expose] public section

noncomputable section

namespace K12

/-- `n` polygons satisfying the hypotheses of Theorem A with `n` faces (see the module
docstring). -/
structure SurfaceN (n : ℕ) where
  /-- Number of vertices of the polygon of face `f`. -/
  nv : Fin n → ℕ
  /-- The polygon of face `f`, as a minimal cyclic vertex list. -/
  poly : (f : Fin n) → _root_.Polygon Pt (nv f)
  /-- The supporting plane of face `f`. -/
  plane : Fin n → AffineSubspace ℝ Pt
  plane_finrank : ∀ f, Module.finrank ℝ (plane f).direction = 2
  mem_plane : ∀ f i, poly f i ∈ plane f
  /-- Each face is a simple polygon. -/
  simple : ∀ f, (poly f).IsSimple ℝ
  /-- Vertex lists are minimal: no three consecutive vertices collinear. -/
  minimal : ∀ f, (poly f).HasNoStraightAngles
  /-- (H3) distinct faces have distinct supporting planes. -/
  plane_ne : ∀ f g, f ≠ g → plane f ≠ plane g
  /-- (H1) for neighbourly surfaces: the closed regions of two faces meet in a single segment
  that is a side of both. -/
  inter : ∀ f g, f ≠ g → ∃ i j,
    regionIn (plane f) ((poly f).boundary ℝ) ∩ regionIn (plane g) ((poly g).boundary ℝ) =
        (poly f).edgeSet ℝ i ∧
      (poly g).edgeSet ℝ j = (poly f).edgeSet ℝ i
  /-- Closedness: every side of every face is a side of another face. -/
  closed : ∀ f i, ∃ g, g ≠ f ∧ ∃ j, (poly g).edgeSet ℝ j = (poly f).edgeSet ℝ i

/-- The hypotheses of Theorem A: twelve faces. -/
abbrev Surface12 := SurfaceN 12

namespace SurfaceN

variable {n : ℕ} (S : SurfaceN n)

/-- The face `f` as a closed planar region. -/
def face (f : Fin n) : Set Pt := regionIn (S.plane f) ((S.poly f).boundary ℝ)

/-- The union of the faces. -/
def carrier : Set Pt := ⋃ f, S.face f

end SurfaceN

end K12

end

end
