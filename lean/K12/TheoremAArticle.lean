import K12.TheoremA
import K12.Polyhedron.Edges
import K12.Polyhedron.Minimal
/-!
# Theorem A in the article's terms

A surface as in the article's Theorem A (`PolyhedralSurface n`, `K12/Defs/Polyhedron.lean`)
gives the `n` polygons of `SurfaceN n` (`PolyhedralSurface.toSurfaceN`):

* each face polygon is replaced by a minimal presentation of its rim (`Polygon.exists_minimal`;
  one such presentation is chosen), which bounds the same region in the same plane;
* by the surface property, no third face meets the open common segment of two faces
  (`notMem_third`), so it contains no vertex (`exists_inter`);
* `inter`: for `f ≠ g`, `F^f ∩ F^g` is a side of both minimal polygons
  (`MinPres.exists_edgeSet_eq_inter`);
* `closed`: every side of a minimal polygon lies in another face, of which it is again a side
  (`MinPres.exists_side_subset`, `MinPres.edgeSet_eq_inter`).

Hence `K12.theoremA_article`: Theorem A, conditional on Proposition B, as stated in the article.
-/

noncomputable section

namespace K12

namespace PolyhedralSurface

variable {n : ℕ} (S : PolyhedralSurface n)

theorem exists_minPres (f : Fin n) : ∃ (m : ℕ) (q : _root_.Polygon Pt m), S.MinPres f q := by
  obtain ⟨m, q, h1, h2, h3, h4⟩ :=
    Polygon.exists_minimal (S.face f).simple (S.face f).mem_plane
  exact ⟨m, q, ⟨h1, h2, h3, h4⟩⟩

/-- Number of vertices of the chosen minimal presentation of face `f`. -/
def minNv (f : Fin n) : ℕ := (S.exists_minPres f).choose

/-- The chosen minimal presentation of the rim of face `f`. -/
def minPoly (f : Fin n) : _root_.Polygon Pt (S.minNv f) :=
  (S.exists_minPres f).choose_spec.choose

theorem minPres (f : Fin n) : S.MinPres f (S.minPoly f) :=
  (S.exists_minPres f).choose_spec.choose_spec

theorem regionIn_minPoly (f : Fin n) :
    regionIn (S.face f).plane ((S.minPoly f).boundary ℝ) = (S.face f).carrier := by
  rw [(S.minPres f).boundary_eq]
  rfl

/-- **A surface as in Theorem A gives an element of `SurfaceN`** (BLUEPRINT, "From the article's
statement to `Surface12`"). -/
def toSurfaceN : SurfaceN n where
  nv := S.minNv
  poly := S.minPoly
  plane f := (S.face f).plane
  plane_finrank f := (S.face f).plane_finrank
  mem_plane f := (S.minPres f).mem_plane
  simple f := (S.minPres f).simple
  minimal f := (S.minPres f).minimal
  plane_ne := S.plane_ne
  inter f g hfg := by
    obtain ⟨i, hi⟩ := (S.minPres f).exists_edgeSet_eq_inter (Ne.symm hfg)
    obtain ⟨j, hj⟩ := (S.minPres g).exists_edgeSet_eq_inter hfg
    refine ⟨i, j, ?_, ?_⟩
    · rw [S.regionIn_minPoly, S.regionIn_minPoly]
      exact hi.symm
    · rw [hi, hj, Set.inter_comm]
  closed f i := by
    obtain ⟨g, hgf, hsub⟩ := (S.minPres f).exists_side_subset i
    have he := (S.minPres f).edgeSet_eq_inter hgf hsub
    obtain ⟨j, hj⟩ := (S.minPres g).exists_edgeSet_eq_inter (Ne.symm hgf)
    exact ⟨g, hgf, j, by rw [hj, he, Set.inter_comm]⟩

end PolyhedralSurface

/-- **Theorem A** (paper: Theorem A), conditional on Proposition B, in the article's terms: there
is no closed embedded polyhedral surface in `ℝ³` consisting of twelve simple planar polygonal
disks with pairwise distinct supporting planes such that the intersection of any two of them is
a single common edge of both (`K12.PolyhedralSurface12`, `K12/Defs/Polyhedron.lean`). -/
theorem theoremA_article (hB : PropB) : ¬ Nonempty PolyhedralSurface12 :=
  fun ⟨S⟩ => theoremA hB ⟨S.toSurfaceN⟩

end K12

end
