module

public import K12.Polyhedron.Manifold
public import K12.Polyhedron.Third
public import K12.Polyhedron.Straight
public import K12.Bridge.Planes
/-!
# Edges of a surface of Theorem A are the sides of the minimal face polygons (BLUEPRINT steps 4–5)

For `S : PolyhedralSurface n`, write `F^f` for the faces, `P_f` for their rims and
`E_fg = F^f ∩ F^g` (`f ≠ g`), a non-degenerate segment on both rims (`PolyhedralSurface.inter`)
whose open part contains no vertex, by the surface property (`PolyhedralSurface.exists_inter`,
`K12/Polyhedron/Third.lean`).

* `not_isVertex_of_straight` (BLUEPRINT step 4, *three germs on a line*): where the rim of a face
  is locally contained in a line, there is no vertex. If `w` were in `F^f, F^g, F^h`, the
  segments `E_fg, E_fh` would run along that line, which then lies in both planes `H_g ≠ H_h`
  (H3), so `E_gh` runs along it too; two of the three segments overlap near `w`, and a point of
  the overlap lies in three faces although it is inside an edge.
* For a minimal presentation `q` of the rim of `F^f` (`MinPres`):
  - every side of `q` lies in some other face (`MinPres.exists_side_subset`, BLUEPRINT step 3:
    the open side contains no vertex and is connected, and each of its points lies in a second
    face by `exists_other_face`);
  - such a side is all of `E_fg` (`MinPres.edgeSet_eq_inter`, by the corner lemma);
  - every `E_fg` is a side of `q` (`MinPres.exists_edgeSet_eq_inter`, BLUEPRINT steps 5–6).
-/

@[expose] public section

noncomputable section

namespace K12

open Set Filter Topology

namespace PolyhedralSurface

variable {n : ℕ} (S : PolyhedralSurface n)

/-- A vertex lies in two faces other than any given face. -/
theorem exists_two_other {x : Pt} (hx : IsVertex S.face x) (f : Fin n) :
    ∃ g h : Fin n, g ≠ f ∧ h ≠ f ∧ g ≠ h ∧ x ∈ (S.face g).carrier ∧ x ∈ (S.face h).carrier := by
  obtain ⟨f₁, f₂, f₃, h12, h13, h23, x1, x2, x3⟩ := hx
  by_cases hf1 : f = f₁
  · subst hf1
    exact ⟨f₂, f₃, Ne.symm h12, Ne.symm h13, h23, x2, x3⟩
  by_cases hf2 : f = f₂
  · subst hf2
    exact ⟨f₁, f₃, h12, Ne.symm h23, h13, x1, x3⟩
  exact ⟨f₁, f₂, Ne.symm hf1, Ne.symm hf2, h12, x1, x2⟩

/-- If two distinct points `p, q` of `line[a, b]` lie in an affine subspace `H`, the whole line
does. -/
theorem line_subset_of_mem {a b p q : Pt} {H : AffineSubspace ℝ Pt} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) (hpH : p ∈ H) (hqH : q ∈ H) :
    (line[ℝ, a, b] : Set Pt) ⊆ H := by
  have hcol := collinear_insert_insert_of_mem_affineSpan_pair hp hq
  have ha : a ∈ line[ℝ, p, q] := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
  have hb : b ∈ line[ℝ, p, q] := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
  have h1 : line[ℝ, a, b] ≤ line[ℝ, p, q] := affineSpan_pair_le_of_mem_of_mem ha hb
  have h2 : line[ℝ, p, q] ≤ H := affineSpan_pair_le_of_mem_of_mem hpH hqH
  exact fun z hz => h2 (h1 hz)

/-- **Three germs on a line** (BLUEPRINT step 4; paper: proof of Theorem A, "a point in the
relative interior of a side lies in no third polygon"): where the rim of a face is locally
contained in a line, there is no vertex. The contradiction is a vertex inside an open common
segment, excluded by the surface property (`exists_inter`, from `notMem_third`). -/
theorem not_isVertex_of_straight {f : Fin n} {w : Pt} (hw : w ∈ (S.face f).rim) {a b : Pt}
    {U : Set Pt} (hU : U ∈ 𝓝 w) (hsub : U ∩ (S.face f).rim ⊆ line[ℝ, a, b]) :
    ¬ IsVertex S.face w := by
  intro hv
  obtain ⟨g, h, hgf, hhf, hgh, hwg, hwh⟩ := S.exists_two_other hv f
  have hwf : w ∈ (S.face f).carrier := (S.face f).rim_subset_carrier hw
  obtain ⟨p₁, q₁, h₁, r₁f, r₁g, v₁, e₁⟩ := S.exists_inter (Ne.symm hgf)
  obtain ⟨p₂, q₂, h₂, r₂f, r₂h, v₂, e₂⟩ := S.exists_inter (Ne.symm hhf)
  obtain ⟨p₃, q₃, h₃, r₃g, r₃h, -, e₃⟩ := S.exists_inter hgh
  have hw₁ : w ∈ segment ℝ p₁ q₁ := e₁ ▸ ⟨hwf, hwg⟩
  have hw₂ : w ∈ segment ℝ p₂ q₂ := e₂ ▸ ⟨hwf, hwh⟩
  have hw₃ : w ∈ segment ℝ p₃ q₃ := e₃ ▸ ⟨hwg, hwh⟩
  -- the segments on the rim of `f` run along the line
  have s₁ : segment ℝ p₁ q₁ ⊆ line[ℝ, a, b] :=
    Seg.segment_subset_of_nhds hw₁ hU fun z hz => hsub ⟨hz.1, r₁f hz.2⟩
  have s₂ : segment ℝ p₂ q₂ ⊆ line[ℝ, a, b] :=
    Seg.segment_subset_of_nhds hw₂ hU fun z hz => hsub ⟨hz.1, r₂f hz.2⟩
  have plane_of_rim : ∀ k : Fin n, ∀ {z : Pt}, z ∈ (S.face k).rim → z ∈ (S.face k).plane :=
    fun k z hz => (S.face k).rim_subset_plane hz
  -- the line lies in `H_g` and `H_h`
  have hLg : (line[ℝ, a, b] : Set Pt) ⊆ (S.face g).plane :=
    line_subset_of_mem h₁ (s₁ (left_mem_segment _ _ _)) (s₁ (right_mem_segment _ _ _))
      (plane_of_rim g (r₁g (left_mem_segment _ _ _)))
      (plane_of_rim g (r₁g (right_mem_segment _ _ _)))
  have hLh : (line[ℝ, a, b] : Set Pt) ⊆ (S.face h).plane :=
    line_subset_of_mem h₂ (s₂ (left_mem_segment _ _ _)) (s₂ (right_mem_segment _ _ _))
      (plane_of_rim h (r₂h (left_mem_segment _ _ _)))
      (plane_of_rim h (r₂h (right_mem_segment _ _ _)))
  -- the three segments are collinear
  set s := segment ℝ p₁ q₁ ∪ segment ℝ p₂ q₂ ∪ segment ℝ p₃ q₃ with hs
  have hsg : s ⊆ (S.face g).plane := by
    rintro z ((hz | hz) | hz)
    · exact plane_of_rim g (r₁g hz)
    · exact hLg (s₂ hz)
    · exact plane_of_rim g (r₃g hz)
  have hsh : s ⊆ (S.face h).plane := by
    rintro z ((hz | hz) | hz)
    · exact hLh (s₁ hz)
    · exact plane_of_rim h (r₂h hz)
    · exact plane_of_rim h (r₃h hz)
  have hcol : Collinear ℝ s :=
    collinear_of_subset_two_planes (S.face g).plane_finrank (S.face h).plane_finrank
      (S.plane_ne g h hgh) hsg hsh
  have in₁ : ∀ z ∈ segment ℝ p₁ q₁, z ∈ (S.face f).carrier ∧ z ∈ (S.face g).carrier :=
    fun z hz => by rw [← e₁] at hz; exact hz
  have in₂ : ∀ z ∈ segment ℝ p₂ q₂, z ∈ (S.face f).carrier ∧ z ∈ (S.face h).carrier :=
    fun z hz => by rw [← e₂] at hz; exact hz
  have in₃ : ∀ z ∈ segment ℝ p₃ q₃, z ∈ (S.face g).carrier ∧ z ∈ (S.face h).carrier :=
    fun z hz => by rw [← e₃] at hz; exact hz
  have hfg : f ≠ g := Ne.symm hgf
  have hfh : f ≠ h := Ne.symm hhf
  obtain ⟨y, hy⟩ := Seg.exists_two_openSegment hcol h₁ h₂ h₃ hw₁ hw₂ hw₃
    (fun z hz => Or.inl (Or.inl hz)) (fun z hz => Or.inl (Or.inr hz)) (fun z hz => Or.inr hz)
  have os := fun {p q : Pt} {z : Pt} (hz : z ∈ openSegment ℝ p q) =>
    openSegment_subset_segment ℝ p q hz
  rcases hy with ⟨ya, yb⟩ | ⟨ya, yb⟩ | ⟨ya, yb⟩
  · exact v₁ y ya (S.isVertex_of_mem hfg hfh hgh (in₁ y (os ya)).1 (in₁ y (os ya)).2
      (in₂ y (os yb)).2)
  · exact v₁ y ya (S.isVertex_of_mem hfg hfh hgh (in₁ y (os ya)).1 (in₁ y (os ya)).2
      (in₃ y (os yb)).2)
  · exact v₂ y ya (S.isVertex_of_mem hfg hfh hgh (in₂ y (os ya)).1 (in₃ y (os yb)).1
      (in₂ y (os ya)).2)

/-- A minimal presentation `q` of the rim of face `f`: a simple polygon without straight angles,
in the plane of `f`, with the rim as its point set. -/
structure MinPres (f : Fin n) {m : ℕ} (q : _root_.Polygon Pt m) : Prop where
  simple : q.IsSimple ℝ
  minimal : q.HasNoStraightAngles
  boundary_eq : q.boundary ℝ = (S.face f).rim
  mem_plane : ∀ i, q i ∈ (S.face f).plane

variable {S} {f : Fin n} {m : ℕ} {q : _root_.Polygon Pt m}

theorem MinPres.edgeSet_subset_rim (hq : S.MinPres f q) (i : Fin m) :
    q.edgeSet ℝ i ⊆ (S.face f).rim := by
  rw [← hq.boundary_eq]
  exact subset_iUnion (fun j => q.edgeSet ℝ j) i

theorem segment_subset_line (a b : Pt) : segment ℝ a b ⊆ line[ℝ, a, b] := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, -, rfl⟩
  exact AffineMap.lineMap_mem_affineSpan_pair t a b

/-- **Every side of a minimal face polygon lies in another face** (BLUEPRINT step 3). -/
theorem MinPres.exists_side_subset (hq : S.MinPres f q) (i : Fin m) :
    ∃ g, g ≠ f ∧ q.edgeSet ℝ i ⊆ (S.face g).carrier := by
  set O := openSegment ℝ (q i) (q (finRotate m i)) with hO
  have hOrim : O ⊆ (S.face f).rim := fun x hx => hq.edgeSet_subset_rim i
    (by rw [q.edgeSet_eq_segment]; exact openSegment_subset_segment _ _ _ hx)
  -- no vertex in the open side
  have hnv : ∀ x ∈ O, ¬ IsVertex S.face x := by
    intro x hx
    obtain ⟨U, hU, hUsub⟩ := hq.simple.exists_nhds_inter_boundary_subset_edgeSet i hx
    refine S.not_isVertex_of_straight (hOrim hx) hU (a := q i) (b := q (finRotate m i)) ?_
    rw [← hq.boundary_eq]
    intro z hz
    have := hUsub hz
    rw [q.edgeSet_eq_segment] at this
    exact segment_subset_line _ _ this
  -- a point of the open side and a second face through it
  have hx0 : q i + (1 / 2 : ℝ) • (q (finRotate m i) - q i) ∈ O :=
    Seg.mem_openSegment_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨g, hgf, hx0g⟩ := S.exists_other_face (hOrim hx0)
  set B : Set Pt := ⋃ k, ⋃ (_ : k ≠ f ∧ k ≠ g), (S.face k).carrier with hB
  have hBc : IsClosed B :=
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
      (S.face k).isClosed_carrier
  have hcover : O ⊆ (S.face g).carrier ∪ B := by
    intro x hx
    obtain ⟨k, hkf, hxk⟩ := S.exists_other_face (hOrim hx)
    by_cases hkg : k = g
    · exact Or.inl (hkg ▸ hxk)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k, ⟨hkf, hkg⟩, hxk⟩)
  have hdisj : O ∩ ((S.face g).carrier ∩ B) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxg, hxB⟩ => ?_
    obtain ⟨k, ⟨hkf, hkg⟩, hxk⟩ := mem_iUnion₂.mp hxB
    exact hnv x hx (S.isVertex_of_mem (Ne.symm hgf) (Ne.symm hkf) (Ne.symm hkg)
      ((S.face f).rim_subset_carrier (hOrim hx)) hxg hxk)
  have hpre : IsPreconnected O := (convex_openSegment _ _).isPreconnected
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre _ _ (S.face g).isClosed_carrier
      hBc hcover hdisj with h | h
  · refine ⟨g, hgf, ?_⟩
    rw [q.edgeSet_eq_segment, ← closure_openSegment]
    exact closure_minimal h (S.face g).isClosed_carrier
  · have hx0B := h hx0
    exact absurd (show q i + (1 / 2 : ℝ) • (q (finRotate m i) - q i) ∈ O ∩ ((S.face g).carrier ∩ B)
      from ⟨hx0, hx0g, hx0B⟩) (by rw [hdisj]; exact notMem_empty _)

/-- **A side of a minimal face polygon contained in `F^g` is all of `F^f ∩ F^g`.** -/
theorem MinPres.edgeSet_eq_inter (hq : S.MinPres f q) {i : Fin m} {g : Fin n} (hg : g ≠ f)
    (hsub : q.edgeSet ℝ i ⊆ (S.face g).carrier) :
    q.edgeSet ℝ i = (S.face f).carrier ∩ (S.face g).carrier := by
  obtain ⟨a, b, hab, haf, -, -, he⟩ := S.exists_inter (Ne.symm hg)
  have hsub' : q.edgeSet ℝ i ⊆ segment ℝ a b := by
    rw [← he]
    exact fun x hx => ⟨(S.face f).rim_subset_carrier (hq.edgeSet_subset_rim i hx), hsub hx⟩
  rw [← hq.boundary_eq] at haf
  have hend : ∀ k : Fin m, q k ∈ segment ℝ a b → q k = a ∨ q k = b := by
    intro k hk
    rw [← insert_endpoints_openSegment] at hk
    rcases hk with hk | hk | hk
    · exact Or.inl hk
    · exact Or.inr hk
    · exact absurd hk (hq.simple.notMem_openSegment hq.minimal k hab haf)
  have hne := hq.simple.hasNondegenerateEdges i
  rw [q.edgeSet_eq_segment] at hsub' ⊢
  rw [he]
  rcases hend i (hsub' (left_mem_segment _ _ _)) with h1 | h1 <;>
    rcases hend (finRotate m i) (hsub' (right_mem_segment _ _ _)) with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]
  · rw [h1, h2, segment_symm]
  · exact absurd (h1.trans h2.symm) hne

/-- **`F^f ∩ F^g` is a side of the minimal polygon of `f`** (BLUEPRINT steps 5–6). -/
theorem MinPres.exists_edgeSet_eq_inter (hq : S.MinPres f q) {g : Fin n} (hg : g ≠ f) :
    ∃ i, q.edgeSet ℝ i = (S.face f).carrier ∩ (S.face g).carrier := by
  obtain ⟨a, b, -, haf, -, hv, he⟩ := S.exists_inter (Ne.symm hg)
  have hy : a + (1 / 2 : ℝ) • (b - a) ∈ openSegment ℝ a b :=
    Seg.mem_openSegment_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  set y := a + (1 / 2 : ℝ) • (b - a)
  have hyE : y ∈ (S.face f).carrier ∩ (S.face g).carrier :=
    he ▸ openSegment_subset_segment _ _ _ hy
  have hyrim : y ∈ q.boundary ℝ := by
    rw [hq.boundary_eq]; exact haf (openSegment_subset_segment _ _ _ hy)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hyrim
  obtain ⟨g', hg'f, hsub⟩ := hq.exists_side_subset i
  have heq := hq.edgeSet_eq_inter hg'f hsub
  by_cases hgg : g' = g
  · exact ⟨i, hgg ▸ heq⟩
  · have hyg' : y ∈ (S.face g').carrier := by
      rw [heq] at hi; exact hi.2
    exact absurd (S.isVertex_of_mem (Ne.symm hg) (Ne.symm hg'f) (Ne.symm hgg) hyE.1 hyE.2 hyg')
      (hv y hy)

end PolyhedralSurface

end K12

end

end
