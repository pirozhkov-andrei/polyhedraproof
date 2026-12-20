module

public import K12.Bridge.PolygonFacts
public import K12.Defs.Surface
public import K12.Defs.Map
/-!
# Sides and corners of the polygons of a `SurfaceN` (paper: lem:trivalent, lem:inducedmap)

For `S : SurfaceN n`:

* `IsSide f g i`: side `i` of the polygon of `f` is `F^f ∩ F^g` (the common side `E(f,g)`);
  for `g ≠ f` it exists (`inter`) and is unique (`isSide_unique`), and a side of `f` contained in
  `F^g` is that side (`isSide_iff_subset`);
* every side has an owner `g ≠ f` (`exists_owner`, from `closed`), and **only one**
  (`owner_unique`): a side shared by three faces `f, g, h` would force three sides of a fourth
  face `k` through one of its ends (the docstring of `K12/Steps/Bridge.lean`);
* hence `sideEquiv f : {g // g ≠ f} ≃ Fin (nv f)` and `nv f = n - 1`;
* corners: for distinct `f, a, b` the faces `F^f, F^a, F^b` have a common point iff `E(f,a)` and
  `E(f,b)` are consecutive sides of `f` (`corner_iff`), the point being their common vertex
  (`corner_eq`); no point lies in four faces (`not_mem_four`, paper: lem:trivalent);
* the triples of faces with a common point form a neighbourly map `S.toMap`
  (paper: lem:inducedmap).
-/

@[expose] public section

noncomputable section

namespace K12

open Polygon Set

namespace SurfaceN

variable {n : ℕ} (S : SurfaceN n)

/-! ### Faces, planes and sides -/

theorem face_subset_plane (f : Fin n) : S.face f ⊆ S.plane f := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem edgeSet_subset_plane (f : Fin n) (i : Fin (S.nv f)) :
    (S.poly f).edgeSet ℝ i ⊆ S.plane f := by
  rintro _ ⟨t, -, rfl⟩
  exact AffineMap.lineMap_mem _ (S.mem_plane f _) (S.mem_plane f _)

theorem edgeSet_subset_face (f : Fin n) (i : Fin (S.nv f)) :
    (S.poly f).edgeSet ℝ i ⊆ S.face f := by
  intro x hx
  have hxb : x ∈ (S.poly f).boundary ℝ := Set.mem_iUnion.mpr ⟨i, hx⟩
  exact ⟨⟨x, S.edgeSet_subset_plane f i hx⟩, TauCeti.subset_filledHull hxb, rfl⟩

/-- Side `i` of `f` is the common side `E(f,g) = F^f ∩ F^g`. -/
def IsSide (f g : Fin n) (i : Fin (S.nv f)) : Prop :=
  (S.poly f).edgeSet ℝ i = S.face f ∩ S.face g

variable {S}

theorem IsSide.subset_left {f g : Fin n} {i : Fin (S.nv f)} (h : S.IsSide f g i) :
    (S.poly f).edgeSet ℝ i ⊆ S.face g :=
  h ▸ Set.inter_subset_right

theorem IsSide.mem {f g : Fin n} {i : Fin (S.nv f)} (h : S.IsSide f g i) {x : Pt} :
    x ∈ (S.poly f).edgeSet ℝ i ↔ x ∈ S.face f ∧ x ∈ S.face g := by
  rw [h]; rfl

variable (S)

theorem exists_isSide {f g : Fin n} (h : f ≠ g) : ∃ i, S.IsSide f g i := by
  obtain ⟨i, j, h1, -⟩ := S.inter f g h
  exact ⟨i, h1.symm⟩

theorem isSide_unique {f g : Fin n} {i i' : Fin (S.nv f)} (hi : S.IsSide f g i)
    (hi' : S.IsSide f g i') : i = i' :=
  (S.simple f).edgeSet_injective (hi.trans hi'.symm)

/-- A side of `f` contained in `F^g` (`g ≠ f`) is the common side `E(f,g)`. -/
theorem isSide_iff_subset {f g : Fin n} (h : f ≠ g) (i : Fin (S.nv f)) :
    S.IsSide f g i ↔ (S.poly f).edgeSet ℝ i ⊆ S.face g := by
  refine ⟨IsSide.subset_left, fun hs => ?_⟩
  obtain ⟨i', hi'⟩ := S.exists_isSide h
  have : i = i' := (S.simple f).eq_of_edgeSet_subset
    (hi' ▸ Set.subset_inter (S.edgeSet_subset_face f i) hs)
  subst this
  exact hi'

/-- Every side of `f` is a common side with some other face (`closed`). -/
theorem exists_owner (f : Fin n) (i : Fin (S.nv f)) : ∃ g, g ≠ f ∧ S.IsSide f g i := by
  obtain ⟨g, hgf, j, hj⟩ := S.closed f i
  refine ⟨g, hgf, (S.isSide_iff_subset hgf.symm i).mpr ?_⟩
  rw [← hj]
  exact S.edgeSet_subset_face g j

/-- **A side is shared by exactly one other face.** If side `i` of `f` were `E(f,g) = E(f,h)`
with `g ≠ h`, the side of `f` before it, `E(f,k)`, and the sides `E(k,f)`, `E(k,g)`, `E(k,h)` of
`k` would be three distinct sides of `k` through the vertex `poly f i`. -/
theorem owner_unique {f g h : Fin n} (hg : g ≠ f) (hh : h ≠ f) {i : Fin (S.nv f)}
    (hgi : S.IsSide f g i) (hhi : S.IsSide f h i) : g = h := by
  by_contra hgh
  have h3 := (S.simple f).three_le_of_fin i
  set i' := (finRotate (S.nv f)).symm i with hi'def
  have hrot : finRotate (S.nv f) i' = i := Equiv.apply_symm_apply _ _
  have hii' : i' ≠ i := by
    intro e
    apply Bridge.finRotate_ne_self (by omega) i'
    rw [hrot, e]
  set v := S.poly f i
  have hv1 : v ∈ (S.poly f).edgeSet ℝ i := apply_mem_edgeSet_self ℝ _ i
  have hv2 : v ∈ (S.poly f).edgeSet ℝ i' := by
    have := apply_finRotate_mem_edgeSet ℝ (S.poly f) i'
    rwa [hrot] at this
  obtain ⟨k, hkf, hki'⟩ := S.exists_owner f i'
  have hkg : k ≠ g := by rintro rfl; exact hii' (S.isSide_unique hki' hgi)
  have hkh : k ≠ h := by rintro rfl; exact hii' (S.isSide_unique hki' hhi)
  obtain ⟨vf, vg⟩ := hgi.mem.mp hv1
  have vh := (hhi.mem.mp hv1).2
  have vk := (hki'.mem.mp hv2).2
  obtain ⟨a, ha⟩ := S.exists_isSide hkf
  obtain ⟨b, hb⟩ := S.exists_isSide hkg
  obtain ⟨c, hc⟩ := S.exists_isSide hkh
  -- `E(k,f) ≠ E(k,x)` for `x = g, h`: otherwise `E(f,k) ⊆ F^x`, so `E(f,k) = E(f,x)`
  have hne : ∀ {x : Fin n} {d : Fin (S.nv k)}, x ≠ f → S.IsSide f x i → S.IsSide k x d →
      a ≠ d := by
    intro x d hx hxi hd e
    subst e
    apply hii'
    refine S.isSide_unique ((S.isSide_iff_subset hx.symm i').mpr ?_) hxi
    intro y hy
    obtain ⟨yf, yk⟩ := hki'.mem.mp hy
    exact (hd.mem.mp (ha.mem.mpr ⟨yk, yf⟩)).2
  have hab : a ≠ b := hne hg hgi hb
  have hac : a ≠ c := hne hh hhi hc
  -- `E(k,g) ≠ E(k,h)`: otherwise that side lies in `E(f,g) ∩ E(f,k)`, a single point
  have hbc : b ≠ c := by
    rintro rfl
    obtain ⟨j, hj⟩ := S.exists_isSide hg
    have hjh : S.IsSide g h j := (S.isSide_iff_subset hgh j).mpr fun y hy => by
      obtain ⟨yg, yf⟩ := hj.mem.mp hy
      exact (hhi.mem.mp (hgi.mem.mpr ⟨yf, yg⟩)).2
    have hsub : (S.poly k).edgeSet ℝ b ⊆
        (S.poly f).edgeSet ℝ i ∩ (S.poly f).edgeSet ℝ i' := by
      intro y hy
      obtain ⟨yk, yg⟩ := hb.mem.mp hy
      have yh := (hc.mem.mp hy).2
      have yf := (hj.mem.mp (hjh.mem.mpr ⟨yg, yh⟩)).2
      exact ⟨hgi.mem.mpr ⟨yf, yg⟩, hki'.mem.mpr ⟨yf, yk⟩⟩
    exact ((S.simple k).edgeSet_nontrivial b).not_subsingleton
      (((S.simple f).subsingleton_edgeSet_inter hii'.symm).anti hsub)
  exact (S.simple k).not_mem_three_edgeSet hab hac hbc (ha.mem.mpr ⟨vk, vf⟩)
    (hb.mem.mpr ⟨vk, vg⟩) (hc.mem.mpr ⟨vk, vh⟩)

/-! ### The bijection between the other faces and the sides -/

/-- The index of the side `E(f,g)` of `f`, for `g ≠ f`. -/
def side (f : Fin n) (g : {g // g ≠ f}) : Fin (S.nv f) :=
  (S.exists_isSide g.2.symm).choose

theorem isSide_side (f : Fin n) (g : {g // g ≠ f}) : S.IsSide f g (S.side f g) :=
  (S.exists_isSide g.2.symm).choose_spec

theorem side_eq_iff {f : Fin n} (g : {g // g ≠ f}) (i : Fin (S.nv f)) :
    S.side f g = i ↔ S.IsSide f g i :=
  ⟨fun e => e ▸ S.isSide_side f g, S.isSide_unique (S.isSide_side f g)⟩

theorem side_bijective (f : Fin n) : Function.Bijective (S.side f) := by
  refine ⟨fun g h e => Subtype.ext (S.owner_unique g.2 h.2 (S.isSide_side f g)
    (e ▸ S.isSide_side f h)), fun i => ?_⟩
  obtain ⟨g, hg, hgi⟩ := S.exists_owner f i
  exact ⟨⟨g, hg⟩, (S.side_eq_iff _ i).mpr hgi⟩

/-- The sides of `f` correspond to the other faces. -/
def sideEquiv (f : Fin n) : {g // g ≠ f} ≃ Fin (S.nv f) :=
  Equiv.ofBijective _ (S.side_bijective f)

@[simp] theorem sideEquiv_apply (f : Fin n) (g : {g // g ≠ f}) : S.sideEquiv f g = S.side f g :=
  rfl

/-- **Each polygon has exactly `n - 1` sides** (paper: lem:inducedmap). -/
theorem nv_eq (f : Fin n) : S.nv f = n - 1 := by
  have := Fintype.card_congr (S.sideEquiv f)
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    at this
  exact this.symm

theorem three_le_nv (hn : 4 ≤ n) (f : Fin n) : 3 ≤ S.nv f := by
  rw [S.nv_eq]; omega

/-! ### Corners -/

/-- Two distinct faces `a, b ≠ f` have distinct sides in `f`. -/
theorem side_ne {f a b : Fin n} (ha : a ≠ f) (hb : b ≠ f) (hab : a ≠ b) {i j : Fin (S.nv f)}
    (hi : S.IsSide f a i) (hj : S.IsSide f b j) : i ≠ j := by
  rintro rfl
  exact hab (S.owner_unique ha hb hi hj)

/-- **Corners** (paper: lem:adjacency for the polygons of `S`): for distinct `f, a, b`, the faces
`F^f, F^a, F^b` have a common point iff the sides `E(f,a)` and `E(f,b)` are consecutive. -/
theorem corner_iff {f a b : Fin n} (ha : a ≠ f) (hb : b ≠ f) (hab : a ≠ b) {i j : Fin (S.nv f)}
    (hi : S.IsSide f a i) (hj : S.IsSide f b j) :
    (∃ x, x ∈ S.face f ∧ x ∈ S.face a ∧ x ∈ S.face b) ↔
      j = finRotate _ i ∨ i = finRotate _ j := by
  constructor
  · rintro ⟨x, xf, xa, xb⟩
    rcases (S.simple f).adj_of_mem (S.side_ne ha hb hab hi hj) (hi.mem.mpr ⟨xf, xa⟩)
      (hj.mem.mpr ⟨xf, xb⟩) with ⟨e, -⟩ | ⟨e, -⟩
    · exact .inl e
    · exact .inr e
  · rintro (e | e)
    · obtain ⟨xf, xb⟩ := hj.mem.mp (apply_mem_edgeSet_self ℝ _ j)
      have := apply_finRotate_mem_edgeSet ℝ (S.poly f) i
      rw [← e] at this
      exact ⟨_, xf, (hi.mem.mp this).2, xb⟩
    · obtain ⟨xf, xa⟩ := hi.mem.mp (apply_mem_edgeSet_self ℝ _ i)
      have := apply_finRotate_mem_edgeSet ℝ (S.poly f) j
      rw [← e] at this
      exact ⟨_, xf, xa, (hj.mem.mp this).2⟩

/-- The common point of three faces at a corner is the polygon vertex between the two sides. -/
theorem corner_eq {f a b : Fin n} {i j : Fin (S.nv f)} (hi : S.IsSide f a i)
    (hj : S.IsSide f b j) (e : j = finRotate _ i) {x : Pt} (xf : x ∈ S.face f)
    (xa : x ∈ S.face a) (xb : x ∈ S.face b) : x = S.poly f j :=
  (S.simple f).eq_vertex_of_next e (hi.mem.mpr ⟨xf, xa⟩) (hj.mem.mpr ⟨xf, xb⟩)

/-- **No point lies in four faces** (paper: lem:trivalent). -/
theorem not_mem_four {f a b c : Fin n} (ha : a ≠ f) (hb : b ≠ f) (hc : c ≠ f) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {x : Pt} (xf : x ∈ S.face f) (xa : x ∈ S.face a)
    (xb : x ∈ S.face b) (xc : x ∈ S.face c) : False := by
  obtain ⟨i, hi⟩ := S.exists_isSide ha.symm
  obtain ⟨j, hj⟩ := S.exists_isSide hb.symm
  obtain ⟨l, hl⟩ := S.exists_isSide hc.symm
  exact (S.simple f).not_mem_three_edgeSet (S.side_ne ha hb hab hi hj) (S.side_ne ha hc hac hi hl)
    (S.side_ne hb hc hbc hj hl) (hi.mem.mpr ⟨xf, xa⟩) (hj.mem.mpr ⟨xf, xb⟩)
    (hl.mem.mpr ⟨xf, xc⟩)

end SurfaceN

end K12

end

end
