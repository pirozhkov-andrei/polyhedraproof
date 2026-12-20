module

public import K12.Bridge.Planes
public import K12.Bridge.Adjacency
/-!
# The supporting covectors of a `SurfaceN` realize its induced map
(paper: lem:bridge, converse part)

With `T = S.toMap hn` (`K12/Bridge/InducedMap.lean`) and `q = S.cov` (`K12/Bridge/Planes.lean`):

* at a triple of `T` the vertex `P_{ijk}` is the common point of the three faces
  (`vertexPt_mem_face`); (R1) follows, distinctness from `SurfaceN.not_mem_four`;
* `E(f,x)` of the realization is the side `E(f,x)` of the polygon of `f` (`edge_eq`), so (R3) is
  `SurfaceN.inter`;
* the link traversal of `T` runs along the sides of `f` in one direction (`linkPerm_toMap`), so the
  face polygon of the realization is the polygon of `f` reindexed along a rotation, or along a
  rotation of its reversal (`facePolygon_reindex`): (R2) and the same boundary, hence the same
  face (`face_eq`);
* (R4) is `SurfaceN.plane_ne`.
-/

@[expose] public section

noncomputable section

namespace K12

open Polygon Set

namespace SurfaceN

variable {n : ℕ} (S : SurfaceN n) (hn : 4 ≤ n)

theorem side_congr {f x y : Fin n} (h : x = y) (hx : x ≠ f) (hy : y ≠ f) :
    S.side f ⟨x, hx⟩ = S.side f ⟨y, hy⟩ := by
  subst h; rfl

/-- At a vertex of the induced map, `P_{ijk}` is the common point of the three faces. -/
theorem vertexPt_mem_face {i j k : Fin n} (h : {i, j, k} ∈ (S.toMap hn).triples) :
    vertexPt S.cov i j k ∈ S.face i ∧ vertexPt S.cov i j k ∈ S.face j ∧
      vertexPt S.cov i j k ∈ S.face k := by
  obtain ⟨hij, hik, hjk, x, xi, xj, xk⟩ := S.triple_mem_cornerTriples.mp h
  have hdet := S.normalDet_ne_zero_of_corner hij hik hjk xi xj xk
  have mem : ∀ {f : Fin n}, x ∈ S.face f → x ∈ K12.plane (S.cov f) := fun hx => by
    rw [S.plane_cov]; exact S.face_subset_plane _ hx
  rw [← eq_vertexPt_of_mem_plane hdet (mem xi) (mem xj) (mem xk)]
  exact ⟨xi, xj, xk⟩

/-- (R1), independence. -/
theorem toMap_indep {i j k : Fin n} (h : {i, j, k} ∈ (S.toMap hn).triples) :
    LinearIndependent ℝ ![normal (S.cov i), normal (S.cov j), normal (S.cov k)] := by
  obtain ⟨hij, hik, hjk, x, xi, xj, xk⟩ := S.triple_mem_cornerTriples.mp h
  exact (linearIndependent_iff_normalDet_ne_zero _ _ _ _).mpr
    (S.normalDet_ne_zero_of_corner hij hik hjk xi xj xk)

/-- (R1), distinctness of the vertices. -/
theorem toMap_distinct {i j k i' j' k' : Fin n} (h : {i, j, k} ∈ (S.toMap hn).triples)
    (h' : {i', j', k'} ∈ (S.toMap hn).triples)
    (he : vertexPt S.cov i j k = vertexPt S.cov i' j' k') :
    ({i, j, k} : Finset (Fin n)) = {i', j', k'} := by
  obtain ⟨hij, hik, hjk, -⟩ := S.triple_mem_cornerTriples.mp h
  obtain ⟨yi, yj, yk⟩ := S.vertexPt_mem_face hn h
  obtain ⟨yi', yj', yk'⟩ := S.vertexPt_mem_face hn h'
  rw [he] at yi yj yk
  by_contra hne
  have hc : ({i, j, k} : Finset (Fin n)).card = ({i', j', k'} : Finset (Fin n)).card := by
    rw [Bridge.card_triple_eq_three.mpr ⟨hij, hik, hjk⟩,
      (S.mem_cornerTriples.mp h').1]
  have hsub : ¬ ({i', j', k'} : Finset (Fin n)) ⊆ {i, j, k} := fun hs =>
    hne (Finset.eq_of_subset_of_card_le hs hc.le).symm
  obtain ⟨l, hl', hl⟩ := Finset.not_subset.mp hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl hl'
  obtain ⟨hli, hlj, hlk⟩ := hl
  have yl : vertexPt S.cov i' j' k' ∈ S.face l := by
    rcases hl' with rfl | rfl | rfl
    exacts [yi', yj', yk']
  exact S.not_mem_four (Ne.symm hij) (Ne.symm hik) hli hjk (Ne.symm hlj) (Ne.symm hlk) yi yj yk yl

/-- The link traversal of the induced map runs along the sides of `f` in one direction. -/
theorem linkPerm_toMap (f : Fin n) :
    (∀ x, x ≠ f → (S.toMap hn).linkPerm f x = S.linkNext f x) ∨
      (∀ x, x ≠ f → (S.toMap hn).linkPerm f x = (S.linkNext f)⁻¹ x) := by
  set T := S.toMap hn
  have hσ := S.linkNext_isCycleOn f
  have hτ := T.linkPerm_isCycleOn f
  have hadj : ∀ a b, a ≠ f → b ≠ f → (S.linkNext f a = b ∨ S.linkNext f b = a ↔
      T.linkPerm f a = b ∨ T.linkPerm f b = a) := fun a b ha hb =>
    (triple_mem_iff_linkNext hn ha hb).symm.trans (T.mem_triples_iff_linkPerm f a b ha hb)
  have hs := T.linkStart_ne f
  rcases (hadj _ _ hs (hτ.1.mapsTo hs)).mpr (.inl rfl) with h | h
  · exact .inl (NeighbourlyMap.eq_of_isCycleOn_of_adj hn hσ hτ hadj hs h.symm)
  · refine .inr (NeighbourlyMap.eq_of_isCycleOn_of_adj hn (Equiv.Perm.isCycleOn_inv.mpr hσ) hτ
      (fun a b ha hb => ?_) hs (Equiv.Perm.eq_inv_iff_eq.mpr h))
    rw [← hadj a b ha hb]
    simp only [Equiv.Perm.inv_eq_iff_eq]
    tauto

/-- `E(f,x)` of the realization is the side `E(f,x)` of the polygon of `f`. -/
theorem edge_eq {f x : Fin n} (hx : x ≠ f) :
    (S.toMap hn).edge S.cov f x = (S.poly f).edgeSet ℝ (S.side f ⟨x, hx⟩) := by
  set T := S.toMap hn
  set τ := T.linkPerm f
  have hτ := T.linkPerm_isCycleOn f
  have ha : τ x ≠ f := hτ.1.mapsTo hx
  have hb : τ⁻¹ x ≠ f := T.linkPerm_inv_ne hx
  have hfix : τ x ≠ x := fun e =>
    NeighbourlyMap.apply_apply_ne_of_isCycleOn hn hτ hx (by rw [e, e])
  have hxb : x ≠ τ⁻¹ x := fun e => hfix (by conv_lhs => rw [e]; simp)
  have hab : τ x ≠ τ⁻¹ x := fun e =>
    NeighbourlyMap.apply_apply_ne_of_isCycleOn hn hτ hx
      (by rw [e]; exact Equiv.apply_symm_apply τ x)
  have mA : {f, x, τ x} ∈ T.triples :=
    (T.mem_triples_iff_linkPerm f x (τ x) hx ha).mpr (.inl rfl)
  have mB : {f, x, τ⁻¹ x} ∈ T.triples :=
    (T.mem_triples_iff_linkPerm f x (τ⁻¹ x) hx hb).mpr (.inr (by simp [τ]))
  obtain ⟨Af, Ax, Aa⟩ := S.vertexPt_mem_face hn mA
  obtain ⟨Bf, Bx, Bb⟩ := S.vertexPt_mem_face hn mB
  rw [NeighbourlyMap.edge, T.ends_eq hx, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton, convexHull_pair, edgeSet, affineSegment_eq_segment]
  have hsx := S.isSide_side f ⟨x, hx⟩
  have hsa := S.isSide_side f ⟨τ x, ha⟩
  have hsb := S.isSide_side f ⟨τ⁻¹ x, hb⟩
  have hsab := S.side_ne ha hb hab hsa hsb
  rcases (S.corner_iff hx ha (Ne.symm hfix) hsx hsa).mp ⟨_, Af, Ax, Aa⟩ with hA | hA <;>
    rcases (S.corner_iff hx hb hxb hsx hsb).mp ⟨_, Bf, Bx, Bb⟩ with hB | hB
  · exact absurd (hA.trans hB.symm) hsab
  · rw [S.corner_eq hsx hsa hA Af Ax Aa, S.corner_eq hsb hsx hB Bf Bb Bx, hA, segment_symm]
  · rw [S.corner_eq hsa hsx hA Af Aa Ax, S.corner_eq hsx hsb hB Bf Bx Bb, hB]
  · exact absurd ((finRotate _).injective (hA.symm.trans hB)) hsab

/-- The face polygon of the realization is the polygon of `f`, reindexed along a rotation or
against it. -/
theorem facePolygon_reindex (f : Fin n) :
    ∃ e : Fin (n - 1) → Fin (S.nv f), Function.Bijective e ∧
      (∀ m, ((S.toMap hn).facePolygon S.cov f) m = S.poly f (e m)) ∧
      ((∀ m, e (finRotate _ m) = finRotate _ (e m)) ∨
        (∀ m, e (finRotate _ m) = (finRotate _).symm (e m))) := by
  set T := S.toMap hn
  set u := T.linkSeq f with hu
  have hne : ∀ m, u m ≠ f := T.linkSeq_ne f
  have hcard : Fintype.card (Fin (n - 1)) = Fintype.card (Fin (S.nv f)) := by
    rw [Fintype.card_fin, Fintype.card_fin, S.nv_eq]
  have hr1 : ∀ m : Fin (n - 1), u (finRotate (n - 1) m) = u (m + 1) := fun m => by
    rw [Bridge.val_finRotate, hu, T.linkSeq_mod]
  have hr2 : ∀ m : Fin (n - 1), u ((finRotate (n - 1) m : ℕ) + 1) = u (m + 1 + 1) := fun m => by
    rw [Bridge.val_finRotate, hu, ← T.linkSeq_mod f ((m + 1) % (n - 1) + 1), Nat.mod_add_mod,
      T.linkSeq_mod]
  have hsucc : ∀ k, u (k + 1) = T.linkPerm f (u k) := T.linkSeq_succ f
  have hmem : ∀ k : ℕ, {f, u k, u (k + 1)} ∈ T.triples := fun k =>
    (T.mem_triples_iff_linkPerm f _ _ (hne k) (hne (k + 1))).mpr (.inl (hsucc k).symm)
  have hdist : ∀ k : ℕ, u k ≠ u (k + 1) := fun k =>
    (Bridge.card_triple_eq_three.mp (T.card_eq_three _ (hmem k))).2.2
  have hvert : ∀ m : Fin (n - 1),
      (T.facePolygon S.cov f) m = vertexPt S.cov f (u m) (u (m + 1)) := fun m => rfl
  have hinj : ∀ c, Function.Injective (fun m : Fin (n - 1) => S.side f ⟨u (m + c), hne _⟩) :=
    fun c a b h => T.linkSeq_add_injective f c (congrArg Subtype.val ((S.side_bijective f).1 h))
  rcases S.linkPerm_toMap hn f with hdir | hdir
  · -- along the rotation: vertex `m` is the start of the side `E(f, u_{m+1})`
    have hstep : ∀ k, S.side f ⟨u (k + 1), hne _⟩ = finRotate _ (S.side f ⟨u k, hne k⟩) := by
      intro k
      rw [← side_linkNext (hne k)]
      exact S.side_congr ((hsucc k).trans (hdir _ (hne k))) _ _
    refine ⟨fun m => S.side f ⟨u (m + 1), hne _⟩,
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj 1, hcard⟩, fun m => ?_,
      .inl fun m => ?_⟩
    · obtain ⟨xf, xa, xb⟩ := S.vertexPt_mem_face hn (hmem m)
      rw [hvert]
      exact S.corner_eq (S.isSide_side f ⟨u m, hne m⟩) (S.isSide_side f ⟨u (m + 1), hne _⟩)
        (hstep m) xf xa xb
    · simp only
      rw [S.side_congr (hr2 m) _ (hne _), hstep]
  · -- against the rotation: vertex `m` is the start of the side `E(f, u_m)`
    have hstep : ∀ k, S.side f ⟨u k, hne k⟩ = finRotate _ (S.side f ⟨u (k + 1), hne _⟩) := by
      intro k
      rw [← side_linkNext (hne (k + 1))]
      refine S.side_congr ?_ _ _
      rw [hsucc, hdir _ (hne k)]
      simp
    refine ⟨fun m => S.side f ⟨u m, hne _⟩,
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj 0, hcard⟩, fun m => ?_,
      .inr fun m => ?_⟩
    · obtain ⟨xf, xa, xb⟩ := S.vertexPt_mem_face hn (hmem m)
      rw [hvert]
      exact S.corner_eq (S.isSide_side f ⟨u (m + 1), hne _⟩) (S.isSide_side f ⟨u m, hne m⟩)
        (hstep m) xf xb xa
    · simp only
      rw [S.side_congr (hr1 m) _ (hne _), hstep m, Equiv.symm_apply_apply]

/-- (R2): the face polygons of the realization are simple. -/
theorem toMap_simple (f : Fin n) : ((S.toMap hn).facePolygon S.cov f).IsSimple ℝ := by
  obtain ⟨e, he, hp, hrot | hrot⟩ := S.facePolygon_reindex hn f
  · exact Bridge.isSimple_of_reindex he.1 hrot hp (S.simple f)
  · exact Bridge.isSimple_of_reindex_rev he.1 hrot hp (S.simple f)

theorem faceBoundary_eq (f : Fin n) :
    (S.toMap hn).faceBoundary S.cov f = (S.poly f).boundary ℝ := by
  obtain ⟨e, he, hp, hrot | hrot⟩ := S.facePolygon_reindex hn f
  · exact Bridge.boundary_of_reindex he.2 hrot hp
  · exact Bridge.boundary_of_reindex_rev he.2 hrot hp

/-- The faces of the realization are the faces of `S`. -/
theorem face_eq (f : Fin n) : (S.toMap hn).face S.cov f = S.face f := by
  rw [NeighbourlyMap.face, S.faceBoundary_eq hn, S.plane_cov]
  rfl

/-- (R3). -/
theorem toMap_inter {i j : Fin n} (hij : i ≠ j) :
    (S.toMap hn).face S.cov i ∩ (S.toMap hn).face S.cov j = (S.toMap hn).edge S.cov i j := by
  rw [S.face_eq hn, S.face_eq hn, S.edge_eq hn hij.symm]
  exact (S.isSide_side i ⟨j, hij.symm⟩).symm

/-- **Surface → realization** (paper: lem:inducedmap, lem:bridge converse). -/
theorem isRealization_toMap : IsRealization (S.toMap hn) S.cov where
  indep _ _ _ h := S.toMap_indep hn h
  distinct _ _ _ _ _ _ h h' he := S.toMap_distinct hn h h' he
  simple f := S.toMap_simple hn f
  inter _ _ hij := S.toMap_inter hn hij
  planes_ne i j hij := by
    rw [S.plane_cov, S.plane_cov]
    exact S.plane_ne i j hij

end SurfaceN

end K12

end

end
