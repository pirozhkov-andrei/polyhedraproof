import K12.Necessity.LayerB

/-!
# Corner bits and the vertex clauses (paper: lem:turn, lem:sf, rem:order-matters,
lem:onereflex, lem:I)

* `sbit`: the orientation bit `s_f` of lem:sf for the face polygon of `f` (its traversal is the
  link order `linkSeq`, which is the encoder's link order by `Glue.linkSucc_eq`);
* `refl_index`: at vertex `i` of the face polygon of `f` (`P_{f,u_i,u_{i+1}}`), the encoder's
  corner bit `refl(f; u_i, u_{i+1})` is `1` iff the polygon corner `i` is reflex;
* `refl_iff`: for every vertex `{f,a,b}` and either order of `a, b`, `refl(f;a,b) = 1` iff the
  corner of `F^f` at `P_{fab}` is reflex (`IsReflexAt`);
* `vertexClauses` (paper lem:I, second part): at most one reflex corner per vertex, from
  `WeakRealization.oneReflex`.
-/

noncomputable section

namespace K12.Necessity

open Encode

open Classical in
/-- **The orientation bit `s_f`** (paper lem:sf): `1` iff the corners of the face polygon of `f`
that are reflex are exactly those with a positive turn (w.r.t. `n_f`). -/
def sbit (T : NeighbourlyMap 12) (q : Fin 12 → Covec) (f : Fin 12) : Bool :=
  decide (∀ i, (T.facePolygon q f).IsReflexCorner (plane (q f)) i ↔
    (negBit ((T.facePolygon q f).turnAt (normal (q f)) i) ^^ true) = true)

/-- The valuation of the encoder's orientation variables: `s_{f+1} = sbit f`. -/
def sv (T : NeighbourlyMap 12) (q : Fin 12 → Covec) : ℕ → Bool := fun u => sbit T q (lab u)

@[simp] theorem sv_succ (T : NeighbourlyMap 12) (q : Fin 12 → Covec) (f : Fin 12) :
    sv T q ((f : ℕ) + 1) = sbit T q f := by
  simp [sv]

open Classical in
/-- lem:sf for the face polygons of a weak realization. -/
theorem sbit_spec {T : NeighbourlyMap 12} {q : Fin 12 → Covec} (hw : WeakRealization T q)
    (f : Fin 12) (i : Fin (12 - 1)) :
    (T.facePolygon q f).IsReflexCorner (plane (q f)) i ↔
      (negBit ((T.facePolygon q f).turnAt (normal (q f)) i) ^^ sbit T q f) = true := by
  obtain ⟨s, hs⟩ := Polygon.exists_reflex_iff_turn (hw.planeData f)
    (hw.facePolygon_planar f).2.1 (hw.simple f) (hw.facePolygon_planar f).2.2
  by_cases hd : ∀ i, (T.facePolygon q f).IsReflexCorner (plane (q f)) i ↔
      (negBit ((T.facePolygon q f).turnAt (normal (q f)) i) ^^ true) = true
  · have : sbit T q f = true := by simp only [sbit]; exact decide_eq_true hd
    rw [this]; exact hd i
  · have h1 : sbit T q f = false := by simp only [sbit]; exact decide_eq_false hd
    have h2 : s = false := by
      cases s
      · rfl
      · exact absurd hs hd
    rw [h1, ← h2]; exact hs i

/-- The two orders of the bit identity of lem:turn. -/
theorem not_xor3 (A B C : Bool) : (!(A ^^ B ^^ C)) = (true ^^ A ^^ B ^^ C) := by
  cases A <;> cases B <;> cases C <;> rfl

variable {T : NeighbourlyMap 12} {m : MapData} (hg : Glue T m)
include hg

/-- `farEnd`: if `Ends(f,a) = {b, x}` then the far end of `E(f,a)` from `b` is `x`. -/
theorem Glue.farEnd_eq {f a b x : Fin 12} (hfa : f ≠ a) (hends : T.ends f a = {b, x})
    (hbx : b ≠ x) : m.farEnd ((f : ℕ) + 1) ((a : ℕ) + 1) ((b : ℕ) + 1) = (x : ℕ) + 1 := by
  obtain ⟨z₀, z₁, hz, hlt, hends'⟩ := hg.endPair_eq hfa
  rw [hends] at hends'
  have hb : b ∈ ({z₀, z₁} : Finset (Fin 12)) := by rw [← hends']; simp
  have hx : x ∈ ({z₀, z₁} : Finset (Fin 12)) := by rw [← hends']; simp
  have h0 : z₀ ∈ ({b, x} : Finset (Fin 12)) := by rw [hends']; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb hx h0
  unfold MapData.farEnd
  rw [hz]
  dsimp only
  by_cases hbz : b = z₀
  · subst hbz
    have : x = z₁ := by rcases hx with h | h; exact absurd h.symm hbx; exact h
    simp [this]
  · have hb1 : b = z₁ := hb.resolve_left hbz
    have : x = z₀ := by rcases h0 with h | h; exact absurd h.symm hbz; exact h.symm
    simp only [this, beq_iff_eq, Nat.add_right_cancel_iff, Fin.val_inj, hbz, ite_false]

variable {q : Fin 12 → Covec} (hG : GeneralPosition q) (hw : WeakRealization T q)
include hG hw

/-- **Corner bits at a polygon vertex** (paper lem:turn + lem:sf, with the pair in link-cycle
order as in rem:order-matters): `refl(f; u_i, u_{i+1}) = 1` iff corner `i` of the face polygon of
`f` is reflex. -/
theorem refl_index (f : Fin 12) (i : Fin (12 - 1)) :
    Spec.refl (bits q) (sv T q) m ((f : ℕ) + 1) ((T.linkSeq f i : ℕ) + 1)
        ((T.linkSeq f ((i : ℕ) + 1) : ℕ) + 1) = true ↔
      (T.facePolygon q f).IsReflexCorner (plane (q f)) i := by
  set σ := T.linkPerm f
  set a := T.linkSeq f i with ha_def
  have ha : a ≠ f := T.linkSeq_ne f _
  have hb_def : T.linkSeq f ((i : ℕ) + 1) = σ a := T.linkSeq_succ f _
  have hx_def : T.linkSeq f (prevIdx i) = σ⁻¹ a := T.linkSeq_prevIdx f i
  have hy_def : T.linkSeq f ((i : ℕ) + 2) = σ (σ a) := by
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 by ring, T.linkSeq_succ, hb_def]
  rw [sbit_spec hw f i, T.facePolygon_turnAt q f i, hb_def, hx_def, hy_def, ← ha_def]
  set b := σ a
  set x := σ⁻¹ a
  set y := σ b
  have hb : b ≠ f := T.linkPerm_ne ha
  have hx : x ≠ f := T.linkPerm_inv_ne ha
  have hy : y ≠ f := T.linkPerm_ne hb
  have hab : a ≠ b := (T.linkPerm_apply_ne ha).symm
  have hxa : x ≠ a := by
    intro e
    have h' : σ x = a := by simp [x]
    rw [e] at h'
    exact T.linkPerm_apply_ne ha h'
  have hxb : x ≠ b := T.linkPerm_inv_ne_apply ha
  have hyb : y ≠ b := T.linkPerm_apply_ne hb
  have hya : y ≠ a := T.linkPerm_apply_apply_ne ha
  -- the encoder's corner pair is `(a, b)`
  have hcp : m.cornerPair ((f : ℕ) + 1) ((a : ℕ) + 1) ((b : ℕ) + 1) =
      ((a : ℕ) + 1, (b : ℕ) + 1) := by
    simp [MapData.cornerPair, hg.linkSucc_eq f a ha, b, σ]
  -- far ends
  have hfx : m.farEnd ((f : ℕ) + 1) ((a : ℕ) + 1) ((b : ℕ) + 1) = (x : ℕ) + 1 :=
    hg.farEnd_eq (Ne.symm ha) (T.ends_eq ha) (Ne.symm hxb)
  have hends_b : T.ends f b = {y, a} := by
    rw [T.ends_eq hb]; simp [y, b, σ]
  have hfy : m.farEnd ((f : ℕ) + 1) ((b : ℕ) + 1) ((a : ℕ) + 1) = (y : ℕ) + 1 :=
    hg.farEnd_eq (Ne.symm hb) (by rw [hends_b, Finset.pair_comm]) (Ne.symm hya)
  unfold Spec.refl
  rw [hcp]
  dsimp only
  unfold Spec.negTurn
  rw [hfx, hfy, sv_succ,
    ord_bits hG (Ne.symm ha) (Ne.symm hx) (Ne.symm hb) (Ne.symm hxa) hab hxb,
    ord_bits hG (Ne.symm hb) (Ne.symm ha) (Ne.symm hy) hab.symm (Ne.symm hyb) hya.symm,
    X_bits hG (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (succ_ne (Ne.symm ha)) (succ_ne (Ne.symm hb)) (succ_ne hab),
    turn_negBit hG (Ne.symm ha) (Ne.symm hb) hab ⟨hx, hxa, hxb⟩ ⟨hy, hya, hyb⟩, not_xor3]
  simp only [bits, bl_zero, bl_succ, X]

/-- **Corner bits** (paper lem:sf, lem:I): for a vertex `{f,a,b}`, in either order of `a, b`,
`refl(f;a,b) = 1` iff the corner of `F^f` at `P_{fab}` is reflex. -/
theorem refl_iff {f a b : Fin 12} (h : {f, a, b} ∈ T.triples) :
    Spec.refl (bits q) (sv T q) m ((f : ℕ) + 1) ((a : ℕ) + 1) ((b : ℕ) + 1) = true ↔
      T.IsReflexAt q f a b := by
  obtain ⟨hfa, hfb, hab⟩ := ne_of_mem_triples h
  have hr : m.isReal ((f : ℕ) + 1) ((a : ℕ) + 1) ((b : ℕ) + 1) = true :=
    (hg.isReal_iff hfa hfb hab).mpr h
  obtain ⟨i, hi | hi⟩ := T.exists_linkSeq_of_mem_triples h
  · -- `a = u_{i+1}`, `b = u_i`
    rw [Spec.refl_comm hg.link _ _ (hg.isFace f) (hg.isFace a) (hg.isFace b) (succ_ne hab)
      (succ_ne (Ne.symm hfa)) (succ_ne (Ne.symm hfb)) hr |>.symm, hi.1, hi.2,
      refl_index hg hG hw f i, ← hw.isReflexAt_iff_isReflexCorner f i]
  · rw [hi.1, hi.2, refl_index hg hG hw f i, ← hw.isReflexAt_iff_isReflexCorner f i,
      hw.isReflexAt_comm]
    rw [← hi.1, ← hi.2, Finset.pair_comm]; exact h

/-- **The vertex clauses** of layer I (paper lem:I with lem:onereflex). -/
theorem vertexClauses : ∀ f g h, (f, g, h) ∈ m.triples →
    ¬ (Spec.refl (bits q) (sv T q) m f g h = true ∧ Spec.refl (bits q) (sv T q) m g f h = true) ∧
    ¬ (Spec.refl (bits q) (sv T q) m f g h = true ∧ Spec.refl (bits q) (sv T q) m h f g = true) ∧
    ¬ (Spec.refl (bits q) (sv T q) m g f h = true ∧
      Spec.refl (bits q) (sv T q) m h f g = true) := by
  intro f g h ht
  have hok := hg.ok _ ht
  simp only at hok
  obtain ⟨h0, h1, h2, h3⟩ := hok
  obtain ⟨F, rfl⟩ := hg.exists_of_isFace (u := f) (by simp only [MapData.IsFace, hg.n_eq]; omega)
  obtain ⟨G, rfl⟩ := hg.exists_of_isFace (u := g) (by simp only [MapData.IsFace, hg.n_eq]; omega)
  obtain ⟨H, rfl⟩ := hg.exists_of_isFace (u := h) (by simp only [MapData.IsFace, hg.n_eq]; omega)
  have hFG : F ≠ G := fun e => by rw [e] at h1; omega
  have hFH : F ≠ H := fun e => by rw [e] at h1; omega
  have hGH : G ≠ H := fun e => by rw [e] at h2; omega
  have hmem : {F, G, H} ∈ T.triples := by
    rw [← hg.isReal_iff hFG hFH hGH, MapData.isReal_iff]
    exact ⟨_, ht, by simp [MapData.triHas], by simp [MapData.triHas], by simp [MapData.triHas]⟩
  have m2 : {G, F, H} ∈ T.triples := by rwa [Finset.insert_comm]
  have m3 : {H, F, G} ∈ T.triples := by
    rwa [Finset.insert_comm, Finset.pair_comm, Finset.insert_comm]
  rw [refl_iff hg hG hw hmem, refl_iff hg hG hw m2, refl_iff hg hG hw m3]
  have o1 := hw.oneReflex F G H hmem
  have o2 := hw.oneReflex F H G (by rwa [Finset.pair_comm])
  have o3 := hw.oneReflex G H F (by rwa [Finset.pair_comm, Finset.insert_comm])
  have c1 := hw.isReflexAt_comm hmem
  have c2 := hw.isReflexAt_comm m2
  have c3 := hw.isReflexAt_comm m3
  refine ⟨o1, ?_, ?_⟩
  · rw [c1]; exact o2
  · rw [c2, c3]; exact o3

end K12.Necessity
