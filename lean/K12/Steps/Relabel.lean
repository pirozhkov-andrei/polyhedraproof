module

public import K12.Defs.Realization
public import K12.Steps.MapLemmas

/-!
# Relabelling realizations

Relabelling the faces by `π` changes the link traversal of a face only by the choice of the
start and possibly the direction (`NeighbourlyMap.relabel_linkSeq`), so the face polygon of
`π f` in the relabelled map is a cyclic rotation, possibly reversed, of the polygon of `f`
(`NeighbourlyMap.relabel_facePolygon`). Simplicity and the boundary do not see the difference
(Tau Ceti: `Polygon.isSimple_rotate_iff`, `Polygon.isSimple_reverse_iff`,
`Polygon.boundary_rotate`, `Polygon.boundary_reverse`).
-/

@[expose] public section

noncomputable section

namespace K12

open Finset

/-! ### Rotating a polygon several steps -/

section PolygonRotate

variable {N : ℕ}

theorem polygon_eq_of_apply {P : Type*} {p p' : _root_.Polygon P N} (h : ∀ m, p m = p' m) :
    p = p' := by
  cases p; cases p'
  congr 1
  funext m
  exact h m

theorem val_finRotate (i : Fin N) : (finRotate N i : ℕ) = ((i : ℕ) + 1) % N := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add]
  rw [Fin.val_one', Nat.add_mod_mod]

theorem rotate_iterate_apply {P : Type*} (p : _root_.Polygon P N) (c : ℕ) (m : Fin N) :
    (_root_.Polygon.rotate^[c] p) m = p ⟨((m : ℕ) + c) % N, Nat.mod_lt _ m.pos⟩ := by
  induction c generalizing p with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt m.2).symm
  | succ c ih =>
    rw [Function.iterate_succ_apply, ih, _root_.Polygon.rotate_apply]
    congr 1
    apply Fin.ext
    rw [val_finRotate]
    simp only
    rw [Nat.mod_add_mod, Nat.add_assoc]

theorem isSimple_rotate_iterate_iff (p : _root_.Polygon Pt N) (c : ℕ) :
    (_root_.Polygon.rotate^[c] p).IsSimple ℝ ↔ p.IsSimple ℝ := by
  induction c generalizing p with
  | zero => rfl
  | succ c ih => rw [Function.iterate_succ_apply, ih, _root_.Polygon.isSimple_rotate_iff]

theorem boundary_rotate_iterate (p : _root_.Polygon Pt N) (c : ℕ) :
    (_root_.Polygon.rotate^[c] p).boundary ℝ = p.boundary ℝ := by
  induction c generalizing p with
  | zero => rfl
  | succ c ih => rw [Function.iterate_succ_apply, ih, _root_.Polygon.boundary_rotate]

end PolygonRotate

namespace NeighbourlyMap

variable {n : ℕ} (T : NeighbourlyMap n)

/-- **Relabelling the link traversal.** The traversal of the link of `f` in the relabelled map is
the image under `π` of the traversal of the link of `π⁻¹ f`, started elsewhere (`r`), forwards or
backwards (one step backwards is `n - 2` steps forwards). -/
theorem relabel_linkSeq (π : Equiv.Perm (Fin n)) (f : Fin n) :
    ∃ r : ℕ, (∀ m : ℕ, (T.relabel π).linkSeq f m = π (T.linkSeq (π.symm f) (r + m))) ∨
      (∀ m : ℕ, (T.relabel π).linkSeq f m = π (T.linkSeq (π.symm f) (r + (n - 2) * m))) := by
  have hn := T.four_le
  set g := π.symm f with hg
  set T' := T.relabel π
  set σ := T.linkPerm g
  set ρ : Equiv.Perm (Fin n) := π * σ * π⁻¹ with hρdef
  have hρ_apply : ∀ x, ρ x = π (σ (π.symm x)) := fun x => rfl
  have hσc := T.linkPerm_isCycleOn g
  have hρc : ρ.IsCycleOn {x | x ≠ f} := by
    have h := hσc.conj (g := π)
    convert h using 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hy
      exact ⟨π.symm y, fun e => hy (by rw [hg] at e; simpa using congrArg π e), by simp⟩
    · rintro ⟨x, hx, rfl⟩ e
      exact hx (by rw [hg, ← e]; simp)
  have hσ' := T'.linkPerm_isCycleOn f
  have hadj : ∀ a b, a ≠ f → b ≠ f →
      (ρ a = b ∨ ρ b = a ↔ T'.linkPerm f a = b ∨ T'.linkPerm f b = a) := by
    intro a b ha hb
    have ha' : π.symm a ≠ g := fun e => ha (by simpa [hg] using congrArg π e)
    have hb' : π.symm b ≠ g := fun e => hb (by simpa [hg] using congrArg π e)
    rw [← T'.mem_triples_iff_linkPerm f a b ha hb, T.mem_relabel_iff π,
      T.mem_triples_iff_linkPerm g _ _ ha' hb', hρ_apply, hρ_apply]
    simp only [← Equiv.eq_symm_apply]
    exact Iff.rfl
  set s' := T'.linkStart f
  have hs' : s' ≠ f := T'.linkStart_ne f
  have hs'g : π.symm s' ≠ g := fun e => hs' (by simpa [hg] using congrArg π e)
  -- `π⁻¹ s'` is reached from the start of the traversal of `g`
  obtain ⟨r, -, hr⟩ : ∃ r < (Finset.univ.erase g).card,
      (σ ^ r) (T.linkStart g) = π.symm s' := by
    have h := hσc
    rw [setOf_ne_eq_coe] at h
    exact h.exists_pow_eq (by simp [T.linkStart_ne g]) (by simpa using hs'g)
  have hseq : ∀ k : ℕ, (σ ^ k) (π.symm s') = T.linkSeq g (r + k) := by
    intro k
    unfold linkSeq
    rw [← hr, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm]
  have hρmaps : ∀ x, x ≠ f → ρ x ≠ f := fun x hx => hρc.1.mapsTo hx
  have hρpow : ∀ k : ℕ, (ρ ^ k) s' = π ((σ ^ k) (π.symm s')) := by
    intro k
    rw [hρdef, conj_pow]
    rfl
  refine ⟨r, ?_⟩
  rcases (hadj s' (T'.linkPerm f s') hs' (hσ'.1.mapsTo hs')).mpr (Or.inl rfl) with h | h
  · left
    have key := eq_of_isCycleOn_of_adj hn hρc hσ' hadj hs' h.symm
    intro m
    show (T'.linkPerm f ^ m) s' = _
    rw [(pow_apply_eq_of_eqOn hρmaps key hs' m).1, hρpow, hseq]
  · right
    have hinvc : ρ⁻¹.IsCycleOn {x | x ≠ f} := Equiv.Perm.isCycleOn_inv.mpr hρc
    have hadj' : ∀ a b, a ≠ f → b ≠ f →
        (ρ⁻¹ a = b ∨ ρ⁻¹ b = a ↔ T'.linkPerm f a = b ∨ T'.linkPerm f b = a) := by
      intro a b ha hb
      rw [← hadj a b ha hb]
      simp only [Equiv.Perm.inv_eq_iff_eq]; tauto
    have h1 : T'.linkPerm f s' = ρ⁻¹ s' := by rw [Equiv.Perm.eq_inv_iff_eq]; exact h
    have key := eq_of_isCycleOn_of_adj hn hinvc hσ' hadj' hs' h1
    have hinvmaps : ∀ x, x ≠ f → ρ⁻¹ x ≠ f := fun x hx => hinvc.1.mapsTo hx
    -- `ρ⁻¹ = ρ ^ (n - 2)`
    have hρpow_card : ρ ^ (n - 1) = 1 := by
      rw [hρdef, conj_pow, T.linkPerm_pow_card]; simp
    have hinv : ρ⁻¹ = ρ ^ (n - 2) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', show n - 2 + 1 = n - 1 by omega, hρpow_card]
    intro m
    show (T'.linkPerm f ^ m) s' = _
    rw [(pow_apply_eq_of_eqOn hinvmaps key hs' m).1, hinv, ← pow_mul, hρpow, hseq]

end NeighbourlyMap

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

theorem vertexPt_relabel (π : Equiv.Perm (Fin n)) (i j k : Fin n) :
    vertexPt (q ∘ π.symm) i j k = vertexPt q (π.symm i) (π.symm j) (π.symm k) := rfl

theorem idx_aux (N r m : ℕ) (hm : m < N) :
    (r + (N - 1) * m) % N = ((N - m) % N + r) % N := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.mod_eq_of_lt (show N - (k + 1) < N by omega)]
    have : r + (N - 1) * (k + 1) = N - (k + 1) + r + N * k := by
      obtain ⟨p, rfl⟩ : ∃ p, N = p + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : p + 1 - (k + 1) + k = p := by omega
      nlinarith
    rw [this, Nat.add_mul_mod_self_left]

namespace NeighbourlyMap

/-- The face polygon of `f` in the relabelled map is a rotation of the face polygon of `π⁻¹ f`,
possibly reversed. -/
theorem relabel_facePolygon (T : NeighbourlyMap n) (q : Fin n → Covec) (π : Equiv.Perm (Fin n))
    (f : Fin n) :
    ∃ c : ℕ, (T.relabel π).facePolygon (q ∘ π.symm) f =
        _root_.Polygon.rotate^[c] (T.facePolygon q (π.symm f)) ∨
      (T.relabel π).facePolygon (q ∘ π.symm) f =
        (_root_.Polygon.rotate^[c] (T.facePolygon q (π.symm f))).reverse := by
  have hn := T.four_le
  set g := π.symm f
  have hfg : π.symm f = g := rfl
  obtain ⟨r, h | h⟩ := T.relabel_linkSeq π f
  · refine ⟨r, Or.inl (polygon_eq_of_apply fun m => ?_)⟩
    rw [rotate_iterate_apply]
    show vertexPt (q ∘ π.symm) f ((T.relabel π).linkSeq f m) ((T.relabel π).linkSeq f (m + 1)) =
      vertexPt q g (T.linkSeq g ((m + r) % (n - 1))) (T.linkSeq g ((m + r) % (n - 1) + 1))
    rw [h, h, vertexPt_relabel, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hfg,
      T.linkSeq_mod, ← T.linkSeq_mod g ((m + r) % (n - 1) + 1), Nat.mod_add_mod,
      T.linkSeq_mod, Nat.add_comm (m : ℕ) r, Nat.add_assoc]
  · refine ⟨r + (n - 2), Or.inr (polygon_eq_of_apply fun m => ?_)⟩
    rw [_root_.Polygon.reverse_apply, rotate_iterate_apply]
    show vertexPt (q ∘ π.symm) f ((T.relabel π).linkSeq f m) ((T.relabel π).linkSeq f (m + 1)) =
      vertexPt q g (T.linkSeq g (((-m : Fin (n - 1)) + (r + (n - 2))) % (n - 1)))
        (T.linkSeq g (((-m : Fin (n - 1)) + (r + (n - 2))) % (n - 1) + 1))
    rw [h, h, vertexPt_relabel, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hfg,
      vertexPt_swap23, ← T.linkSeq_mod g (_ % (n - 1) + 1), Nat.mod_add_mod, T.linkSeq_mod,
      T.linkSeq_mod]
    -- index arithmetic modulo `n - 1`
    have hm := m.2
    rw [Fin.val_neg']
    have hN : n - 2 = (n - 1) - 1 := by omega
    have H := idx_aux (n - 1) r m hm
    rw [hN]
    have e1 : ∀ x y, x % (n - 1) = y % (n - 1) → T.linkSeq g x = T.linkSeq g y :=
      fun x y hxy => by rw [← T.linkSeq_mod g x, hxy, T.linkSeq_mod]
    congr 1
    · apply e1
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_mod, H, ← Nat.add_mod, ← Nat.add_assoc]
    · apply e1
      rw [H, show (n - 1 - m) % (n - 1) + (r + (n - 1 - 1)) + 1 =
        (n - 1 - m) % (n - 1) + r + (n - 1) by omega, Nat.add_mod_right]

theorem relabel_facePolygon_isSimple (T : NeighbourlyMap n) (q : Fin n → Covec)
    (π : Equiv.Perm (Fin n)) (f : Fin n) :
    ((T.relabel π).facePolygon (q ∘ π.symm) f).IsSimple ℝ ↔
      (T.facePolygon q (π.symm f)).IsSimple ℝ := by
  obtain ⟨c, h | h⟩ := T.relabel_facePolygon q π f <;> rw [h]
  · exact isSimple_rotate_iterate_iff _ c
  · rw [_root_.Polygon.isSimple_reverse_iff]; exact isSimple_rotate_iterate_iff _ c

theorem relabel_faceBoundary (T : NeighbourlyMap n) (q : Fin n → Covec)
    (π : Equiv.Perm (Fin n)) (f : Fin n) :
    (T.relabel π).faceBoundary (q ∘ π.symm) f = T.faceBoundary q (π.symm f) := by
  unfold faceBoundary
  obtain ⟨c, h | h⟩ := T.relabel_facePolygon q π f <;> rw [h]
  · exact boundary_rotate_iterate _ c
  · rw [_root_.Polygon.boundary_reverse]; exact boundary_rotate_iterate _ c

theorem relabel_face (T : NeighbourlyMap n) (q : Fin n → Covec) (π : Equiv.Perm (Fin n))
    (f : Fin n) : (T.relabel π).face (q ∘ π.symm) f = T.face q (π.symm f) := by
  unfold face
  rw [relabel_faceBoundary]
  rfl

theorem relabel_edge (T : NeighbourlyMap n) (q : Fin n → Covec) (π : Equiv.Perm (Fin n))
    (i j : Fin n) : (T.relabel π).edge (q ∘ π.symm) i j = T.edge q (π.symm i) (π.symm j) := by
  unfold edge
  rw [relabel_ends]
  congr 1
  ext x
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding,
    vertexPt_relabel]
  constructor
  · rintro ⟨k, ⟨k', hk', rfl⟩, rfl⟩
    exact ⟨k', hk', by simp⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨π k, ⟨k, hk, rfl⟩, by simp⟩

end NeighbourlyMap

/-- Relabelling the faces of a map by `π` and permuting the covectors accordingly (the new face
`π f` carries the old covector `q f`) keeps a realization. -/
theorem IsRealization.relabel (h : IsRealization T q) (π : Equiv.Perm (Fin n)) :
    IsRealization (T.relabel π) (q ∘ π.symm) where
  indep i j k hijk := h.indep _ _ _ ((T.mem_relabel_iff π i j k).mp hijk)
  distinct i j k i' j' k' h1 h2 he := by
    have := h.distinct _ _ _ _ _ _ ((T.mem_relabel_iff π i j k).mp h1)
      ((T.mem_relabel_iff π i' j' k').mp h2) he
    have := congrArg (Finset.map π.toEmbedding) this
    simpa [Finset.map_insert, Finset.map_singleton] using this
  simple f := (T.relabel_facePolygon_isSimple q π f).mpr (h.simple _)
  inter i j hij := by
    rw [NeighbourlyMap.relabel_face, NeighbourlyMap.relabel_face, NeighbourlyMap.relabel_edge]
    exact h.inter _ _ (fun e => hij (π.symm.injective e))
  planes_ne i j hij := h.planes_ne _ _ (fun e => hij (π.symm.injective e))

end K12

end

end
