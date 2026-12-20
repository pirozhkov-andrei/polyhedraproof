module

public import K12.Defs.Realization
public import K12.Steps.Polygons

/-!
# The gauge (paper: lem:gaugegroup, cor:gauge)

Two operations preserve weak realizations and act on bracket signs:
* `q_i ↦ -q_i` (same plane) flips exactly the brackets containing the label `i.succ`;
* the point reflection `x ↦ -x` of `ℝ³` acts on covectors by `(a,b,c,d) ↦ (-a,-b,-c,d)`
  (it fixes `q0`) and flips every bracket.
The explicit element `gaugeEps`, `gaugeGamma` of the group they generate moves every weak
realization in general position into gauge (the article shows that the 13 functionals of
`gaugeBrackets` form a basis; that is not needed, and not proved, here).

**Proof organization.** Both operations are handled through general lemmas: rescaling every
covector by a non-zero factor (`WeakRealization.smul`, `bracketSet_ext_smul`) keeps planes and
vertices, hence all of the weak realization; the reflection maps vertices, edges, polygons and
regions by `x ↦ -x` (`facePolygon_reflect`, `edge_reflect`, `faceBoundary_reflect`, and the
naturality of the region `K12.regionIn_map`). For `exists_gauged`, the element of the
group is written down explicitly (`gaugeEps`, `gaugeGamma`): it is the inverse of the 13×13
matrix of the functionals of `gaugeBrackets` over `𝔽₂`, applied to the sign pattern; that it
solves the 13 equations is checked bracket by bracket by xor arithmetic.
-/

@[expose] public section

noncomputable section

namespace K12

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

/-- The covector of the image of a plane under the point reflection `x ↦ -x`. -/
def reflectCovec (c : Covec) : Covec := ![-c 0, -c 1, -c 2, c 3]

open Matrix

/-! ### Signs of bits -/

/-- `bitSign b = (-1)^b`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

theorem bitSign_xor (a b : Bool) : bitSign (a ^^ b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> simp [bitSign]

@[simp] theorem bitSign_true : bitSign true = -1 := rfl

@[simp] theorem bitSign_false : bitSign false = 1 := rfl

theorem bitSign_ne_zero (b : Bool) : bitSign b ≠ 0 := by
  cases b <;> simp [bitSign]

theorem bitSign_mul_pos {e : Bool} {x : ℝ} (he : e = negBit x) (hx : x ≠ 0) :
    0 < bitSign e * x := by
  subst he
  rcases lt_or_gt_of_ne hx with h | h
  · have hs : bitSign (negBit x) * x = -x := by
      rw [show negBit x = true from decide_eq_true h, bitSign_true, neg_one_mul]
    rw [hs]; linarith
  · have hs : bitSign (negBit x) * x = x := by
      rw [show negBit x = false from decide_eq_false (not_lt.mpr h.le), bitSign_false, one_mul]
    rw [hs]; exact h

/-! ### Rows of a bracket rescaled or reflected -/

/-- Rescaling the rows of a bracket multiplies it by the product of the factors. -/
theorem bracketSet_smul_rows {m : ℕ} (t : Fin m → ℝ) (Q : Fin m → Covec)
    (S : Finset (Fin m)) :
    bracketSet (fun x => t x • Q x) S = (∏ x ∈ S, t x) * bracketSet Q S := by
  unfold bracketSet
  split_ifs with h
  · have hM : (Matrix.of fun r => t (S.orderEmbOfFin h r) • Q (S.orderEmbOfFin h r)) =
        Matrix.diagonal (fun r => t (S.orderEmbOfFin h r)) *
          Matrix.of fun r => Q (S.orderEmbOfFin h r) := by
      ext r k
      simp [Matrix.diagonal_mul]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
    congr 1
    conv_rhs => rw [← S.map_orderEmbOfFin_univ h, Finset.prod_map]
    rfl
  · simp

theorem ext_smul (s : Fin n → ℝ) (q : Fin n → Covec) :
    ext (fun a => s a • q a) = fun x => (Fin.cons (1 : ℝ) s : Fin (n + 1) → ℝ) x • ext q x := by
  funext x
  refine Fin.cases ?_ (fun a => ?_) x <;> simp [ext]

/-- Rescaling the covectors `q a` by `s a` multiplies a bracket by the factors of its labels
(`q0` is not rescaled). -/
theorem bracketSet_ext_smul (s : Fin n → ℝ) (q : Fin n → Covec) (S : Finset (Fin (n + 1))) :
    bracketSet (ext (fun a => s a • q a)) S =
      (∏ x ∈ S, (Fin.cons (1 : ℝ) s : Fin (n + 1) → ℝ) x) * bracketSet (ext q) S := by
  rw [ext_smul, bracketSet_smul_rows]

theorem update_neg_eq_smul (q : Fin n → Covec) (i : Fin n) :
    Function.update q i (-q i) = fun a => (if a = i then -1 else 1 : ℝ) • q a := by
  funext a
  by_cases h : a = i
  · subst h; simp
  · simp [h]

theorem reflectCovec_q0 : reflectCovec q0 = q0 := by
  ext k; fin_cases k <;> simp [reflectCovec, q0]

theorem ext_reflect (q : Fin n → Covec) :
    ext (fun i => reflectCovec (q i)) = fun x => reflectCovec (ext q x) := by
  funext x
  refine Fin.cases ?_ (fun a => ?_) x
  · simp [reflectCovec_q0]
  · simp

theorem bracketSet_reflect_rows {m : ℕ} (Q : Fin m → Covec) (S : Finset (Fin m))
    (hS : S.card = 4) :
    bracketSet (fun x => reflectCovec (Q x)) S = - bracketSet Q S := by
  unfold bracketSet
  simp only [hS, ↓reduceDIte]
  have hM : (Matrix.of fun r => reflectCovec (Q (S.orderEmbOfFin hS r))) =
      (Matrix.of fun r => Q (S.orderEmbOfFin hS r)) * Matrix.diagonal ![-1, -1, -1, 1] := by
    ext r k
    rw [Matrix.mul_diagonal]
    fin_cases k <;> simp [reflectCovec]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

/-! ### Geometry of rescaled covectors -/

theorem Covec.eval_smul (s : ℝ) (c : Covec) (x : Pt) : (s • c).eval x = s * c.eval x := by
  simp only [Covec.eval, normal, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem plane_smul (c : Covec) {s : ℝ} (hs : s ≠ 0) : plane (s • c) = plane c := by
  ext x
  simp [Covec.eval_smul, hs]

theorem normalDet_smul (s : Fin n → ℝ) (q : Fin n → Covec) (i j k : Fin n) :
    normalDet (fun a => s a • q a) i j k = s i * s j * s k * normalDet q i j k := by
  simp only [normalDet, normalMatrix, Matrix.det_fin_three, normal, Pi.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Two families with the same planes and the same degenerate triples have the same vertices. -/
theorem vertexPt_eq_of_plane_eq {q q' : Fin n → Covec} (hp : ∀ a, plane (q' a) = plane (q a))
    (hd : ∀ a b c, normalDet q' a b c = 0 ↔ normalDet q a b c = 0) (a b c : Fin n) :
    vertexPt q' a b c = vertexPt q a b c := by
  by_cases h : normalDet q a b c = 0
  · rw [vertexPt_of_normalDet_eq_zero h, vertexPt_of_normalDet_eq_zero ((hd a b c).mpr h)]
  · have h' : normalDet q' a b c ≠ 0 := fun h0 => h ((hd a b c).mp h0)
    obtain ⟨h1, h2, h3⟩ := vertexPt_mem_plane h
    exact (eq_vertexPt_of_mem_plane h' (by rw [hp]; exact h1) (by rw [hp]; exact h2)
      (by rw [hp]; exact h3)).symm

/-- A weak realization only depends on the planes and on which normal triples are
independent. -/
theorem WeakRealization.of_plane_eq {q' : Fin n → Covec} (hw : WeakRealization T q)
    (hp : ∀ a, plane (q' a) = plane (q a))
    (hd : ∀ a b c, normalDet q' a b c = 0 ↔ normalDet q a b c = 0) :
    WeakRealization T q' := by
  have hv : vertexPt q' = vertexPt q := by
    funext a b c; exact vertexPt_eq_of_plane_eq hp hd a b c
  have hpoly : ∀ f, T.facePolygon q' f = T.facePolygon q f := fun f => by
    simp only [NeighbourlyMap.facePolygon, hv]
  have hedge : ∀ f a, T.edge q' f a = T.edge q f a := fun f a => by
    simp only [NeighbourlyMap.edge, hv]
  have hrefl : ∀ f a b, T.IsReflexAt q' f a b ↔ T.IsReflexAt q f a b := fun f a b => by
    simp only [NeighbourlyMap.IsReflexAt, NeighbourlyMap.faceBoundary, hedge, hpoly, hp, hv]
  refine ⟨fun i j k h => ?_, fun i j k i' j' k' h h' he => ?_, fun f => ?_, fun f g h hm => ?_⟩
  · rw [linearIndependent_iff_normalDet_ne_zero, ne_eq, hd, ← ne_eq,
      ← linearIndependent_iff_normalDet_ne_zero]
    exact hw.indep i j k h
  · rw [hv] at he; exact hw.distinct i j k i' j' k' h h' he
  · rw [hpoly]; exact hw.simple f
  · rw [hrefl, hrefl]; exact hw.oneReflex f g h hm

/-- Rescaling the covectors by non-zero factors keeps a weak realization (same planes, same
vertices). -/
theorem WeakRealization.smul (hw : WeakRealization T q) (s : Fin n → ℝ) (hs : ∀ a, s a ≠ 0) :
    WeakRealization T (fun a => s a • q a) :=
  hw.of_plane_eq (fun a => plane_smul (q a) (hs a)) (fun a b c => by
    rw [normalDet_smul]; simp [hs])

/-! ### Geometry of the reflection `x ↦ -x` -/

/-- The point reflection `x ↦ -x` of `ℝ³`. -/
def negE : Pt ≃ᵃ[ℝ] Pt := (LinearEquiv.neg ℝ).toAffineEquiv

@[simp] theorem negE_apply (x : Pt) : negE x = -x := rfl

@[simp] theorem negE_toAffineMap_apply (x : Pt) : (negE : Pt →ᵃ[ℝ] Pt) x = -x := rfl

theorem Covec.eval_reflect (c : Covec) (x : Pt) : (reflectCovec c).eval x = c.eval (-x) := by
  simp only [Covec.eval, normal, reflectCovec, dotProduct, Fin.sum_univ_three, WithLp.ofLp_neg,
    Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem plane_reflect (c : Covec) :
    plane (reflectCovec c) = (plane c).map (negE : Pt →ᵃ[ℝ] Pt) := by
  ext x
  rw [AffineSubspace.mem_map]
  constructor
  · intro h
    exact ⟨-x, by simpa [Covec.eval_reflect] using h, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [Covec.eval_reflect] using hy

theorem normalDet_reflect (q : Fin n → Covec) (i j k : Fin n) :
    normalDet (fun a => reflectCovec (q a)) i j k = - normalDet q i j k := by
  simp only [normalDet, normalMatrix, Matrix.det_fin_three, normal, reflectCovec,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem vertexPt_reflect (q : Fin n → Covec) (a b c : Fin n) :
    vertexPt (fun i => reflectCovec (q i)) a b c = negE (vertexPt q a b c) := by
  by_cases h : normalDet q a b c = 0
  · rw [vertexPt_of_normalDet_eq_zero h, vertexPt_of_normalDet_eq_zero
      (by rw [normalDet_reflect, h, neg_zero])]
    simp
  · have h' : normalDet (fun i => reflectCovec (q i)) a b c ≠ 0 := by
      rw [normalDet_reflect]; exact neg_ne_zero.mpr h
    obtain ⟨h1, h2, h3⟩ := vertexPt_mem_plane h
    simp only [mem_plane] at h1 h2 h3
    refine (eq_vertexPt_of_mem_plane h' ?_ ?_ ?_).symm <;>
      simpa [Covec.eval_reflect]

theorem polygon_eq_map {k : ℕ} (P p : Polygon Pt k) (g : Pt → Pt) (h : ∀ i, P i = g (p i)) :
    P = p.map g := by
  rcases P with ⟨v⟩
  generalize hQ : p.map g = Q
  rcases Q with ⟨u⟩
  congr 1
  funext i
  have := Polygon.map_apply g p i
  rw [hQ] at this
  exact (h i).trans this.symm

theorem facePolygon_reflect (f : Fin n) :
    T.facePolygon (fun i => reflectCovec (q i)) f =
      (T.facePolygon q f).map (negE : Pt →ᵃ[ℝ] Pt) := by
  refine polygon_eq_map _ _ _ fun m => ?_
  simp only [NeighbourlyMap.facePolygon, vertexPt_reflect]
  rfl

theorem faceBoundary_reflect (f : Fin n) :
    T.faceBoundary (fun i => reflectCovec (q i)) f = negE '' T.faceBoundary q f := by
  rw [NeighbourlyMap.faceBoundary, facePolygon_reflect, Polygon.boundary_map]
  rfl

theorem edge_reflect (f a : Fin n) :
    T.edge (fun i => reflectCovec (q i)) f a = negE '' T.edge q f a := by
  have := AffineMap.image_convexHull (negE : Pt →ᵃ[ℝ] Pt)
    ((fun k => vertexPt q f a k) '' (T.ends f a : Set (Fin n)))
  simp only [NeighbourlyMap.edge, vertexPt_reflect]
  rw [show (negE '' _ : Set Pt) = (negE : Pt →ᵃ[ℝ] Pt) '' _ from rfl, this, Set.image_image]
  rfl

/-- Reflexness is invariant under the reflection (it uses the naturality of the region,
`regionIn_map`). -/
theorem isReflexAtIn_reflect (H : AffineSubspace ℝ Pt) (C : Set Pt) (v w : Pt) :
    IsReflexAtIn (H.map (negE : Pt →ᵃ[ℝ] Pt)) (negE '' C) (negE v) (negE w) ↔
      IsReflexAtIn H C v w := by
  unfold IsReflexAtIn GermAwayIn
  rw [regionIn_map]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun t => ?_)
  have hpt : negE v + t • (negE v - negE w) = negE (v + t • (v - w)) := by
    simp only [negE_apply]; module
  rw [hpt, Set.mem_sdiff, Set.mem_sdiff, negE.injective.mem_set_image,
    negE.injective.mem_set_image]

theorem isReflexAt_reflect (f a b : Fin n) :
    T.IsReflexAt (fun i => reflectCovec (q i)) f a b ↔ T.IsReflexAt q f a b := by
  unfold NeighbourlyMap.IsReflexAt
  rw [edge_reflect, faceBoundary_reflect, plane_reflect, vertexPt_reflect, Set.exists_mem_image]
  refine exists_congr fun w => and_congr_right fun _ => and_congr ?_ ?_
  · exact not_congr negE.injective.eq_iff
  · exact isReflexAtIn_reflect _ _ _ _

/-- Negating one covector multiplies the brackets containing its label by `-1`. -/
theorem bracketSet_ext_neg (q : Fin n → Covec) (i : Fin n) (S : Finset (Fin (n + 1))) :
    bracketSet (ext (Function.update q i (-q i))) S =
      (if i.succ ∈ S then -1 else 1) * bracketSet (ext q) S := by
  rw [update_neg_eq_smul, bracketSet_ext_smul]
  congr 1
  have hc : (Fin.cons (1 : ℝ) (fun a => if a = i then -1 else 1) : Fin (n + 1) → ℝ) =
      fun x => if x = i.succ then -1 else 1 := by
    funext x
    refine Fin.cases ?_ (fun a => ?_) x
    · simp [(Fin.succ_ne_zero i).symm]
    · simp [Fin.succ_inj]
  rw [hc, Finset.prod_ite_eq']

/-- Reflecting all covectors negates every bracket (`q0` is fixed, `det M⁻¹ = -1`). -/
theorem bracketSet_ext_reflect (q : Fin n → Covec) (S : Finset (Fin (n + 1))) (hS : S.card = 4) :
    bracketSet (ext (fun i => reflectCovec (q i))) S = - bracketSet (ext q) S := by
  rw [ext_reflect, bracketSet_reflect_rows _ _ hS]

/-- Negating a covector keeps a weak realization (same planes, same vertices). -/
theorem WeakRealization.neg (hw : WeakRealization T q) (i : Fin n) :
    WeakRealization T (Function.update q i (-q i)) := by
  rw [update_neg_eq_smul]
  exact hw.smul _ fun a => by split_ifs <;> norm_num

/-- The mirror image of a weak realization under `x ↦ -x` is a weak realization of the same map
(planes, vertices, polygons and regions are mirrored; reflexness is preserved). -/
theorem WeakRealization.reflect (hw : WeakRealization T q) :
    WeakRealization T (fun i => reflectCovec (q i)) := by
  refine ⟨fun i j k h => ?_, fun i j k i' j' k' h h' he => ?_, fun f => ?_, fun f g h hm => ?_⟩
  · refine (linearIndependent_iff_normalDet_ne_zero (fun a => reflectCovec (q a)) i j k).mpr ?_
    rw [normalDet_reflect, neg_ne_zero, ← linearIndependent_iff_normalDet_ne_zero]
    exact hw.indep i j k h
  · rw [vertexPt_reflect, vertexPt_reflect] at he
    exact hw.distinct i j k i' j' k' h h' (negE.injective he)
  · rw [facePolygon_reflect, Polygon.isSimple_map_iff negE.injective]
    exact hw.simple f
  · rw [isReflexAt_reflect, isReflexAt_reflect]
    exact hw.oneReflex f g h hm

/-! ### The gauge element (paper: cor:gauge) -/

/-- The negativity bit `X_{S_k}` of the `k`-th pinned bracket (`k = 0..12` in the order of
`gaugeBrackets`: `S_k = {0,1,2,k+3}` for `k ≤ 9`, then `{0,1,3,4}, {1,2,3,4}, {0,2,3,4}`). -/
def gaugeBit (q : Fin 12 → Covec) (k : Fin 13) : Bool :=
  negBit (bracketSet (ext q) (gaugeBrackets.getD k ∅))

/-- The reflection bit `γ` of the gauge element. With `c₁, c₂, c₃` the bits of the brackets
`{0,1,3,4}, {1,2,3,4}, {0,2,3,4}` (`gaugeBit 10, 11, 12`) and `b_j` that of `{0,1,2,j}`
(`gaugeBit (j-3)`): `γ = c₁ ⊕ c₂ ⊕ c₃ ⊕ b₃ ⊕ b₄`. -/
def gaugeGamma (q : Fin 12 → Covec) : Bool :=
  gaugeBit q 10 ^^ gaugeBit q 11 ^^ gaugeBit q 12 ^^ gaugeBit q 0 ^^ gaugeBit q 1

/-- The reorientation bits `ε_x`, indexed by the labels (`ε_0 = 0`): `ε₁ = c₂ ⊕ c₃`,
`ε₂ = c₁ ⊕ c₂`, `ε_j = b_j ⊕ c₂ ⊕ b₃ ⊕ b₄` for `j ≥ 3` (notation of `gaugeGamma`). Together with
`gaugeGamma` this is the unique solution of `γ ⊕ ⊕_{x ∈ S_k} ε_x = X_{S_k}`, `k = 0..12`: it is the
inverse over `𝔽₂` of the matrix of the functionals of `gaugeBrackets` applied to the pattern. -/
def gaugeEps (q : Fin 12 → Covec) (x : Fin 13) : Bool :=
  if x = 0 then false
  else if x = 1 then gaugeBit q 11 ^^ gaugeBit q 12
  else if x = 2 then gaugeBit q 10 ^^ gaugeBit q 11
  else gaugeBit q (x - 3) ^^ gaugeBit q 11 ^^ gaugeBit q 0 ^^ gaugeBit q 1

theorem xor_cancel_left' (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

/-- A pinned bracket is positive after the transformation once its xor equation holds. -/
theorem gauge_pos {a b c d : Fin 13} (ha : a ∉ ({b, c, d} : Finset (Fin 13)))
    (hb : b ∉ ({c, d} : Finset (Fin 13))) (hc : c ≠ d) {γ : Bool} {ε : Fin 13 → Bool} {x : ℝ}
    (hx : x ≠ 0) (h : (γ ^^ (ε a ^^ ε b ^^ ε c ^^ ε d)) = negBit x) :
    0 < bitSign γ * ((∏ y ∈ ({a, b, c, d} : Finset (Fin 13)), bitSign (ε y)) * x) := by
  have hp : ∏ y ∈ ({a, b, c, d} : Finset (Fin 13)), bitSign (ε y) =
      bitSign (ε a ^^ ε b ^^ ε c ^^ ε d) := by
    rw [Finset.prod_insert ha, Finset.prod_insert hb,
      Finset.prod_insert (by simpa using hc), Finset.prod_singleton]
    simp only [bitSign_xor]
    ring
  rw [hp, ← mul_assoc, ← bitSign_xor]
  exact bitSign_mul_pos h hx

-- `all_goals rfl` below is a no-op when `simp only` already closes a bracket's goal.
set_option linter.unusedTactic false in
/-- **cor:gauge**: a weak realization in general position can be moved by the group generated by
the two operations into gauge. -/
theorem exists_gauged {T : NeighbourlyMap 12} {q : Fin 12 → Covec} (hw : WeakRealization T q)
    (hG : GeneralPosition q) :
    ∃ q', WeakRealization T q' ∧ GeneralPosition q' ∧ Gauged q' := by
  let q1 : Fin 12 → Covec := fun a => bitSign (gaugeEps q a.succ) • q a
  have hw1 : WeakRealization T q1 := hw.smul _ fun a => bitSign_ne_zero _
  have hb1 : ∀ S, bracketSet (ext q1) S =
      (∏ x ∈ S, bitSign (gaugeEps q x)) * bracketSet (ext q) S := by
    intro S
    rw [bracketSet_ext_smul]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    refine Fin.cases ?_ (fun a => ?_) x
    · simp [gaugeEps, bitSign]
    · simp
  have main : ∃ q', WeakRealization T q' ∧ ∀ S : Finset (Fin 13), S.card = 4 →
      bracketSet (ext q') S =
        bitSign (gaugeGamma q) * ((∏ x ∈ S, bitSign (gaugeEps q x)) * bracketSet (ext q) S) := by
    cases gaugeGamma q
    · exact ⟨q1, hw1, fun S _ => by rw [hb1]; simp [bitSign]⟩
    · exact ⟨_, hw1.reflect, fun S hS => by
        rw [bracketSet_ext_reflect _ S hS, hb1]; simp [bitSign]⟩
  obtain ⟨q', hw', hq'⟩ := main
  refine ⟨q', hw', fun S hS => ?_, fun S hS => ?_⟩
  · rw [hq' S hS]
    exact mul_ne_zero (bitSign_ne_zero _) (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ => bitSign_ne_zero _) (hG S hS))
  · simp only [gaugeBrackets, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [hq' _ (by decide)]
      refine gauge_pos (by decide) (by decide) (by decide) (hG _ (by decide)) ?_
      -- the xor normal form of the left side is the atom `gaugeBit q k`, defeq to the right side
      (simp only [gaugeGamma, gaugeEps, Fin.isValue, Fin.reduceEq, Fin.reduceSub, ↓reduceIte,
        Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, Bool.xor_self,
        Bool.false_xor, xor_cancel_left'])
      all_goals rfl

end K12

end

end
