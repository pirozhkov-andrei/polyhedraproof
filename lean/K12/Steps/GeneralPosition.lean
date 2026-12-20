module

public import K12.Defs.Realization
public import K12.Polygon.Face
public import K12.Polygon.Stable
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# General position (paper: thm:genpos, lem:onereflex, lem:step1, lem:step2)

The article proves thm:genpos by triangulating the faces and moving the planes. The Lean route
is simpler: a realization is a weak realization (lem:onereflex), weak realizations
form an open set of covector tuples, and (G) holds on a dense set (the product of the brackets
is a non-zero polynomial). `WeakRealization.exists_generalPosition` is proved here from these.
-/

@[expose] public section

noncomputable section

namespace K12

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

open Set Filter Topology Matrix

/-! ### lem:onereflex -/

namespace GenPos

/-- The point `v + t (v - u)`, `t > 0`, beyond `v` is not on the segment `[v, u]` when `u ≠ v`. -/
theorem notMem_segment_beyond {v u : Pt} (hne : u ≠ v) {t : ℝ} (ht : 0 < t) :
    v + t • (v - u) ∉ segment ℝ v u := by
  rintro ⟨a, b, ha, hb, hab, heq⟩
  have h1 : (b + t) • (u - v) = 0 := by
    rw [show a = 1 - b by linarith] at heq
    have : (1 - b) • v + b • u - (v + t • (v - u)) = 0 := by rw [heq, sub_self]
    rw [← this]; module
  rcases smul_eq_zero.mp h1 with h | h
  · linarith
  · exact hne (sub_eq_zero.mp h)

/-- `E(g,f) = E(f,g)`. -/
theorem edge_comm (f g : Fin n) : T.edge q g f = T.edge q f g := by
  have hends : T.ends g f = T.ends f g := by
    ext k; simp [NeighbourlyMap.ends, Finset.insert_comm]
  simp only [NeighbourlyMap.edge, hends, vertexPt_swap12]

/-- At a vertex `v = P_{fgh}` the edge `E(f,g)` is a segment `[v, u]`; if a reflex witness exists,
`u ≠ v` and the corner is reflex along `u`. -/
theorem exists_germ_of_isReflexAt {f g h : Fin n} (hfgh : {f, g, h} ∈ T.triples)
    (hr : T.IsReflexAt q f g h) :
    ∃ u, T.edge q f g = segment ℝ (vertexPt q f g h) u ∧ u ≠ vertexPt q f g h ∧
      GermAwayIn (T.face q f \ T.faceBoundary q f) (vertexPt q f g h) u := by
  obtain ⟨hg, -⟩ := T.ne_of_mem_triples hfgh
  have hhe : h ∈ (T.ends f g : Set (Fin n)) := by
    simp [NeighbourlyMap.ends, hfgh]
  rw [T.coe_ends hg] at hhe
  have hseg : ∃ u, T.edge q f g = segment ℝ (vertexPt q f g h) u := by
    rcases hhe with rfl | rfl
    · exact ⟨_, T.edge_eq q hg⟩
    · exact ⟨_, by rw [T.edge_eq q hg, segment_symm]⟩
  obtain ⟨u, hu⟩ := hseg
  obtain ⟨w, hw, hwv, hgerm⟩ := hr
  rw [hu] at hw
  have hne : u ≠ vertexPt q f g h := by
    rintro rfl
    rw [segment_same] at hw
    exact hwv hw
  exact ⟨u, hu, hne, (exists_segment_germ_iff hne).mp ⟨w, hw, hwv, hgerm⟩⟩

end GenPos

/-! ### Openness -/

namespace GenPos

theorem continuous_normalMatrix (i j k : Fin n) :
    Continuous fun q : Fin n → Covec => normalMatrix q i j k := by
  unfold normalMatrix
  refine continuous_pi fun r => continuous_pi fun c => ?_
  fin_cases r <;> fin_cases c <;> simp [normal] <;> fun_prop

theorem continuous_normalDet (i j k : Fin n) :
    Continuous fun q : Fin n → Covec => normalDet q i j k :=
  (continuous_normalMatrix i j k).matrix_det

/-- `P_{ijk}` (Cramer's rule) is continuous in the covectors where `det(n_i, n_j, n_k) ≠ 0`. -/
theorem continuousAt_vertexPt {q₀ : Fin n → Covec} {i j k : Fin n}
    (h : normalDet q₀ i j k ≠ 0) :
    ContinuousAt (fun q : Fin n → Covec => vertexPt q i j k) q₀ := by
  have hinv : ∀ q : Fin n → Covec, (normalMatrix q i j k)⁻¹ =
      (normalDet q i j k)⁻¹ • (normalMatrix q i j k).adjugate := fun q => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have hb : Continuous fun q : Fin n → Covec => ![-(q i 3), -(q j 3), -(q k 3)] := by
    refine continuous_pi fun r => ?_
    fin_cases r <;> simp <;> fun_prop
  have hA : ContinuousAt (fun q : Fin n → Covec =>
      (normalDet q i j k)⁻¹ • (normalMatrix q i j k).adjugate) q₀ :=
    ((continuous_normalDet i j k).continuousAt.inv₀ h).smul
      (continuous_normalMatrix i j k).matrix_adjugate.continuousAt
  have hmv : Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) => p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  unfold vertexPt
  simp_rw [hinv]
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp
    (hmv.continuousAt.comp (f := fun q => ((normalDet q i j k)⁻¹ •
      (normalMatrix q i j k).adjugate, ![-(q i 3), -(q j 3), -(q k 3)]))
      (hA.prodMk hb.continuousAt))

/-- Reflexness at the vertices is determined by the corner patterns of the face polygons. -/
theorem isReflexAt_iff_of_pattern {q q' : Fin n → Covec} (hq : R1R2 T q) (hq' : R1R2 T q')
    (hpat : ∀ f (m : Fin (n - 1)), (T.facePolygon q f).IsReflexCorner (plane (q f)) m ↔
      (T.facePolygon q' f).IsReflexCorner (plane (q' f)) m)
    {f a b : Fin n} (h : {f, a, b} ∈ T.triples) :
    T.IsReflexAt q f a b ↔ T.IsReflexAt q' f a b := by
  have key : ∀ u, u ≠ f →
      (T.IsReflexAt q f (T.linkPerm f u) u ↔ T.IsReflexAt q' f (T.linkPerm f u) u) := by
    intro u hu
    obtain ⟨m, rfl⟩ := T.exists_linkSeq_eq hu
    rw [← T.linkSeq_succ, hq.isReflexAt_iff_isReflexCorner', hq'.isReflexAt_iff_isReflexCorner']
    exact hpat f m
  obtain ⟨ha, hb⟩ := T.ne_of_mem_triples h
  rcases (T.mem_triples_iff_linkPerm f a b ha hb).mp h with hab | hba
  · subst hab
    rw [hq.isReflexAt_comm' h, hq'.isReflexAt_comm' h]
    exact key a ha
  · subst hba
    exact key b hb

end GenPos

/-! ### Density of (G) -/

namespace GenPos

open MvPolynomial

/-- The rows of the extended family `(q0, q_1, …, q_n)` as polynomials in the `4n` covector
entries `X (i, c) = q_i c`. -/
def extP : Fin (n + 1) → Fin 4 → MvPolynomial (Fin n × Fin 4) ℝ :=
  Fin.cons (fun c => C (q0 c)) (fun i c => X (i, c))

/-- The bracket `[S]` as a polynomial in the covector entries (`1` when `S` is not a 4-subset). -/
def bracketPoly (S : Finset (Fin (n + 1))) : MvPolynomial (Fin n × Fin 4) ℝ :=
  if h : S.card = 4 then (Matrix.of fun r c => extP (S.orderEmbOfFin h r) c).det else 1

theorem eval_extP (x : Fin n × Fin 4 → ℝ) (s : Fin (n + 1)) (c : Fin 4) :
    eval x (extP s c) = ext (Function.curry x) s c := by
  cases s using Fin.cases with
  | zero => simp [extP]
  | succ i => simp [extP, Function.curry]

theorem eval_bracketPoly (x : Fin n × Fin 4 → ℝ) (S : Finset (Fin (n + 1))) (h : S.card = 4) :
    eval x (bracketPoly S) = bracketSet (ext (Function.curry x)) S := by
  simp only [bracketPoly, bracketSet, h, ↓reduceDIte]
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp [RingHom.mapMatrix_apply, eval_extP]

/-- A point where the bracket `[S]` is `±1`: the rows of `S` are `e₃, e₀, e₁, e₂` in this order
(the row `q0 = e₃`, if `0 ∈ S`, is the first one). -/
def testPt (S : Finset (Fin (n + 1))) (h : S.card = 4) : Fin n × Fin 4 → ℝ :=
  fun p => if S.orderEmbOfFin h (p.2 + 1) = p.1.succ then 1 else 0

theorem bracketPoly_ne_zero (S : Finset (Fin (n + 1))) : bracketPoly S ≠ 0 := by
  by_cases h : S.card = 4
  · intro h0
    have := congrArg (eval (testPt S h)) h0
    rw [eval_bracketPoly _ _ h, map_zero] at this
    have hM : (Matrix.of fun r => ext (Function.curry (testPt S h)) (S.orderEmbOfFin h r)) =
        Equiv.Perm.permMatrix ℝ (Equiv.subRight (1 : Fin 4)) := by
      ext r c
      change _ = PEquiv.toMatrix (Equiv.subRight (1 : Fin 4)).toPEquiv r c
      simp only [Matrix.of_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
        Option.some_inj, Equiv.subRight_apply]
      rcases Fin.eq_zero_or_eq_succ (S.orderEmbOfFin h r) with h0 | ⟨i, hi⟩
      · have hr : r = 0 := by
          have : S.orderEmbOfFin h r ≤ S.orderEmbOfFin h 0 := by rw [h0]; exact Fin.zero_le _
          exact Fin.le_zero_iff.mp ((S.orderEmbOfFin h).le_iff_le.mp this)
        subst hr
        rw [h0, ext_zero]
        fin_cases c <;> simp [q0] <;> decide
      · have key : (S.orderEmbOfFin h (c + 1) = i.succ) ↔ (r - 1 = c) := by
          rw [← hi, (S.orderEmbOfFin h).injective.eq_iff, sub_eq_iff_eq_add, eq_comm]
        rw [hi, ext_succ]
        by_cases hc : r - 1 = c
        · simp [Function.curry, testPt, hc, key.mpr hc]
        · simp [Function.curry, testPt, hc, mt key.mp hc]
    simp only [bracketSet, h, ↓reduceDIte] at this
    rw [hM, Matrix.det_permutation] at this
    simp at this
  · simp [bracketPoly, h]

end GenPos

/-- **lem:onereflex**: a realization is a weak realization. Two reflex corners of `F^f` and `F^g`
at `P_{fgh}`, both read along `E(f,g)`, put a germ of the ray `R` opposite to `E(f,g)` in
`F^f ∩ F^g = E(f,g)` (R3), which misses `R`. -/
theorem IsRealization.toWeak (h : IsRealization T q) : WeakRealization T q := by
  refine ⟨h.indep, h.distinct, h.simple, fun f g k hfgk ⟨hf, hg⟩ => ?_⟩
  obtain ⟨u, hu, hne, hgf⟩ := GenPos.exists_germ_of_isReflexAt hfgk hf
  obtain ⟨hgf_ne, -⟩ := T.ne_of_mem_triples hfgk
  -- the reflex witness of `F^g`, read on the same segment
  obtain ⟨w, hw, hwv, hgerm⟩ := hg
  rw [GenPos.edge_comm, hu] at hw
  rw [vertexPt_swap12] at hwv hgerm
  have hgg := (exists_segment_germ_iff hne).mp ⟨w, hw, hwv, hgerm⟩
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((hgf.and hgg).and self_mem_nhdsWithin).exists
  have hmem : vertexPt q f g k + t • (vertexPt q f g k - u) ∈ T.edge q f g := by
    rw [← h.inter f g hgf_ne.symm]
    exact ⟨h1.1, h2.1⟩
  rw [hu] at hmem
  exact GenPos.notMem_segment_beyond hne ht hmem

/-- Weak realizations of a fixed map form an open set of covector tuples: (R1) is open, and by
`Polygon.eventually_stable` simplicity and the reflex pattern are locally constant. -/
theorem WeakRealization.isOpen (T : NeighbourlyMap n) :
    IsOpen {q : Fin n → Covec | WeakRealization T q} := by
  refine isOpen_iff_mem_nhds.mpr fun q₀ hw => ?_
  -- (R1)
  have hR1 : ∀ᶠ q in 𝓝 q₀, ∀ i j k, {i, j, k} ∈ T.triples → normalDet q i j k ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases ht : {i, j, k} ∈ T.triples
    · exact ((GenPos.continuous_normalDet i j k).continuousAt.eventually_ne
        (hw.normalDet_ne ht)).mono fun q hq _ => hq
    · exact Eventually.of_forall fun q h => absurd h ht
  -- distinct vertices
  have hdist : ∀ᶠ q in 𝓝 q₀, ∀ i j k i' j' k', {i, j, k} ∈ T.triples →
      {i', j', k'} ∈ T.triples → vertexPt q i j k = vertexPt q i' j' k' →
      ({i, j, k} : Finset (Fin n)) = {i', j', k'} := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      eventually_all.mpr fun i' => eventually_all.mpr fun j' => eventually_all.mpr fun k' => ?_
    by_cases hc : {i, j, k} ∈ T.triples ∧ {i', j', k'} ∈ T.triples ∧
        ({i, j, k} : Finset (Fin n)) ≠ {i', j', k'}
    · have hne : vertexPt q₀ i j k ≠ vertexPt q₀ i' j' k' := fun he =>
        hc.2.2 (hw.distinct _ _ _ _ _ _ hc.1 hc.2.1 he)
      exact (((GenPos.continuousAt_vertexPt (hw.normalDet_ne hc.1)).sub
        (GenPos.continuousAt_vertexPt (hw.normalDet_ne hc.2.1))).eventually_ne
        (sub_ne_zero.mpr hne)).mono fun q hq _ _ he => absurd (sub_eq_zero.mpr he) hq
    · exact Eventually.of_forall fun q h1 h2 _ => by
        by_contra hne; exact hc ⟨h1, h2, hne⟩
  -- the face polygons: simplicity and the corner pattern
  have hface : ∀ f, ∀ᶠ q in 𝓝 q₀, (T.facePolygon q f).IsSimple ℝ ∧
      ∀ m, ((T.facePolygon q f).IsReflexCorner (plane (q f)) m ↔
        (T.facePolygon q₀ f).IsReflexCorner (plane (q₀ f)) m) := by
    intro f
    obtain ⟨-, -, hns⟩ := hw.facePolygon_planar' f
    have hp : ∀ m, ContinuousAt (fun q => T.facePolygon q f m) q₀ := fun m => by
      simp only [NeighbourlyMap.facePolygon_apply']
      exact GenPos.continuousAt_vertexPt
        (hw.normalDet_ne (T.mem_triples_linkPerm (T.linkSeq_ne f m)))
    have hloc : ∀ᶠ q in 𝓝 q₀, Module.finrank ℝ (plane (q f)).direction = 2 ∧
        ∀ m, T.facePolygon q f m ∈ plane (q f) := by
      filter_upwards [hR1] with q hq
      have hr : ∀ m : Fin (n - 1),
          normalDet q f (T.linkSeq f m) (T.linkPerm f (T.linkSeq f m)) ≠ 0 := fun m =>
        hq _ _ _ (T.mem_triples_linkPerm (T.linkSeq_ne f m))
      refine ⟨finrank_direction_plane ?_, fun m => ?_⟩
      · intro h0
        have hn : 0 < n - 1 := by have := T.four_le; omega
        apply hr ⟨0, hn⟩
        exact Matrix.det_eq_zero_of_row_eq_zero 0 fun c => by simp [normalMatrix, h0]
      · rw [T.facePolygon_apply']
        exact (vertexPt_mem_plane (hr m)).1
    exact (Polygon.eventually_stable_of_eventually (fun q => T.facePolygon q f) hp
      (fun q => plane (q f)) hloc (hw.simple f) hns).mono fun q hq => ⟨hq.1, hq.2.2⟩
  filter_upwards [hR1, hdist, eventually_all.mpr hface] with q h1 h2 h3
  have hindep : ∀ i j k, {i, j, k} ∈ T.triples →
      LinearIndependent ℝ ![normal (q i), normal (q j), normal (q k)] := fun i j k ht =>
    (linearIndependent_iff_normalDet_ne_zero q i j k).mpr (h1 i j k ht)
  have hR : R1R2 T q := ⟨hindep, h2, fun f => (h3 f).1⟩
  refine ⟨hindep, h2, fun f => (h3 f).1, fun f g k ht hfg => ?_⟩
  have ht' : {g, f, k} ∈ T.triples := by rwa [Finset.insert_comm]
  have hpat := fun f m => (h3 f).2 m
  rw [GenPos.isReflexAt_iff_of_pattern hR hw.toR1R2 hpat ht,
    GenPos.isReflexAt_iff_of_pattern hR hw.toR1R2 hpat ht'] at hfg
  exact hw.oneReflex f g k ht hfg

/-- (G) holds on a dense set: the product of the `binom(n+1,4)` brackets is a non-zero polynomial
in the covector entries (`MvPolynomial.dense_setOf_eval_ne_zero`, Tau Ceti). -/
theorem dense_generalPosition : Dense {q : Fin n → Covec | GeneralPosition q} := by
  classical
  have hP : (∏ S : Finset (Fin (n + 1)), GenPos.bracketPoly S) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun S _ => GenPos.bracketPoly_ne_zero S
  have hsurj : Function.Surjective (Function.curry : (Fin n × Fin 4 → ℝ) → Fin n → Covec) :=
    fun q => ⟨Function.uncurry q, Function.curry_uncurry q⟩
  have hcont : Continuous (Function.curry : (Fin n × Fin 4 → ℝ) → Fin n → Covec) :=
    continuous_pi fun i => continuous_pi fun c => continuous_apply (i, c)
  refine hsurj.denseRange.dense_of_mapsTo hcont (MvPolynomial.dense_setOf_eval_ne_zero _ hP) ?_
  intro x hx S hS
  rw [Set.mem_ofPred_eq, map_prod, Finset.prod_ne_zero_iff] at hx
  have := hx S (Finset.mem_univ _)
  rwa [GenPos.eval_bracketPoly x S hS] at this

/-- **thm:genpos**, in the form used: a map with a weak realization has a weak realization in
general position (arbitrarily close, though this is not recorded). -/
theorem WeakRealization.exists_generalPosition (hw : WeakRealization T q) :
    ∃ q', WeakRealization T q' ∧ GeneralPosition q' := by
  obtain ⟨q', hq'⟩ := dense_generalPosition.inter_open_nonempty _
    (WeakRealization.isOpen T) ⟨q, hw⟩
  exact ⟨q', hq'.1, hq'.2⟩

end K12

end

end
