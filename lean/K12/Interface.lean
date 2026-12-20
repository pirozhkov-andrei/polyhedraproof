import K12.Defs.Realization
import K12.Steps.Cubes
import K12.Encode.Data59
import K12.Encode.Formula
import K12.Encode.WellFormed
import K12.Encode.LinkMaps
import K12.Encode.SpecInterface
import K12.Necessity.Main
import K12.Maps.OfData
import K12.Cases.Final

/-!
# Interface between the geometric reduction and the encoder

The statements that join the geometric reduction to the encoder (`K12.Encode.*`). The geometric
files are `module`s and do not depend on the encoder. The encoder (core Lean only), the files
that depend on it, directly or through the certificate checker (this file, `K12/Necessity/`,
`K12/Cases/`, `K12/Maps/`, `K12/Compute/`), and the final theorems are plain files, because a
`module` cannot import a non-module.

* `mapOf`: the 59 neighbourly maps, built from the encoder's map data;
* `caseList`: every orientable neighbourly map on 12 faces is a relabelling of one of the 59
  (paper: thm:59);
* `necessity`: a weak realization of map `k` in general position and in gauge yields a valuation
  satisfying the encoder's specification (paper: thm:necessity; proved in `K12/Necessity/*`
  for any map glued to its encoder data by `Necessity.Glue`; `glue_mapOf` glues the 59 maps), hence
  `satisfiable_of_weakRealization`;
* `unsat_of_cubeTree`: a refuted cube tree with the empty root refutes the formula
  (paper: thm:coverage (b) with the empty root, the step used in cor:treecover).

**Label conventions.** Label `i : Fin 12` of a `NeighbourlyMap 12` is the encoder's face `i+1`;
`q i` is the covector of face `i+1`; bracket labels are `0..12` with `0` the plane at infinity.
`mapOf` translates the encoder's face numbering accordingly (`mem_mapOf_triples`), and
`gaugeBrackets_eq_gaugeTargets` shows that `gaugeBrackets` is the encoder's gauge for gauge face `1`
(needed inside `necessity`). Facts about the encoder used by `necessity`:
`Encode.maps59_wellFormed`, `Encode.maps59_linkOk`, `Encode.Spec.X_of_alternating`,
`Encode.Spec.ord_eq_o`, `Encode.Spec.orientRhs_eq_parity`.
-/

noncomputable section

namespace K12

/-- Encoder face `a ∈ {1,…,12}` as a label of `Fin 12`: `a - 1`. -/
def encLabel (a : ℕ) : Fin 12 := Fin.ofNat 12 (a - 1)

/-- An encoder vertex `(a,b,c)` as a 3-set of `Fin 12` labels. -/
def encTriple (t : ℕ × ℕ × ℕ) : Finset (Fin 12) := {encLabel t.1, encLabel t.2.1, encLabel t.2.2}

theorem encLabel_spec (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 12) : (encLabel a : ℕ) + 1 = a := by
  simp only [encLabel, Fin.val_ofNat]; omega

/-- No vertex is listed twice in the encoder's maps. -/
theorem maps59_nodup (k : Fin 59) : (Encode.maps59 k).triples.Nodup := by
  revert k; decide +kernel

/-- An encoder bracket `(a,b,c,d)` (labels `0..12`, `0` the plane at infinity) as a 4-set of
bracket labels `Fin 13`: encoder label `i` is the index `i`. -/
def encQuad (S : ℕ × ℕ × ℕ × ℕ) : Finset (Fin 13) :=
  {Fin.ofNat 13 S.1, Fin.ofNat 13 S.2.1, Fin.ofNat 13 S.2.2.1, Fin.ofNat 13 S.2.2.2}

/-- **The pinned brackets are the encoder's** (paper: cor:gauge and the remark after it):
`gaugeBrackets` (`K12/Defs/Realization.lean`) is the encoder's `gaugeTargets 12 1`, in the same
order, under encoder label `i` ↔ index `i : Fin 13`. -/
theorem gaugeBrackets_eq_gaugeTargets :
    gaugeBrackets = (Encode.gaugeTargets 12 1).map encQuad := by
  rw [Encode.gaugeTargets_12_1]
  decide

/-- Each pinned encoder bracket is a strictly increasing tuple of labels `< 13`, so its row order
is the increasing order used by `bracketSet`. -/
theorem gaugeTargets_sorted :
    ∀ S ∈ Encode.gaugeTargets 12 1,
      S.1 < S.2.1 ∧ S.2.1 < S.2.2.1 ∧ S.2.2.1 < S.2.2.2 ∧ S.2.2.2 < 13 := by
  rw [Encode.gaugeTargets_12_1]
  decide

/-- The `k`-th map of the case list (map number `k+1` of release v1.0.0), built from the
encoder's data `Encode.maps59 k` with labels shifted down by one. Its axioms (M1), (M2) are
finite checks on the 59 data sets (`decide +kernel`; (M2) with explicit permutations). -/
def mapOf (k : Fin 59) : NeighbourlyMap 12 where
  four_le := by norm_num
  triples := ((Encode.maps59 k).triples.map encTriple).toFinset
  card_eq_three := OfData.card_eq_three encLabel encLabel_spec _ (maps59_n k) (maps59_wellFormedB k)
  m1 := OfData.m1 encLabel encLabel_spec _ (maps59_n k) (maps59_wellFormedB k) (maps59_nodup k)
  m2 := OfData.m2 encLabel encLabel_spec _ (maps59_n k) (maps59_wellFormedB k)
    (Encode.maps59_linkOk k)

/-- The vertices of `mapOf k` are the encoder's vertices of map `k+1`, labels shifted by one:
`{a,b,c}` is a vertex iff some encoder triple has the faces `a+1, b+1, c+1`. -/
theorem mem_mapOf_triples (k : Fin 59) (a b c : Fin 12) :
    {a, b, c} ∈ (mapOf k).triples ↔
      ∃ t ∈ (Encode.maps59 k).triples,
        ({t.1, t.2.1, t.2.2} : Finset ℕ) = {a.val + 1, b.val + 1, c.val + 1} :=
  OfData.mem_toFinset_iff encLabel encLabel_spec _
    (OfData.tripleOk_of_wellFormedB _ (maps59_n k) (maps59_wellFormedB k)) a b c

/-- **thm:59** (case list, the direction used): every orientable neighbourly map on twelve faces
is isomorphic to one of the 59 maps of the release. -/
theorem caseList (T : NeighbourlyMap 12) (hT : T.Orientable) :
    ∃ (k : Fin 59) (π : Equiv.Perm (Fin 12)), T.relabel π = mapOf k := by
  obtain ⟨k, π, h⟩ := Cases.caseGoal_of_orientable T hT
  exact ⟨k, π, NeighbourlyMap.ext' h⟩

/-- `mapOf k` and the encoder's map data `maps59 k` describe the same map (labels shifted by one),
with the encoder's link conventions (input of `necessity`). -/
theorem glue_mapOf (k : Fin 59) : Necessity.Glue (mapOf k) (Encode.maps59 k) where
  n_eq := maps59_n k
  wf := Encode.maps59_wellFormed k
  link := Encode.maps59_linkOk k
  dir := Encode.maps59_linkDirB k
  ok t ht := (OfData.tripleOk_iff t).mp
    (OfData.tripleOk_of_wellFormedB _ (maps59_n k) (maps59_wellFormedB k) t ht)
  triples := mem_mapOf_triples k

/-- **thm:necessity** (core): a weak realization of map `k` in general position and in gauge gives
a valuation of the bracket and traversal bits satisfying the encoder's specification of `Φ_T`
with gauge face 1. -/
theorem necessity (k : Fin 59) (q : Fin 12 → Covec) (hw : WeakRealization (mapOf k) q)
    (hG : GeneralPosition q) (hg : Gauged q) :
    ∃ (x : Encode.BracketBits) (s : Nat → Bool), Encode.Spec (Encode.maps59 k) 1 x s :=
  ⟨_, _, Necessity.spec_of_weakRealization (glue_mapOf k) hw hG hg⟩

/-- **thm:necessity**: `Φ_T` (gauge face 1) is satisfiable for map `k` if it has a weak
realization in general position and in gauge. -/
theorem satisfiable_of_weakRealization (k : Fin 59) (q : Fin 12 → Covec)
    (hw : WeakRealization (mapOf k) q) (hG : GeneralPosition q) (hg : Gauged q) :
    (Encode.formula (Encode.maps59 k) 1).Satisfiable := by
  obtain ⟨x, s, h⟩ := necessity k q hw hG hg
  exact Encode.maps59_satisfiable_of_spec k x s h

/-- **thm:coverage (b), empty root** (the step used in cor:treecover): a well-formed cube tree
with the empty root that is refuted for the models of `Φ_T` shows that `Φ_T` is unsatisfiable. -/
theorem unsat_of_cubeTree (k : Fin 59) (t : Cubes.CubeTree) (ht : t.WF) (hroot : t.label = [])
    (hr : t.Refuted (fun τ => (Encode.formula (Encode.maps59 k) 1).Eval τ)) :
    ¬ (Encode.formula (Encode.maps59 k) 1).Satisfiable := by
  rintro ⟨a, ha⟩
  exact Cubes.CubeTree.refutes_label ht hr a ha (by rw [hroot]; simp [Cubes.CubeSat])

end K12

end
