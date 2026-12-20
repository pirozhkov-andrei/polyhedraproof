import K12.Encode.Layers

/-!
# The gauge (paper: sec:gauge, lem:gaugegroup, cor:gauge)

Port of `neighbourly/encoding/gauge.py`: the `n+1` brackets pinned at `chi(S) > 0` (bit `0`),
chosen greedily so that their GF(2) functionals `γ ⊕ ⊕_{i ∈ S, i ≥ 1} ε_i` are independent.
The sorted 4-subsets of `0..n` are tried in `itertools.combinations` order, those containing
the gauge face first. For `n = 12` and gauge face `1` the list is `gaugeTargets_12_1`.
-/

namespace K12.Encode

/-- The GF(2) functional of a bracket as a bit vector: bit 0 for the global reflection `γ`,
bit `e` for the reorientation `ε_e` of each face `e ≥ 1` in the bracket. -/
def gaugeVector (S : Nat × Nat × Nat × Nat) : Nat :=
  [S.1, S.2.1, S.2.2.1, S.2.2.2].foldl (fun v e => if 1 ≤ e then v ||| (1 <<< e) else v) 1

/-- Insert into a list sorted in decreasing order. -/
def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if y ≥ x then y :: insertDesc x l else x :: y :: l

/-- The greedy basis: go through `cands`, keep a bracket if its functional reduced by the
current basis (`r ↦ min r (r ⊕ row)` over the rows in decreasing order) is nonzero; stop at
`want` brackets. -/
def gaugeGreedy (want : Nat) : List (Nat × Nat × Nat × Nat) → List Nat →
    List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat)
  | [], _, chosen => chosen
  | S :: cands, basis, chosen =>
    let reduced := basis.foldl (fun r row => min r (r ^^^ row)) (gaugeVector S)
    if reduced != 0 then
      let chosen := chosen ++ [S]
      if chosen.length == want then chosen
      else gaugeGreedy want cands (insertDesc reduced basis) chosen
    else gaugeGreedy want cands basis chosen

/-- The brackets pinned by the gauge with gauge face `face` (Python `gauge_targets(n, face)`). -/
def gaugeTargets (n face : Nat) : List (Nat × Nat × Nat × Nat) :=
  let cands := quads (List.range (n + 1))
  let has (S : Nat × Nat × Nat × Nat) : Bool :=
    S.1 == face || S.2.1 == face || S.2.2.1 == face || S.2.2.2 == face
  gaugeGreedy (n + 1) (cands.filter has ++ cands.filter (fun S => !has S)) [] []

namespace Layers

open St

/-- One unit clause `¬X_S` per pinned bracket, in order. -/
def gauge (m : MapData) (face : Nat) (st : St) : St :=
  (gaugeTargets m.n face).foldl (fun st S =>
    let r := st.bracketVar S.1 S.2.1 S.2.2.1 S.2.2.2
    r.2.addClause [-r.1]) st

end Layers

end K12.Encode

namespace K12.Encode

/-- The 13 brackets of the base formulas (`n = 12`, gauge face `1`), as the Python encoder
lists them. -/
theorem gaugeTargets_12_1 : gaugeTargets 12 1 =
    [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 2, 6), (0, 1, 2, 7), (0, 1, 2, 8),
     (0, 1, 2, 9), (0, 1, 2, 10), (0, 1, 2, 11), (0, 1, 2, 12), (0, 1, 3, 4), (1, 2, 3, 4),
     (0, 2, 3, 4)] := by
  decide +kernel

end K12.Encode
