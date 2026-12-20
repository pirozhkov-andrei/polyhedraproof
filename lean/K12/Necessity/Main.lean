import K12.Necessity.Orientation

/-!
# Necessity (paper: thm:necessity)

`spec_of_weakRealization`: for a neighbourly map `T` glued to the encoder's map data `m`
(`Necessity.Glue`), a weak realization in general position and in gauge gives bracket bits
`bits q` and orientation bits `sv T q` satisfying every field of the encoder's specification
`Encode.Spec m 1` (layers H, A, B, the vertex clauses and the orientation equation of layer I,
and the gauge). `K12.necessity` (`K12/Interface.lean`) applies it to the 59 maps.
-/

namespace K12.Necessity

open Encode

/-- **thm:necessity** (core, for a glued map): the valuation `X_S = [ [S] < 0 ]`,
`s_f = ` the traversal bit of lem:sf satisfies the specification of `Φ_T` with gauge face `1`. -/
theorem spec_of_weakRealization {T : NeighbourlyMap 12} {m : MapData} (hg : Glue T m)
    {q : Fin 12 → Covec} (hw : WeakRealization T q) (hG : GeneralPosition q) (hgau : Gauged q) :
    Spec m 1 (bits q) (sv T q) where
  H := layerH hG hg
  A := layerA hG hg
  B := layerB hG hg hw
  vertex := vertexClauses hg hG hw
  orientation := orientation hg hG hw
  gauge := by rw [hg.n_eq]; exact gauge_bits hgau

end K12.Necessity
