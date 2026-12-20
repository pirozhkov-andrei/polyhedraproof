import K12.Encode.Gauge

/-!
# The formula `Φ_T` (paper: def:formula)

Port of `neighbourly/encoding/formula.py` (`build_encoder(cmap, "S,H,A,B,I", gauge_face)`):
the `C(n+1,4)` bracket variables first, then layers `S, H, A, B, I` in that order, then the
`n+1` gauge clauses. For each of the 59 maps and gauge face `1`, `Cnf.toDimacs` of this formula
is byte-identical to the release formula (`lean/scripts/check_hashes.sh`).
-/

namespace K12.Encode

open Layers in
/-- The builder state after emitting the whole formula. -/
def formulaState (m : MapData) (gaugeFace : Nat) : St :=
  St.empty |> brackets m |> layerS m |> layerH m |> layerA m |> layerB m |> layerI m
    |> gauge m gaugeFace

/-- The formula of the map `m` with the given gauge face (paper: def:formula). -/
def formula (m : MapData) (gaugeFace : Nat) : Cnf :=
  (formulaState m gaugeFace).toCnf

end K12.Encode
