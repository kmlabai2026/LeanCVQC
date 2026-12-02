import Theorems.Lem_QSampVerif_BrickworkTiles
import Theorems.Lem_QSampVerif_RealCopyBrickworkVertical

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- The fresh keys, masks and raw reports for one complete horizontal column.
The incoming keys are carried from the previous public sweep action. -/
structure RealCopyColumnRecord (rows : ℕ) where
  successorKey : Fin rows → RealCopyWireKey
  mask : Fin rows → ZMod 2
  report : Fin rows → Bool

def RealCopyColumnRecord.site {rows : ℕ} (record : RealCopyColumnRecord rows)
    (angle : Fin rows → ZMod 8) (key : Fin rows → RealCopyWireKey) (row : Fin rows) :
    RealTeleportSite :=
  ⟨angle row, (key row).1, (record.successorKey row).1, record.mask row,
    (key row).2, (record.successorKey row).2, record.report row⟩

/-- The exact updated X and T exponents after the decoded teleportation report
on each row. -/
def RealCopyColumnRecord.outgoingKey {rows : ℕ} (record : RealCopyColumnRecord rows)
    (key : Fin rows → RealCopyWireKey) : Fin rows → RealCopyWireKey := fun row =>
  let new := record.successorKey row
  let k := updateCZ (key row).1 (key row).2 new.1 new.2
  teleportOutputKeyEquiv (decodedTeleportBit (record.report row) (record.mask row)) (k.2.2.1, k.2.2.2)

noncomputable def realCopyLogicalHorizontal {rows : ℕ} (angle : Fin rows → ZMod 8) :
    Matrix (Qubits rows) (Qubits rows) ℂ := rowTensor fun row => brickworkStep (angle row)

/-- The horizontal transport with the row-wise retained key update as actual data.
Every raw report has probability two to the negative number of rows, also on
arbitrary entangled rows. -/
theorem realCopyBrickworkHorizontal_transport {rows : ℕ} (record : RealCopyColumnRecord rows)
    (angle : Fin rows → ZMod 8) (key : Fin rows → RealCopyWireKey) :
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ∧
      realCopyColumnCiphertext (record.site angle key) * realCopyRowPad key =
        c • (realCopyRowPad (record.outgoingKey key) * realCopyLogicalHorizontal angle) := by
  simpa only [Fintype.card_fin, RealTeleportSite.incomingPad, RealTeleportSite.outgoingPad,
    RealTeleportSite.logicalGate, RealCopyColumnRecord.site, RealCopyColumnRecord.outgoingKey,
    realCopyRowPad, realCopyWirePad, realCopyLogicalHorizontal, brickworkStep] using
    realCopyColumnCiphertext_transport (record.site angle key)

end QSampVerif
