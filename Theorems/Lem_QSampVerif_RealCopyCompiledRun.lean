import Theorems.Lem_QSampVerif_RealCopyBrickworkSchedule

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def RealCopyBrickworkAction.numMeasuredColumns {rows : ℕ} : RealCopyBrickworkAction rows → ℕ
  | .horizontal _ => 1
  | .vertical _ => 0

/-- Give each horizontal column the next actual raw record from the interaction.
Vertical steps consume no records and keep the same public chronology. -/
def realCopyAttachRecords {rows : ℕ} (record : ℕ → RealCopyColumnRecord rows) :
    ℕ → List (RealCopyBrickworkAction rows) → List (RealCopyBrickworkStep rows)
  | _, [] => []
  | j, .horizontal angle :: ss => .horizontal angle (record j) :: realCopyAttachRecords record (j + 1) ss
  | j, .vertical shifted :: ss => .vertical shifted :: realCopyAttachRecords record j ss

theorem realCopyAttachRecords_action {rows : ℕ} (record : ℕ → RealCopyColumnRecord rows)
    (j : ℕ) (ss : List (RealCopyBrickworkAction rows)) :
    (realCopyAttachRecords record j ss).map RealCopyBrickworkStep.action = ss := by
  induction ss generalizing j with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [realCopyAttachRecords, RealCopyBrickworkStep.action, ih]

theorem realCopyAttachRecords_columns {rows : ℕ} (record : ℕ → RealCopyColumnRecord rows)
    (j : ℕ) (ss : List (RealCopyBrickworkAction rows)) :
    (realCopyAttachRecords record j ss).map RealCopyBrickworkStep.numMeasuredColumns =
      ss.map RealCopyBrickworkAction.numMeasuredColumns := by
  induction ss generalizing j with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp [realCopyAttachRecords, RealCopyBrickworkStep.numMeasuredColumns,
      RealCopyBrickworkAction.numMeasuredColumns, ih]

theorem realCopyBrickworkActions_columns {rows : ℕ} (hr : 2 ≤ rows) (ss : List (BrickworkStripPair rows)) :
    ((realCopyBrickworkActions hr ss).map RealCopyBrickworkAction.numMeasuredColumns).sum = 8 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change (((realCopyStripActions hr false s.even ++ realCopyStripActions hr true s.odd) ++
      realCopyBrickworkActions hr ss).map RealCopyBrickworkAction.numMeasuredColumns).sum = _
    rw [List.map_append, List.sum_append, ih]
    change 8 + 8 * ss.length = 8 * (ss.length + 1)
    omega

/-- Run the fixed public brickwork program for a native circuit, with all
arbitrary raw records and the exact incoming and outgoing row pads. -/
noncomputable def runRealCopyCompiled {n : ℕ} (c : Layered n) (slots : ℕ)
    (key : Fin (n + 2) → RealCopyWireKey) (record : ℕ → RealCopyColumnRecord (n + 2)) :
    (Fin (n + 2) → RealCopyWireKey) × Matrix (Qubits (n + 2)) (Qubits (n + 2)) ℂ :=
  runRealCopyBrickwork (by omega) key
    (realCopyAttachRecords record 0 (realCopyBrickworkActions (by omega) (brickworkFixedStrips c slots)))

/-- Each complete raw transcript of the physical real copy performs the original
native circuit on the input, including arbitrary spectator entanglement.
The retained row pad is explicit and the squared branch coefficient is fixed
by the public dimensions. -/
theorem runRealCopyCompiled_apply {n : ℕ} (c : Layered n) (slots : ℕ)
    (hSlots : (brickworkCompiledStrips c).length ≤ slots)
    (key : Fin (n + 2) → RealCopyWireKey) (record : ℕ → RealCopyColumnRecord (n + 2))
    (ψ : QState (n + 2)) :
    let result := runRealCopyCompiled c slots key record
    ∃ a : ℂ, ‖a‖ ^ 2 = ((2 : ℝ) ^ (n + 2))⁻¹ ^ (8 * slots) ∧
      result.2.mulVec ((realCopyRowPad key).mulVec ψ) =
        a • (realCopyRowPad result.1).mulVec (runLayered (brickworkPaddedCircuit c) ψ) := by
  let ss := brickworkFixedStrips c slots
  let hr : 2 ≤ n + 2 := by omega
  obtain ⟨a, ha, hA⟩ := runRealCopyBrickwork_transport hr key
    (realCopyAttachRecords record 0 (realCopyBrickworkActions hr ss))
  obtain ⟨b, hb, hB⟩ := brickworkFixedStrips_apply c slots ψ
  rw [realCopyAttachRecords_columns, realCopyBrickworkActions_columns,
    brickworkFixedStrips_length c slots hSlots] at ha
  rw [realCopyAttachRecords_action, realCopyBrickworkActions_logical] at hA
  refine ⟨a * b, by simp [norm_mul, hb, ha], ?_⟩
  rw [Matrix.mulVec_mulVec, runRealCopyCompiled, hA, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_smul, smul_smul]

end QSampVerif
