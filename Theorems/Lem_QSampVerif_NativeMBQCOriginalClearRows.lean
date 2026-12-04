import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalPairPads
import Theorems.Lem_QSampVerif_MBQCPrivateRecordFactors

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev W := Fin 1 → ZMod 2

/-- The exact original hidden row check in the factored native MBQC
round. Real teleportation keeps both private rows. -/
def nativeMBQCOriginalHorizontalPass (mode : MBQCHorizontalMode) (d : W) : Bool :=
  match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)

/-- The current copy's prescribed plaintext and one original Pauli and
decoded row give the next actual clear survivor. The public masking
instruction and arbitrary prover operator are separate inputs. -/
noncomputable def nativeMBQCOriginalHorizontalClearRow {R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (ψ : W × (Bool × R) → ℂ) (q : W × W) : W → Bool × R → ℂ :=
  let e := nativeMBQCMeasuredChart R
  let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e
  match mode with
  | .real _ => teleportCopyBranch q (U *ᵥ ψ)
  | .trap _ => TrapCopy.trapDecodedPauliBranch q (U *ᵥ ψ)

/-- The original raw and Pauli label specify the entire next outer
coefficient independently of the hidden clear row and copy choice. -/
noncomputable def nativeMBQCOriginalHorizontalOuter {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (δ : ZMod 8) (K : Matrix (Qubits n) (W × (Bool × R)) ℂ)
    (a : Qubits s.outW.length) (q : W × W) : Matrix (Qubits n) (Bool × R) ℂ :=
  let chart := nativeMBQCMeasuredChart R
  let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
  nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) (List.ofFn (phaseBits δ)) (K * V) a q

end QSampVerif.NativeFixedTranscript
