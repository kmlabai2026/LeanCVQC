import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearProduct
import Theorems.Lem_QSampVerif_MBQCTrapPauliFactor

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8400

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev W := Fin 1 → ZMod 2

/-- On an unaffected trap/dummy pair, the actual original native
horizontal clear row has the deterministic measured Pauli factor and
the original untouched trap or dummy successor. -/
theorem nativeMBQCOriginalHorizontalClearRow_trapProduct {R : Type*} [Fintype R] [DecidableEq R]
    (checked : Bool) (η : R → ℂ) (q : W × W) (d : W) (b : Bool) (r : R) :
    nativeMBQCOriginalHorizontalClearRow (.trap checked) (fun p : W × (Bool × R) =>
      TrapCopy.vertexKet checked (nativeMBQCMeasuredBit p.1) * TrapCopy.vertexKet (!checked) p.2.1 * η p.2.2) q d (b,r) =
    TrapCopy.trapMeasuredKet checked (nativeMBQCMeasuredBit q.1) (nativeMBQCMeasuredBit q.2) (nativeMBQCMeasuredBit d) *
      TrapCopy.vertexKet (!checked) b * η r := by
  let ψ (p : W × (Bool × R)) := TrapCopy.vertexKet checked (nativeMBQCMeasuredBit p.1) *
    TrapCopy.vertexKet (!checked) p.2.1 * η p.2.2
  let A := mbqcHorizontalKnownTransform (.trap checked : MBQCHorizontalMode).angle
  let before := A *ᵥ fun t : Bool × Bool => ψ (nativeMBQCMeasuredBit.symm t.1,t.2,r)
  let Q := TrapCopy.measuredTrapPauli (nativeMBQCMeasuredBit q.1) (nativeMBQCMeasuredBit q.2)
  have hPlain : (fun t : Bool × Bool => ψ (nativeMBQCMeasuredBit.symm t.1,t.2,r)) = η r • TrapCopy.edgeKet checked := by
    funext t
    simp only [ψ,Equiv.apply_symm_apply,TrapCopy.edgeKet,TrapCopy.pairKet,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hGate : A = (hadamard ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ := by
    change mbqcHorizontalKnownTransform 0 = _
    simp only [mbqcHorizontalKnownTransform,ZMod.val_zero,pow_zero,Matrix.mul_one]
  have hBefore (t : Bool × Bool) : before t = (hadamard *ᵥ TrapCopy.vertexKet checked) t.1 * TrapCopy.vertexKet (!checked) t.2 * η r := by
    unfold before
    rw [hPlain,Matrix.mulVec_smul,hGate,← Matrix.mulVec_mulVec,TrapCopy.controlledZ_edgeKet]
    change η r * (((hadamard ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ TrapCopy.edgeKet checked) (t.1,t.2)) = _
    rw [mbqcKroneckerIdentityFiber]
    simp only [TrapCopy.edgeKet,TrapCopy.pairKet,Matrix.mulVec,dotProduct]
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hRow : nativeMBQCOriginalHorizontalClearRow (.trap checked) ψ q d (b,r) =
      ((Q ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ before) (nativeMBQCMeasuredBit d,b) :=
    nativeMBQCOriginalHorizontalClearRow_trapRecord checked ψ q d b r
  rw [hRow,mbqcKroneckerIdentityFiber]
  simp only [TrapCopy.trapMeasuredKet,Matrix.mulVec,dotProduct,hBefore,Finset.sum_mul,mul_assoc,Q]

/-- A nonzero measured X label kills an accepting original checked
trap at its own native preparation turn, on every spectator fiber. -/
theorem nativeMBQCOriginalHorizontalClearRow_checkedFault_zero {R : Type*} [Fintype R] [DecidableEq R]
    (η : R → ℂ) (q : W × W) (d : W) (hFlip : nativeMBQCMeasuredBit q.1 = true)
    (hCheck : nativeMBQCOriginalHorizontalPass (.trap true) d = true) :
    nativeMBQCOriginalHorizontalClearRow (.trap true) (fun p : W × (Bool × R) =>
      TrapCopy.vertexKet true (nativeMBQCMeasuredBit p.1) * TrapCopy.vertexKet false p.2.1 * η p.2.2) q d = 0 := by
  have hDecode : d 0 = 0 := by simpa only [nativeMBQCOriginalHorizontalPass,Bool.not_true,Bool.false_or,decide_eq_true_eq] using hCheck
  have hBit : nativeMBQCMeasuredBit d = false := by
    change decide (d 0 = 1) = false
    rw [hDecode]
    decide
  funext ⟨b,r⟩
  have h := nativeMBQCOriginalHorizontalClearRow_trapProduct true η q d b r
  change _ = (0 : ℂ)
  refine h.trans ?_
  simp [hFlip,hBit,TrapCopy.trapMeasuredKet_checked]

end QSampVerif.NativeFixedTranscript
