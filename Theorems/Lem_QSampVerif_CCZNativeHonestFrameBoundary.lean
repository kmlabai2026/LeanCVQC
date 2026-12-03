import Theorems.Lem_QSampVerif_CCZNativeHonestUseBoundary
import Theorems.Lem_QSampVerif_CCZNativeHonestLaterPrefix

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection HNTest

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (aux : LiteralUseResourceKeys v)

/-- A virtual frame update changes the working logical amplitude and pad
without consuming any remaining resource or moving any retained report. -/
theorem honestLiteralUseBoundary_frame {Ref : Type*} (s : Fin 11) (raw : UseBankReports v)
    (input η : QState ambient) (previous : ℂ) (gain : Fin 3 → (Fin 2 → Report v) → ℂ)
    (keys : RegisterKeys v (nativeUseWorkingCount s))
    (ψ : Qubits (nativeUseWorkingCount s) → Ref → ℂ) (memory : Qubits ambient → Ref)
    (site : Fin (nativeUseWorkingCount s)) (x z : Bool) (hAxis : (x && z) = false) :
    let K := Function.update keys site (absorbLogicalFrame π (keys site) x z)
    let phase := PauliBinary.sign ((keys site).z ⬝ᵥ logicalPhysicalMask π x)
    P.useProjectedPrefix node member split tracks i raw input s =
      P.useHistoryPrefix node member split tracks i raw s (previous •
        P.honestLiteralUseBoundary node member split tracks i π aux s keys ψ memory gain η) →
    P.useProjectedPrefix node member split tracks i raw input s =
      P.useHistoryPrefix node member split tracks i raw s ((previous*phase) •
        P.honestLiteralUseBoundary node member split tracks i π aux s K (logicalFrameAt site x z ψ) memory gain η) := by
  intro K phase hPrefix
  exact P.honestUsePrefix_virtualFrame node member split tracks i s raw input previous memory
    (fun y => P.literalUseResourceTail node member split tracks i π aux.hadamard aux.left aux.right aux.output s y *
      (P.literalUseLowerGain node member i gain s y * η y)) π keys ψ site x z hAxis hPrefix

/-- The full original single-bank trace leaves a three-qubit authenticated
working state and the complete lower history; no unopened factor survives. -/
theorem honestLiteralUseBoundary_done {Ref : Type*}
    (keys : RegisterKeys v 3) (ψ : Qubits 3 → Ref → ℂ) (memory : Qubits ambient → Ref)
    (gain : Fin 3 → (Fin 2 → Report v) → ℂ) (η : QState ambient) (x : Qubits ambient) :
    P.honestLiteralUseBoundary node member split tracks i π aux 10 keys ψ memory gain η x =
      encodeRegister v 3 π keys ψ (ambientPacketBasis (P.useWorkingPlace node member i 10) x).1 (memory x) *
        (P.literalUseLowerGain node member i gain 10 x * η x) := by
  have hTail : P.literalUseResourceTail node member split tracks i π aux.hadamard aux.left aux.right aux.output 10 x = 1 :=
    P.literalUseResourceTail_done node member split tracks i π aux.hadamard aux.left aux.right aux.output x
  unfold honestLiteralUseBoundary
  rw [hTail,one_mul]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
