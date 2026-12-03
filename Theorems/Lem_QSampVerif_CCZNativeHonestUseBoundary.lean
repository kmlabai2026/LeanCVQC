import Theorems.Lem_QSampVerif_CCZNativeHonestLowerGain
import Theorems.Lem_QSampVerif_GadgetIndexedEncoding

set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode HNTest CCZInjection

/-- Transport register encoding along its explicit live-label table. -/
theorem encodeRegister_reindex_live {R : Type*} {v m n : ℕ} (e : Fin m ≃ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v m) (ψ : Qubits m → R → ℂ)
    (a : RegisterBasis v n) (r : R) :
    encodeRegister v m π k ψ (a ∘ e) r =
      encodeRegister v n π (k ∘ e.symm) (fun b => ψ (b ∘ e)) a r := by
  let F := fun b : Qubits m => ψ b r
  have h := indexedCipherColumn_reindex e.symm π k F (a ∘ e)
  have hk : (a ∘ e) ∘ e.symm = a := by
    funext j
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rw [hk] at h
  exact h.symm

/-- Keys on all seven selected fresh resource groups. The Bell input key
tables include their two live input entries, determined by verifier replay. -/
structure LiteralUseResourceKeys (v : ℕ) where
  hadamard : Fin 4 → Fin 2 → Pad (Positions v)
  left : Fin 3 → Fin 8 → Pad (Positions v)
  right : Fin 3 → Fin 8 → Pad (Positions v)
  output : Fin 3 → Fin 4 → Pad (Positions v)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (aux : LiteralUseResourceKeys v)

/-- All factors of a literal accepted single-use boundary, including the
still-coherent unopened resources and already parked lower output tracks. -/
noncomputable def honestLiteralUseBoundary {Ref : Type*} (s : Fin 11)
    (keys : RegisterKeys v (nativeUseWorkingCount s))
    (ψ : Qubits (nativeUseWorkingCount s) → Ref → ℂ) (memory : Qubits ambient → Ref)
    (gain : Fin 3 → (Fin 2 → Report v) → ℂ) (η : QState ambient) : QState ambient := fun x =>
  encodeRegister v _ π keys ψ (ambientPacketBasis (P.useWorkingPlace node member i s) x).1 (memory x) *
    (P.literalUseResourceTail node member split tracks i π aux.hadamard aux.left aux.right aux.output s x *
      (P.literalUseLowerGain node member i gain s x * η x))

/-- The exact old lower-track and future-resource multiplier can pass
through an arbitrary current word. Additional spectators satisfy the same
physical support condition. -/
theorem preservesUseMultiplier_honestBoundary (s : Fin 10)
    (gain : Fin 3 → (Fin 2 → Report v) → ℂ) (η : QState ambient)
    (hη : P.PreservesUseMultiplier node member split tracks i s η) :
    P.PreservesUseMultiplier node member split tracks i s (fun x =>
      P.literalUseResourceTail node member split tracks i π aux.hadamard aux.left aux.right aux.output s.succ x *
        (P.literalUseLowerGain node member i gain s.castSucc x * η x)) :=
  P.preservesUseMultiplier_mul node member split tracks i s _ _
    (P.preservesUseMultiplier_resourceTail node member split tracks i s π aux.hadamard aux.left aux.right aux.output)
    (P.preservesUseMultiplier_mul node member split tracks i s _ _
      (P.preservesUseMultiplier_lowerGain node member split tracks i s gain) hη)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
