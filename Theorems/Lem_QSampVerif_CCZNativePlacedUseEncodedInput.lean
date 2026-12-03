import Theorems.Lem_QSampVerif_CCZNativePlacedUseSuperposition
import Theorems.Lem_QSampVerif_CCZNativeParallelUseInput

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped BigOperators Classical

private def dataAddress : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv

/-- Reindex the three encoded blocks by their fourteen transversal uses. -/
def transversalQuestions : Qubits 42 ≃ (Fin 14 → Qubits 3) :=
  (Equiv.arrowCongr dataAddress.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ Bool)

private theorem transversalQuestions_apply (a : Qubits 42) (i : Fin 14) (r : Fin 3) :
    transversalQuestions a i r = a (transversalAddress i r) := rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

private abbrev BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- The ciphertext data basis assigned to a local invocation is the exact
transversal coordinate of the original placed outer encoder output. -/
theorem useBankDataBasis (i : Fin 14) (r : Fin 3) (x : Qubits ambient) :
    (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex (.inl (r.natAdd 3))) =
      (ambientPacketBasis (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) x).1 (transversalAddress i r) := by
  funext p
  rw [ambientPacketBasis_used,ambientPacketBasis_used,P.useBankPlace_packet]
  have h := node.parallelUseInput_encoded member i r
  exact congrArg (fun t => packetBit (x (P.place (t,finProdFinEquiv p)))) h

/-- One honest input basis column on the exact current six live packets.
The fresh child magic and independent auxiliary amplitudes are carried
by `resource` on that same full physical bank. -/
noncomputable def useBankEncodedInput (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (resource : Fin 14 → BankBasis v → ℂ) (i : Fin 14) (d : Qubits 3) (a : BankBasis v) : ℂ :=
  (∏ r : Fin 3, cipherBasis v π (keys (transversalAddress i r)) (d r)
    (a (useBankPacketIndex (.inl (r.natAdd 3))))) * resource i a

/-- Expand the exact encrypted three-block outer output and independently
supplied per-use resources in the component basis of the literal fourteen
bank placements. This includes the entangled outer-code input. -/
theorem useBankEncodedInput_superposition (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (ψ : Qubits 42 → ℂ) (resource : Fin 14 → BankBasis v → ℂ) (η : QState ambient) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    (fun x => encodeRegister v 42 π keys (fun a (_ : Unit) => ψ a) (ambientPacketBasis place x).1 () *
      P.useBankProduct node member resource η x) =
      ∑ d : Fin 14 → Qubits 3, ψ (transversalQuestions.symm d) •
        P.useBankProduct node member (fun i => useBankEncodedInput π keys resource i (d i)) η := by
  intro place
  funext x
  unfold encodeRegister useBankProduct useBankEncodedInput
  rw [← Equiv.sum_comp transversalQuestions.symm,Finset.sum_mul,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Equiv.prod_comp dataAddress,Fintype.prod_prod_type,Finset.prod_mul_distrib]
  simp only [show ∀ i r, dataAddress (i,r) = transversalAddress i r from fun _ _ => rfl]
  simp_rw [P.useBankDataBasis node member _ _ x]
  ac_rfl

/-- The actual projected 140-command layer applied to the encrypted outer
output has the coherent sum of the fourteen independently operated local
basis columns, with no trace over surviving or consumed packets. -/
theorem projectNodeUseLayer_encodedInput (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (raw : Fin 14 → UseBankReports v) (ψ : Qubits 42 → ℂ) (resource : Fin 14 → BankBasis v → ℂ)
    (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    P.projectNodeUseLayer node member split tracks raw
      (fun x => encodeRegister v 42 π keys (fun a (_ : Unit) => ψ a) (ambientPacketBasis place x).1 () *
        P.useBankProduct node member resource η x) =
      ∑ d : Fin 14 → Qubits 3, ψ (transversalQuestions.symm d) •
        P.useBankProduct node member
          (fun i => useBankBranch node member split tracks raw i (useBankEncodedInput π keys resource i (d i))) η := by
  intro place
  rw [P.useBankEncodedInput_superposition node member π keys ψ resource η]
  exact P.projectNodeUseLayer_superposition node member split tracks raw
    (useBankEncodedInput π keys resource) (ψ ∘ transversalQuestions.symm) η hη

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
