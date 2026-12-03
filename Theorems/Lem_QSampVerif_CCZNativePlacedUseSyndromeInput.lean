import Theorems.Lem_QSampVerif_CCZNativePlacedUseEncodedInput
import Theorems.Lem_QSampVerif_CCZNativeUseWorking

set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity CCZInjection TrapCode
open scoped BigOperators Classical

private abbrev BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

private def outputDataAddress : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv

private theorem phase_product (a : Qubits 42) :
    (∏ i : Fin 14, PauliBinary.sign (packetBit (transversalQuestions a i 0) *
      packetBit (transversalQuestions a i 1) * packetBit (transversalQuestions a i 2))) =
      PauliBinary.sign (parity (transversalBasis a).1 (transversalBasis a).2.1 (transversalBasis a).2.2) := by
  let f (i : Fin 14) := packetBit (transversalQuestions a i 0) *
    packetBit (transversalQuestions a i 1) * packetBit (transversalQuestions a i 2)
  change (∏ i, PauliBinary.sign (f i)) = PauliBinary.sign (∑ i, f i)
  induction (Finset.univ : Finset (Fin 14)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty,PauliBinary.sign_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,PauliBinary.sign_add,ih]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

/-- The terminal working triple in the original full bank, in physical
order before the syndrome reads. -/
def useBankOutputSlot (i : Fin 14) (r : Fin 3) : UseBankPacket :=
  useBankWorkingRole (member node i) 10 r

theorem useBankOutputBasis (i : Fin 14) (r : Fin 3) (x : Qubits ambient) :
    (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex (useBankOutputSlot node member i r)) =
      P.decoderWorkingReport node member 0 x (transversalAddress i r) := by
  funext p
  rw [ambientPacketBasis_used,P.useBankPlace_packet]
  unfold decoderWorkingReport decoderPacketReport
  rw [node.decoderWorkingPackets_zero]
  change packetBit (x (P.place (node.useWorkingBank member i 10 r,finProdFinEquiv p))) = _
  rw [node.useWorkingBank_terminal]
  have h : node.decoderInputPacket member (transversalAddress i r) = .inr (node,CCZNodeAuxPacket.useOutput (member node i) i r) := by
    unfold CCZTreeNode.decoderInputPacket transversalAddress
    simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    change Sum.inr (node,match syndromeSites.symm (syndromeDataSite r i) with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
    rw [show syndromeSites.symm (syndromeDataSite r i) = .inl (r,i) from syndromeSites.symm_apply_apply _]
  rw [h]

/-- Authenticated basis column after an honest invocation, including its
local CCZ phase. The gain carries the original measured and lower tracks. -/
noncomputable def useBankEncodedOutput (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (gain : Fin 14 → BankBasis v → ℂ) (i : Fin 14) (d : Qubits 3) (a : BankBasis v) : ℂ :=
  ((∏ r : Fin 3, cipherBasis v π (keys (transversalAddress i r)) (d r)
    (a (useBankPacketIndex (useBankOutputSlot node member i r)))) *
    PauliBinary.sign (packetBit (d 0) * packetBit (d 1) * packetBit (d 2))) * gain i a

/-- Reassemble the local terminal columns as one phased, re-encrypted outer
state in the exact syndrome input chart. No reference coordinates are
summed out when combining the fourteen local amplitudes. -/
theorem useBankEncodedOutput_superposition (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (ψ : Qubits 42 → ℂ) (gain : Fin 14 → BankBasis v → ℂ) (η : QState ambient) :
    (∑ d : Fin 14 → Qubits 3, ψ (transversalQuestions.symm d) •
      P.useBankProduct node member (fun i => useBankEncodedOutput node member π keys gain i (d i)) η) =
      fun x => encodeRegister v 42 π keys (fun a (_ : Unit) =>
        let p := transversalBasis a
        PauliBinary.sign (parity p.1 p.2.1 p.2.2) * ψ a)
          (P.decoderWorkingReport node member 0 x) () * P.useBankProduct node member gain η x := by
  funext x
  unfold encodeRegister useBankProduct useBankEncodedOutput
  rw [Finset.sum_apply,← Equiv.sum_comp transversalQuestions.symm,Finset.sum_mul]
  simp only [Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d _
  let a := transversalQuestions.symm d
  let cipher (j : Fin 42) := cipherBasis v π (keys j) (a j) (P.decoderWorkingReport node member 0 x j)
  let bank (i : Fin 14) := (ambientPacketBasis (P.useBankPlace node member i) x).1
  have hCipher : (∏ j, cipher j) = ∏ i, ∏ r,
      cipherBasis v π (keys (transversalAddress i r)) (d i r) (bank i (useBankPacketIndex (useBankOutputSlot node member i r))) := by
    rw [← Equiv.prod_comp outputDataAddress cipher,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro r _
    have hBit : a (transversalAddress i r) = d i r :=
      congrFun (congrFun (Equiv.apply_symm_apply transversalQuestions d) i) r
    change cipherBasis v π (keys (transversalAddress i r)) (a (transversalAddress i r))
      (P.decoderWorkingReport node member 0 x (transversalAddress i r)) = _
    rw [hBit,← P.useBankOutputBasis node member i r x]
  change ψ a * ((∏ i, ((∏ r, cipherBasis v π (keys (transversalAddress i r)) (d i r)
    (bank i (useBankPacketIndex (useBankOutputSlot node member i r)))) *
      PauliBinary.sign (packetBit (d i 0) * packetBit (d i 1) * packetBit (d i 2))) * gain i (bank i)) * η x) =
    ((∏ j, cipher j) * (PauliBinary.sign _ * ψ a)) * ((∏ j, gain j (bank j)) * η x)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,hCipher]
  have hp := phase_product (transversalQuestions.symm d)
  rw [Equiv.apply_symm_apply] at hp
  rw [hp]
  ac_rfl

/-- Once the three-coordinate local ciphertext laws are supplied, the
actual 140-command product implements the phased outer state on the
literal syndrome data packets for arbitrary coherent outer input. -/
theorem projectNodeUseLayer_syndromeInput (π : Equiv.Perm (Positions v)) (before after : RegisterKeys v 42)
    (raw : Fin 14 → UseBankReports v) (ψ : Qubits 42 → ℂ) (resource gain : Fin 14 → BankBasis v → ℂ)
    (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x)
    (hLocal : ∀ i d, useBankBranch node member split tracks raw i (useBankEncodedInput π before resource i d) =
      useBankEncodedOutput node member π after gain i d) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    P.projectNodeUseLayer node member split tracks raw
      (fun x => encodeRegister v 42 π before (fun a (_ : Unit) => ψ a) (ambientPacketBasis place x).1 () *
        P.useBankProduct node member resource η x) =
      fun x => encodeRegister v 42 π after (fun a (_ : Unit) =>
        let p := transversalBasis a
        PauliBinary.sign (parity p.1 p.2.1 p.2.2) * ψ a)
          (P.decoderWorkingReport node member 0 x) () * P.useBankProduct node member gain η x := by
  intro place
  rw [P.projectNodeUseLayer_encodedInput node member split tracks π before raw ψ resource η hη]
  simp_rw [hLocal]
  exact P.useBankEncodedOutput_superposition node member π after ψ gain η

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
