import Theorems.Lem_QSampVerif_CCZNativeNodeMassChart
import Theorems.Lem_QSampVerif_CCZNativeNodeTerminalWeight

set_option autoImplicit false
set_option maxRecDepth 12800
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private noncomputable instance nativeNodeTailWorkFintype (v : ℕ) :
    Fintype (SyndromeRegisters (Report v) × ((Fin 11 → BellRecord v) × RegisterBasis v 42)) := by
  letI : Fintype (Fin 11 → BellRecord v) := Pi.instFintype
  letI : Fintype (SyndromeRegisters (Report v)) := instFintypeProd _ _
  letI : Fintype ((Fin 11 → BellRecord v) × RegisterBasis v 42) := instFintypeProd _ _
  exact instFintypeProd _ _

private def nodeTailColumn (π : Equiv.Perm (Positions v)) (final : RegisterKeys v 42)
    (scalar syndromeCoeff : ℂ) (syndrome : SyndromeRegisters (Report v)) (bell : Fin 11 → BellRecord v)
    (rest : (OutsideSelection firstCandidateAddress → Report v) → ℂ)
    (r : SyndromeRegisters (Report v) × ((Fin 11 → BellRecord v) × RegisterBasis v 42)) : ℂ :=
  if r.1 = syndrome ∧ r.2.1 = bell then
    scalar * syndromeCoeff * nativeTerminalWorkColumn π final rest r.2.2
  else 0

private theorem nodeTailColumn_weight (π : Equiv.Perm (Positions v)) (final : RegisterKeys v 42)
    (scalar syndromeCoeff : ℂ) (syndrome : SyndromeRegisters (Report v)) (bell : Fin 11 → BellRecord v)
    (rest : (OutsideSelection firstCandidateAddress → Report v) → ℂ)
    (hRest : ∑ s, ‖rest s‖ ^ 2 = 1) :
    (∑ r, ‖nodeTailColumn π final scalar syndromeCoeff syndrome bell rest r‖ ^ 2) = ‖scalar‖^2 * ‖syndromeCoeff‖^2 := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single syndrome]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single bell]
    · simp only [nodeTailColumn,true_and,if_true,norm_mul,mul_pow,← Finset.mul_sum,nativeTerminalWorkColumn_weight π final rest hRest,mul_one]
    · intro b _ hb
      simp only [nodeTailColumn,true_and,if_neg hb,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    · simp
  · intro a _ ha
    simp only [nodeTailColumn,if_neg (not_and_of_not_left _ ha),norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
  · simp

/-- Born weight of a complete strict original physical node branch.
Every discarded coordinate is summed exactly once, including the three
unmeasured pairs of lower outputs and the unused gadget alternatives. -/
theorem honestPlacedNode_branch_weight (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (R : HonestPlacedNodeReplay node member split tr π) (η : P.HonestOutsideNode node member → ℂ)
    (hInactive : ∀ i, ∑ a, ‖R.inactive i a‖^2 = 1) :
    let input := P.honestPlacedNodeInput node member split tr π R η
    let state := P.projectPlacedNode node member split tr R.useRaw R.syndromeRaw R.decoderRaw input
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys R.syndromeKeys))
      (zeroSyndromePads v) R.syndromeRaw
    bornWeight state =
      (∏ i, ∑ lower, ‖nativeAcceptedCoeff split tr π (originalNativeUseAux (R.pads i)) (originalNativeUseKeys (R.pads i))
        (useBankRawRecord (R.useRaw i)) lower‖^2) * (‖R.decoderScalar‖^2 * ‖coeff‖^2) *
      (∑ r : AmbientPacketReference (P.fullBankPlace node member), ‖η (P.fullBankOutside node member r)‖^2) := by
  intro input state coeff
  let chosen (i : Fin 14) := useDecodedBit (R.decoded i).2.2
  let chart := P.fullNodeTerminalBasis node member split tr chosen R.order
  let outside := η ∘ P.nodeSpectatorOutside node member ∘ P.nodeMemorySpectators node member
  let discarded := P.orderedNodeDiscardedAmplitude node member split tr π R.pads R.decoded R.useRaw R.order R.inactive outside
  have hRetained := P.projectPlacedNode_honestSpectator node member split tr π R.initialKeys
    R.syndromeKeys R.decoderKeys R.pads R.decoded R.useRaw R.syndromeRaw R.decoderRaw R.order R.inactive
      (η ∘ P.nodeSpectatorOutside node member) R.decode_eq R.member_eq R.input_eq R.output_eq
      R.final R.decoderScalar R.accepted_eq
  change P.PlacedNodeRetainedOutput node member π R.syndromeKeys R.syndromeRaw R.decoderRaw
    R.final R.decoderScalar discarded state at hRetained
  obtain ⟨rest,hRest,hState⟩ := hRetained
  let useGain (i : Fin 14) := nativeTerminalUseGain split tr π (R.pads i) (R.useRaw i) (R.inactive i)
  let tail := nodeTailColumn π R.final R.decoderScalar coeff R.syndromeRaw R.decoderRaw rest
  let external := η ∘ P.fullBankOutside node member
  have hGain (i : Fin 14) (x : Qubits ambient) :
      orderedCCZGainColumn split tr i π (R.pads i) (R.decoded i) (R.useRaw i) (R.order i) (R.inactive i)
        (P.nodeMemoryBankBasis node member i (P.nodeMemoryWord node member x)) = useGain i ((chart x).1.1 i) := by
    rw [P.orderedCCZGainColumn_nodeMemory node member split tr i π (R.pads i) (R.decoded i) (R.useRaw i) (R.order i)
      (R.inactive i) (R.member_eq i) x]
    change _ = useGain i ((P.fullNodeTerminalBasis node member split tr chosen R.order x).1.1 i)
    rw [P.fullNodeTerminalBasis_use,localTerminalUseBasis_apply]
    unfold orderedCCZGainColumn useGain nativeTerminalUseGain
    rw [orderedNativeUsePlace_basis]
    rfl
  have hOutside (x : Qubits ambient) : outside (P.nodeMemoryWord node member x) = external (chart x).2 := by
    change η (P.outsideNodeWord node member x) = η (P.fullBankOutside node member (chart x).2)
    exact congrArg η (P.fullNodeTerminalBasis_outside node member split tr chosen R.order x).symm
  have hPoint : state = fun x => (∏ i, useGain i ((chart x).1.1 i)) * tail (chart x).1.2 * external (chart x).2 := by
    funext x
    have hChart := P.fullNodeTerminalBasis_tail_readout node member split tr chosen R.order x R.member_eq
    change (chart x).1.2 = _ at hChart
    by_cases h : P.syndromeBasisReport node member x = R.syndromeRaw ∧
        ∀ g, P.decoderBasisBellReport node member g x = R.decoderRaw g
    · rw [hState x h.1 h.2,hChart]
      have hBell : (fun g => P.decoderBasisBellReport node member g x) = R.decoderRaw := funext h.2
      have hDisc : discarded (P.nodeMemoryWord node member x) =
          (∏ i, useGain i ((chart x).1.1 i)) * external (chart x).2 := by
        unfold discarded orderedNodeDiscardedAmplitude
        rw [hOutside]
        exact congrArg (fun c => c * external (chart x).2) (Finset.prod_congr rfl (fun i _ => hGain i x))
      have hKept (r : Fin 3) : P.decoderPacketReport x (node.retainedPacket member r) =
          P.decoderWorkingReport node member 11 x (firstCandidateAddress r) := by
        unfold decoderWorkingReport
        rw [node.decoderWorkingPackets_terminal]
      simp only [tail,nodeTailColumn,h.1,hBell,and_true,if_true,nativeTerminalWorkColumn,hDisc]
      change R.decoderScalar * ((authenticatedMagicColumn π (R.final ∘ firstCandidateAddress)
        (fun r => P.decoderPacketReport x (node.retainedPacket member r)) *
          ((_ * _) * coeff)) * _) = _
      have hKept' : (fun r => P.decoderPacketReport x (node.retainedPacket member r)) =
          ((selectedRegister firstCandidateAddress (Report v)) (P.decoderWorkingReport node member 11 x)).1 := funext hKept
      rw [hKept']
      ring
    · have hz := P.projectPlacedNode_zero_unless_reports node member split tr R.useRaw R.syndromeRaw R.decoderRaw input x h
      change state x = 0 at hz
      rw [hz,hChart]
      have hn : ¬ (P.syndromeBasisReport node member x = R.syndromeRaw ∧
          (fun g => P.decoderBasisBellReport node member g x) = R.decoderRaw) :=
        fun hN => h ⟨hN.1,congrFun hN.2⟩
      simp only [tail,nodeTailColumn,if_neg hn,zero_mul,mul_zero]
  rw [hPoint]
  change (∑ x : Qubits ambient, ‖(∏ i, useGain i ((chart x).1.1 i)) * tail (chart x).1.2 * external (chart x).2‖^2) = _
  rw [nativeNodeTerminalProduct_weight chart useGain tail external]
  rw [show ∑ r, ‖tail r‖^2 = ‖R.decoderScalar‖^2 * ‖coeff‖^2 from
    nodeTailColumn_weight π R.final R.decoderScalar coeff R.syndromeRaw R.decoderRaw rest hRest]
  have hu (i : Fin 14) := nativeTerminalUseGain_weight split tr π (R.pads i) (R.useRaw i) (R.inactive i) (hInactive i)
  exact congrArg (fun a => a * (‖R.decoderScalar‖^2 * ‖coeff‖^2) * _) (Finset.prod_congr rfl (fun i _ => hu i))

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
