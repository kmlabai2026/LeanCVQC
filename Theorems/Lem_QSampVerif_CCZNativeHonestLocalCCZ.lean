import Theorems.Lem_QSampVerif_CCZNativeHonestLocalReplay
import Theorems.Lem_QSampVerif_CCZNativeHonestReplayCoefficient
import Theorems.Lem_QSampVerif_CCZNativeClearSteps

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose Distillation
open scoped BigOperators Classical

variable {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
variable (raw : CCZGlobalPreparationLayout.UseBankReports v) (b : UseDecodedRecord)

private abbrev PhysicalUseBank (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

private theorem literalLocalUseResourceTail_last (aux : LiteralUseResourceKeys v) (a : PhysicalUseBank v) :
    literalLocalUseResourceTail split tr selected i π aux 10 a = 1 := by
  have hH (g : Fin 4) : ¬ (10 : Fin 11).val ≤ (cczUseOpenHadamard g).val := Nat.not_le_of_lt (cczUseOpenHadamard g).isLt
  have hC (g : Fin 3) : ¬ (10 : Fin 11).val ≤ (cczUseControlCut g).val := Nat.not_le_of_lt (cczUseControlCut g).isLt
  simp only [literalLocalUseResourceTail,hH,hC,if_false,Finset.prod_const_one,one_mul]

private theorem literalLocalUseLowerGain_last (a : PhysicalUseBank v)
    (hMember : ∀ g, selected g = useDecodedBit b.2.2 g) :
    literalLocalUseLowerGain split tr selected π p raw b 10 a =
      literalReplayRawLowerGain split tr π p raw b (useBankLowerReport selected a) := by
  have h (g : Fin 3) : (cczUseControlCut g).val < (10 : Fin 11).val := (cczUseControlCut g).isLt
  unfold literalLocalUseLowerGain literalReplayRawLowerGain
  simp only [h,if_true]
  exact Finset.prod_congr rfl (fun g _ => by rw [hMember g])

/-- Initial physical magic and the current arbitrary logical data, prepared
with the selected original fresh resources in the relative bank. -/
noncomputable def literalLocalCCZInput {R : Type*} (ψ : Qubits 3 → R → ℂ)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → R → ℂ) (a : PhysicalUseBank v) (r : R) : ℂ :=
  literalLocalUseReplayState split tr selected i π p raw b
    (fun x (_ : Unit) => (magicState (x 0,x 1,x 2) : ℂ) * ψ ![x 3,x 4,x 5] r)
    (fun u => extra u r) 0 a

/-- The placed honest local CCZ has the ideal logical action on every
reference fiber, with the original report and exact final verification
keys. The lower and unselected outputs remain present coherently. -/
theorem nativeLocalBankPrefix_honestCCZ {R : Type*} (ψ : Qubits 3 → R → ℂ)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → R → ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hMember : ∀ g, selected g = useDecodedBit b.2.2 g) (a : PhysicalUseBank v) (r : R) :
    let keys : RegisterKeys v 3 := nativeUseBoundaryWorkingKeys split tr π p b 10
    let work : RegisterBasis v 3 := fun j => a (useBankPacketIndex (useBankWorkingRole selected 10 j))
    let coeff := nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw)
      (useBankLowerReport selected a)
    nativeLocalBankPrefix split tr selected i raw (literalLocalCCZInput split tr selected i π p raw b ψ extra) 10 a r =
      if literalLocalUseReports split tr selected i a = raw then
        coeff * encodeRegister v 3 π keys (logicalInstruction (.ccz 0 1 2) ψ) work r *
          extra (literalUseInactiveBankBasis selected a) r
      else 0 := by
  intro keys work coeff
  let input := literalLocalCCZInput split tr selected i π p raw b ψ extra
  let φ : Qubits 6 → Unit → ℂ := fun x _ => (magicState (x 0,x 1,x 2) : ℂ) * ψ ![x 3,x 4,x 5] r
  rw [← nativeLocalBankPrefix_fixedRef split tr selected i raw input r 10 a]
  have h := nativeLocalBankPrefix_honest split tr selected i π p raw b φ (fun u => extra u r) hDecode hMember a
  change nativeLocalBankPrefix split tr selected i raw (fun u (_ : Unit) => input u r) 10 a () = _ at h
  rw [h]
  split
  · let L := literalReplayRawLowerGain split tr π p raw b (useBankLowerReport selected a)
    unfold literalLocalUseReplayState
    have ideal : nativeUseGroupedLogicalTrajectory b φ 10 =
        fun u (_ : Unit) => (branchScale : ℂ) * logicalInstruction (.ccz 0 1 2) ψ u r := by
      rw [nativeUseGroupedLogicalTrajectory_final split tr π (originalNativeUseAux p)]
      have hIdeal := nativeHonestUseProgram_logical_ccz split tr π (originalNativeUseAux p) b.2.2
        (fun u (_ : Unit) => ψ u r)
      rw [hIdeal]
      rfl
    simp only [literalLocalUseResourceTail_last,literalLocalUseLowerGain_last split tr selected π p raw b a hMember,one_mul,ideal]
    change CCZGlobalPreparationLayout.literalReplayEndGain split tr π p raw b *
      (encodeRegister v 3 π keys (fun u (_ : Unit) => (branchScale : ℂ) * logicalInstruction (.ccz 0 1 2) ψ u r) work () *
        (L * extra (literalUseInactiveBankBasis selected a) r)) = _
    rw [encodeRegister_mulRef v 3 π keys (logicalInstruction (.ccz 0 1 2) ψ)
      (fun _ : Unit => r) (fun _ => (branchScale : ℂ)) work ()]
    rw [show coeff = (branchScale : ℂ) * CCZGlobalPreparationLayout.literalReplayEndGain split tr π p raw b * L
      from nativeAcceptedCoeff_eq_literalReplay split tr π p raw b _ hDecode]
    ring
  · rfl

end QSampVerif.TriorthogonalCCZ
