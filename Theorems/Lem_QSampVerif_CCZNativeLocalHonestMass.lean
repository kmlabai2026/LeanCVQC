import Theorems.Lem_QSampVerif_CCZNativeHonestOrderedUse
import Theorems.Lem_QSampVerif_CCZNativeLocalTerminalMass
import Theorems.Lem_QSampVerif_CCZNativeTreeStrictMass
import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 4900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection NativeFixedTranscript
open scoped Classical

noncomputable section

/-- A single placed strict report has the exact physical Born mass
given by its lower-track coefficient and the prior logical data with
reference. This includes a normalized unselected routed partner. -/
theorem nativeLocalUsePrefix_branch_weight {v ambient : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (order : Fin 3 → Bool) (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (pads : OriginalUsePads v)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (ψ : Qubits 3 → AmbientPacketReference (orderedNativeUsePlace order place) → ℂ)
    (unused : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hUnused : ∑ u, ‖unused u‖^2 = 1)
    (hDecode : decodeNativeUse split tracks π (originalNativeUseAux pads) (originalNativeUseKeys pads)
      (useBankRawRecord raw) = some decoded) :
    let selected := useDecodedBit decoded.2.2
    let q := orderedNativeUsePlace order place
    let φ := ambientPacketState q (literalLocalCCZInput split tracks selected i π pads raw decoded ψ (fun a _ => unused a))
    let coeff := nativeAcceptedCoeff split tracks π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord raw)
    bornWeight (nativeLocalUsePrefix split tracks (orderedNativeUseMembers selected order) i raw place φ 10) =
      (∑ lower : Fin 3 → Fin 2 → Report v, ‖coeff lower‖ ^ 2) *
        (∑ r : AmbientPacketReference q, ∑ b : Qubits 3, ‖ψ b r‖ ^ 2) := by
  intro selected q φ coeff
  let chart := localTerminalUseBasis v split tracks selected i
  let next : RegisterKeys v 3 := nativeUseBoundaryWorkingKeys split tracks π pads decoded 10
  let ideal := logicalInstruction (.ccz 0 1 2) ψ
  let residual (a : RegisterBasis v 3) (u : Fin 3 → GadgetMemberEndpoint 2 → Report v)
      (r : AmbientPacketReference q) := encodeRegister v 3 π next ideal a r * unused u
  have he := nativeLocalUsePrefix_honestOrderedCCZ split tracks i order place π pads raw decoded ψ
    (fun a _ => unused a) hDecode
  change nativeLocalUsePrefix split tracks (orderedNativeUseMembers selected order) i raw place φ 10 = _ at he
  rw [he]
  have hBranch := localTerminalUseBranch_mass split tracks selected i raw coeff residual
  have hReindex : bornWeight (ambientPacketState q (fun a r =>
      if literalLocalUseReports split tracks selected i a = raw then
        coeff (useBankLowerReport selected a) * encodeRegister v 3 π next ideal
          (fun j => a (useBankPacketIndex (useBankWorkingRole selected 10 j))) r *
          unused (literalUseInactiveBankBasis selected a) else 0)) =
      ∑ a : RegisterBasis v (Fintype.card UseBankPacket), ∑ r : AmbientPacketReference q,
        if (chart a).1.1 = raw then ‖coeff (chart a).1.2 * residual (chart a).2.1 (chart a).2.2 r‖ ^ 2 else 0 := by
    unfold bornWeight
    rw [← Equiv.sum_comp (ambientPacketBasis q).symm,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro r _
    have hBasis : ambientPacketBasis q ((ambientPacketBasis q).symm (a,r)) = (a,r) := Equiv.apply_symm_apply _ _
    simp only [ambientPacketState,hBasis,chart,localTerminalUseBasis_apply,residual]
    by_cases hRecord : literalLocalUseReports split tracks selected i a = raw
    · have hSame : (localUseRecordBasis v split tracks selected i a).1.1 = raw := hRecord
      simp only [hRecord,hSame,if_true,mul_assoc]
      rfl
    · have hSame : (localUseRecordBasis v split tracks selected i a).1.1 ≠ raw := hRecord
      simp only [hRecord,hSame,if_false,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  change _ = _
  rw [hReindex,hBranch]
  apply congrArg ((∑ lower : Fin 3 → Fin 2 → Report v, ‖coeff lower‖^2) * ·)
  have hU (a : RegisterBasis v 3) (r : AmbientPacketReference q) :
      (∑ u, ‖residual a u r‖ ^ 2) = ‖encodeRegister v 3 π next ideal a r‖ ^ 2 := by
    simp only [residual,norm_mul,mul_pow,← Finset.mul_sum,hUnused,mul_one]
  have hL (r : AmbientPacketReference q) :
      (∑ work, ‖encodeRegister v 3 π next ideal work r‖ ^ 2) = ∑ b : Qubits 3, ‖ψ b r‖ ^ 2 := by
    rw [encodeRegister_total_weight]
    apply Finset.sum_congr rfl
    intro y _
    change ‖if y 0 && y 1 && y 2 then -ψ y r else ψ y r‖ ^ 2 = ‖ψ y r‖ ^ 2
    split <;> first | rw [norm_neg] | rfl
  calc
    _ = ∑ a : RegisterBasis v 3, ∑ r : AmbientPacketReference q, ∑ u, ‖residual a u r‖ ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ r : AmbientPacketReference q, ∑ a : RegisterBasis v 3, ‖encodeRegister v 3 π next ideal a r‖ ^ 2 := by
      simp only [hU]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun r _ => hL r)

/-- Summing the strict physical fibers over the original control
selection and raw grouped reports recovers the full prior data mass. -/
theorem nativeLocalUsePrefix_adaptive_weight {v ambient : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (order : Fin 3 → Bool) (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (pads : Reports → OriginalUsePads v)
    (ψ : Qubits 3 → AmbientPacketReference (orderedNativeUsePlace order place) → ℂ)
    (unused : Reports → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hUnused : ∀ bits, ∑ u, ‖unused bits u‖ ^ 2 = 1) (φ : QState ambient) :
    let q := orderedNativeUsePlace order place
    let decoded (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
      decodeNativeUse split tracks π (originalNativeUseAux (pads bits)) (originalNativeUseKeys (pads bits)) (useBankRawRecord raw)
    let accepts (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
      (decoded bits raw).any (fun b => decide (b.2.2 = bits))
    (∀ raw b, decoded b.2.2 raw = some b →
      φ = ambientPacketState q (literalLocalCCZInput split tracks (useDecodedBit b.2.2) i π (pads b.2.2) raw b ψ
        (fun a _ => unused b.2.2 a))) →
    (∑ bits : Reports, ∑ raw, if accepts bits raw then
      bornWeight (nativeLocalUsePrefix split tracks (orderedNativeUseMembers (useDecodedBit bits) order) i raw place φ 10)
      else 0) = ∑ r : AmbientPacketReference q, ∑ b : Qubits 3, ‖ψ b r‖ ^ 2 := by
  intro q decoded accepts hLoad
  let physicalPrefix (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
    nativeLocalUsePrefix split tracks (orderedNativeUseMembers (useDecodedBit bits) order) i raw place φ 10
  let weight (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v)
      (lower : Fin 3 → Fin 2 → Report v) :=
    originalUseOutcomeWeight split tracks π (originalNativeUseAux ∘ pads) (originalNativeUseKeys ∘ pads) (bits,raw,lower)
  let mass : ℝ := ∑ r : AmbientPacketReference q, ∑ b : Qubits 3, ‖ψ b r‖ ^ 2
  have hBranch (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :
      (if accepts bits raw then bornWeight (physicalPrefix bits raw) else 0) = (∑ lower, weight bits raw lower) * mass := by
    cases hb : decoded bits raw with
    | none =>
      have invalid : ¬ accepts bits raw := by simp [accepts,hb]
      rw [if_neg invalid]
      have hz (q : Fin 3 → Fin 2 → Report v) : weight bits raw q = 0 := by
        unfold weight originalUseOutcomeWeight
        exact if_neg invalid
      simp only [hz,Finset.sum_const_zero,zero_mul]
    | some b =>
      by_cases he : b.2.2 = bits
      · have valid : accepts bits raw := by simp [accepts,hb,he]
        subst bits
        rw [if_pos valid]
        unfold physicalPrefix
        rw [hLoad raw b hb]
        have h := nativeLocalUsePrefix_branch_weight split tracks i order place π (pads b.2.2)
          raw b ψ (unused b.2.2) (hUnused b.2.2) hb
        refine h.trans ?_
        apply congrArg (· * mass)
        apply Finset.sum_congr rfl
        intro q _
        unfold weight originalUseOutcomeWeight
        exact (if_pos valid).symm
      · have invalid : ¬ accepts bits raw := by simp [accepts,hb,he]
        rw [if_neg invalid]
        have hz (q : Fin 3 → Fin 2 → Report v) : weight bits raw q = 0 := by
          unfold weight originalUseOutcomeWeight
          exact if_neg invalid
        simp only [hz,Finset.sum_const_zero,zero_mul]
  change (∑ bits : Reports, ∑ raw, if accepts bits raw then bornWeight (physicalPrefix bits raw) else 0) = mass
  simp_rw [hBranch,← Finset.sum_mul]
  have hMass : (∑ bits : Reports, ∑ raw, ∑ lower, weight bits raw lower) = 1 := by
    have h := originalUseOutcomeWeight_total split tracks π (originalNativeUseAux ∘ pads) (originalNativeUseKeys ∘ pads)
    simpa only [OriginalUseOutcome,Fintype.sum_prod_type,weight] using h
  rw [hMass,one_mul]

end

end QSampVerif.TriorthogonalCCZ
