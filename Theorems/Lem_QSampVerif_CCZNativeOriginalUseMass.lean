import Theorems.Lem_QSampVerif_CCZNativeOriginalUseUnique
import Theorems.Lem_QSampVerif_CCZNativeLocalHonestMass

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 870000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v ambient : ℕ}

def OriginalUseDecoded (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (order : Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (b : UseDecodedRecord) : Prop :=
  let p := nodeUseOriginalPads tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order) i K incoming
  decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b

theorem originalUseDecoded_subsingleton (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (order : Fin 3 → Bool)
    (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) {a b : UseDecodedRecord}
    (ha : OriginalUseDecoded split tracks π i order K incoming raw a)
    (hb : OriginalUseDecoded split tracks π i order K incoming raw b) : a = b :=
  originalUseDecoded_unique split tracks π i order K incoming (useBankRawRecord raw) a b ha hb

/-- The accepted raw replies exhaust one original physical native
invocation without duplicating control labels. The strict decoding
chooses a unique member chart for each accepted report word. -/
theorem nativeOriginalUsePrefix_raw_mass
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (order : Fin 3 → Bool) (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6)
    (ψ : Qubits 3 → AmbientPacketReference (orderedNativeUsePlace order place) → ℂ)
    (unused : Reports → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hUnused : ∀ bits, ∑ u, ‖unused bits u‖ ^ 2 = 1) (φ : QState ambient) :
    let q := orderedNativeUsePlace order place
    let pads (bits : Reports) := nodeUseOriginalPads tracks (orderedNativeUseMembers (useDecodedBit bits) order) i K incoming
    let valid := OriginalUseDecoded split tracks π i order K incoming
    (∀ raw b, valid raw b → φ = ambientPacketState q
      (literalLocalCCZInput split tracks (useDecodedBit b.2.2) i π (pads b.2.2) raw b ψ (fun a _ => unused b.2.2 a))) →
    (∑ raw : CCZGlobalPreparationLayout.UseBankReports v, if h : ∃ b, valid raw b then
      bornWeight (nativeLocalUsePrefix split tracks (orderedNativeUseMembers (useDecodedBit h.choose.2.2) order) i raw place φ 10)
      else 0) = ∑ r : AmbientPacketReference q, ∑ b : Qubits 3, ‖ψ b r‖ ^ 2 := by
  intro q pads valid hInput
  let check (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
    decodeNativeUse split tracks π (originalNativeUseAux (pads bits)) (originalNativeUseKeys (pads bits)) (useBankRawRecord raw)
  let accepts (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
    (check bits raw).any (fun b => decide (b.2.2 = bits))
  let branchWeight (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
    bornWeight (nativeLocalUsePrefix split tracks (orderedNativeUseMembers (useDecodedBit bits) order) i raw place φ 10)
  have hMass := nativeLocalUsePrefix_adaptive_weight split tracks i order place π pads ψ unused hUnused φ hInput
  change (∑ bits : Reports, ∑ raw, if accepts bits raw then branchWeight bits raw else 0) = _ at hMass
  rw [← hMass,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro raw _
  have hExtract (bits : Reports) (h : accepts bits raw) : ∃ b, valid raw b ∧ b.2.2 = bits := by
    cases hCheck : check bits raw with
    | none => simp only [accepts,hCheck,Option.any_none,Bool.false_eq_true] at h
    | some b =>
      have he : b.2.2 = bits := by
        simpa only [accepts,hCheck,Option.any_some,decide_eq_true_eq] using h
      refine ⟨b,?_,he⟩
      change check b.2.2 raw = some b
      rw [he]
      exact hCheck
  by_cases h : ∃ b, valid raw b
  · rw [dif_pos h]
    have hPass : accepts h.choose.2.2 raw := by
      have hp : check h.choose.2.2 raw = some h.choose := h.choose_spec
      simp only [accepts,hp,Option.any_some,decide_true]
    rw [Finset.sum_eq_single h.choose.2.2]
    · exact (if_pos hPass).symm
    · intro bits _ hNe
      refine if_neg ?_
      intro ha
      obtain ⟨b,hb,hBits⟩ := hExtract bits ha
      have he := originalUseDecoded_subsingleton split tracks π i order K incoming raw hb h.choose_spec
      exact hNe (hBits.symm.trans (congrArg (fun q : UseDecodedRecord => q.2.2) he))
    · simp
  · rw [dif_neg h,Finset.sum_eq_zero]
    intro bits _
    exact if_neg (fun hp => by obtain ⟨b,hb,_⟩ := hExtract bits hp; exact h ⟨b,hb⟩)

/-- An injective reply padding preserves the accepted mass, counting
each raw reply once and assigning zero to reports outside that image. -/
theorem nativePaddedUse_sum {α β γ : Type*} [Fintype α] [Fintype β]
    (valid : α → γ → Prop)
    (pad : α ↪ β) (mass : α → γ → ℝ) :
    (∑ p : β, if h : ∃ a, pad a = p ∧ ∃ b, valid a b then
      mass h.choose h.choose_spec.2.choose else 0) =
      ∑ a : α, if h : ∃ b, valid a b then mass a h.choose else 0 := by
  let weight (a : α) := if h : ∃ b, valid a b then mass a h.choose else 0
  let lifted (p : β) := if h : ∃ a, pad a = p then weight h.choose else 0
  have hPad (a : α) : lifted (pad a) = weight a := by
    have h : ∃ z, pad z = pad a := ⟨a,rfl⟩
    rw [show lifted (pad a) = _ from dif_pos h,pad.injective h.choose_spec]
  have hSum : (∑ p : β, lifted p) = ∑ a : α, weight a := by
    symm
    calc
      _ = ∑ a : α, lifted (pad a) := Finset.sum_congr rfl (fun a _ => (hPad a).symm)
      _ = ∑ p ∈ Finset.univ.map pad, lifted p := (Finset.sum_map Finset.univ pad lifted).symm
      _ = ∑ p : β, lifted p := by
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro p _ hp
        unfold lifted
        exact dif_neg (fun ⟨a,ha⟩ => hp (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,ha⟩))
  rw [← hSum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : ∃ a, pad a = p ∧ ∃ b, valid a b
  · let ha : ∃ a, pad a = p := ⟨hp.choose,hp.choose_spec.1⟩
    have he : ha.choose = hp.choose := pad.injective (ha.choose_spec.trans hp.choose_spec.1.symm)
    rw [dif_pos hp,show lifted p = weight ha.choose from dif_pos ha,he]
    unfold weight
    rw [dif_pos hp.choose_spec.2]
  · rw [dif_neg hp]
    by_cases ha : ∃ a, pad a = p
    · rw [show lifted p = weight ha.choose from dif_pos ha]
      have h : ¬ ∃ b, valid ha.choose b := fun hb => hp ⟨ha.choose,ha.choose_spec,hb⟩
      unfold weight
      rw [dif_neg h]
    · unfold lifted
      rw [dif_neg ha]


end

end QSampVerif.TriorthogonalCCZ
