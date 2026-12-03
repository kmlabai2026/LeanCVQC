import Theorems.Lem_QSampVerif_ProtocolTargetCCZRegisterWeight

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation
open scoped BigOperators Classical

/-- The ten original grouped raw records embed into the actual fixed
public reply width at every native cut. -/
def targetCCZPaddedReplies {v reports : ℕ}
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) :
    CCZGlobalPreparationLayout.UseBankReports v ↪ (Fin 10 → Qubits reports) where
  toFun raw stage := paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage))
  inj' := by
    intro a b h
    funext stage
    exact (nativeRawPacketEquiv v _).symm.injective ((paddedOutcome (hCount stage)).injective (congrFun h stage))

/-- Restrict the native padded alphabet to the original strict CCZ
reports, preserving their full physical multiplicities. -/
theorem targetCCZPaddedReplies_sum {A : Type*} [AddCommMonoid A] {v reports : ℕ}
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (accepts : CCZGlobalPreparationLayout.UseBankReports v → Prop) (value : (Fin 10 → Qubits reports) → A) :
    let pad := targetCCZPaddedReplies hCount
    (∑ raw, if accepts raw then value (pad raw) else 0) =
      ∑ reply, if ∃ raw, pad raw = reply ∧ accepts raw then value reply else 0 := by
  intro pad
  let mass (reply : Fin 10 → Qubits reports) := if ∃ raw, pad raw = reply ∧ accepts raw then value reply else 0
  have hSelect (r : CCZGlobalPreparationLayout.UseBankReports v) : (∃ raw, pad raw = pad r ∧ accepts raw) ↔ accepts r := by
    constructor
    · rintro ⟨raw,hEq,hYes⟩
      exact (pad.injective hEq) ▸ hYes
    · exact fun h => ⟨r,rfl,h⟩
  calc
    _ = ∑ r, mass (pad r) := by simp only [mass,hSelect]
    _ = ∑ r ∈ Finset.univ.map pad, mass r := (Finset.sum_map Finset.univ pad mass).symm
    _ = ∑ r, mass r := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro reply _ hOut
      exact if_neg (fun ⟨raw,hEq,_⟩ => hOut (Finset.mem_map.mpr ⟨raw,Finset.mem_univ _,hEq⟩))

/-- Strict decoding labels each physical record by at most one control
triple. The accepted branch sum can therefore be indexed by original
physical report words with no multiplicity from the private controls. -/
theorem targetCCZAccepted_sum_reports {A : Type*} [AddCommMonoid A] {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (value : Reports → CCZGlobalPreparationLayout.UseBankReports v → A) :
    let original (bits : Reports) := targetCCZSelectedOriginalPads G fallback tracks (orderedNativeUseMembers (useDecodedBit bits) order) keys
    let accepts (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
      (decodeNativeUse split tracks π (originalNativeUseAux (original bits)) (originalNativeUseKeys (original bits))
        (useBankRawRecord raw)).any (fun b => decide (b.2.2 = bits))
    (∑ bits : Reports, ∑ raw, if accepts bits raw then value bits raw else 0) =
      ∑ raw, if h : ∃ bits, accepts bits raw then value h.choose raw else 0 := by
  intro original accepts
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro raw _
  by_cases h : ∃ bits, accepts bits raw
  · rw [dif_pos h]
    let dec (bits : Reports) := decodeNativeUse split tracks π (originalNativeUseAux (original bits))
      (originalNativeUseKeys (original bits)) (useBankRawRecord raw)
    have hExtract (bits : Reports) (hs : accepts bits raw) : ∃ b, dec b.2.2 = some b ∧ b.2.2 = bits := by
      cases hb : dec bits with
      | none => simp only [show accepts bits raw = (dec bits).any _ from rfl,hb,Option.any_none,Bool.false_eq_true] at hs
      | some b =>
        have hBits : b.2.2 = bits := by
          simpa only [show accepts bits raw = (dec bits).any _ from rfl,hb,Option.any_some,decide_eq_true_eq] using hs
        exact ⟨b,hBits ▸ hb,hBits⟩
    have hUnique (bits : Reports) (hs : accepts bits raw) : bits = h.choose := by
      obtain ⟨a,ha,haBits⟩ := hExtract bits hs
      obtain ⟨b,hb,hbBits⟩ := hExtract h.choose h.choose_spec
      have he := targetCCZHonestReport_unique G fallback split tracks π order keys raw hCount a b ha hb
      exact haBits.symm.trans ((congrArg (fun d : UseDecodedRecord => d.2.2) he).trans hbBits)
    rw [Finset.sum_eq_single h.choose]
    · simp only [if_pos h.choose_spec]
    · intro bits _ hb
      exact if_neg (fun hs => hb (hUnique bits hs))
    · simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero (fun bits _ => if_neg (fun hs => h ⟨bits,hs⟩))

/-- The strictly decoded honest physical CCZ branches exhaust the weight
of the input data and untouched history. Each of the three decoded
control bits may select its own originally keyed resource member. -/
theorem targetCCZAccepted_weight {v base height logical ambient gates reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates)
    (before : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (old : RegisterKeys v logical) (ψ : QState logical) (φ : QState ambient)
    (unused : Reports → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hUnused : ∀ bits, ∑ a, ‖unused bits a‖ ^ 2 = 1) :
    let physical := targetCCZLocalBankPlace G.place
    let bank := orderedNativeUsePlace order physical
    (∀ i j, before (operand i,j) ∈ Set.range bank) →
    ∀ (hOutside : ∀ u : OutsideSelection operand, ∀ j, before (u.val,j) ∉ Set.range bank)
      (history : (TargetCCZOutside bank before → Bool) → ℂ),
    let reference := targetCCZRegisterReference bank before operand hOutside (fun _ => ())
    let input (b : Qubits 3) r := focusSelectedRegister operand π old (fun z (_ : Unit) => ψ z) b (reference r)
    let chosen := useDecodedBit
    let selected (bits : Reports) := orderedNativeUseMembers (chosen bits) order
    let original (bits : Reports) := targetCCZSelectedOriginalPads G fallback tracks (selected bits) keys
    let extra (bits : Reports) (a : Fin 3 → GadgetMemberEndpoint 2 → Report v) (r : AmbientPacketReference bank) :=
      unused bits a * history (fun w => r ⟨w.val,w.2.1⟩)
    let decoded (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
      decodeNativeUse split tracks π (originalNativeUseAux (original bits)) (originalNativeUseKeys (original bits))
        (useBankRawRecord raw)
    (∀ raw b, decoded b.2.2 raw = some b →
      φ = ambientPacketState bank (literalLocalCCZInput split tracks (chosen b.2.2) 0 π (original b.2.2) raw b input (extra b.2.2))) →
    (∑ bits : Reports, ∑ raw : CCZGlobalPreparationLayout.UseBankReports v,
      if (decoded bits raw).any (fun b => decide (b.2.2 = bits)) then
        bornWeight (targetCCZSharedUsePrefix G.place split tracks (fun _ => selected bits) raw hCount hGates φ (Fin.last 10))
      else 0) = bornWeight ψ * ∑ ext, ‖history ext‖ ^ 2 := by
  intro physical bank hIn hOutside history reference input chosen selected original extra decoded hInitial
  let accepts (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
    (decoded bits raw).any (fun b => decide (b.2.2 = bits))
  let coeff (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
    nativeAcceptedCoeff split tracks π (originalNativeUseAux (original bits)) (originalNativeUseKeys (original bits)) (useBankRawRecord raw)
  let next (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) : RegisterKeys v 3 :=
    ((decoded bits raw).map (fun b => nativeUseBoundaryWorkingKeys split tracks π (original bits) b 10)).getD (fun r => keys (r.castAdd 3))
  let ideal := logicalInstruction (.ccz 0 1 2) input
  let retained (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) (w : RegisterBasis v 3)
      (u : Fin 3 → GadgetMemberEndpoint 2 → Report v) (r : AmbientPacketReference bank) :=
    encodeRegister v 3 π (next bits raw) ideal w r * extra bits u r
  have hNative (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) (h : accepts bits raw) :
      bornWeight (targetCCZSharedUsePrefix G.place split tracks (fun _ => selected bits) raw hCount hGates φ (Fin.last 10)) =
        let chart := localTerminalUseBasis v split tracks (chosen bits) 0
        ∑ a : RegisterBasis v (Fintype.card UseBankPacket), ∑ r : AmbientPacketReference bank,
          if (chart a).1.1 = raw then ‖coeff bits raw (chart a).1.2 * retained bits raw (chart a).2.1 (chart a).2.2 r‖ ^ 2 else 0 := by
    have hb : ∃ b, decoded bits raw = some b ∧ b.2.2 = bits := by
      cases hd : decoded bits raw with
      | none => simp [accepts,hd] at h
      | some b =>
        exact ⟨b,rfl,by simpa only [accepts,hd,Option.any_some,decide_eq_true_eq] using h⟩
    obtain ⟨b,hb,hBits⟩ := hb
    subst bits
    have hPrefix := targetCCZSharedUsePrefix_eq_local G.place split tracks (fun _ => selected b.2.2)
      (selected b.2.2) (fun _ _ _ => rfl) raw hCount hGates φ (Fin.last 10)
    rw [hPrefix,hInitial raw b hb]
    have hAction := nativeLocalUsePrefix_honestOrderedCCZ split tracks 0 order physical π (original b.2.2) raw b input
      (extra b.2.2) hb
    change bornWeight (nativeLocalUsePrefix split tracks (selected b.2.2) 0 raw physical
      (ambientPacketState bank (literalLocalCCZInput split tracks (chosen b.2.2) 0 π (original b.2.2) raw b input (extra b.2.2)))
      (Fin.last 10)) = _
    refine (congrArg bornWeight hAction).trans ?_
    unfold bornWeight
    rw [← Equiv.sum_comp (ambientPacketBasis bank).symm,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro r _
    have hBasis : ambientPacketBasis (orderedNativeUsePlace order physical) ((ambientPacketBasis bank).symm (a,r)) = (a,r) :=
      (ambientPacketBasis bank).apply_symm_apply _
    simp only [ambientPacketState,hBasis,localTerminalUseBasis_apply,retained,next,hb,Option.map_some,Option.getD_some]
    by_cases hReport : literalLocalUseReports split tracks (chosen b.2.2) 0 a = raw
    · have hEq : (localUseRecordBasis v split tracks (chosen b.2.2) 0 a).1.1 = raw := hReport
      simp only [chosen] at hReport
      simp only [hReport,hEq,if_true,mul_assoc]
      rfl
    · have hEq : (localUseRecordBasis v split tracks (chosen b.2.2) 0 a).1.1 ≠ raw := hReport
      simp only [chosen] at hReport
      simp only [hReport,hEq,if_false,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  have hMass (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :
      (∑ work, ∑ u, ∑ r, ‖retained bits raw work u r‖ ^ 2) = bornWeight ψ * ∑ ext, ‖history ext‖ ^ 2 :=
    targetCCZFocusedRetained_weight bank before operand hIn hOutside π old (next bits raw) ψ (unused bits) (hUnused bits) history
  have hSum := localTerminalUse_adaptive_mass split tracks π 0 chosen
    (originalNativeUseAux ∘ original) (originalNativeUseKeys ∘ original) retained
    (bornWeight ψ * ∑ ext, ‖history ext‖ ^ 2) (fun bits raw _ => hMass bits raw)
  refine Eq.trans ?_ hSum
  apply Finset.sum_congr rfl
  intro bits _
  apply Finset.sum_congr rfl
  intro raw _
  change (if accepts bits raw then
    bornWeight (targetCCZSharedUsePrefix G.place split tracks (fun _ => selected bits) raw hCount hGates φ (Fin.last 10))
    else 0) = (if accepts bits raw then
      let chart := localTerminalUseBasis v split tracks (chosen bits) 0
      ∑ a : RegisterBasis v (Fintype.card UseBankPacket), ∑ r : AmbientPacketReference bank,
        if (chart a).1.1 = raw then ‖coeff bits raw (chart a).1.2 * retained bits raw (chart a).2.1 (chart a).2.2 r‖ ^ 2 else 0
    else 0)
  by_cases h : accepts bits raw
  · simp only [if_pos h]
    exact hNative bits raw h
  · simp only [if_neg h]

end QSampVerif
