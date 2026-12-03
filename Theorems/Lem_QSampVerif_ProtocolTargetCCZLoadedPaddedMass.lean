import Theorems.Lem_QSampVerif_ProtocolTargetCCZLoadedWeight

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 512

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ
open CCZInjection Distillation NativeEvalProgram
open scoped BigOperators Classical

/-- The original prepared physical CCZ input spends all of its weight
on valid actual public padded reports, with the correct choice of the
three actual private member controls for each report. -/
theorem targetCCZLoadedPadded_mass {v base height logical ambient gates reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (before : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (old : RegisterKeys v logical) (ψ : QState logical)
    (magic : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (magicKeys : RegisterKeys v 3)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates) :
    let physicalKeys := targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)
    let ordered := targetCCZOrderedPadTable physicalKeys order
    let bank := orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    (∀ (i : Fin 3) j, G.incomingPlace (E (.inl i),j) = magic (i,j)) →
    (∀ (i : Fin 3) j, G.incomingPlace (E (.inr i),j) = before (operand i,j)) →
    (∀ i, keys (E (.inl i)) = magicKeys i) →
    (∀ i, keys (E (.inr i)) = old (operand i)) →
    ∀ (_hOutside : ∀ i : OutsideSelection operand, ∀ j, before (i.val,j) ∉ Set.range bank)
      (history : (TargetCCZOutside bank before → Bool) → ℂ) (φ : QState ambient),
    (∀ x, φ x = authenticatedMagicColumn π magicKeys (ambientPacketBasis magic x).1 *
      encodeRegister v logical π old (fun z (_ : Unit) => ψ z) (ambientPacketBasis before x).1 () *
      (targetCCZPreparedAuxColumn π ordered (ambientPacketBasis bank x).1 * history (fun w => x w.val))) →
    let members (bits : Reports) := orderedNativeUseMembers (useDecodedBit bits) order
    let original (bits : Reports) := targetCCZSelectedOriginalPads G fallback tracks (members bits) keys
    let accepts (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
      (decodeNativeUse split tracks π (originalNativeUseAux (original bits)) (originalNativeUseKeys (original bits))
        (useBankRawRecord raw)).any (fun b => decide (b.2.2 = bits))
    let witness (reply : Fin 10 → Qubits reports) :=
      ∃ raw, targetCCZPaddedReplies hCount raw = reply ∧ ∃ bits, accepts bits raw
    (∑ reply : Fin 10 → Qubits reports, if h : witness reply then
      bornWeight (targetCCZSharedUsePrefix G.place split tracks (fun _ => members h.choose_spec.2.choose)
        h.choose hCount hGates φ (Fin.last 10))
      else 0) = bornWeight φ := by
  intro physicalKeys ordered bank E hMagic hData hMagicKey hDataKey hOutside history φ hLoaded members original accepts witness
  let unused (bits : Reports) := targetUseUnusedMembers π ordered (useDecodedBit bits)
  obtain ⟨hUnused,hInitial⟩ := targetCCZPreparedInput_of_loaded G fallback split tracks π order keys before operand old ψ
    magic magicKeys hMagic hData hMagicKey hDataKey hOutside history φ hLoaded
  have hSlot (i : Fin 6) (j : Fin (3*7^v)) : bank (useBankPacketIndex (.inl i),j) = G.incomingPlace (i,j) := by
    have he := congrArg (fun e : Fin 6 × Fin (3*7^v) ↪ Fin ambient => e (i,j))
      (targetCCZOrderedWorkingPlace_initial G (fun _ => false) order)
    convert he using 1
    fin_cases i <;> rfl
  have hMagicAt (i : Fin 3) (j : Fin (3*7^v)) :
      bank (useBankPacketIndex (.inl (Fin.castAdd 3 i)),j) = magic (i,j) :=
    (hSlot _ j).trans (hMagic i j)
  have hDataAt (i : Fin 3) (j : Fin (3*7^v)) :
      bank (useBankPacketIndex (.inl (Fin.natAdd 3 i)),j) = before (operand i,j) :=
    (hSlot _ j).trans (hData i j)
  have hIn (i : Fin 3) (j : Fin (3*7^v)) : before (operand i,j) ∈ Set.range bank := ⟨_,hDataAt i j⟩
  have hWeight := targetCCZLoaded_weight bank before magic operand π old magicKeys ordered ψ history φ
    hMagicAt hDataAt hOutside hLoaded
  have hMass := targetCCZAccepted_weight G fallback split tracks π order keys hCount hGates before operand old ψ φ
    unused hUnused hIn hOutside history (fun raw dec _ => hInitial raw dec)
  let mass (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
    bornWeight (targetCCZSharedUsePrefix G.place split tracks (fun _ => members bits) raw hCount hGates φ (Fin.last 10))
  rw [hWeight,← hMass]
  change (∑ reply : Fin 10 → Qubits reports, if h : witness reply then mass h.choose_spec.2.choose h.choose else 0) =
    ∑ bits : Reports, ∑ raw : CCZGlobalPreparationLayout.UseBankReports v, if accepts bits raw then mass bits raw else 0
  rw [targetCCZAccepted_sum_reports G fallback split tracks π order keys hCount mass]
  let pad := targetCCZPaddedReplies hCount
  let f (reply : Fin 10 → Qubits reports) := if h : witness reply then mass h.choose_spec.2.choose h.choose else 0
  let image := Finset.univ.map pad
  change ∑ reply, f reply = _
  have hSum : (∑ reply ∈ image, f reply) = ∑ reply, f reply := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro reply _ hOff
    exact dif_neg (fun h : witness reply => hOff (Finset.mem_map.mpr ⟨h.choose,Finset.mem_univ _,h.choose_spec.1⟩))
  rw [← hSum]
  change (∑ reply ∈ Finset.univ.map pad, f reply) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro raw _
  change f (pad raw) = if h : ∃ bits, accepts bits raw then mass h.choose raw else 0
  by_cases h : ∃ bits, accepts bits raw
  · have hYes : witness (pad raw) := ⟨raw,rfl,h⟩
    have he : hYes.choose = raw := pad.injective hYes.choose_spec.1
    rw [show f (pad raw) = mass hYes.choose_spec.2.choose hYes.choose from dif_pos hYes,dif_pos h]
    have hSame (r : CCZGlobalPreparationLayout.UseBankReports v) (hr : ∃ bits, accepts bits r)
        (eq : r = raw) : mass hr.choose r = mass h.choose raw := by
      subst r
      rfl
    exact hSame hYes.choose hYes.choose_spec.2 he
  · have hNo : ¬ witness (pad raw) := fun q => h ((pad.injective q.choose_spec.1) ▸ q.choose_spec.2)
    simp only [f,dif_neg hNo,dif_neg h]

end QSampVerif
