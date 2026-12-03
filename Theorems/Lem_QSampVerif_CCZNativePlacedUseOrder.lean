import Theorems.Lem_QSampVerif_CCZNativeHonestOrderedUse
import Theorems.Lem_QSampVerif_CCZNativeHonestReplayBank

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2350000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped BigOperators Classical

private abbrev BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- A fresh coherent magic column, physically loaded resources, and every
unselected spectator member, in the logical packet chart. -/
noncomputable def logicalCCZResourceColumn {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ) (a : BankBasis v) : ℂ :=
  let chosen := useDecodedBit b.2.2
  let aux := literalUseReplayAux split tr π p b
  let k : RegisterKeys v 6 := nativeUseBoundaryWorkingKeys split tr π p b 0
  encodeRegister v 3 π (k ∘ Fin.castAdd 3) (fun y (_ : Unit) => (magicState (y 0,y 1,y 2) : ℂ))
    (fun j => a (useBankPacketIndex (.inl (j.castAdd 3)))) () *
    (literalLocalUseResourceTail split tr chosen i π aux 0 a * extra (literalUseInactiveBankBasis chosen a))

/-- Loaded CCZ resource read on the original physical member addresses. -/
noncomputable def orderedCCZResourceColumn {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (order : Fin 3 → Bool) (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ) (a : BankBasis v) : ℂ :=
  logicalCCZResourceColumn split tr i π p b extra (a ∘ nativeUseMemberPerm order)

/-- Retained strict raw and lower-index gain on the original reordered
physical member coordinates. -/
noncomputable def orderedCCZGainColumn {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (order : Fin 3 → Bool) (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ) (a : BankBasis v) : ℂ :=
  let chosen := useDecodedBit b.2.2
  let chart := a ∘ nativeUseMemberPerm order
  if literalLocalUseReports split tr chosen i chart = raw then
    nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw)
      (useBankLowerReport chosen chart) * extra (literalUseInactiveBankBasis chosen chart)
  else 0

private theorem logicalCCZInput_delta {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (d : Qubits 3)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ) (a : BankBasis v) :
    let k : RegisterKeys v 6 := nativeUseBoundaryWorkingKeys split tr π p b 0
    literalLocalCCZInput split tr (useDecodedBit b.2.2) i π p raw b (fun x (_ : Unit) => if x = d then 1 else 0)
      (fun z (_ : Unit) => extra z) a () =
      (∏ r : Fin 3, cipherBasis v π (k (r.natAdd 3)) (d r) (a (useBankPacketIndex (.inl (r.natAdd 3))))) *
        logicalCCZResourceColumn split tr i π p b extra a := by
  intro k
  let chosen := useDecodedBit b.2.2
  let input : RegisterBasis v 6 := fun j => a (useBankPacketIndex (useBankWorkingRole chosen 0 j))
  let aux := literalUseReplayAux split tr π p b
  have hLow : literalLocalUseLowerGain split tr chosen π p raw b 0 a = 1 := by
    have h (g : Fin 3) : ¬ (cczUseControlCut g).val < (0 : Fin 11).val := Nat.not_lt_zero _
    simp only [literalLocalUseLowerGain,h,if_false,Finset.prod_const_one]
  have hi : input = fun j => a (useBankPacketIndex (.inl j)) := by
    funext j
    fin_cases j <;> rfl
  change encodeRegister v 6 π k (nativeUseMagicDataColumn d) input () *
    (literalLocalUseResourceTail split tr chosen i π aux 0 a *
      (literalLocalUseLowerGain split tr chosen π p raw b 0 a * extra (literalUseInactiveBankBasis chosen a))) = _
  rw [encodeNativeUseMagicDataColumn π k d input,hi,hLow,one_mul]
  unfold logicalCCZResourceColumn
  dsimp only [Function.comp_apply]
  ac_rfl

private theorem logicalCCZ_delta {v : ℕ} (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3)
    (a : RegisterBasis v 3) (d : Qubits 3) :
    encodeRegister v 3 π k (logicalInstruction (.ccz 0 1 2) (fun x (_ : Unit) => if x = d then 1 else 0)) a () =
      (∏ j : Fin 3, cipherBasis v π (k j) (d j) (a j)) *
        PauliBinary.sign (packetBit (d 0) * packetBit (d 1) * packetBit (d 2)) := by
  let c := PauliBinary.sign (packetBit (d 0) * packetBit (d 1) * packetBit (d 2))
  have h : logicalInstruction (.ccz 0 1 2) (fun x (_ : Unit) => if x = d then 1 else 0) =
      fun x (_ : Unit) => c * (if x = d then 1 else 0) := by
    funext x t
    change (if x 0 && x 1 && x 2 then -(if x = d then 1 else 0 : ℂ) else if x = d then 1 else 0) = _
    by_cases he : x = d
    · subst x
      unfold c
      cases h₀ : d 0 <;> cases h₁ : d 1 <;> cases h₂ : d 2 <;> simp [packetBit,PauliBinary.sign]
    · simp [he]
  rw [h,encodeRegister_delta]

namespace CCZGlobalPreparationLayout

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Per-invocation honest column, now on the actual private member slot
ordering used by both Section 10's node and the Section 11 target. -/
theorem useBankBranch_literalOrderedColumn {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (raw : Fin 14 → UseBankReports v) (d : Qubits 3)
    (beforeKeys afterKeys : RegisterKeys v 42) (resource gain : Fin 14 → BankBasis v → ℂ)
    (order : Fin 3 → Bool) (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord (raw i)) = some b)
    (hMember : member node i = orderedNativeUseMembers (useDecodedBit b.2.2) order)
    (hInput : ∀ r : Fin 3, nativeUseBoundaryWorkingKeys split tr π p b 0 (r.natAdd 3) = beforeKeys (transversalAddress i r))
    (hOutput : ∀ r : Fin 3, nativeUseBoundaryWorkingKeys split tr π p b 10 r = afterKeys (transversalAddress i r))
    (hResource : resource i = orderedCCZResourceColumn split tr i π p b order extra)
    (hGain : gain i = orderedCCZGainColumn split tr i π p b (raw i) order extra) :
    useBankBranch node member split tr raw i (useBankEncodedInput π beforeKeys resource i d) =
      useBankEncodedOutput node member π afterKeys gain i d := by
  let E := nativeUseMemberPerm order
  let chosen := useDecodedBit b.2.2
  let φ := literalLocalCCZInput split tr chosen i π p (raw i) b (fun x (_ : Unit) => if x = d then 1 else 0)
    (fun z (_ : Unit) => extra z)
  let f : BankBasis v → Unit → ℂ := fun a _ => useBankEncodedInput π beforeKeys resource i d a
  have hInputData (r : Fin 3) : E.symm (useBankPacketIndex (.inl (r.natAdd 3))) =
      useBankPacketIndex (.inl (r.natAdd 3)) := by
    apply E.injective
    rw [Equiv.apply_symm_apply]
    exact (nativeUseMemberPerm_packet order (.inl (r.natAdd 3))).symm
  have hLoaded : (fun a t => f (a ∘ E.symm) t) = φ := by
    funext a t
    cases t
    have h := logicalCCZInput_delta split tr i π p b (raw i) d extra a
    change φ a () = _ at h
    rw [h]
    unfold f useBankEncodedInput
    rw [hResource]
    unfold orderedCCZResourceColumn
    have hReindex : (a ∘ E.symm) ∘ nativeUseMemberPerm order = a := by
      change (a ∘ E.symm) ∘ E = a
      funext x
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
    simp only [hReindex,Function.comp_apply,hInputData,hInput]
  funext a
  unfold useBankBranch
  change useBankProjectedPrefix node member split tr i (raw i) f 10 a () = _
  rw [useBankProjectedPrefix_eq_local,hMember,nativeLocalBankPrefix_ordered split tr chosen order i (raw i) f () 10 a,hLoaded]
  have h := nativeLocalBankPrefix_honestCCZ split tr chosen i π p (raw i) b (fun x (_ : Unit) => if x = d then 1 else 0)
    (fun z (_ : Unit) => extra z) hDecode (fun _ => rfl) (a ∘ E) ()
  let k : RegisterKeys v 3 := nativeUseBoundaryWorkingKeys split tr π p b 10
  let out : RegisterBasis v 3 := fun r => (a ∘ E) (useBankPacketIndex (useBankWorkingRole chosen 10 r))
  let coeff := nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord (raw i))
    (useBankLowerReport chosen (a ∘ E))
  change nativeLocalBankPrefix split tr chosen i (raw i) φ 10 (a ∘ E) () =
    (if literalLocalUseReports split tr chosen i (a ∘ E) = raw i then
      coeff * encodeRegister v 3 π k (logicalInstruction (.ccz 0 1 2) (fun x (_ : Unit) => if x = d then 1 else 0)) out () *
        extra (literalUseInactiveBankBasis chosen (a ∘ E)) else 0) at h
  rw [h]
  unfold useBankEncodedOutput
  rw [hGain]
  unfold orderedCCZGainColumn
  by_cases hRead : literalLocalUseReports split tr chosen i (a ∘ E) = raw i
  · have hReadPhysical : literalLocalUseReports split tr (useDecodedBit b.2.2) i
        (a ∘ nativeUseMemberPerm order) = raw i := hRead
    rw [if_pos hRead,if_pos hReadPhysical,logicalCCZ_delta π k out d]
    have hOut (r : Fin 3) : out r = a (useBankPacketIndex (useBankOutputSlot node member i r)) := by
      unfold out useBankOutputSlot
      rw [hMember]
      exact congrArg a (nativeUseMemberPerm_working_final chosen order r)
    simp only [hOut,k,hOutput,coeff,chosen,E]
    ring
  · have hReadPhysical : literalLocalUseReports split tr (useDecodedBit b.2.2) i
        (a ∘ nativeUseMemberPerm order) ≠ raw i := hRead
    rw [if_neg hRead,if_neg hReadPhysical,mul_zero]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
