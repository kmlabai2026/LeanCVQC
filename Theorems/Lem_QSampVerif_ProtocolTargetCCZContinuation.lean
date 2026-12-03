import Theorems.Lem_QSampVerif_ProtocolTargetCCZLoadedPaddedMass
import Theorems.Lem_QSampVerif_NativeSharedCoreFullMass

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 512

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open TrapCode TriorthogonalCCZ CCZInjection Distillation NativeEvalProgram HNTest.NativeMeasurement
open scoped BigOperators Classical

/-- Transfer the full strict CCZ mass to the original ten adaptive
interpreter rounds. The transcript certificates receive each actual
grouped reply and its uniquely determined original control choices. -/
theorem targetCCZAdaptive_full_mass {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds start : ℕ) (hRound : start+10 ≤ rounds)
    (next : Transcript → Str) (past : Transcript)
    {v base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming P.n) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (φ : QState P.n)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ (j : Fin (sharedEvalWidth M P gates reports rounds)), j.val < P.n → carried j = false)
    (good : Transcript → QState (sharedEvalWidth M P gates reports rounds) → Prop)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let initial : QState Q.n := appendZeroState φ work ∘ xorBits carried
    let pad := targetCCZPaddedReplies hCount
    let members (bits : Reports) := orderedNativeUseMembers (useDecodedBit bits) order
    let original (bits : Reports) := targetCCZSelectedOriginalPads G fallback tracks (members bits) keys
    let determine (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
      decodeNativeUse split tracks π (originalNativeUseAux (original bits)) (originalNativeUseKeys (original bits))
        (useBankRawRecord raw)
    let accepts (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
      (determine bits raw).any (fun b => decide (b.2.2 = bits))
    let witness (reply : Fin 10 → Qubits reports) := ∃ raw, pad raw = reply ∧ ∃ bits, accepts bits raw
    let state (bits : Reports) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
      targetCCZSharedUsePrefix G.place split tracks (fun _ => members bits) raw hCount hGates φ (Fin.last 10)
    (∀ j : Fin 10, (sharedEvalPlacement M P gates reports rounds ⟨start+j.val,by have := j.isLt; omega⟩).WorkspaceZero
      M.toTM2ComputableAux initial) →
    (∀ bits raw (decoded : UseDecodedRecord), determine bits raw = some decoded → decoded.2.2 = bits →
      ∀ tr, past <+: tr → tr.length = past.length+10 →
        (∀ j : Fin 10, (tr[past.length+j.val]?).map Prod.snd = some (List.ofFn (pad raw j))) →
        ∀ j : Fin 10,
          let e := (targetCCZSharedUseRecord G.place split tracks (fun _ => members bits) raw hCount hGates j).circuit
          next (tr.take (past.length+j.val)) = evalProgram P.n gates reports e le_rfl) →
    (∀ bits raw (decoded : UseDecodedRecord), determine bits raw = some decoded → decoded.2.2 = bits →
      ∀ tr, past <+: tr → tr.length = past.length+10 →
        (∀ j : Fin 10, (tr[past.length+j.val]?).map Prod.snd = some (List.ofFn (pad raw j))) →
        ∀ mask : Qubits Q.n, (∀ j, j.val < P.n → mask j = false) →
          good tr (appendZeroState (state bits raw) work ∘ xorBits mask)) →
    (∑ reply : Fin 10 → Qubits reports, if h : witness reply then bornWeight (state h.choose_spec.2.choose h.choose) else 0) = bornWeight φ →
    bornWeight initial ≤ ∑ path : Path Q (P.steps.length+start) 10,
      let leaf := adaptivePath Q next (P.steps.length+start) 10 path past initial
      if good leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
  intro Q work initial pad members original determine accepts witness state hClean hNext hGood hMass
  let output (reply : Fin 10 → Qubits reports) (j : Fin 10) : SharedEvalRecord P.n gates reports :=
    if h : witness reply then targetCCZSharedUseRecord G.place split tracks (fun _ => members h.choose_spec.2.choose)
      h.choose hCount hGates j else
      targetCCZSharedUseRecord G.place split tracks (fun _ _ => false) (fun _ _ _ => 0) hCount hGates j
  have hDecode (bits raw) (h : accepts bits raw) : ∃ d : UseDecodedRecord, determine bits raw = some d ∧ d.2.2 = bits := by
    cases hDec : determine bits raw with
    | none => simp only [accepts,hDec,Option.any_none,Bool.false_eq_true] at h
    | some d => exact ⟨d,rfl,by simpa only [accepts,hDec,Option.any_some,decide_eq_true_eq] using h⟩
  have hSuccessor (reply) (h : witness reply) :
      (List.ofFn (output reply)).foldl sharedEvalCoreStep φ = state h.choose_spec.2.choose h.choose := by
    simp only [output,dif_pos h,state,targetCCZSharedUsePrefix_foldl,Fin.val_last]
    rw [List.take_of_length_le]
    simp only [List.length_ofFn,le_refl]
  apply sharedEvalAdaptivePath_full_mass M P gates reports rounds next start 10 hRound past φ carried hCore
    good witness output hDecoder hClean
  · intro reply h tr hPrefix hLength hWords j
    let raw := h.choose
    let bits := h.choose_spec.2.choose
    obtain ⟨decoded,hDec,hBits⟩ := hDecode bits raw h.choose_spec.2.choose_spec
    have hEq : pad raw = reply := h.choose_spec.1
    have hWords' (k) : (tr[past.length+k.val]?).map Prod.snd = some (List.ofFn (pad raw k)) := by
      rw [hEq]
      exact hWords k
    simp only [output,dif_pos h]
    exact ⟨congrFun hEq j,hNext bits raw decoded hDec hBits tr hPrefix hLength hWords' j⟩
  · intro reply h tr hPrefix hLength hWords mask hMask
    let raw := h.choose
    let bits := h.choose_spec.2.choose
    obtain ⟨decoded,hDec,hBits⟩ := hDecode bits raw h.choose_spec.2.choose_spec
    have hEq : pad raw = reply := h.choose_spec.1
    change good tr (appendZeroState ((List.ofFn (output reply)).foldl sharedEvalCoreStep φ) work ∘ xorBits mask)
    rw [hSuccessor reply h]
    exact hGood bits raw decoded hDec hBits tr hPrefix hLength
      (fun j => (hWords j).trans (congrArg (some ∘ List.ofFn) (congrFun hEq j).symm)) mask hMask
  · refine Eq.trans ?_ hMass
    apply Finset.sum_congr rfl
    intro reply _
    by_cases h : witness reply
    · simp only [if_pos h,dif_pos h,hSuccessor reply h]
    · simp only [if_neg h,dif_neg h]

end QSampVerif
