import Theorems.Lem_QSampVerif_NativeSharedCoreTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped BigOperators Classical

noncomputable section

/-- A certified physical reply block carrying the whole core mass
advances the literal adaptive prover on the same original transcript.
The controller contracts use only the stored chronological reply words. -/
theorem sharedEvalAdaptivePath_full_mass {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds : ℕ) (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ rounds) (past : Transcript) (ψ : QState P.n)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (good : Transcript → QState (sharedEvalWidth M P gates reports rounds) → Prop)
    (valid : (Fin count → Qubits reports) → Prop)
    (record : (Fin count → Qubits reports) → Fin count → SharedEvalRecord P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let initial : QState Q.n := appendZeroState ψ work ∘ xorBits carried
    let successor (raw : Fin count → Qubits reports) := (List.ofFn (record raw)).foldl sharedEvalCoreStep ψ
    let words (raw : Fin count → Qubits reports) (tr : Transcript) :=
      ∀ j : Fin count, (tr[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw j))
    (∀ j : Fin count, (sharedEvalPlacement M P gates reports rounds ⟨first+j.val,by have := j.isLt; omega⟩).WorkspaceZero
      M.toTM2ComputableAux initial) →
    (∀ raw, valid raw → ∀ tr, past <+: tr → tr.length = past.length+count → words raw tr → ∀ j : Fin count,
      (record raw j).reply = raw j ∧ next (tr.take (past.length+j.val)) =
        evalProgram P.n gates reports (record raw j).circuit (record raw j).dataFits) →
    (∀ raw, valid raw → ∀ tr, past <+: tr → tr.length = past.length+count → words raw tr →
      ∀ mask : Qubits Q.n, (∀ j, j.val < P.n → mask j = false) →
        good tr (appendZeroState (successor raw) work ∘ xorBits mask)) →
    (∑ raw, if valid raw then bornWeight (successor raw) else 0) = bornWeight ψ →
    bornWeight initial ≤ ∑ path : Path Q (P.steps.length+first) count,
      let leaf := adaptivePath Q next (P.steps.length+first) count path past initial
      if good leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
  intro Q work initial successor words hClean hCommand hGood hWeight
  let w := sharedEvalReplyWords M P gates reports rounds first count hFit
  let terminal (raw : Fin count → Qubits reports) := past ++
    (adaptiveRecords Q next (P.steps.length+first) count (w.symm raw) past).map Prod.snd
  have hPrefix (raw) : past <+: terminal raw := List.prefix_append ..
  have hReply (raw) : (terminal raw).length = past.length+count ∧ words raw (terminal raw) :=
    sharedEvalReplyWords_terminal M P gates reports rounds next first count hFit past raw
  have hLower := sharedEvalAdaptivePath_good_mass M P gates reports rounds next first count hFit past ψ carried hCore
    good valid record hDecoder (fun raw hv j => by
      obtain ⟨hRecord,hNext⟩ := hCommand raw hv (terminal raw) (hPrefix raw) (hReply raw).1 (hReply raw).2 j
      exact ⟨hRecord,hClean j,hNext⟩)
    (fun raw hv mask hMask => hGood raw hv (terminal raw) (hPrefix raw) (hReply raw).1 (hReply raw).2 mask hMask)
  have hInitial : bornWeight initial = bornWeight ψ := by
    trans bornWeight (appendZeroState ψ work)
    · unfold bornWeight
      exact Equiv.sum_comp (xorMask_involutive carried).toPerm (fun x => ‖appendZeroState ψ work x‖ ^ 2)
    · exact appendZeroState_bornWeight _ _
  rw [hInitial,← hWeight]
  exact hLower

end

end QSampVerif.NativeEvalProgram
