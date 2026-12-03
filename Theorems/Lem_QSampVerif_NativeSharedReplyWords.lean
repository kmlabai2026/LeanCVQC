import Theorems.Lem_QSampVerif_NativeSharedProtocolCore

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

private def reportWidth {n : ℕ} (s : Option (RoundStep n)) : ℕ :=
  (s.map fun r => r.outW.length).getD 0

private def outcomeWord {n : ℕ} (s : Option (RoundStep n)) : Outcome s ≃ Qubits (reportWidth s) := by
  cases s with
  | none =>
    change Unit ≃ Qubits 0
    exact ⟨fun _ i => Fin.elim0 i,fun _ => (),fun _ => rfl,fun _ => funext fun i => Fin.elim0 i⟩
  | some s => exact Equiv.refl _

private theorem outcomeWord_reply {n : ℕ} (s : Option (RoundStep n)) (a : Outcome s) :
    List.ofFn (outcomeWord s a) = reply s a := by
  cases s with
  | none => exact List.ofFn_zero
  | some s => rfl

/-- Reindex a scheduled interval by the original fixed-width reply words
in chronological order. This does not alter the verifier's feedback. -/
private def uniformReplyWords (P : Prover) (width : ℕ) : (start count : ℕ) →
    (∀ j, start ≤ j → j < start+count → reportWidth P.steps[j]? = width) →
    Path P start count ≃ (Fin count → Qubits width)
  | _, 0, _ => ⟨fun _ i => Fin.elim0 i,fun _ => (),fun _ => rfl,fun _ => funext fun i => Fin.elim0 i⟩
  | start, k+1, h =>
    let head := (outcomeWord P.steps[start]?).trans (Equiv.arrowCongr (finCongr (h start le_rfl (by omega))) (Equiv.refl Bool))
    let tail := uniformReplyWords P width (start+1) k (fun j hj hk => h j (by omega) (by omega))
    (head.prodCongr tail).trans (Fin.consEquiv (fun _ : Fin (k+1) => Qubits width))

/-- Each Cartesian coordinate is the actual raw response seen at that round. -/
private theorem adaptiveRecords_uniformReplyWords (P : Prover) (width : ℕ) (next : Transcript → Str)
    (start count : ℕ) (h : ∀ j, start ≤ j → j < start+count → reportWidth P.steps[j]? = width)
    (a : Path P start count) (history : Transcript) :
    (adaptiveRecords P next start count a history).map (fun r => r.2.2) =
      List.ofFn (fun i => List.ofFn (uniformReplyWords P width start count h a i)) := by
  induction count generalizing start history with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,b⟩ := a
    let s := P.steps[start]?
    let head := (outcomeWord s).trans (Equiv.arrowCongr (finCongr (h start le_rfl (by omega))) (Equiv.refl Bool))
    let ht (j : ℕ) (hj : start+1 ≤ j) (hk : j < start+1+k) := h j (by omega) (by omega)
    have hHead : List.ofFn (head a) = reply s a := by
      have he : reportWidth s = width := h start le_rfl (by omega)
      change List.ofFn (outcomeWord s a ∘ (finCongr he).symm) = reply s a
      rw [← outcomeWord_reply s a]
      apply List.ext_getElem
      · simp [he]
      · intro j hj hj'
        simp only [List.getElem_ofFn]
        rfl
    change reply s a :: (adaptiveRecords P next (start+1) k b (history++[(next history,reply s a)])).map
      (fun r => r.2.2) = List.ofFn (fun i : Fin (k+1) => List.ofFn (Fin.cons
        (α := fun _ : Fin (k+1) => Qubits width) (head a) (uniformReplyWords P width (start+1) k ht b) i))
    rw [List.ofFn_succ,Fin.cons_zero,hHead,ih (start+1) ht b]
    simp only [Fin.cons_succ]

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

private theorem placementReplyWidth (R : SharedPipelinePlacement M.toTM2ComputableAux) :
    (R.step M.toTM2ComputableAux).outW.length = R.bounds.reports := by
  change (List.map _ (List.ofFn _)).length = _
  rw [List.length_map,List.length_ofFn]

private theorem sharedEvalWidthAt (first count : ℕ) (hFit : first+count ≤ rounds) (j : ℕ)
    (hStart : P.steps.length+first ≤ j) (hEnd : j < P.steps.length+first+count) :
    (((Q M P gates reports rounds).steps[j]?).map (fun s => s.outW.length)).getD 0 = reports := by
  let i : Fin rounds := ⟨j-P.steps.length,by omega⟩
  have hi : j = P.steps.length+i.val := by dsimp only [i]; omega
  rw [hi,appendSharedPipeline_step_at M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds i]
  exact placementReplyWidth M (sharedEvalPlacement M P gates reports rounds i)

/-- The actual shared interpreter contributes one complete padded word
per round, in the exact order of the fixed suffix clock. -/
def sharedEvalReplyWords (first count : ℕ) (hFit : first+count ≤ rounds) :
    Path (Q M P gates reports rounds) (P.steps.length+first) count ≃ (Fin count → Qubits reports) :=
  uniformReplyWords (Q M P gates reports rounds) reports (P.steps.length+first) count
    (sharedEvalWidthAt M P gates reports rounds first count hFit)

theorem sharedEvalReplyWords_records (next : Transcript → Str) (first count : ℕ) (hFit : first+count ≤ rounds)
    (a : Path (Q M P gates reports rounds) (P.steps.length+first) count) (history : Transcript) :
    (adaptiveRecords (Q M P gates reports rounds) next (P.steps.length+first) count a history).map (fun r => r.2.2) =
      List.ofFn (fun i => List.ofFn (sharedEvalReplyWords M P gates reports rounds first count hFit a i)) :=
  adaptiveRecords_uniformReplyWords _ _ next _ _ _ a history

/-- The actual honest output sum can range over the public array of
padded reports. Each accepted record has those exact replies and applies
its checked native operator to the original preparation core. -/
theorem outDist_eq_sharedEvalCoreReplyWords_with (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (certified : Str → Transcript → ℕ → SharedEvalCommand P.n gates → Prop)
    (hSpec : ProtocolEvalCommandSpecWith V lam C P.steps.length P.n gates reports certified)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let decide (tape : Qubits (V.coinLen x)) tr := V.output (V.view x (List.ofFn tape) tr)
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (Q M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a raw, decide tape (terminal tape a raw) = some symbol →
        rows tape a raw = (records tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i)) ∧
        ∀ r ∈ records tape a raw, certified (List.ofFn tape) (terminal tape a raw) (P.steps.length+r.1.val) r.2.toCommand) ∧
      outDist V (Q M P gates reports rounds) lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if decide tape (terminal tape a raw) = some symbol then
            bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0 := by
  intro x next decide init path rows terminal
  let E := sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)
  obtain ⟨R,hRecords,hSum⟩ := outDist_eq_sharedEvalCorePaths_with M P gates reports rounds V lam C symbol hRounds certified hSpec hDecoder
  refine ⟨fun tape a raw => R tape a (path raw),?_,?_⟩
  · intro tape a raw hAccept
    obtain ⟨hEq,hCert⟩ := hRecords tape a (path raw) hAccept
    change rows tape a raw = (R tape a (path raw)).map (sharedEvalLiteralRecord M P gates reports rounds) at hEq
    refine ⟨hEq,?_,hCert⟩
    have hWords := sharedEvalReplyWords_records M P gates reports rounds (next tape) 0 rounds (by simp) (path raw) (init tape a).1
    change (rows tape a raw).map (fun r => r.2.2) = List.ofFn (fun i => List.ofFn (E (E.symm raw) i)) at hWords
    rw [hEq,List.map_map,E.apply_symm_apply] at hWords
    exact hWords
  · rw [hSum]
    congr 1
    apply Finset.sum_congr rfl
    intro tape _
    apply Finset.sum_congr rfl
    intro a _
    let value (b : Path (Q M P gates reports rounds) P.steps.length rounds) :=
      let tr := (init tape a).1++(adaptiveRecords (Q M P gates reports rounds) (next tape) P.steps.length rounds b (init tape a).1).map Prod.snd
      if decide tape tr = some symbol then bornWeight ((R tape a b).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0
    exact (E.symm.sum_comp value).symm

theorem outDist_eq_sharedEvalCoreReplyWords (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpec V lam C P.steps.length P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let decide (tape : Qubits (V.coinLen x)) tr := V.output (V.view x (List.ofFn tape) tr)
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (Q M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a raw, decide tape (terminal tape a raw) = some symbol →
        rows tape a raw = (records tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i))) ∧
      outDist V (Q M P gates reports rounds) lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if decide tape (terminal tape a raw) = some symbol then
            bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0 := by
  intro x next decide init path rows terminal
  obtain ⟨records,hRecords,hMass⟩ := outDist_eq_sharedEvalCoreReplyWords_with M P gates reports rounds V lam C symbol
    hRounds _ hSpec.toWith hDecoder
  exact ⟨records,fun tape a raw h => ⟨(hRecords tape a raw h).1,(hRecords tape a raw h).2.1⟩,hMass⟩

end

end QSampVerif.NativeEvalProgram
