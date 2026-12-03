import Theorems.Lem_QSampVerif_NativeSharedAdaptiveOutput
import Theorems.Lem_QSampVerif_NativeSharedProtocolCore
import Theorems.Lem_QSampVerif_NativeSharedReplyWords
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordIndices

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7800

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped Classical

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)

private abbrev fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- One chronological interpreter block preserves the physical core
state exactly. Earlier and newly used workspaces contribute only a
basis translation which fixes every core wire. -/
theorem sharedEvalReplay_coreState (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1))
    (ψ : QState P.n) (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux
      (appendZeroState ψ (work M P gates reports rounds) ∘ xorBits carried))
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    ∃ mask : Qubits (sharedEvalWidth M P gates reports rounds),
      (∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → mask j = false) ∧
      records.foldl (sharedEvalReplayStep M P gates reports rounds)
        (appendZeroState ψ (work M P gates reports rounds) ∘ xorBits carried) =
          appendZeroState (records.foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ) (work M P gates reports rounds) ∘ xorBits mask := by
  let initial : QState (sharedEvalWidth M P gates reports rounds) := appendZeroState ψ (work M P gates reports rounds)
  let step := sharedEvalReplayStep M P gates reports rounds
  let direct := sharedEvalDirectStep M P gates reports rounds
  obtain ⟨mask,hMask,hReplay⟩ := sharedEvalReplay_exact M P gates reports rounds records hOrder (initial ∘ xorBits carried) hClean hDecoder
  have hCoreFold (word : List (Fin rounds × SharedEvalRecord P.n gates reports)) (φ : QState P.n) :
      word.foldl direct (appendZeroState φ (work M P gates reports rounds)) =
      appendZeroState (word.foldl (fun state r => sharedEvalCoreStep state r.2) φ) (work M P gates reports rounds) := by
    induction word generalizing φ with
    | nil => rfl
    | cons r rest ih =>
      change rest.foldl direct (direct (appendZeroState φ (work M P gates reports rounds)) r) = _
      rw [show direct (appendZeroState φ (work M P gates reports rounds)) r = _ from
        sharedEvalDirectStep_appendZero M P gates reports rounds φ r]
      exact ih (sharedEvalCoreStep φ r.2)
  refine ⟨fun j => xor (mask j) (carried j),?_,?_⟩
  · intro j hj
    change xor (mask j) (carried j) = false
    rw [hMask j hj,hCore j hj]
    rfl
  funext x
  have hAt := hReplay (xorBits mask x)
  change records.foldl step (initial ∘ xorBits carried) (xorBits mask (xorBits mask x)) = _ at hAt
  rw [show xorBits mask (xorBits mask x) = x from xorMask_involutive mask x,
    sharedEvalDirect_fold_xor M P gates reports rounds records initial carried hCore,
    show records.foldl direct initial = _ from hCoreFold records ψ] at hAt
  refine hAt.trans ?_
  apply congrArg (appendZeroState _ _)
  funext j
  change xor (xor (x j) (mask j)) (carried j) = xor (x j) (xor (mask j) (carried j))
  exact Bool.xor_assoc _ _ _

/-- The exact same state transport holds on a reachable branch of the
original adaptive prover, using its literal command and reply records. -/
theorem sharedEvalAdaptivePath_coreState (next : Transcript → Str) (start count : ℕ)
    (path : Path (fullProver M P gates reports rounds) start count) (history : Transcript)
    (ψ : QState P.n) (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hRecords : adaptiveRecords (fullProver M P gates reports rounds) next start count path history =
      records.map (sharedEvalLiteralRecord M P gates reports rounds))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1))
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux
      (appendZeroState ψ (work M P gates reports rounds) ∘ xorBits carried))
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let leaf := adaptivePath (fullProver M P gates reports rounds) next start count path history
      (appendZeroState ψ (work M P gates reports rounds) ∘ xorBits carried)
    leaf.1 = history ++ (records.map (sharedEvalLiteralRecord M P gates reports rounds)).map Prod.snd ∧
    ∃ mask : Qubits (sharedEvalWidth M P gates reports rounds),
      (∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → mask j = false) ∧
      leaf.2 = appendZeroState (records.foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ)
        (work M P gates reports rounds) ∘ xorBits mask := by
  intro leaf
  let initial : QState (fullProver M P gates reports rounds).n := appendZeroState ψ (work M P gates reports rounds) ∘ xorBits carried
  have hPath := adaptivePath_eq_replay (fullProver M P gates reports rounds) next start count path history initial
  let rows := adaptiveRecords (fullProver M P gates reports rounds) next start count path history
  change leaf = (history++rows.map Prod.snd,rows.foldl replayRecord initial) at hPath
  rw [show rows = _ from hRecords,sharedEvalLiteralRecord_replay M P gates reports rounds] at hPath
  rw [hPath]
  exact ⟨rfl,sharedEvalReplay_coreState M P gates reports rounds records hOrder ψ carried hCore hClean hDecoder⟩

/-- Certified next messages on chronological prefixes give exactly the
literal quantum record list for the complete padded outcome array. -/
theorem sharedEvalAdaptiveRecords_of_next (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ rounds) (past : Transcript) (raw : Fin count → Qubits reports)
    (record : Fin count → SharedEvalRecord P.n gates reports) (hReply : ∀ i, (record i).reply = raw i) :
    let atRound := P.steps.length+first
    let words := sharedEvalReplyWords M P gates reports rounds first count hFit
    let actual := adaptiveRecords (fullProver M P gates reports rounds) next atRound count (words.symm raw) past
    let terminal := past++actual.map Prod.snd
    let index (i : Fin count) : Fin rounds := ⟨first+i.val,by have := i.isLt; omega⟩
    (∀ i : Fin count, next (terminal.take (past.length+i.val)) =
      evalProgram P.n gates reports (record i).circuit (record i).dataFits) →
    actual = (List.ofFn fun i => (index i,record i)).map (sharedEvalLiteralRecord M P gates reports rounds) := by
  intro atRound words actual terminal index hNext
  let candidate := (List.ofFn fun i => (index i,record i)).map (sharedEvalLiteralRecord M P gates reports rounds)
  have hLength : candidate.length = count := by simp only [candidate,List.length_map,List.length_ofFn]
  have hAt (i : Fin count) : candidate[i.val]? = some (sharedEvalLiteralRecord M P gates reports rounds (index i,record i)) := by
    simp only [candidate,List.map_ofFn,List.getElem?_ofFn,dif_pos i.isLt,Fin.eta,Function.comp_apply]
  have hWords : actual.map (fun r => r.2.2) = List.ofFn (fun i => List.ofFn (raw i)) := by
    have h := sharedEvalReplyWords_records M P gates reports rounds next first count hFit (words.symm raw) past
    change actual.map (fun r => r.2.2) = List.ofFn (fun i => List.ofFn ((words (words.symm raw)) i)) at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  refine adaptiveRecords_eq_of_fields (fullProver M P gates reports rounds) next atRound count (words.symm raw) past
    candidate hLength ?_ ?_
  · intro j hj
    let i : Fin count := ⟨j,hj⟩
    rw [List.getElem?_map,show candidate[j]? = _ from hAt i,Option.map_some]
    change some (fullProver M P gates reports rounds).steps[P.steps.length+(first+j)]? = _
    rw [← Nat.add_assoc]
  · intro j act want hAct hWant
    have hj : j < count := (adaptiveRecords_length (fullProver M P gates reports rounds) next atRound count
      (words.symm raw) past) ▸ (List.getElem?_eq_some_iff.mp hAct).choose
    let i : Fin count := ⟨j,hj⟩
    have hw := Option.some.inj (hWant.symm.trans (hAt i))
    subst want
    have hm := (adaptiveRecords_at (fullProver M P gates reports rounds) next atRound count
      (words.symm raw) past j act hAct).2.1
    have hr := congrArg (fun rs : List Str => rs[j]?) hWords
    rw [List.getElem?_map,show actual[j]? = some act from hAct,Option.map_some,List.getElem?_ofFn,dif_pos hj] at hr
    exact Prod.ext (hm.trans (hNext i)) ((Option.some.inj hr).trans (congrArg List.ofFn (hReply i)).symm)

/-- A raw reply array appears in the actual extended transcript at its
original chronological positions, before any verifier-side clipping. -/
theorem sharedEvalReplyWords_terminal (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ rounds) (past : Transcript) (raw : Fin count → Qubits reports) :
    let words := sharedEvalReplyWords M P gates reports rounds first count hFit
    let actual := adaptiveRecords (fullProver M P gates reports rounds) next (P.steps.length+first) count (words.symm raw) past
    let terminal := past++actual.map Prod.snd
    terminal.length = past.length+count ∧
      ∀ i : Fin count, (terminal[past.length+i.val]?).map Prod.snd = some (List.ofFn (raw i)) := by
  intro words actual terminal
  refine ⟨by simp only [terminal,List.length_append,List.length_map,actual,adaptiveRecords_length],?_⟩
  intro i
  have hWords := sharedEvalReplyWords_records M P gates reports rounds next first count hFit (words.symm raw) past
  change actual.map (fun r => r.2.2) = List.ofFn (fun j => List.ofFn ((words (words.symm raw)) j)) at hWords
  rw [Equiv.apply_symm_apply] at hWords
  change ((past++actual.map Prod.snd)[past.length+i.val]?).map Prod.snd = _
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,← List.getElem?_map,List.map_map]
  change (actual.map (fun r => r.2.2))[i.val]? = _
  rw [hWords,List.getElem?_ofFn,dif_pos i.isLt,Fin.eta]

/-- Complete native report words with checked commands transfer their
physical mass into the corresponding actual adaptive successor paths. -/
theorem sharedEvalAdaptivePath_good_mass (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ rounds) (past : Transcript) (ψ : QState P.n)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (good : Transcript → QState (sharedEvalWidth M P gates reports rounds) → Prop)
    (valid : (Fin count → Qubits reports) → Prop)
    (record : (Fin count → Qubits reports) → Fin count → SharedEvalRecord P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let atRound := P.steps.length+first
    let words := sharedEvalReplyWords M P gates reports rounds first count hFit
    let initial : QState (fullProver M P gates reports rounds).n := appendZeroState ψ (work M P gates reports rounds) ∘ xorBits carried
    let successor (raw : Fin count → Qubits reports) := (List.ofFn (record raw)).foldl sharedEvalCoreStep ψ
    let terminal (raw : Fin count → Qubits reports) := past++
      (adaptiveRecords (fullProver M P gates reports rounds) next atRound count (words.symm raw) past).map Prod.snd
    (∀ raw, valid raw → ∀ j : Fin count, (record raw j).reply = raw j ∧
      (sharedEvalPlacement M P gates reports rounds ⟨first+j.val,by have := j.isLt; omega⟩).WorkspaceZero M.toTM2ComputableAux initial ∧
      next ((terminal raw).take (past.length+j.val)) =
        evalProgram P.n gates reports (record raw j).circuit (record raw j).dataFits) →
    (∀ raw, valid raw → ∀ mask : Qubits (sharedEvalWidth M P gates reports rounds),
      (∀ j, j.val < P.n → mask j = false) →
      good (terminal raw) (appendZeroState (successor raw) (work M P gates reports rounds) ∘ xorBits mask)) →
    (∑ raw : Fin count → Qubits reports, if valid raw then bornWeight (successor raw) else 0) ≤
      ∑ path : Path (fullProver M P gates reports rounds) atRound count,
        let leaf := adaptivePath (fullProver M P gates reports rounds) next atRound count path past initial
        if good leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
  intro atRound words initial successor terminal hCommand hGood
  let weight (path : Path (fullProver M P gates reports rounds) atRound count) :=
    let leaf := adaptivePath (fullProver M P gates reports rounds) next atRound count path past initial
    if good leaf.1 leaf.2 then bornWeight leaf.2 else 0
  change _ ≤ ∑ path, weight path
  rw [← Equiv.sum_comp words.symm weight]
  apply Finset.sum_le_sum
  intro raw _
  let leaf := adaptivePath (fullProver M P gates reports rounds) next atRound count (words.symm raw) past initial
  change (if valid raw then bornWeight (successor raw) else 0) ≤ (if good leaf.1 leaf.2 then bornWeight leaf.2 else 0)
  by_cases h : valid raw
  · let index (j : Fin count) : Fin rounds := ⟨first+j.val,by have := j.isLt; omega⟩
    let records := List.ofFn fun j => (index j,record raw j)
    have hOrder : records.Pairwise (fun a b => a.1 < b.1) := List.pairwise_ofFn.mpr (fun _ _ hj => Nat.add_lt_add_left hj first)
    have hRecords := sharedEvalAdaptiveRecords_of_next M P gates reports rounds next first count hFit past raw (record raw)
      (fun j => (hCommand raw h j).1) (fun j => (hCommand raw h j).2.2)
    have hReady : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux initial := by
      intro r hr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      exact (hCommand raw h j).2.1
    obtain ⟨hTr,mask,hMask,hState⟩ := sharedEvalAdaptivePath_coreState M P gates reports rounds next atRound count
      (words.symm raw) past ψ carried hCore records hRecords hOrder hReady hDecoder
    have hState' : leaf.2 = appendZeroState (successor raw) (work M P gates reports rounds) ∘ xorBits mask := by
      refine hState.trans ?_
      change appendZeroState (records.foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ) (work M P gates reports rounds) ∘ xorBits mask = _
      rw [← List.foldl_map]
      simp only [records,successor,List.map_ofFn,Function.comp_def]
    have hTr' : leaf.1 = terminal raw := hTr.trans (congrArg (fun rows => past++rows.map Prod.snd) hRecords.symm)
    have hAccept : good leaf.1 leaf.2 := by rw [hTr',hState']; exact hGood raw h mask hMask
    rw [if_pos h,if_pos hAccept,hState']
    let value : QState (sharedEvalWidth M P gates reports rounds) := appendZeroState (successor raw) (work M P gates reports rounds)
    have hChange : bornWeight (value ∘ xorBits mask) = bornWeight value := by
      unfold bornWeight
      exact Fintype.sum_equiv (xorMask_involutive mask).toPerm _ _ (fun _ => rfl)
    exact (hChange.trans (appendZeroState_bornWeight (successor raw) _)).ge
  · rw [if_neg h]
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rfl

end

end QSampVerif.NativeEvalProgram
