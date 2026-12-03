import Theorems.Lem_QSampVerif_NativeSharedAdaptiveRecords

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open scoped Classical

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

private abbrev commonNext (V : ClassicalVerifier) (x tape : Str) (tr : Transcript) : Str :=
  (V.next (V.view x tape tr)).take (V.msgBound x)

private abbrev commonDecision (V : ClassicalVerifier) (x tape : Str) (tr : Transcript) : Option Str :=
  V.output (V.view x tape tr)

/-- Each prefix of an actual accepting terminal history names the Eval
circuit run at that position. Preparation and disclosure precede this interval. -/
def ProtocolEvalCommandSpec (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (first core gates reports : ℕ) : Prop :=
  ∀ tape (tr : Transcript) k,
    let x := commonInput lam C
    tr.length = V.rounds x → first ≤ k → k < tr.length →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand core gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        evalProgram core gates reports cmd.circuit cmd.dataFits

/-- Retain the physical command certificate alongside its clipped bytes. -/
def ProtocolEvalCommandSpecWith (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (first core gates reports : ℕ) (certified : Str → Transcript → ℕ → SharedEvalCommand core gates → Prop) : Prop :=
  ∀ tape (tr : Transcript) k,
    let x := commonInput lam C
    tr.length = V.rounds x → first ≤ k → k < tr.length →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand core gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        evalProgram core gates reports cmd.circuit cmd.dataFits ∧ certified tape tr k cmd

theorem ProtocolEvalCommandSpec.toWith {V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit}
    {first core gates reports : ℕ} (h : ProtocolEvalCommandSpec V lam C first core gates reports) :
    ProtocolEvalCommandSpecWith V lam C first core gates reports (fun _ _ _ _ => True) := by
  intro tape tr k _ hLen hStart hEnd hAccept
  obtain ⟨cmd,hCount,hMessage⟩ := h tape tr k hLen hStart hEnd hAccept
  exact ⟨cmd,hCount,hMessage,trivial⟩

private theorem adaptivePath_length (Q : Prover) (next : Transcript → Str) (i count : ℕ)
    (path : Path Q i count) (history : Transcript) (ψ : QState Q.n) :
    (adaptivePath Q next i count path history ψ).1.length = history.length+count := by
  have h := congrArg (fun z : Transcript × QState Q.n => z.1.length) (adaptivePath_eq_replay Q next i count path history ψ)
  rw [h,List.length_append,List.length_map,adaptiveRecords_length]

/-- Derive the per-path circuit premises from the final verifier's
command correctness on complete accepted transcripts. -/
theorem sharedEvalPhysicalCommands_of_terminalSpec (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpec V lam C P.steps.length P.n gates reports)
    (tape : Qubits (V.coinLen (commonInput lam C)))
    (a : Path (fullProver M P gates reports rounds) 0 P.steps.length)
    (b : Path (fullProver M P gates reports rounds) P.steps.length rounds) :
    let x := commonInput lam C
    let Q := fullProver M P gates reports rounds
    let next := commonNext V x (List.ofFn tape)
    let decide := commonDecision V x (List.ofFn tape)
    let initial := adaptivePath Q next 0 P.steps.length a [] (zeroState Q.n)
    let leaf := adaptivePath Q next P.steps.length rounds b initial.1 initial.2
    decide leaf.1 = some symbol →
    ∀ i : Fin rounds,
      let rows := adaptiveRecords Q next P.steps.length rounds b initial.1
      let prior := (initial.1 ++ rows.map Prod.snd).take (initial.1.length+i.val)
      ∃ cmd : SharedEvalCommand P.n gates,
        next prior = evalProgram P.n gates reports cmd.circuit cmd.dataFits := by
  intro x Q next decide initial leaf hOutput i rows prior
  have hInitial : initial.1.length = P.steps.length := by
    simpa only [List.length_nil,Nat.zero_add] using adaptivePath_length Q next 0 P.steps.length a [] (zeroState Q.n)
  have hLeaf : leaf.1 = initial.1 ++ rows.map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay Q next P.steps.length rounds b initial.1 initial.2)
  have hLen : leaf.1.length = V.rounds x := by
    change V.rounds x = P.steps.length+rounds at hRounds
    rw [hLeaf,List.length_append,List.length_map,show rows.length = rounds from adaptiveRecords_length ..,hInitial,hRounds]
  have hOrdinal : P.steps.length+i.val < leaf.1.length := by
    rw [hLen,show V.rounds x = P.steps.length+rounds from hRounds]
    exact Nat.add_lt_add_left i.isLt _
  have hAccepted : (V.output (V.view x (List.ofFn tape) leaf.1)).isSome = true := by
    change (decide leaf.1).isSome = true
    rw [hOutput]
    rfl
  obtain ⟨cmd,_,hCmd⟩ := hSpec (List.ofFn tape) leaf.1 (P.steps.length+i.val) hLen (Nat.le_add_right ..) hOrdinal hAccepted
  refine ⟨cmd,?_⟩
  change next ((initial.1 ++ rows.map Prod.snd).take (initial.1.length+i.val)) = _
  rw [← hLeaf,hInitial]
  exact hCmd

/-- The measured preparation state enters the actual shared Eval suffix.
On every accepted path the witness command can be read at the original
transcript prefix, so the entire suffix can be evaluated by its native
physical circuits and complete padded reports. -/
theorem outDist_eq_sharedEvalPhysicalPaths (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit)
    (hCommands : ∀ (tape : Qubits (V.coinLen (commonInput lam C)))
      (a : Path (fullProver M P gates reports rounds) 0 P.steps.length)
      (b : Path (fullProver M P gates reports rounds) P.steps.length rounds),
      let x := commonInput lam C
      let Q := fullProver M P gates reports rounds
      let next := commonNext V x (List.ofFn tape)
      let decide := commonDecision V x (List.ofFn tape)
      let initial := adaptivePath Q next 0 P.steps.length a [] (zeroState Q.n)
      let leaf := adaptivePath Q next P.steps.length rounds b initial.1 initial.2
      decide leaf.1 = some symbol →
      ∀ i : Fin rounds,
        let rows := adaptiveRecords Q next P.steps.length rounds b initial.1
        let prior := (initial.1 ++ rows.map Prod.snd).take (initial.1.length+i.val)
        ∃ cmd : SharedEvalCommand P.n gates,
          next prior = evalProgram P.n gates reports cmd.circuit cmd.dataFits) :
    let x := commonInput lam C
    let Q := fullProver M P gates reports rounds
    ∃ records : Qubits (V.coinLen x) → Path Q 0 P.steps.length → Path Q P.steps.length rounds →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      ((∀ tape a b,
        let next := commonNext V x (List.ofFn tape)
        let init := adaptivePath Q next 0 P.steps.length a [] (zeroState Q.n)
        let leaf := adaptivePath Q next P.steps.length rounds b init.1 init.2
        commonDecision V x (List.ofFn tape) leaf.1 = some symbol →
        adaptiveRecords Q next P.steps.length rounds b init.1 =
          (records tape a b).map (sharedEvalLiteralRecord M P gates reports rounds)) ∧
      outDist V Q lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x),
          ∑ a : Path Q 0 P.steps.length,
            let next := commonNext V x (List.ofFn tape)
            let init := adaptivePath Q next 0 P.steps.length a [] (zeroState Q.n)
            ∑ b : Path Q P.steps.length rounds,
              let leaf := adaptivePath Q next P.steps.length rounds b init.1 init.2
              if commonDecision V x (List.ofFn tape) leaf.1 = some symbol then
                bornWeight ((records tape a b).foldl (sharedEvalDirectStep M P gates reports rounds) init.2) else 0) := by
  intro x Q
  let next (tape : Qubits (V.coinLen x)) := commonNext V x (List.ofFn tape)
  let decision (tape : Qubits (V.coinLen x)) := commonDecision V x (List.ofFn tape)
  let initial (tape : Qubits (V.coinLen x)) (a : Path Q 0 P.steps.length) :=
    adaptivePath Q (next tape) 0 P.steps.length a [] (zeroState Q.n)
  let accepted (tape : Qubits (V.coinLen x)) (a : Path Q 0 P.steps.length) (b : Path Q P.steps.length rounds) :=
    decision tape (adaptivePath Q (next tape) P.steps.length rounds b (initial tape a).1 (initial tape a).2).1 = some symbol
  have hRecord (tape : Qubits (V.coinLen x)) (a : Path Q 0 P.steps.length) (b : Path Q P.steps.length rounds) :
      ∃ records : List (Fin rounds × SharedEvalRecord P.n gates reports), accepted tape a b →
        adaptiveRecords Q (next tape) P.steps.length rounds b (initial tape a).1 =
          records.map (sharedEvalLiteralRecord M P gates reports rounds) ∧ records.Pairwise (fun a b => a.1 < b.1) := by
    by_cases h : accepted tape a b
    · let init := initial tape a
      let rows := adaptiveRecords Q (next tape) P.steps.length rounds b init.1
      choose command hCommand using hCommands tape a b h
      have hCommand' (i : Fin rounds) :
          let row := rows[i.val]'(by rw [show rows.length = rounds from adaptiveRecords_length ..]; exact i.isLt)
          row.2.1 = evalProgram P.n gates reports (command i).circuit (command i).dataFits := by
        intro row
        have hIndex : i.val < rows.length := by rw [show rows.length = rounds from adaptiveRecords_length ..]; exact i.isLt
        have hRow : rows[i.val]? = some row := List.getElem?_eq_getElem hIndex
        exact (adaptiveRecords_at Q (next tape) P.steps.length rounds b init.1 i.val row hRow).2.1.trans (hCommand i)
      obtain ⟨rec,hRows,hOrder⟩ := sharedEvalRecordsOfAdaptivePath M P gates reports rounds (next tape) 0 rounds
        (by simp) b init.1 command hCommand'
      exact ⟨rec,fun _ => ⟨hRows,hOrder⟩⟩
    · exact ⟨[],fun ha => (h ha).elim⟩
  choose records hRecords using hRecord
  refine ⟨records,fun tape a b h => (hRecords tape a b h).1,?_⟩
  unfold outDist
  rw [hRounds]
  congr 1
  apply Finset.sum_congr rfl
  intro tape _
  change runFrom (adaptiveParty (next tape) (decision tape)) Q (some symbol) 0
    (P.steps.length+rounds) [] (zeroState Q.n) = _
  rw [runFrom_adaptive_splice]
  simp only [Nat.zero_add]
  apply Finset.sum_congr rfl
  intro a _
  let init := initial tape a
  exact sharedEvalAdaptiveAcceptedOutput_eq M P gates reports rounds (next tape) (decision tape) symbol
    P.steps.length rounds init.1 init.2 (records tape a) (fun b h => by
      obtain ⟨hRec,hOrder⟩ := hRecords tape a b h
      refine ⟨hRec,hOrder,fun r _ => ?_⟩
      exact appendSharedPipeline_workspace_after_prefix M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports)
        rfl rounds r.1 (next tape) P.steps.length (Nat.le_add_right ..) a) hDecoder

end

end QSampVerif.NativeEvalProgram
