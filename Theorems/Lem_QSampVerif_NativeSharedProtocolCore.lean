import Theorems.Lem_QSampVerif_NativeSharedProtocolOutput
import Theorems.Lem_QSampVerif_NativeSharedPreparationPrefix

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement Steane
open scoped Classical

noncomputable section

/-- A complete padded report on the original prover core. All encoded
shared interpreter workspaces have been eliminated from this map. -/
def sharedEvalCoreStep {core gates reports : ℕ} (ψ : QState core)
    (record : SharedEvalRecord core gates reports) : QState core :=
  let e := Fin.castLEEmb record.dataFits
  fun x => if desiredReport record.circuit.outW (x ∘ e) = record.reply then
    runLayered (embedCircuit e record.circuit.circ) ψ x else 0

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)

private abbrev sharedProver :=
  appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- In a direct physical Eval round, the original ordered report is
computed on the core and every appended interpreter interval factors out. -/
theorem sharedEvalDirectStep_appendZero (ψ : QState P.n)
    (r : Fin rounds × SharedEvalRecord P.n gates reports) :
    sharedEvalDirectStep M P gates reports rounds (appendZeroState ψ (work M P gates reports rounds)) r =
      appendZeroState (sharedEvalCoreStep ψ r.2) (work M P gates reports rounds) := by
  let q := work M P gates reports rounds
  let E := r.2.circuit
  let e : Fin E.N ↪ Fin P.n := Fin.castLEEmb r.2.dataFits
  let c : Fin P.n ↪ Fin (P.n+q) := Fin.castLEEmb (Nat.le_add_right P.n q)
  let g : Fin E.N ↪ Fin (P.n+q) := e.trans c
  funext x
  change Qubits (P.n+q) at x
  have hCore (u : Qubits E.N) : replaceBits g x u ∘ c = replaceBits e (x ∘ c) u := by
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      exact (replaceBits_inside g x u i).trans (replaceBits_inside e (x ∘ c) u i).symm
    · have hOutside : c j ∉ Set.range g := by
        rintro ⟨i,hi⟩
        exact h ⟨i,c.injective hi⟩
      exact (replaceBits_outside g x u (c j) hOutside).trans (replaceBits_outside e (x ∘ c) u j h).symm
  have hWork (u : Qubits E.N) : replaceBits g x u ∘ Fin.natAdd P.n = x ∘ Fin.natAdd P.n := by
    funext j
    apply replaceBits_outside
    rintro ⟨i,hi⟩
    have he := congrArg Fin.val hi
    change (e i).val = P.n+j.val at he
    have h := (e i).isLt
    omega
  let a := zeroState q (x ∘ Fin.natAdd P.n)
  have hFiber : (fun u => appendZeroState ψ q (replaceBits g x u)) =
      a • (fun u => ψ (replaceBits e (x ∘ c) u)) := by
    funext u
    change ψ (replaceBits g x u ∘ c) * zeroState q (replaceBits g x u ∘ Fin.natAdd P.n) = _
    rw [hCore,hWork]
    exact mul_comm _ _
  change (if desiredReport E.outW (x ∘ g) = r.2.reply then runLayered (embedCircuit g E.circ) (appendZeroState ψ q) x else 0) =
    (if desiredReport E.outW ((x ∘ c) ∘ e) = r.2.reply then runLayered (embedCircuit e E.circ) ψ (x ∘ c) else 0)*a
  rw [runEmbedded_apply g E.circ (appendZeroState ψ q) x,runEmbedded_apply e E.circ ψ (x ∘ c),hFiber,runLayered_smul]
  change (if desiredReport E.outW (x ∘ g) = r.2.reply then
    a * runLayered E.circ (fun u => ψ (replaceBits e (x ∘ c) u)) (x ∘ g) else 0) = _
  by_cases h : desiredReport E.outW (x ∘ g) = r.2.reply
  · rw [if_pos h,if_pos (show desiredReport E.outW ((x ∘ c) ∘ e) = r.2.reply from h),mul_comm]
    rfl
  · rw [if_neg h,if_neg (show desiredReport E.outW ((x ∘ c) ∘ e) ≠ r.2.reply from h),zero_mul]

/-- A chronological physical continuation can be evaluated on the original
core without changing a single raw report or the accepted branch weight. -/
theorem sharedEvalDirect_fold_core (records : List (Fin rounds × SharedEvalRecord P.n gates reports)) (ψ : QState P.n) :
    bornWeight (records.foldl (sharedEvalDirectStep M P gates reports rounds)
      (appendZeroState ψ (work M P gates reports rounds))) =
      bornWeight (records.foldl (fun state r => sharedEvalCoreStep state r.2) ψ) := by
  induction records generalizing ψ with
  | nil => exact appendZeroState_bornWeight _ _
  | cons r rs ih =>
    rw [List.foldl_cons,List.foldl_cons,sharedEvalDirectStep_appendZero]
    exact ih _

private theorem sharedEval_initialWorkspace (ψ : QState P.n) (i : Fin rounds) :
    (sharedEvalPlacement M P gates reports rounds i).WorkspaceZero M.toTM2ComputableAux
      (appendZeroState ψ (work M P gates reports rounds)) := by
  let q := work M P gates reports rounds
  intro x hx j hj _
  change Qubits (P.n+q) at x
  change Fin (P.n+q) at j
  change appendZeroState ψ q x ≠ 0 at hx
  have hFirst : P.n ≤ j.val := by
    change P.n+i.val*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n) ≤ j.val at hj
    omega
  let t : Fin q := ⟨j.val-P.n,by have h := j.isLt; change j.val < P.n+q at h; omega⟩
  have hJ : Fin.natAdd P.n t = j := Fin.ext (by change P.n+(j.val-P.n) = j.val; omega)
  have hZero : x ∘ Fin.natAdd P.n = fun _ => false := by
    by_contra h
    apply hx
    change ψ (x ∘ Fin.castAdd q) * (if x ∘ Fin.natAdd P.n = (fun _ : Fin q => false) then 1 else 0) = 0
    rw [if_neg h,mul_zero]
  have hAt : x (Fin.natAdd P.n t) = false := congrFun hZero t
  rw [hJ] at hAt
  exact hAt

/-- The literal honest histogram uses preparation branches on the original
prover, followed by padded direct circuits on that same core. The native
interpreter's workspace and quantum measurement copies contribute no extra
weight to any accepted trajectory. -/
theorem outDist_eq_sharedEvalCorePaths_with (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (certified : Str → Transcript → ℕ → SharedEvalCommand P.n gates → Prop)
    (hSpec : ProtocolEvalCommandSpecWith V lam C P.steps.length P.n gates reports certified)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let Q := sharedProver M P gates reports rounds
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let decide (tape : Qubits (V.coinLen x)) tr := V.output (V.view x (List.ofFn tape) tr)
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let rows tape a (b : Path Q P.steps.length rounds) := adaptiveRecords Q (next tape) P.steps.length rounds b (init tape a).1
    let terminal tape a b := (init tape a).1 ++ (rows tape a b).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → Path Q P.steps.length rounds →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a b, decide tape (terminal tape a b) = some symbol →
        rows tape a b = (records tape a b).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        ∀ r ∈ records tape a b, certified (List.ofFn tape) (terminal tape a b) (P.steps.length+r.1.val) r.2.toCommand) ∧
      outDist V Q lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ b : Path Q P.steps.length rounds,
          if decide tape (terminal tape a b) = some symbol then
            bornWeight ((records tape a b).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0 := by
  intro x Q next decide init rows terminal
  let q := work M P gates reports rounds
  have hInit (tape : Qubits (V.coinLen x)) (a : Path P 0 P.steps.length) : (init tape a).1.length = P.steps.length := by
    have h := adaptivePath_eq_replay P (next tape) 0 P.steps.length a [] (zeroState P.n)
    change (init tape a).1.length = _
    rw [show init tape a = _ from h,List.nil_append,List.length_map,adaptiveRecords_length]
  have hLeaf (tape : Qubits (V.coinLen x)) (a : Path P 0 P.steps.length) (b : Path Q P.steps.length rounds) :
      (adaptivePath Q (next tape) P.steps.length rounds b (init tape a).1 (appendZeroState (init tape a).2 q)).1 =
        terminal tape a b :=
    congrArg Prod.fst (adaptivePath_eq_replay Q (next tape) P.steps.length rounds b (init tape a).1 _)
  have hRecords (tape : Qubits (V.coinLen x)) (a : Path P 0 P.steps.length) (b : Path Q P.steps.length rounds) :
      ∃ rs : List (Fin rounds × SharedEvalRecord P.n gates reports), decide tape (terminal tape a b) = some symbol →
        rows tape a b = rs.map (sharedEvalLiteralRecord M P gates reports rounds) ∧ rs.Pairwise (fun a b => a.1 < b.1) ∧
        ∀ r ∈ rs, certified (List.ofFn tape) (terminal tape a b) (P.steps.length+r.1.val) r.2.toCommand := by
    by_cases hOut : decide tape (terminal tape a b) = some symbol
    · have hLength : (terminal tape a b).length = V.rounds x := by
        change ((init tape a).1++(rows tape a b).map Prod.snd).length = _
        rw [List.length_append,List.length_map,hInit,show (rows tape a b).length = rounds from adaptiveRecords_length ..,
          show V.rounds x = P.steps.length+rounds from hRounds]
      have hAccept : (V.output (V.view x (List.ofFn tape) (terminal tape a b))).isSome = true := by
        change (decide tape (terminal tape a b)).isSome = true
        rw [hOut]
        rfl
      have hCommand (i : Fin rounds) :
          ∃ cmd : SharedEvalCommand P.n gates,
            next tape ((terminal tape a b).take (P.steps.length+i.val)) =
              evalProgram P.n gates reports cmd.circuit cmd.dataFits ∧
            certified (List.ofFn tape) (terminal tape a b) (P.steps.length+i.val) cmd := by
        have hi : P.steps.length+i.val < (terminal tape a b).length := by
          rw [hLength,show V.rounds x = P.steps.length+rounds from hRounds]
          exact Nat.add_lt_add_left i.isLt _
        obtain ⟨cmd,_,he,hc⟩ := hSpec (List.ofFn tape) (terminal tape a b) (P.steps.length+i.val)
          hLength (Nat.le_add_right ..) hi hAccept
        exact ⟨cmd,he,hc⟩
      choose cmd hc hCert using hCommand
      have hRows (i : Fin rounds) :
          let row := (rows tape a b)[i.val]'(by rw [show (rows tape a b).length = rounds from adaptiveRecords_length ..]; exact i.isLt)
          row.2.1 = evalProgram P.n gates reports (cmd i).circuit (cmd i).dataFits := by
        intro row
        have hw : (rows tape a b)[i.val]? = some row := List.getElem?_eq_getElem _
        have he := (adaptiveRecords_at Q (next tape) P.steps.length rounds b (init tape a).1 i.val row hw).2.1
        rw [show (init tape a).1.length = P.steps.length from hInit tape a] at he
        exact he.trans (hc i)
      obtain ⟨rs,he,hOrder,hPlaced⟩ := sharedEvalRecordsOfAdaptivePath_with M P gates reports rounds (next tape) 0 rounds
        (by simp) b (init tape a).1 cmd hRows (fun i => certified (List.ofFn tape) (terminal tape a b) (P.steps.length+i))
        (by simpa only [Nat.zero_add] using hCert)
      exact ⟨rs,fun _ => ⟨he,hOrder,hPlaced⟩⟩
    · exact ⟨[],fun h => (hOut h).elim⟩
  choose records hr using hRecords
  refine ⟨records,fun tape a b h => ⟨(hr tape a b h).1,(hr tape a b h).2.2⟩,?_⟩
  unfold outDist
  rw [hRounds]
  congr 1
  apply Finset.sum_congr rfl
  intro tape _
  let d := sharedEvalBounds M P.n gates reports
  change runParty (adaptiveParty (next tape) (decide tape)) Q (P.steps.length+rounds) (some symbol) = _
  rw [runFrom_appendSharedPipeline_preparationPrefix M.toTM2ComputableAux P d rfl rounds P.steps.length rounds le_rfl]
  apply Finset.sum_congr rfl
  intro a _
  let u := init tape a
  change runFrom (adaptiveParty (next tape) (decide tape)) Q (some symbol) P.steps.length rounds u.1
    (appendZeroState u.2 q) = _
  rw [sharedEvalAdaptiveAcceptedOutput_eq M P gates reports rounds (next tape) (decide tape) symbol
    P.steps.length rounds u.1 (appendZeroState u.2 q) (records tape a) (fun b hb => by
      rw [hLeaf tape a b] at hb
      obtain ⟨hRecord,hOrder,_⟩ := hr tape a b hb
      exact ⟨hRecord,hOrder,fun r _ => sharedEval_initialWorkspace M P gates reports rounds u.2 r.1⟩) hDecoder]
  apply Finset.sum_congr rfl
  intro b _
  change (if decide tape (adaptivePath Q (next tape) P.steps.length rounds b (init tape a).1
      (appendZeroState (init tape a).2 q)).1 = some symbol then
    bornWeight ((records tape a b).foldl (sharedEvalDirectStep M P gates reports rounds)
      (appendZeroState (init tape a).2 q)) else 0) = _
  rw [hLeaf tape a b]
  by_cases hp : decide tape (terminal tape a b) = some symbol
  · rw [if_pos hp,if_pos hp]
    exact sharedEvalDirect_fold_core M P gates reports rounds (records tape a b) (init tape a).2
  · rw [if_neg hp,if_neg hp]

/-- Evaluate the actual honest output on the original core. -/
theorem outDist_eq_sharedEvalCorePaths (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpec V lam C P.steps.length P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let Q := sharedProver M P gates reports rounds
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let decide (tape : Qubits (V.coinLen x)) tr := V.output (V.view x (List.ofFn tape) tr)
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let rows tape a (b : Path Q P.steps.length rounds) := adaptiveRecords Q (next tape) P.steps.length rounds b (init tape a).1
    let terminal tape a b := (init tape a).1 ++ (rows tape a b).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → Path Q P.steps.length rounds →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a b, decide tape (terminal tape a b) = some symbol →
        rows tape a b = (records tape a b).map (sharedEvalLiteralRecord M P gates reports rounds)) ∧
      outDist V Q lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ b : Path Q P.steps.length rounds,
          if decide tape (terminal tape a b) = some symbol then
            bornWeight ((records tape a b).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0 := by
  intro x Q next decide init rows terminal
  obtain ⟨records,hRecords,hMass⟩ := outDist_eq_sharedEvalCorePaths_with M P gates reports rounds V lam C symbol
    hRounds _ hSpec.toWith hDecoder
  exact ⟨records,fun tape a b h => (hRecords tape a b h).1,hMass⟩

end

end QSampVerif.NativeEvalProgram
