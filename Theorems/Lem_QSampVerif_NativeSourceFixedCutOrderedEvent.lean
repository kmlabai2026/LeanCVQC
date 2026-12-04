import Theorems.Lem_QSampVerif_NativeSourceRetainedCutExperiment
import Theorems.Lem_QSampVerif_NativeSourceTapeInitialize
import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedCut
import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- Initialize the actual private seeds once and apply every original
source call in order. The guarded Born sum equals its physical raw
history expansion from the original zero prover state. -/
theorem nativeSourceOrderedCalls_initialized_event (N m : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m)
    (hChart : ∀ i, (T i).input.trans (chart i.succ) = chart i.castSucc) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let a := nativeSourceTapeSeed width (fun i => (T i).seed)
    let ss := List.ofFn (fun i => (T i).placed (chart i.succ) (nativeSourceTapeSlice width i))
    ∀ (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool),
      (∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (packetWire m tape j)) →
      let all := nativeSourceTapeInitialize a ++ (ss.flatMap NativeSourceRecordedStage.circuit ++ W)
      (∑ x : Qubits (m+tape), if ss.all (fun s => s.guard x) && accept x then
        ‖runLayered all (zeroState _) x‖^2 else 0) =
        ∑ p : NativeSourceRecordedStage.Path ss, let out := NativeSourceRecordedStage.outputs ss p a (zeroState m)
          ∑ x, if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0 := by
  intro tape a ss W accept hW all
  have hSeed : runLayered (nativeSourceTapeInitialize a) (zeroState (m+tape)) = withPacket (zeroState m) a := by
    rw [← withPacket_zero m tape,nativeSourceTapeInitialize_run]
  have hRun : runLayered all (zeroState (m+tape)) =
      runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W) (withPacket (zeroState m) a) := by
    unfold all
    rw [show runLayered (nativeSourceTapeInitialize a ++ (ss.flatMap NativeSourceRecordedStage.circuit ++ W))
        (zeroState (m+tape)) = runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W)
        (runLayered (nativeSourceTapeInitialize a) (zeroState (m+tape))) from List.foldl_append ..,hSeed]
  rw [hRun]
  have hEvent := nativeSourceOrderedCalls_event N m live width T chart hChart (zeroState (live 0)) W accept hW
  rw [Steane.onRegister_zero] at hEvent
  exact hEvent

/-- Sum the terminal event over all exact protected source reports. -/
noncomputable def NativeSourceRecordedStage.terminalEvent {m tape : ℕ}
    (ss : List (NativeSourceRecordedStage m tape)) (a : Qubits tape) (ψ : QState m)
    (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool) : ℝ :=
  ∑ p : Path ss, let out := outputs ss p a ψ
    ∑ x, if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0

/-- The genuine selected ciphertext distribution can be applied to
the full ordered native source circuit. In each summand the complete
raw verifier history is still within that circuit's acceptance. -/
theorem nativeSourceFixedCutValue_ordered_event (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (N m : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : Str → ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m)
    (hChart : ∀ msg i, (T msg i).input.trans (chart i.succ) = chart i.castSucc) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let a (msg : Str) := nativeSourceTapeSeed width (fun i => (T msg i).seed)
    let ss (msg : Str) := List.ofFn (fun i => (T msg i).placed (chart i.succ) (nativeSourceTapeSlice width i))
    ∀ (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool) (tests : List (Fin (m+tape) × Bool)),
      (∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (packetWire m tape j)) →
      (∀ msg x, tests.all (fun p => x p.1 == p.2) = ((ss msg).all (fun s => s.guard x) && accept x)) →
      let C (msg : Str) := nativeSourceTapeInitialize (a msg) ++ ((ss msg).flatMap NativeSourceRecordedStage.circuit ++ W)
      nativeSourceFixedCutValue S κ L q C tests =
        ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
          let keys := S.gen κ L (List.ofFn g)
          ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * ∑ c : Qubits (S.encCoins κ (Question.frameWidth 9)),
            let msg := tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c)]
            NativeSourceRecordedStage.terminalEvent (ss msg) (a msg) (zeroState m) W accept := by
  intro tape a ss W accept tests hW hTests C
  have hTerm (msg : Str) :
      (∑ x : Qubits (m+tape), if tests.all (fun p => x p.1 == p.2) then
        ‖runLayered (C msg) (zeroState _) x‖^2 else 0) =
      NativeSourceRecordedStage.terminalEvent (ss msg) (a msg) (zeroState m) W accept := by
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
      (nativeSourceOrderedCalls_initialized_event N m live width (T msg) chart (hChart msg) W accept hW)
    exact congrArg (fun pass : Bool => if pass then ‖runLayered (C msg) (zeroState _) x‖^2 else 0) (hTests msg x)
  unfold nativeSourceFixedCutValue
  refine congrArg (fun r : ℝ => ((2 : ℝ)^S.genCoins κ L)⁻¹*r) (Finset.sum_congr rfl fun g _ => ?_)
  refine congrArg (fun r : ℝ => ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹*r) (Finset.sum_congr rfl fun c _ => ?_)
  exact hTerm _

/-- The selected draw remains one original uniform key and encryption
sample in the complete guarded experiment. An exact terminal value
for each ciphertext extends to exactly the weighted full experiment. -/
theorem nativeSourceFixedCutValue_average {m : ℕ} (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (C : Str → Layered m) (tests : List (Fin m × Bool)) (value : Str → ℝ)
    (hValue : ∀ msg, (∑ x : Qubits m, if tests.all (fun t => x t.1 == t.2) then
      ‖runLayered (C msg) (zeroState m) x‖^2 else 0) = value msg) :
    nativeSourceFixedCutValue S κ L q C tests =
      ∑ a : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L *
        value (let keys := S.gen κ L (List.ofFn a.1)
          tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn a.2)]) := by
  unfold nativeSourceFixedCutValue
  simp only [hValue]
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Finset.mul_sum,nativeSourceCipherWeight,mul_assoc]

/-- Splice the selected fixed ciphertext into the actual chronological
tape program. Its prefix has already prepared the original prover,
and the physical tail and original terminal test are unchanged across
all selected messages. -/
theorem nativeSourceRetainedCutExperiment_ordered_value {n final N : ℕ} (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (cut : Fin N) (early : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin n)
    (late : ∀ i : Fin (N+1), Fin (live i) ↪ Fin final)
    (chart : Fin (regularTagWidth n) ↪ Fin final)
    (hChart : ∀ j, (early j).trans ((regularTagInputWire n).trans chart) = late (Fin.castLE cut.isLt.le j).succ)
    (selected : Str → NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut))
    (hSeed : ∀ msg, (selected msg).seed = (T cut).seed)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (word : PublicSourceResidualWord) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun i => (T i).seed)
    let ss := List.ofFn (fun i => (T i).placed (late i.succ) (slot i))
    ∀ (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
      (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
      (W : Layered (final+tape)) (tests : List (Fin (final+tape) × Bool)),
      (∀ j, firstRaw j ∈ Set.range (slot cut)) →
      (∀ j, a (firstRaw j) = false) →
      (∀ j, firstRaw j ∉ Set.range answer) → (∀ j, firstRaw j ∉ Set.range secondRaw) →
      (∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (packetWire final tape j)) →
      (∀ msg, ((selected msg).placed (late cut.succ) (slot cut)).circuit =
        Steane.embedCircuit (sourceTapeChartPlacement chart tape)
          (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit n axes) firstRaw answer secondRaw)) →
      let prep := nativeSourceTapeOrderedPrefix live width T slot cut early a
      let tail := (ss.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ W
      let E := nativeSourceRetainedCutExperiment chart first next prep anchor axes firstRaw answer secondRaw tail tests
      let branch (msg : Str) := Function.update T cut (selected msg)
      let C (msg : Str) := nativeSourceTapeInitialize (nativeSourceTapeSeed width (fun i => (branch msg i).seed)) ++
        ((List.ofFn fun i => (branch msg i).placed (late i.succ) (slot i)).flatMap NativeSourceRecordedStage.circuit ++ W)
      E.value S κ L word q = nativeSourceFixedCutValue S κ L q C tests := by
  intro tape slot a ss firstRaw answer secondRaw W tests hRaw hBlank hAnswer hSecond hW hSelected prep tail E branch C
  have hPrep (l : List (Instr (n+tape))) (hl : l ∈ prep) (g : Instr (n+tape)) (hg : g ∈ l)
      (j : Fin first.outW.length) : historyMixingWire g ≠ some (packetWire n tape (firstRaw j)) := by
    have hApart (i : Fin N) (hi : i.val < cut.val) : firstRaw j ∉ Set.range (slot i) := by
      obtain ⟨u,hu⟩ := hRaw j
      rw [← hu]
      exact nativeSourceTapeSlice_off width (fun h => (Nat.ne_of_lt hi) (congrArg Fin.val h).symm) u
    exact nativeSourceTapeOrderedPrefix_preserves_blank live width T slot cut early a (firstRaw j) (hBlank j) hApart l hl g hg
  have hTail (l : List (Instr (final+tape))) (hl : l ∈ tail) (g : Instr (final+tape)) (hg : g ∈ l)
      (j : Fin first.outW.length) : historyMixingWire g ≠ some (packetWire final tape (firstRaw j)) := by
    rcases List.mem_append.mp hl with h | h
    · obtain ⟨p,hp⟩ := hRaw j
      rw [← hp]
      exact nativeSourceTapeOrderedTail_preserves_cut live width T slot cut late
        (fun i j hij => nativeSourceTapeSlice_off width hij) p l h g hg
    · exact hW l h g hg (firstRaw j)
  have hValue := nativeSourceRetainedCutExperiment_value S κ L chart first next prep anchor axes
    firstRaw answer secondRaw tail tests hPrep hAnswer hSecond hTail word q
  apply hValue.trans
  refine nativeSourceFixedCutValue_congr S κ L q _ _ tests fun msg => ?_
  have hCut := nativeSourceTapeOrderedCircuit_atCut live width T cut early late ((regularTagInputWire n).trans chart)
    hChart (selected msg) (hSeed msg)
  dsimp only at hCut
  rw [hSelected msg] at hCut
  unfold C branch tail
  simp only [← List.append_assoc]
  rw [hCut]
  simp only [← List.append_assoc,prep,a,ss,slot,tape]

end QSampVerif.HNTest.NativeLabel
