import Theorems.Lem_QSampVerif_NativeSharedPreparationPrefix
import Theorems.Lem_QSampVerif_NativeSharedPipelineBounds
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect
import Theorems.Lem_QSampVerif_RSPCompactMBQCPlacement

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeRoundSerializer NativeEvalProgram
open scoped Classical

noncomputable section

private theorem widenPlacedSourceStep {n m l : ℕ} (e : Fin n ↪ Fin m) (h : m ≤ l) (s : RoundStep n) :
    widenPipelinePrefixStep h (remapStep e s) = remapStep (e.trans (Fin.castLEEmb h)) s := by
  rw [← remapStep_trans]
  let cast : Fin m ↪ Fin l := Fin.castLEEmb h
  change (⟨(remapStep e s).inW.map cast,Steane.embedCircuit cast (remapStep e s).circ,
    (remapStep e s).outW.map cast⟩ : RoundStep l) = remapStep cast (remapStep e s)
  have hLayer (c : Layered m) :
      Steane.embedCircuit cast (singletonLayers c) = singletonLayers (Steane.embedCircuit cast (singletonLayers c)) := by
    have hFlat (word : List (Instr m)) :
        (word.map (fun g => [Steane.embedInstr cast g])).flatten = word.map (Steane.embedInstr cast) := by
      induction word with
      | nil => rfl
      | cons g gs ih => simp [ih]
    unfold Steane.embedCircuit singletonLayers
    rw [List.map_map]
    simp only [Function.comp_def,List.map_singleton,hFlat,List.map_map]
  exact congrArg (fun c => (⟨(remapStep e s).inW.map cast,c,(remapStep e s).outW.map cast⟩ : RoundStep l))
    (hLayer (Steane.embedCircuit e s.circ))

private theorem sourcePaths_after_width (P Q : Prover) (scratch : ℕ) (hWidth : Q.n = P.n+scratch)
    (next : Transcript → Str) (accept : Transcript → Bool) (message : ℕ → Str) (cutoff tail : ℕ)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (hSteps : ∀ j < cutoff, Q.steps[j]? = P.steps[j]?.map
      (remapStep (Fin.castLEEmb (hWidth.symm ▸ Nat.le_add_right P.n scratch)))) :
    runParty (party next accept) Q (cutoff+tail) (some [true]) =
      ∑ a : Path P 0 cutoff,
        let history := pathTranscript P message 0 cutoff a
        let ψ := pathState P message 0 cutoff a (zeroState P.n)
        runFrom (party next accept) Q (some [true]) cutoff tail history
          (fun x => appendZeroState ψ scratch (x ∘ Fin.cast hWidth.symm)) := by
  cases Q with
  | mk n steps =>
    change n = P.n+scratch at hWidth
    subst n
    have h := runFrom_prefix_paths_appendZero P scratch steps next accept message cutoff hFixed hSteps
      0 cutoff tail [] rfl (by simp) (zeroState P.n)
    change runParty (party next accept) ⟨P.n+scratch,steps⟩ (cutoff+tail) (some [true]) =
      ∑ a : Path P 0 cutoff, runFrom (party next accept) ⟨P.n+scratch,steps⟩ (some [true]) cutoff tail
        (pathTranscript P message 0 cutoff a) (appendZeroState (pathState P message 0 cutoff a (zeroState P.n)) scratch)
    simpa only [runParty,Nat.zero_add,List.nil_append,appendZeroState_zeroState] using h

variable {r : ℕ} {decode : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
variable (hData : d.attempts*d.tag.stride+mbqcVertexCount copies ≤ d.tag.pipeline.data)
variable (gates reports rounds : ℕ)

private abbrev sourceProver := d.prover A
private abbrev prepProver := routedSourceMBQCProver A d copies hData
private abbrev evalBounds := sharedEvalBounds M (prepProver A d copies hData).n gates reports
private abbrev fullProver := appendSharedPipeline M.toTM2ComputableAux (prepProver A d copies hData).appendDisclosure
  (evalBounds M A d copies hData gates reports) rfl rounds
private abbrev mbqcAncillas := mbqcVertexCount copies*7
private abbrev evalAncillas := rounds*((evalBounds M A d copies hData gates reports).width M.toTM2ComputableAux-
  (evalBounds M A d copies hData gates reports).data)

/-- The full honest prover through the target still begins with the same
source attempt instruments. Each original grouped source outcome enters
its actual remaining verifier continuation with the unnormalized product
state and the fresh physical workspaces. -/
theorem HonestRSPSchedule.sharedEval_sourcePaths (next : Transcript → Str) (accept : Transcript → Bool)
    (message : ℕ → Str) (hFixed : ∀ tr : Transcript, tr.length < 2*d.attempts → next tr = message tr.length)
    (remaining : ℕ) :
    let P := sourceProver A d
    let Q := fullProver M A d copies hData gates reports rounds
    let scratch := mbqcAncillas copies+evalAncillas M A d copies hData gates reports rounds
    let width : Q.n = P.n+scratch := Nat.add_assoc ..
    runParty (party next accept) Q (2*d.attempts+remaining) (some [true]) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let tr := pathTranscript P message 0 (2*d.attempts) (d.sourcePaths A a)
        let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
        runFrom (party next accept) Q (some [true]) (2*d.attempts) remaining tr
          (fun x => appendZeroState (d.bankState A states) scratch (x ∘ Fin.cast width.symm)) := by
  intro P Q scratch width
  let prep := prepProver A d copies hData
  let work := mbqcAncillas copies
  let eval := evalAncillas M A d copies hData gates reports rounds
  let e : Fin P.n ↪ Fin prep.n := Fin.castLEEmb (Nat.le_add_right P.n work)
  let emb : Fin prep.n ↪ Fin Q.n := Fin.castLEEmb (Nat.le_add_right prep.n eval)
  have hLen : 2*d.attempts ≤ P.steps.length := by
    change 2*d.attempts ≤ (d.sourceSteps A ++ [d.tag.step A]).length
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
    omega
  have hPrep (j : ℕ) (hj : j < 2*d.attempts) : prep.steps[j]? = P.steps[j]?.map (remapStep e) := by
    have hj' : j < P.steps.length := hj.trans_le hLen
    change (P.steps.map (remapStep e) ++ _)[j]? = _
    rw [List.getElem?_append_left (by simpa only [List.length_map] using hj'),List.getElem?_map]
  have hPrepLen : P.steps.length ≤ prep.steps.length := by
    change P.steps.length ≤ (P.steps.map (remapStep e) ++ _).length
    rw [List.length_append,List.length_map]
    exact Nat.le_add_right ..
  have hSteps (j : ℕ) (hj : j < 2*d.attempts) : Q.steps[j]? = P.steps[j]?.map
      (remapStep (Fin.castLEEmb (width.symm ▸ Nat.le_add_right P.n scratch))) := by
    have hj' : j < prep.steps.length := hj.trans_le (hLen.trans hPrepLen)
    have hjD : j < prep.appendDisclosure.steps.length := by rw [Prover.appendDisclosure_rounds]; omega
    have hHere := appendSharedPipeline_prefix_step M.toTM2ComputableAux prep.appendDisclosure
      (evalBounds M A d copies hData gates reports) rfl rounds j hjD
    change Q.steps[j]? = prep.appendDisclosure.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right prep.n eval)) at hHere
    rw [show prep.appendDisclosure.steps[j]? = prep.steps[j]? from List.getElem?_append_left hj',hPrep j hj,Option.map_map] at hHere
    rw [hHere]
    apply congrArg (fun map => P.steps[j]?.map map)
    funext s
    rw [Function.comp_apply,widenPlacedSourceStep]
    rfl
  rw [sourcePaths_after_width P Q scratch width next accept message (2*d.attempts) remaining hFixed hSteps]
  let output (a : Path P 0 (2*d.attempts)) :=
    runFrom (party next accept) Q (some [true]) (2*d.attempts) remaining (pathTranscript P message 0 (2*d.attempts) a)
      (fun x => appendZeroState (pathState P message 0 (2*d.attempts) a (zeroState P.n)) scratch (x ∘ Fin.cast width.symm))
  change (∑ a, output a) = _
  rw [← (d.sourcePaths A).sum_comp output]
  apply Finset.sum_congr rfl
  intro a _
  let N := d.attempts
  let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
  have hState : pathState P message 0 (2*N) (d.sourcePaths A a) (zeroState P.n) = d.bankState A states := by
    rw [show zeroState P.n = d.bankState A (fun _ => zeroState d.attempt.n) from (d.bankState_zero A).symm]
    change pathState (d.prover A) message (2*0) (2*N) (d.sourcePath A a 0 N (by omega))
      (d.bankState A (fun _ => zeroState d.attempt.n)) = _
    refine (d.sourcePath_state A message a 0 N (by omega) (fun _ => zeroState d.attempt.n)).trans ?_
    apply congrArg (d.bankState A)
    funext i
    have hi : 0 ≤ i.val ∧ i.val < 0+N := by simpa only [Nat.zero_le,Nat.zero_add,true_and,N] using i.isLt
    rw [if_pos hi]
  change output (d.sourcePaths A a) = _
  unfold output
  rw [hState]

end

end QSampVerif.HNTest.NativeMeasurement
