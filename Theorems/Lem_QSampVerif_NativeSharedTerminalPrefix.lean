import Theorems.Lem_QSampVerif_NativeSharedPreparationPrefix
import Theorems.Lem_QSampVerif_RSPPhysicalFrontContinuation
import Theorems.Lem_QSampVerif_NativeAdaptiveTerminalEffect

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeRoundSerializer
open HNTest.NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The original disclosure round produces the empty reply and carries
the exact conditioned preparation state into the shared evaluation. -/
theorem runFrom_shared_disclosure (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (next : Transcript → Str) (accept : Transcript → Bool) (history : Transcript)
    (ψ : QState (appendSharedPipeline A P.appendDisclosure d hData rounds).n) :
    let Q := appendSharedPipeline A P.appendDisclosure d hData rounds
    runFrom (party next accept) Q (some [true]) P.steps.length (rounds+1) history ψ =
      runFrom (party next accept) Q (some [true]) (P.steps.length+1) rounds
        (history ++ [(next history,[])]) ψ := by
  intro Q
  let idle : RoundStep Q.n := ⟨[],[],[]⟩
  have hOld : P.appendDisclosure.steps[P.steps.length]? = some ⟨[],[],[]⟩ := by
    change (P.steps ++ [⟨[],[],[]⟩])[P.steps.length]? = _
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hStep : Q.steps[P.steps.length]? = some idle := by
    have h := appendSharedPipeline_prefix_step A P.appendDisclosure d hData rounds P.steps.length
      (by rw [Prover.appendDisclosure_rounds]; omega)
    rw [hOld] at h
    exact h
  have hReply (a : Qubits idle.outW.length) : List.ofFn a = [] := rfl
  have hIdle : rawResponse (some idle) (next history) [] ψ = ψ := by
    funext y
    change loadX ([] : List (Fin Q.n)) (padEnc (next history)) ψ y = ψ y
    simp only [loadX,show xmask ([] : List (Fin Q.n)) (padEnc (next history)) = (fun _ => false) from rfl,Bool.xor_false]
  rw [runFrom_some_rawReports Q next accept P.steps.length rounds history ψ idle hStep]
  simp_rw [hReply,hIdle]
  change (∑ _ : Qubits 0, _) = _
  simp

/-- Replace all rounds after the original preparation by their exact
terminal effect at the preparation boundary. The original disclosure
message is included before applying the finish law. -/
theorem runFrom_shared_preparationEffect (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (hTime : i+k = P.steps.length) (history : Transcript) (hLen : history.length = i)
    (ψ : QState P.n) (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let Q := appendSharedPipeline A P.appendDisclosure d hData rounds
    let work := rounds*(d.width A-d.data)
    (∀ tr : Transcript, tr.length = P.steps.length → ∀ φ : QState P.n,
      runFrom (party next accept) Q (some [true]) (P.steps.length+1) rounds
        (tr ++ [(next tr,[])]) (appendZeroState φ work) = (quad (finish tr) φ).re) →
    runFrom (party next accept) Q (some [true]) i (k+(rounds+1)) history (appendZeroState ψ work) =
      (quad (adaptiveTerminalEffect P next finish i k history) ψ).re := by
  intro Q work hFinish
  let answer (tr : Transcript) : Option Str := some [accept tr]
  have hProgram (j : ℕ) (_ : i ≤ j) (hj : j < i+k) :
      Q.steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n work)) := by
    have hJ := hTime ▸ hj
    have hOld : j < P.appendDisclosure.steps.length := by rw [Prover.appendDisclosure_rounds]; omega
    have h := appendSharedPipeline_prefix_step A P.appendDisclosure d hData rounds j hOld
    rw [show P.appendDisclosure.steps[j]? = P.steps[j]? from List.getElem?_append_left hJ] at h
    exact h
  have hPrefix := runFrom_adaptivePrefix_appendZero P work Q.steps next answer (some [true])
    i k (rounds+1) hProgram history ψ
  have hStart : runFrom (party next accept) Q (some [true]) i (k+(rounds+1)) history (appendZeroState ψ work) =
      ∑ a : Path P i k,
        let leaf := adaptivePath P next i k a history ψ
        runFrom (party next accept) Q (some [true]) (i+k) (rounds+1) leaf.1 (appendZeroState leaf.2 work) := hPrefix
  refine hStart.trans ?_
  rw [adaptiveTerminalEffect_quad,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next i k a history ψ
  change runFrom (party next accept) Q (some [true]) (i+k) (rounds+1) leaf.1 (appendZeroState leaf.2 work) =
    (quad (finish leaf.1) leaf.2).re
  have hLeaf : leaf.1.length = P.steps.length := by
    change (adaptivePath P next i k a history ψ).1.length = _
    rw [adaptivePath_eq_replay,List.length_append,List.length_map,adaptiveRecords_length,hLen,hTime]
  calc
    _ = runFrom (party next accept) Q (some [true]) P.steps.length (rounds+1) leaf.1
      (appendZeroState leaf.2 work) := congrArg (fun j => runFrom (party next accept) Q (some [true]) j
        (rounds+1) leaf.1 (appendZeroState leaf.2 work)) hTime
    _ = _ := (runFrom_shared_disclosure A P d hData rounds next accept leaf.1
      (appendZeroState leaf.2 work)).trans (hFinish _ hLeaf _)

end

end QSampVerif.NativeEvalProgram
