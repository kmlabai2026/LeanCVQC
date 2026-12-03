import Theorems.Lem_QSampVerif_NativeSharedPipelineHorizon
import Theorems.Lem_QSampVerif_InteractionProbabilities
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixCongruence

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3600000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeRoundSerializer NativeFixedTranscript HNTest.NativeMeasurement
open scoped Classical

/-- A verified set of earlier native physical paths supplies a mass
lower bound for the actual later continuation on the same private tape.
The certificate can depend on each original history and quantum branch. -/
theorem runFrom_sharedPipeline_of_pathFamily (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    {short long : ℕ} (h : short ≤ long) (start count remaining : ℕ) (hCount : start+count ≤ P.steps.length+short)
    (before next : Transcript → Str) (decide : Transcript → Option Str) (output : Option Str)
    (history : Transcript) (ψ : QState (appendSharedPipeline A P d hData short).n)
    (hNext : ∀ tail : Transcript, tail.length < count → before (history++tail) = next (history++tail))
    {Raw : Type} [Fintype Raw]
    (paths : Raw ↪ Path (appendSharedPipeline A P d hData short) start count) (mass : Raw → ℝ) :
    let first := appendSharedPipeline A P d hData short
    let later := appendSharedPipeline A P d hData long
    let fresh := (long-short)*(d.width A-d.data)
    let width : later.n = first.n+fresh := by
      change P.n+long*(d.width A-d.data) = P.n+short*(d.width A-d.data)+(long-short)*(d.width A-d.data)
      rw [Nat.add_assoc,← Nat.add_mul,Nat.add_comm short,Nat.sub_add_cancel h]
    let lift (u : QState first.n) : QState later.n := width.symm ▸ appendZeroState u fresh
    (∀ raw : Raw, let leaf := adaptivePath first before start count (paths raw) history ψ
      mass raw ≤ runFrom (adaptiveParty next decide) later output (start+count) remaining leaf.1 (lift leaf.2)) →
    (∑ raw : Raw, mass raw) ≤ runFrom (adaptiveParty next decide) later output start (count+remaining) history (lift ψ) := by
  intro first later fresh width lift hContinue
  let term (path : Path first start count) : ℝ :=
    let leaf := adaptivePath first next start count path history ψ
    runFrom (adaptiveParty next decide) later output (start+count) remaining leaf.1 (lift leaf.2)
  have hFormula : runFrom (adaptiveParty next decide) later output start (count+remaining) history (lift ψ) = ∑ a, term a :=
    runFrom_appendSharedPipeline_horizon A P d hData h start count remaining hCount next decide output history ψ
  have hBranch (raw : Raw) : mass raw ≤ term (paths raw) := by
    obtain ⟨tail,u,_,hBefore,hAfter⟩ := adaptivePath_sharedSuffix first before next start count history history (paths raw) ψ hNext
    have he := hContinue raw
    change mass raw ≤ runFrom (adaptiveParty next decide) later output (start+count) remaining
      (adaptivePath first before start count (paths raw) history ψ).1
      (lift (adaptivePath first before start count (paths raw) history ψ).2) at he
    change mass raw ≤ runFrom (adaptiveParty next decide) later output (start+count) remaining
      (adaptivePath first next start count (paths raw) history ψ).1
      (lift (adaptivePath first next start count (paths raw) history ψ).2)
    rw [hBefore] at he
    rw [hAfter]
    exact he
  rw [hFormula]
  calc
    _ ≤ ∑ raw, term (paths raw) := Finset.sum_le_sum (fun raw _ => hBranch raw)
    _ = ∑ path ∈ Finset.univ.map paths, term path := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => runFrom_nonneg ..)

end QSampVerif.NativeEvalProgram
