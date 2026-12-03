import Theorems.Lem_QSampVerif_HNSourceCompiledCompleteness
import Theorems.Lem_QSampVerif_HonestSourceEvalUniform

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeProgramEncoding
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The source prefix uses the same native circuit and framed plaintext
length at every security and homomorphic depth parameter. -/
def sourceRequest (κ L : ℕ) : Request :=
  ⟨κ, L, Question.frameWidth 9, sourceCircuit⟩

private theorem sourcePublic_eq (d : PublicSource) (h : d.circuit = sourceCircuit) (hFit : 11 ≤ d.data) :
    sourcePublic d.packetSize d.data d.gates d.reports hFit = d := by
  rcases d with ⟨C, p, n, g, r, hC⟩
  change C = sourceCircuit at h
  subst C
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- One polynomial-time uniform two-round prover realizes the quantitative
source score for every public security parameter and honest evaluation level. -/
theorem uniformHonestSourceProver {S : QFHEScheme} (hS : S.Efficient)
    (security level : ℕ → TargetCircuit → ℕ)
    (hRequest : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = (sourceRequest (security lam C) (level lam C)).serialInput) :
    ∃ P : ℕ → TargetCircuit → Prover, IsQPTProver P ∧ ∀ lam C,
      ∃ first second : RoundStep (P lam C).n,
        (P lam C).steps = [first, second] ∧
        ∀ (bits : ℕ) (σ ε : ℝ), S.CorrectWithin (security lam C) (level lam C) σ ε →
          depth sourceCircuit.circ ≤ level lam C → (sourceCircuit.size : ℝ) ≤ σ →
          (22 + Real.sqrt 2) / 24 - ε - ((2 : ℝ) ^ bits)⁻¹ ≤
            sampledCliffordScore S (security lam C) (level lam C) (bits + 120) first second
              (zeroState (P lam C).n) (sourceFirstDecoder sourceCircuit.code) := by
  obtain ⟨f, hF, hProgram⟩ := packetCompilerWithDummy_polytime hS
  obtain ⟨raw⟩ := hF
  let M := FiniteStackAlphabet.normalize raw
  let alphabet : ∀ k, Fintype (M.tm.Γ k) := fun k => FiniteStackAlphabet.normalizeAlphabet raw k
  let A := M.toTM2ComputableAux
  obtain ⟨source, hC, ⟨publicCode, hPublicCode, hp⟩, hFit⟩ := schemeBounds_polytime hS
  obtain ⟨boundsCode, hBoundsCode, hb⟩ := PublicSource.bounds_polytime M
  obtain ⟨requestCode, hRequestCode, hr⟩ := hRequest
  let request (lam : ℕ) (C : TargetCircuit) := sourceRequest (security lam C) (level lam C)
  let original (lam : ℕ) (C : TargetCircuit) := source (request lam C)
  have hFixed (lam : ℕ) (C : TargetCircuit) : (original lam C).circuit = sourceCircuit := hC (request lam C)
  have hData (lam : ℕ) (C : TargetCircuit) : 11 ≤ (original lam C).data := by
    have hK : (original lam C).circuit.k = 11 := congrArg COCircuit.k (hFixed lam C)
    rw [← hK]
    exact (original lam C).inputFits
  let chosen (lam : ℕ) (C : TargetCircuit) :=
    sourcePublic (original lam C).packetSize (original lam C).data (original lam C).gates
      (original lam C).reports (hData lam C)
  have hChosen (lam : ℕ) (C : TargetCircuit) : chosen lam C = original lam C :=
    sourcePublic_eq (original lam C) (hFixed lam C) (hData lam C)
  let family (lam : ℕ) (C : TargetCircuit) := (chosen lam C).bounds M
  have hAux (lam : ℕ) (C : TargetCircuit) : 11 ≤ (family lam C).source.k := by
    change 11 ≤ 11
    exact le_rfl
  have hFamily : ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ lam C,
      g (commonInput lam C) = serializationInput (family lam C) := by
    refine ⟨boundsCode ∘ publicCode ∘ requestCode, hBoundsCode.comp (hPublicCode.comp hRequestCode), fun lam C => ?_⟩
    change boundsCode (publicCode (requestCode (commonInput lam C))) =
      serializationInput ((chosen lam C).bounds M)
    rw [hr, show sourceRequest (security lam C) (level lam C) = request lam C from rfl, hp, hChosen, hb]
  let P (lam : ℕ) (C : TargetCircuit) := twoStepProver A (family lam C) questionCap (hAux lam C)
  refine ⟨P, twoStepProver_qpt A questionCap family hAux hFamily, fun lam C => ?_⟩
  let d := family lam C
  let first := attachedFirst A d questionCap
  let second := attachedSecond A d questionCap (hAux lam C)
  refine ⟨first, second, rfl, fun bits σ ε hCorrect hDepth hSize => ?_⟩
  let cfg := original lam C
  have hPackets : SourcePacketsFit S (security lam C) (level lam C) cfg.packetSize cfg.data cfg.gates cfg.reports := by
    intro x hx g e
    exact hFit (request lam C) (List.ofFn g) x (List.ofFn e) List.length_ofFn
      hx.le List.length_ofFn
  have hCompiler : SourceCompilerCorrect S f := by
    intro n gs rs ek ct ha hn hg hr
    have h := hProgram n gs rs sourceCircuit ek ct hn hg hr
    have hAux : ¬ (S.eval ek sourceCircuit.code ct).N < sourceCircuit.k := Nat.not_lt_of_ge ha
    rw [if_neg hAux] at h
    exact h
  exact honestSampledCliffordScore_ge M (security lam C) (level lam C) bits cfg.packetSize cfg.data cfg.gates cfg.reports
    (hData lam C) hPackets hCompiler σ ε hCorrect hDepth hSize

end

end QSampVerif.HNTest.NativeMeasurement
