import Theorems.Lem_QSampVerif_RSPIndependentMarkedStaticTemplate
import Theorems.Lem_QSampVerif_RSPNativeMarkedMessagePorts
import Theorems.Lem_QSampVerif_FiniteStackAlphabet

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 740000

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout NativeTapeTemplate
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private def stepAttempt {rounds : ℕ} (i : Fin (2*rounds)) : Fin rounds :=
  ⟨i.val/2, by have h := i.isLt; omega⟩

private theorem stepAttempt_index {rounds : ℕ} (i : Fin rounds) (second : Bool) :
    stepAttempt (scheduledStepIndex i second) = i := by
  apply Fin.ext
  change (2*i.val+second.toNat)/2 = i.val
  cases second <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

/-- The original first and second replies of each attempt read the same
independent auxiliary axes field and the same original private tape. -/
def independentMarkedScheduledWords {size base rounds : ℕ} (original : Fin size ↪ Fin base)
    (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (marks : Fin modes.length ↪ Fin base)
    (families : Fin modes.length × Fin 121 ↪ Fin base) (fresh : Fin rounds → Fin (tagSampleBits bits) ↪ Fin base) :
    Fin (2*rounds) → Template base :=
  fun i => independentMarkedStaticFields original C₀ d κ L bits i.val modes
    (nativeMarksTemplate marks) (nativeFamiliesTemplate families) (fresh (stepAttempt i))

theorem independentMarkedScheduledWords_round {size base rounds : ℕ} (original : Fin size ↪ Fin base)
    (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (marks : Fin modes.length ↪ Fin base)
    (families : Fin modes.length × Fin 121 ↪ Fin base) (fresh : Fin rounds → Fin (tagSampleBits bits) ↪ Fin base)
    (i : Fin rounds) (b : Bool) :
    independentMarkedScheduledWords original C₀ d κ L bits modes marks families fresh (scheduledStepIndex i b) =
      independentMarkedStaticFields original C₀ d κ L bits (2*i.val+b.toNat) modes
        (nativeMarksTemplate marks) (nativeFamiliesTemplate families) (fresh i) := by
  unfold independentMarkedScheduledWords
  rw [stepAttempt_index]
  rfl

/-- An exact physical prepass for both messages of every original prover
attempt. Every occupied output reads the same protected native
mark/family tape and populates the original padded input loader. -/
theorem independentMarkedMessagePrepass {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ M : TM2ComputableInPolyTime (id : Str → Str) id f,
    ∃ alphabet : ∀ r, Fintype (M.tm.Γ r),
      letI := alphabet
      ∀ (P : Prover) (rounds cap time size base : ℕ) (hWidth : P.size ≤ 2*cap)
      (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (original : Fin size ↪ Fin base)
      (marks : Fin modes.length ↪ Fin base) (families : Fin modes.length × Fin 121 ↪ Fin base)
      (fresh : Fin rounds → Fin (tagSampleBits bits) ↪ Fin base),
      1 ≤ C₀ → 0 < d → d ≤ modes.length →
      let words := independentMarkedScheduledWords original C₀ d κ L bits modes marks families fresh
      let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
      let W := Padded.width M.toTM2ComputableAux cap time
      let extra := base + (2*rounds)*(W+P.size+4)
      let area := arenaWidth P.n rounds extra
      let tail := arenaTail P.n rounds extra
      (∀ j, M.time.eval (words j).length ≤ time) →
      (∀ j, (words j).length + time * pushMax M.tm.m ≤ cap) →
      ∀ (ψ : QState area),
      (∀ x, ψ x ≠ 0 → ∀ i j, x ((layout.slot i).work j) = false) →
      ∀ (y : Qubits area), runLayered (programListCircuit M cap time layout words) ψ y ≠ 0 →
      ∀ aux : RSPMarkedTape modes.length,
        (∀ i, y (layout.source (marks i)) = aux.marks i) →
        (∀ i j, y (layout.source (families (i,j))) = decide (sourceDefectFamilyIndex (aux.families i) = j)) →
        ∀ (i : Fin rounds) (b : Bool),
          let ports := scheduledPorts (time := time) P base M hWidth i b
          let msg := independentMarkedStaticMessage S κ L bits C₀ d (2*i.val+b.toNat) modes
            (List.ofFn (y ∘ layout.source ∘ original)) reference aux (y ∘ layout.source ∘ fresh i)
          ∀ j, (y ∘ tail ∘ ports.tape) (ports.bank.input j) = (padEnc msg).getD j.val false := by
  obtain ⟨f,raw,hM⟩ := independentMarkedStaticMachine_nativeBanks hS reference
  let M := FiniteStackAlphabet.normalize raw
  let alphabet : ∀ k, Fintype (M.tm.Γ k) := FiniteStackAlphabet.normalizeAlphabet raw
  letI := alphabet
  refine ⟨f,M,alphabet,?_⟩
  intro P rounds cap time size base hWidth C₀ d κ L bits modes original marks families fresh hC hd hK words layout W extra area tail
    hTime hCap ψ hZero y hy aux hMark hFamily i b ports msg j
  obtain ⟨_,_,_,hPorts⟩ := scheduledMessageLayout_support P rounds base M hWidth words ψ hZero hTime hCap y hy
  have hPacket : f (instantiate (y ∘ layout.source) (words (scheduledStepIndex i b))) = msg := by
    dsimp only [words]
    rw [independentMarkedScheduledWords_round]
    exact hM original C₀ d κ L bits (2*i.val+b.toNat) modes marks families (fresh i)
      (y ∘ layout.source) aux hC hd hK hMark hFamily
  have hPort := hPorts i b j
  change (y ∘ tail ∘ ports.tape) (ports.bank.input j) =
    (padEnc (f (instantiate (y ∘ layout.source) (words (scheduledStepIndex i b))))).getD j.val false at hPort
  exact hPort.trans (congrArg (fun w => (padEnc w).getD j.val false) hPacket)

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts
