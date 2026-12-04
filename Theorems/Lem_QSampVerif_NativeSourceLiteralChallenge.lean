import Theorems.Lem_QSampVerif_NativeSourceLiteralWindowAverage
import Theorems.Lem_QSampVerif_NativeSourceChallengeAdvice
import Theorems.Lem_QSampVerif_NativeSourceLabelObservable

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Applying the final grouped source effect to the original
chronology separates the selected ciphertext from all other advice. -/
theorem nativeSourceLiteralChallenge_terminal {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows) (init : V 0)
    (unretained : ∀ k, ℕ → V k →ₗ[ℝ] V k) (retained : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1))
    (selected : Fin windows.tagged.length) (mode : Fin windows.tagged.length → Option SourcePhysicalPhaseMode)
    (call : ∀ i, NativeSourceChallengeAdvice S κ L selected mode i →
      V (nativeSourceAttemptRank windows i.val) →ₗ[ℝ] V (nativeSourceAttemptRank windows (i.val+1)))
    (observe : V windows.before.length →ₗ[ℝ] ℝ) :
    let N := windows.tagged.length
    let K := windows.before.length
    let rank := nativeSourceAttemptRank windows
    let weight := nativeSourceChallengeAdviceWeight S κ L selected mode
    let result := nativeAttemptWindow (unretained K) windows.after
      (dependentChronologicalApply V init K (fun i => (retained i.val (windows.before.get i).2).comp
        (nativeAttemptWindow (unretained i.val) (windows.before.get i).1)))
    let emit (s : Sigma V) (tag : ℕ × Bool) : Sigma V :=
      if tag.2 then ⟨s.1+1,retained s.1 tag.1 s.2⟩ else ⟨s.1,unretained s.1 tag.1 s.2⟩
    let read (x : V (rank N)) := observe (cast (congrArg V (nativeSourceAttemptRank_final windows)) x)
    let e := nativeSourceChallengeAdviceEquiv S κ L selected mode
    (∀ (i : Fin N) (u : V (rank i.val)), emit ⟨rank i.val,u⟩ (windows.tagged.get i) =
      ⟨rank (i.val+1),(∑ a, weight i a • call i a) u⟩) →
    observe result = ∑ rest : NativeSourceUnchallengedAdvice S κ L selected mode,
      nativeSourceUnchallengedAdviceWeight S κ L selected mode *
        ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L *
          read (dependentChronologicalApply (fun k => V (rank k)) init N (fun i => call i (e.symm (rest,cipher) i))) := by
  intro N K rank weight result emit read e hCall
  let Advice := NativeSourceChallengeAdvice S κ L selected mode
  let final (a : ∀ i, Advice i) := read (dependentChronologicalApply (fun k => V (rank k)) init N (fun i => call i (a i)))
  have h := nativeSourceLiteralWindow_independentAdvice windows init unretained retained Advice weight call hCall
  calc
    _ = ∑ a : ∀ i, Advice i, (∏ i, weight i (a i)) * final a := by
      have hObs := congrArg observe h
      simpa only [map_sum,map_smul,smul_eq_mul,final,read] using hObs
    _ = _ := nativeSourceChallengeAdvice_split S κ L selected mode final

/-- The actual terminal reads the same original core after identifying
the equal final live ranks of the clock and retained windows. -/
theorem nativeSourceLabelObservable_cast {n k j : ℕ} (h : k = j)
    (effect : List (Qubits 9) → Matrix (Qubits n) (Qubits n) ℂ)
    (ρ : List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLabelObservable n j effect
      (cast (congrArg (fun u => List (Qubits 9) →₀
        Matrix (Qubits (nativeSourceWidth n u)) (Qubits (nativeSourceWidth n u)) ℂ) h) ρ) =
      nativeSourceLabelObservable n k effect ρ := by
  subst j
  rfl

end QSampVerif.HNTest.NativeLabel
