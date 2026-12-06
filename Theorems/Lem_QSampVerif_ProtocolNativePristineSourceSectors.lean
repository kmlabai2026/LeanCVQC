import Theorems.Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeFixedTranscript
open NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- The independent marked answer words and the original majority flag
partition the literal signed source readout. Each summand still sees
the complete original retained log and its coherent density. -/
theorem nativeSourceCanonicalPristineLowReadout_answers_majority {S : QFHEScheme} {B : Type*}
    [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N B) :
    let majority := nativeSourceCanonicalMajority (S := S) P p N
    let answers := nativeSourceCanonicalMarkedAnswers (S := S) P p N hK T
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read =
      ∑ b : Bool, ∑ word : ↥T → Qubits 9,
        nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
          (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
            if (majority pick marks hFull modes hMarked path hKeep s a log ρ,
                answers pick marks hFull modes hMarked path hKeep s a log ρ) = (b,word)
            then read pick marks hFull modes hMarked path hKeep s a log ρ else 0) := by
  intro majority answers
  let classify : NativeSourceCanonicalBranchReader (S := S) P p N (Bool × (↥T → Qubits 9)) :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      (majority pick marks hFull modes hMarked path hKeep s a log ρ,
        answers pick marks hFull modes hMarked path hKeep s a log ρ)
  have h := nativeSourceCanonicalPristineLowReadout_split P p N hK setupCoins cipher reference anchor t T f classify read
  rw [Fintype.sum_prod_type] at h
  exact h

end QSampVerif.HNTest.NativeMeasurement
