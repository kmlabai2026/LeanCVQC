import Theorems.Lem_QSampVerif_NativeSourceChallengeSlot
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity
import Theorems.Lem_QSampVerif_NativeSourceSelectedPhaseAverage

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Reindexing the scratch tape changes neither the live label
density map nor the physical gate count. -/
theorem NativeSourceLoggedCall.withTapeWidth_labelStep {a b tape tape' : ℕ} (T : NativeSourceLoggedCall a b tape)
    (e : tape = tape') :
    (T.withTapeWidth e).labelStep = T.labelStep := by
  subst tape'
  rfl

theorem NativeSourceLoggedCall.withTapeWidth_numInstr {a b tape tape' : ℕ} (T : NativeSourceLoggedCall a b tape)
    (e : tape = tape') :
    numInstr (T.withTapeWidth e).call.circuit = numInstr T.call.circuit := by
  subst tape'
  rfl

theorem NativeSourceLoggedCall.withOutputWidth_numInstr {a b b' tape : ℕ} (T : NativeSourceLoggedCall a b tape)
    (e : b = b') :
    numInstr (T.withOutputWidth e).call.circuit = numInstr T.call.circuit := by
  subst b'
  rfl

/-- The selected comparison word has the exact original local cipher
average at the reserved reply, on the configured physical tape slice. -/
theorem nativeSourceSelectedClockCall_labelPaths {n tape : ℕ}
    (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (q : Question 9)
    (axes : SourceAxisRequest) (word : PublicSourceResidualWord) (work : ℕ)
    (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = tape)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := word.circuit (nativeSourceWidth n k) axes
    let K := nativeSourceWordKetStep k S κ L first next anchor axes word q
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    let T (a : RSPAttemptCipherCoins S κ L) :=
      nativeSourceSelectedClockCall first next (nativeSourceSelectedMessage S κ L q a) anchor w work rfl hTape
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).labelStep x := by
  intro w K x T
  have hPoint := nativeSourceSelectedWord_loggedPaths k S κ L first next anchor q axes word work history ψ
  have hMap (a : RSPAttemptCipherCoins S κ L) : (T a).labelStep =
      (nativeSourceRetainedWordLoggedCall first next (nativeSourceSelectedMessage S κ L q a) anchor w work).labelStep := by
    subst tape
    rfl
  exact hPoint.trans (Finset.sum_congr rfl fun a _ =>
    congrArg (fun C => nativeSourceCipherWeight S κ L • C x) (hMap a).symm)

end QSampVerif.HNTest.NativeLabel
