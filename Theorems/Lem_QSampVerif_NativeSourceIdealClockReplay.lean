import Theorems.Lem_QSampVerif_NativeSourceRetainedWordMatrix
import Theorems.Lem_QSampVerif_NativeSourceIdealClockDensity
import Theorems.Lem_QSampVerif_NativeSourceOrdinaryLoggedCalls

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeSourceOriginalPacket nativeMarkedSecondLinear nativeCompleteSourceCall

private theorem sourceIdealClock_projectedDraw {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (work : ℕ)
    (a : RSPAttemptCipherCoins S κ L) (q : IdealTwirlCoins) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let T := nativeSourceIdealClockCall S κ L first next c.anchor c.axes c.reference work (a,q)
    nativeSourceLabelDensity n (k+1) (nativeSourceIdealFixedDensity k S κ L first next c history ψ a q) =
      T.labelStep (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))) := by
  intro T
  let n' := nativeSourceWidth n k
  let R := Qubits first.outW.length × Qubits 9 × Qubits next.outW.length
  let labels := nativeSourceLabels history
  let word := nativeIdealTwirlWord n' q ++ reconstructionCircuit (retainedLabelLayout n') c.axes
  let msg := nativeSourceSelectedMessage S κ L c.reference a
  let log (r : R) := history ++ [nativeSourceIdealFixedRawRecord S κ L first c r.2.1 (a.1,a.2,r.1) (List.ofFn r.2.2)]
  let before (r : R) := nativeSourceIdealRecordedWord S κ L first next c.anchor c.axes c.reference (a.1,a.2,r.1) q r.2.1 ψ
  let reserve (r : R) := nativeMarkedSecondLinear next c.anchor [] r.2.2
  let physical (r : R) : QState (nativeSourceWidth n (k+1)) := nativeSourceRetainedWordKet first next msg c.anchor word ψ r.1 r.2.1 r.2.2
  let ket (r : R) : QState (nativeSourceWidth n (k+1)) := (reserve r).toMatrix' *ᵥ before r
  have hProject := nativeSourceIdealProjectedRows (n := n) (k := k+1) log ket
  have hPhysical := nativeSourceRetainedWordLoggedCall_density first next msg c.anchor word work labels ψ
  refine hProject.trans ((Finset.sum_congr rfl ?_).trans hPhysical.symm)
  intro r _
  let u : SourceRecord S κ L first := (a.1,a.2,r.1)
  let key := labels++[r.2.1]
  have hKey : nativeSourceLabels (log r) = key := nativeSourceIdealRawRecord_label S κ L first c u r.2.1 (List.ofFn r.2.2) history
  let prepared (msg' : Str) := nativeSourceRetainedWordPreparedKet first next msg' c.anchor word ψ r.1 r.2.1
  have hBefore : prepared msg = before r := congrArg prepared (nativeSourceSelectedMessage_eq_original S κ L first c.reference a r.1)
  have hRaw : physical r = nativeMarkedReservedMatrix next c.anchor [] r.2.2 *ᵥ prepared msg :=
    nativeSourceRetainedWordKet_matrix first next msg c.anchor word ψ r.1 r.2.1 r.2.2 (prepared msg) rfl
  have hMatrix : physical r = (reserve r).toMatrix' *ᵥ prepared msg := hRaw
  have hKet : physical r = ket r := hMatrix.trans (congrArg ((reserve r).toMatrix' *ᵥ ·) hBefore)
  exact congrArg₂ (fun h ket => Finsupp.single h (Matrix.vecMulVec ket (star ket))) hKey hKet.symm

private theorem sourceIdealClock_projectedCase {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (work : ℕ)
    (a : RSPAttemptCipherCoins S κ L) (q : IdealTwirlCoins) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) (T : NativeSourceLabelState n k →ₗ[ℝ] NativeSourceLabelState n (k+1))
    (hT : T = (nativeSourceIdealClockCall S κ L first next c.anchor c.axes c.reference work (a,q)).labelStep) :
    nativeSourceLabelDensity n (k+1) (nativeSourceIdealFixedDensity k S κ L first next c history ψ a q) =
      T (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))) := by
  let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
  exact (sourceIdealClock_projectedDraw k S κ L first next c work a q history ψ).trans
    (congrArg (fun F => F x) hT.symm)

/-- The actual compiled ideal clock call implements its exact original
weighted label density on a pure history. -/
theorem nativeSourceIdealClock_exact {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (j : ℕ) → RoundStep (nativeSourceWidth n j))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (work : ℕ) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (hIdeal : (choose k history).ideal = true)
    (T : NativeSourceRetainedAdvice S κ L (.inl false) → NativeSourceLabelState n k →ₗ[ℝ] NativeSourceLabelState n (k+1))
:
    let c := choose k history
    (∀ a, T a = (nativeSourceIdealClockCall S κ L (first k) (next k) c.anchor c.axes c.reference work a).labelStep) →
    let K := nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k)
    let B := nativeSourceSecondKetStep k (next k) c.anchor
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (B (K (Finsupp.single (history,ψ) 1))) =
      ∑ a : NativeSourceRetainedAdvice S κ L (.inl false),
        nativeSourceRetainedAdviceWeight S κ L (.inl false) • (T a) x := by
  intro c hT K B x
  have hProject (a : RSPAttemptCipherCoins S κ L) (q : IdealTwirlCoins) :=
    sourceIdealClock_projectedCase k S κ L (first k) (next k) c work a q history ψ (T (a,q)) (hT (a,q))
  exact nativeSourceIdealClockCall_ofProjectedDraws (n := n) k S κ L first next choose history ψ hIdeal T hProject

/-- The original ideal call uses one fixed local circuit family across
all prior histories of the same original preparation choice. -/
theorem nativeSourceIdealClock_replay_onStage {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (j : ℕ) → RoundStep (nativeSourceWidth n j))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (c : NativeSourceChoice)
    (hChoice : ∀ history, choose k history = c) (hIdeal : ∀ history, (choose k history).ideal = true)
    (work : ℕ) :
    let T := nativeSourceIdealClockCall S κ L (first k) (next k) c.anchor c.axes c.reference work
    let K := (nativeSourceSecondKetStep (n := n) k (next k) c.anchor).comp
      (nativeSourcePreparationKetStep (n := n) k S κ L (first k) (next k) (choose k))
    ∀ (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)),
      nativeSourceLabelKetDensity n (k+1) (K (Finsupp.single (history,ψ) 1)) =
        ∑ a : NativeSourceRetainedAdvice S κ L (.inl false), nativeSourceRetainedAdviceWeight S κ L (.inl false) •
          (T a).labelStep (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))) := by
  intro T K history ψ
  let run (c' : NativeSourceChoice) (a : NativeSourceRetainedAdvice S κ L (.inl false)) :=
    (nativeSourceIdealClockCall S κ L (first k) (next k) c'.anchor c'.axes c'.reference work a).labelStep
  have hDensity (a : NativeSourceRetainedAdvice S κ L (.inl false)) :
      (T a).labelStep = run (choose k history) a := congrArg (run · a) (hChoice history).symm
  let initial : NativeSourceKetHistory n k := Finsupp.single (history,ψ) 1
  let prepare := nativeSourcePreparationKetStep (n := n) k S κ L (first k) (next k) (choose k)
  let read (a : Fin 9) := nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep (n := n) k (next k) a (prepare initial))
  have hAnchor : c.anchor = (choose k history).anchor := congrArg NativeSourceChoice.anchor (hChoice history).symm
  have hReplay := nativeSourceIdealClock_exact (n := n) k S κ L first next choose work history ψ (hIdeal history)
    (fun a => (T a).labelStep) hDensity
  exact (congrArg read hAnchor).trans hReplay

end QSampVerif.HNTest.NativeLabel
