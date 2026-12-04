import Theorems.Lem_QSampVerif_NativeSourceMarkedSlotDensity
import Theorems.Lem_QSampVerif_NativeSourceMarkedAuxiliaryAverage
import Theorems.Lem_QSampVerif_NativeSourceIndependentMarkedAdvice

set_option autoImplicit false
set_option maxRecDepth 11300
set_option maxHeartbeats 4000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeRetainedSecondTransform nativeSourceMarkedSideFirstDensity nativeSourceOriginalPacket oldSourceLabel

theorem nativeSourceMarkedReportDensity_phase {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right phase phase' : Bool) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (report label : Qubits 9) :
    nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ a r w report label =
      nativeSourceMarkedReportDensity k S κ L first next c f right phase' history ψ a r w report label := rfl

private theorem nativeSourceMarkedReportDensity_unforced {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right phase : Bool) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w w' : Qubits 19) (report label : Qubits 9)
    (hForce : f.1.1 = none) :
    nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ a r w report label =
      nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ a r w' report label := by
  simp only [nativeSourceMarkedReportDensity,nativeSourceMarkedReportInput,MarkedContinuationSetting.word,nativeMarkedContinuationWord,
    nativeMarkedMemoryWord,hForce,Option.elim_none]

private theorem nativeSourceAdviceReport_reindex {G C U D W T : Type*} [Fintype G] [Fintype C] [Fintype U]
    [Fintype D] [Fintype W] [AddCommMonoid T] [Module ℝ T]
    (c w : ℝ) (law : D → ℝ) (F : (G × C × U) → D → W → T) :
    (∑ d : D, law d • ∑ r : G × C × U, w • ∑ t : W, c • F r d t) =
      ∑ a : (G × C) × D × W, (c * law a.2.1 * w) • ∑ u : U, F (a.1.1,a.1.2,u) a.2.1 a.2.2 := by
  let e := Equiv.prodAssoc G C U
  calc
    _ = ∑ d : D, law d • ∑ cipher : G × C, ∑ u : U, w • ∑ t : W, c • F (cipher.1,cipher.2,u) d t := by
      apply Finset.sum_congr rfl
      intro d _
      apply congrArg (fun x : T => law d • x)
      rw [← e.sum_comp (fun r => w • ∑ t : W, c • F r d t),Fintype.sum_prod_type]
      rfl
    _ = ∑ cipher : G × C, ∑ d : D, ∑ t : W, (c * law d * w) • ∑ u : U, F (cipher.1,cipher.2,u) d t := by
      simp only [Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro cipher _
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro u _
      exact congrArg (fun z : ℝ => z • F (cipher.1,cipher.2,u) d t) (by ring)
    _ = _ := by
      symm
      exact (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _))

/-- The full original marked-slot operation under one independent
per-attempt advice draw, with both of its original raw words recorded. -/
noncomputable def nativeSourceMarkedDrawAverage {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) : NativeSourcePublicState n (k+1) :=
  let report := nativeSourceMarkedReportDensity k S κ L first next c f right false history ψ
  ∑ a : NativeSourceMarkedAdvice S κ L, nativeSourceMarkedAdviceWeight S κ L a •
    ∑ u : Qubits first.outW.length,
      let axes := f.1.1.elim c.axes (fun j => independentForcedAxes j a.2.1)
      let r : SourceRecord S κ L first := (a.1.1,a.1.2,u)
      let w := a.2.2 ∘ coreWire 19 1
      if markedReconstructsLabel (.paired f) then ∑ label : Qubits 9, report axes r w label label
      else report axes r w (fun _ => false) (preparationBits (oldSourceLabel S κ L first axes c.decode r))

/-- The original marked packet instrument followed by its literal
reserved raw response at the same chart cut. -/
noncomputable def nativeSourceMarkedCompletedSide {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9)
    (choose : List NativeSourcePublicRecord → NativeSourceChoice) (f : SourceDefectFamily) (right : Bool)
    (X : NativeSourcePublicState n k) : NativeSourcePublicState n (k+1) :=
  nativeRetainedSecondTransform k next anchor (nativeSourceMarkedSideFirstDensity k S κ L first next choose f right X)

/-- The retained positive marked channel uses exactly the original
per-slot independent advice law, with the reserved raw response still
recorded by its physical matrix at each measured report. -/
theorem nativeSourceMarkedSideRetained_adviceAverage {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let c := choose history
    nativeRetainedSecondTransform k next c.anchor
      (nativeSourceMarkedSideFirstDensity k S κ L first next choose f right
        (Finsupp.single history (Matrix.vecMulVec ψ (star ψ)))) =
      nativeSourceMarkedDrawAverage k S κ L first next c f right history ψ := by
  intro c
  let report := nativeSourceMarkedReportDensity k S κ L first next c f right false history ψ
  let branch (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) :=
    if markedReconstructsLabel (.paired f) then ∑ label : Qubits 9, report a r w label label
    else report a r w (fun _ => false) (preparationBits (oldSourceLabel S κ L first a c.decode r))
  let read (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) :=
    nativeSourceCipherWeight S κ L • branch a r w
  have hUnforced (hf : f.1.1 = none) (r : SourceRecord S κ L first) (w : Qubits 19) :
      read c.axes r w = read c.axes r (fun _ => false) := by
    have h (v l : Qubits 9) : report c.axes r w v l = report c.axes r (fun _ => false) v l :=
      nativeSourceMarkedReportDensity_unforced k S κ L first next c f right false history ψ c.axes r w _ v l hf
    simp only [read,branch,h]
  have hWindow := nativeSourceMarkedSideRetained_reportDensity k S κ L first next choose f right false history ψ
  have hAux := nativeSourceMarkedRecordFold_auxiliary_average f.1.1 c.axes read hUnforced
  have hJoint := nativeSourceAdviceReport_reindex (nativeSourceCipherWeight S κ L) ((2 : ℝ)^20)⁻¹ sourceDiagnosticExactLaw
    (fun r (d : Fin 8 → Axis) (w : Qubits 20) =>
      branch (f.1.1.elim c.axes (fun j => independentForcedAxes j d)) r (w ∘ coreWire 19 1))
  exact hWindow.trans (hAux.trans hJoint)

theorem nativeSourceMarkedCompletedSide_adviceAverage {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let c := choose history
    nativeSourceMarkedCompletedSide k S κ L first next c.anchor choose f right
      (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
      nativeSourceMarkedDrawAverage k S κ L first next c f right history ψ := by
  intro c
  exact nativeSourceMarkedSideRetained_adviceAverage (n := n) k S κ L first next choose f right history ψ

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
