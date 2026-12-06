import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFrameSupport
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFourierTrapRead

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open HNTest.RSPMBQCSharedReplay HNTest.NativeMeasurement
open scoped Classical Matrix

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Density (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- A paired record contributes zero if either clear arm has vanished
on every admitted decoded graph outcome. -/
theorem selectedPairedOutput_zero_of_clear {P : Prover} {p : List MBQCCopyPlan} {S A O : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] {cap start : ℕ}
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0)
    (l b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Density P →ₗ[ℂ] (O → ℂ))
    (h : ∀ d : NativeFramedOutcomes r.width r.accepts 0 r.count,
      (nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d l u).clear = 0 ∨
      (nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d b v).clear = 0) :
    r.selectedPairedOutput hCols u v l b selected aux observe = 0 := by
  let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
  let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
  unfold selectedPairedOutput
  refine Finset.sum_eq_zero fun d _ => ?_
  refine (congrArg (_ • ·) (Finset.sum_eq_zero fun pad _ => ?_)).trans (smul_zero _)
  let left := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d l u
  let right := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d b v
  change observe pad (mbqcOriginalTerminalSelectedCoherentAt selected r.correction pad aux
    (r.matrix hCols left) (r.matrix hCols right) (left.clear ∘ E.symm) (right.clear ∘ E.symm)
    (F left.charge) (F right.charge)) = 0
  rcases h d with hl | hr
  · exact mbqcOriginalGraphSelectedRead_zero_left selected r.correction pad aux _ _ _ _ _ _
      (funext fun x => congrFun hl (E.symm x)) (observe pad)
  · exact mbqcOriginalGraphSelectedRead_zero_right selected r.correction pad aux _ _ _ _ _ _
      (funext fun x => congrFun hr (E.symm x)) (observe pad)

/-- In the literal paired Fourier sum, both frame tapes are supported
on the measured marked equatorial input clocks of their own arm. -/
theorem selectedPairedOutput_sum_supportedFrames {P : Prover} {p : List MBQCCopyPlan} {S A O : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] {cap start e₁ z₁ e₂ z₂ : ℕ}
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (eqL : Fin e₁ ↪ Inputs p) (cpL : Fin z₁ ↪ Inputs p) (eqR : Fin e₂ ↪ Inputs p) (cpR : Fin z₂ ↪ Inputs p)
    (K : Labels e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (L : Labels e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis p S 0 → ℂ) (ν : Labels e₁ z₁) (ω : Labels e₂ z₂)
    (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Density P →ₗ[ℂ] (O → ℂ)) :
    let u := mbqcOriginalRosterSourceFourierSide eqL cpL K ψ ν
    let v := mbqcOriginalRosterSourceFourierSide eqR cpR L φ ω
    let Frame := MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count
    let array := MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 r.count
    let Left := MBQCOriginalFourierChoice (fun j : Fin r.count => decide (j.val ∈ mbqcOriginalMarkedFrameClocks eqL))
    let Right := MBQCOriginalFourierChoice (fun j : Fin r.count => decide (j.val ∈ mbqcOriginalMarkedFrameClocks eqR))
    let value (l b : Frame) := r.selectedPairedOutput hCols u v l b selected aux observe
    (∑ l : Frame, ∑ b : Frame, value l b) =
      ∑ l : Left, ∑ b : Right, value (array l.val) (array b.val) := by
  intro u v Frame array Left Right value
  have hLeft (f : Fin r.count → Bool) (h : ∃ j, f j = true ∧ j.val ∉ mbqcOriginalMarkedFrameClocks eqL)
      (b : Frame) : value (array f) b = 0 := by
    apply r.selectedPairedOutput_zero_of_clear
    intro d
    exact Or.inl (mbqcOriginalSourceFourierFrame_clear_zero cap (fun i => p[i].choice.mode)
      (fun k => nativePacketProverStep P (start+k)) r.raw r.angle eqL cpL ν K ψ r.masks d f h)
  have hRight (f : Fin r.count → Bool) (h : ∃ j, f j = true ∧ j.val ∉ mbqcOriginalMarkedFrameClocks eqR)
      (b : Frame) : value b (array f) = 0 := by
    apply r.selectedPairedOutput_zero_of_clear
    intro d
    exact Or.inr (mbqcOriginalSourceFourierFrame_clear_zero cap (fun i => p[i].choice.mode)
      (fun k => nativePacketProverStep P (start+k)) r.raw r.angle eqR cpR ω L φ r.masks d f h)
  have h := mbqcOriginalMarkedFrameChoices_sum eqL (fun l : Frame => ∑ b : Frame, value l b)
    (fun f hf => Finset.sum_eq_zero fun b _ => hLeft f hf b)
  refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact mbqcOriginalMarkedFrameChoices_sum eqR (value (array l.val)) (fun f hf => hRight f hf (array l.val))

end QSampVerif.MBQCOriginalRankedGraphRecord
