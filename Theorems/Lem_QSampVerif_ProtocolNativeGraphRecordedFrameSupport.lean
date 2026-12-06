import Theorems.Lem_QSampVerif_ProtocolNativeGraphBellRecordedMean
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


namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord RSPMBQCSharedReplay Distillation CCZInjection
open scoped Classical Matrix

private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Density (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

private theorem recordedFrames_moveAverage {F I Y : Type*} [Fintype F] [Fintype I]
    [AddCommMonoid Y] [Module ℂ Y] (c : ℂ) (v : I → F → F → Y) :
    (∑ f : F, ∑ g : F, c • ∑ i, v i f g) = c • ∑ i, ∑ f : F, ∑ g : F, v i f g := by
  simp only [← Finset.smul_sum]
  apply congrArg (c • ·)
  calc
    (∑ f : F, ∑ g : F, ∑ i : I, v i f g) = ∑ f : F, ∑ i : I, ∑ g : F, v i f g :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The original accepted recorded graph output admits the two
physical supported frame tapes in every Bell and terminal cell.
Both original public angle and terminal phase means remain normalized. -/
theorem protocolNativeGraphOriginalRecordedOutput_supportedFrames {A O R B I T : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {e₁ z₁ e₂ z₂ : ℕ} (front : ClassicalVerifier) (P : Prover) (x : Str)
    (stop cap r : ℕ) [NeZero r] (p : List MBQCCopyPlan) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (priorLog : RSPAttemptLog) (E : MBQCOriginalRosterBasis p R 0 ≃ B × R) (ψ φ : B → ℂ)
    (U : Matrix R T ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ Inputs p) (comp₁ : Fin z₁ ↪ Inputs p)
    (equator₂ : Fin e₂ ↪ Inputs p) (comp₂ : Fin z₂ ↪ Inputs p)
    (K : Labels e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (L : Labels e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (selected : A ↪ Rows p) (allowL : Labels e₁ z₁ → Prop) (allowR : Labels e₂ z₂ → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds p) →
      Path P (stop+1+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum →
      (A → ZMod 2 × ZMod 2) → Density P →ₗ[ℂ] (O → ℂ)) :
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds p
    let t := (mbqcOriginalTerminalSizes p).sum
    let clearL (j : T) (u : MBQCOriginalRosterBasis p R 0) := ψ (E u).1 * U (E u).2 j
    let clearR (j : T) (u : MBQCOriginalRosterBasis p R 0) := φ (E u).1 * U (E u).2 j
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p R (front.msgBound x) mode step
    let width (j : ℕ) := (D j).width
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let Frames := MBQCOriginalCopyChoices (fun _ => Bool) 0 e
    let Path₁ := Path P start e
    let Path₂ := Path P (start+e) t
    let left (a : Outcome bell) (i : I) ν := if allowL ν then responseKraus bell msg a * K ν i else 0
    let right (a : Outcome bell) (i : I) ν := if allowR ν then responseKraus bell msg a * L ν i else 0
    let G (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ (left a i) (clearL j)
    let H (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ (right a i) (clearR j)

    let F₁ := MBQCOriginalFourierChoice (fun j : Fin e => decide (j.val ∈ mbqcOriginalMarkedFrameClocks equator₁))
    let F₂ := MBQCOriginalFourierChoice (fun j : Fin e => decide (j.val ∈ mbqcOriginalMarkedFrameClocks equator₂))
    let array := MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 e
    protocolNativeGraphOriginalRecordedOutput front P x stop cap r p hCols priorLog E ψ φ U aux
      equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe =
    ∑ a : Outcome bell, if rspTagReplyAccepted r priorLog ((reply bell a).take cap) then
      ∑ i : I, ∑ j : T, ∑ edge : Path₁, ∑ terminal : Path₂, ∑ ν : Labels e₁ z₁, ∑ ω : Labels e₂ z₂,
        (Fintype.card Public : ℂ)⁻¹ • ∑ angles : Public,
          ∑ q : FutureUseMasks width 0 e,
            (Fintype.card (Rows p → ZMod 4) : ℂ)⁻¹ • ∑ τ : Rows p → ZMod 4,
              ∑ f : F₁, ∑ g : F₂,
                let record := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := R) (cap := front.msgBound x)
                  edge terminal angles τ (fun _ => false) q
                record.selectedPairedOutput hCols (G a i j ν) (H a i j ω) (array f.val) (array g.val)
                  selected aux (observe a edge terminal)
      else 0 := by
  intro bell msg start e t clearL clearR mode step D width Public Frames Path₁ Path₂ left right G H F₁ F₂ array
  unfold protocolNativeGraphOriginalRecordedOutput
  refine Finset.sum_congr rfl fun a _ => ?_
  let pass := rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true
  refine if_congr (Iff.refl pass) ?_ rfl
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun edge _ => Finset.sum_congr rfl fun terminal _ =>
    Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ω _ => ?_
  apply congrArg ((Fintype.card Public : ℂ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun angles _ => Finset.sum_congr rfl fun q _ => ?_
  let record (τ : Rows p → ZMod 4) := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := R)
    (cap := front.msgBound x) edge terminal angles τ (fun _ => false) q
  let value (τ : Rows p → ZMod 4) (f g : Frames) :=
    (record τ).selectedPairedOutput hCols (G a i j ν) (H a i j ω) f g selected aux (observe a edge terminal)
  let avg := (Fintype.card (Rows p → ZMod 4) : ℂ)⁻¹
  change (∑ f : Frames, ∑ g : Frames, avg • ∑ τ, value τ f g) = _
  refine (recordedFrames_moveAverage avg value).trans ?_
  apply congrArg (avg • ·)
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact (record τ).selectedPairedOutput_sum_supportedFrames hCols equator₁ comp₁ equator₂ comp₂
    (left a i) (right a i) (clearL j) (clearR j) ν ω selected aux (observe a edge terminal)

end QSampVerif.HNTest.NativeMeasurement
