import Theorems.Lem_QSampVerif_ProtocolNativeGraphGuardedFourier
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphPaths
import Theorems.Lem_QSampVerif_ProtocolNativeGraphPositiveContinuation

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 14000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open HNTest.RSPMBQCSharedReplay HNTest.NativeMeasurement
open scoped Matrix Classical

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

namespace MBQCOriginalRankedGraphRecord

variable {P : Prover} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

/-- The literal public data at an original Fourier term. The raw
outcomes, angle tape, measured Pauli tape and terminal correction
are the ones from the same original physical graph path. -/
def ofLiteralPath (edge : Path P start (mbqcPlanEdgeRounds p))
    (terminal : Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum)
    (f : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts p S cap
      (fun i => p[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds p))
    (τ : Rows p → ZMod 4) (frame : ℕ → Bool)
    (q : FutureUseMasks (fun j => (mbqcOriginalRosterCuts p S cap
      (fun i => p[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).width) 0 (mbqcPlanEdgeRounds p)) :
    MBQCOriginalRankedGraphRecord P p S cap start :=
  (⟨fun _ _ => false,f,fun _ => (0,0),frame,terminal,τ⟩ :
    MBQCOriginalRankedGraphRecord P p S cap start).onPath edge q terminal

/-- The original terminal selected cross output at a single public
record. The actual admitted private graph replies and selected pads
remain shared between its two coherent frame tapes. -/
def selectedPairedOutput {A O : Type*} [Fintype A]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0)
    (l b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count)
    (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) : O → ℂ :=
  let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
  let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
  ∑ d : NativeFramedOutcomes r.width r.accepts 0 r.count,
    (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ a : A → ZMod 2 × ZMod 2,
      let left := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d l u
      let right := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d b v
      observe a (mbqcOriginalTerminalSelectedCoherentAt selected r.correction a aux
        (r.matrix hCols left) (r.matrix hCols right) (left.clear ∘ E.symm) (right.clear ∘ E.symm)
        (F left.charge) (F right.charge))

/-- On the main diagonal of the literal paired expression, the row
is exactly the positive continuation used in the ranked high bound. -/
theorem selectedPairedOutput_diag {A O : Type*} [Fintype A] [Fintype O] [DecidableEq O]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) :
    r.selectedPairedOutput hCols u u r.frames r.frames selected aux observe =
      r.selectedPositiveOutput hCols u selected aux observe := rfl

/-- Fix one complete original Fourier tape in the physical graph
record used by the positive ranked reference bound. -/
def withFrameTape (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count) : MBQCOriginalRankedGraphRecord P p S cap start :=
  {r with frame := MBQCOriginalCopyChoices.table (fun _ => false) 0 r.count b}

theorem withFrameTape_frames (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count) : (r.withFrameTape b).frames = b :=
  MBQCOriginalCopyChoices.ofFunction_table (fun _ => false) 0 r.count b

/-- The literal same-frame diagonal is exactly the admitted positive
output at that recorded Fourier tape. -/
theorem selectedPairedOutput_diagonalFrame {A O : Type*} [Fintype A] [Fintype O] [DecidableEq O]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count)
    (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) :
    r.selectedPairedOutput hCols u u b b selected aux observe =
      (r.withFrameTape b).selectedPositiveOutput hCols u selected aux observe := by
  rw [← (r.withFrameTape b).selectedPairedOutput_diag,withFrameTape_frames]
  rfl

private theorem terminalPaired_clock {n j k : ℕ} {A O : Type*} [Fintype A]
    (h : j = k) (hj : mbqcPlanEdgeRounds p ≤ j) (hk : mbqcPlanEdgeRounds p ≤ k)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide n p S j) (K : Matrix (Qubits n) (Qubits n) ℂ)
    (selected : A ↪ Rows p) (aux : Matrix S S ℂ) (τ : Rows p → ZMod 4) (a : A → ZMod 2 × ZMod 2)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] (O → ℂ)) :
    let T := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide n p S) h)
    let eval (t : ℕ) (ht : mbqcPlanEdgeRounds p ≤ t)
        (u v : MBQCOriginalRosterCoherentSide n p S t) :=
      let E := mbqcOriginalRosterTerminalFlatEquiv p S ht hCols
      let F := mbqcOriginalRosterTerminalFlatCharacters p ht hCols
      let outer (w : MBQCOriginalRosterCoherentSide n p S t) :=
        (K * w.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
      read (mbqcOriginalTerminalSelectedCoherentAt selected τ a aux (outer u) (outer v)
        (u.clear ∘ E.symm) (v.clear ∘ E.symm) (F u.charge) (F v.charge))
    eval j hj u v = eval k hk (T u) (T v) := by
  subst k
  rfl

/-- Replace the raw Fourier RHS at fixed public angle, Pauli and
terminal correction by the same recorded row used for ranked
exception bounds. Each original raw reply and decoded row is kept. -/
theorem selectedPairedOutput_literal {A O : Type*} [Fintype A]
    (edge : Path P start (mbqcPlanEdgeRounds p))
    (terminal : Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) :
    let e := mbqcPlanEdgeRounds p
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p S cap mode step
    let m (j : ℕ) := (D j).width
    let accept (j : ℕ) := (D j).accept
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e edge [])
    ∀ (f : MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e)
      (τ : Rows p → ZMod 4) (q : FutureUseMasks m 0 e)
      (l b : MBQCOriginalCopyChoices (fun _ => Bool) 0 e),
    let r := ofLiteralPath (P := P) (p := p) (S := S) (cap := cap) edge terminal f τ (fun _ => false) q
    let angle := mbqcOriginalRosterAngles D (mbqcOriginalRosterCuts_defaultAngle p S cap mode step) 0 e f
    let advance := mbqcOriginalRosterCoherentAdvance p cap mode step raw angle
    let hEnd := (physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)
    let T := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n p S) hEnd)
    let E := mbqcOriginalRosterTerminalFlatEquiv p S (k := e) le_rfl hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters p (k := e) le_rfl hCols
    let outer (w : MBQCOriginalRosterCoherentSide P.n p S e) :=
      (mbqcOriginalRosterTerminalOperator P p S cap start mode raw terminal f τ * w.cipher.submatrix id E.symm) *
        mbqcOriginalTerminalBankUndo τ
    (∑ d : NativeFramedOutcomes m accept 0 e,
      (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ a : A → ZMod 2 × ZMod 2,
        let left := T (nativeOriginalCoherentSidePath m accept advance 0 e q d l u)
        let right := T (nativeOriginalCoherentSidePath m accept advance 0 e q d b v)
        observe a (mbqcOriginalTerminalSelectedCoherentAt selected τ a aux (outer left) (outer right)
          (left.clear ∘ E.symm) (right.clear ∘ E.symm) (F left.charge) (F right.charge))) =
      r.selectedPairedOutput hCols u v l b selected aux observe := by
  intro e mode step D m accept raw f τ q l b r angle advance hEnd T E F outer
  have hRaw : r.raw = raw := onPath_raw _ edge q terminal
  have hMask : r.masks = q := onPath_pauli _ edge q terminal
  have hAdvance : r.advance = advance := by
    change mbqcOriginalRosterCoherentAdvance p cap mode step r.raw angle = _
    rw [hRaw]
  have hResponse : r.response = mbqcOriginalRosterTerminalOperator P p S cap start mode raw terminal f τ := by
    change mbqcOriginalRosterTerminalOperator P p S cap start mode r.raw terminal f τ = _
    rw [hRaw]
  unfold selectedPairedOutput
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro a _
  simp only [matrix,hAdvance,hMask,hResponse]
  symm
  exact terminalPaired_clock hEnd r.last_ge le_rfl hCols _ _ _ selected aux τ a (observe a)

end MBQCOriginalRankedGraphRecord

end

end QSampVerif

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × (Fin (mbqcPlanVertices p) → Bool)
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

private theorem correctionAverage_comm {I J Y : Type*} [Fintype I] [Fintype J]
    [AddCommMonoid Y] [Module ℂ Y] (c : ℂ) (val : I → J → Y) :
    (∑ i, c • ∑ j, val i j) = c • ∑ j, ∑ i, val i j := by
  rw [← Finset.smul_sum,Finset.sum_comm]

/-- The guarded original seed Fourier expansion uses the exact
recorded rows of the ranked graph tail. The same actual terminal
observer is applied to every selected-pad pair at the original
Bell reply, graph path and terminal path. -/
theorem originalGraphSeedFourier_guarded_onRecords {A O : Type*} [Fintype A]
    {e₁ z₁ e₂ z₂ : ℕ} (P : Prover) (p : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (front : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (edge : Path P start (mbqcPlanEdgeRounds p))
    (terminal : Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum)
    (aux : Matrix S S ℂ) (bellK : Den P)
    (E : Fin e₁ ↪ Inputs p) (C : Fin z₁ ↪ Inputs p) (F : Fin e₂ ↪ Inputs p) (D' : Fin z₂ ↪ Inputs p)
    (K : Labels e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (L : Labels e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis p S 0 → ℂ) (selected : A ↪ Rows p)
    (read : Seed p → Den P →ₗ[ℂ] (O → ℂ)) (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (allow : Seed p → Prop) (allowL : Labels e₁ z₁ → Prop) (allowR : Labels e₂ z₂ → Prop) :
    let book (s : Seed p) := (mbqcOriginalRosterInputKeysEquiv p).symm s.1
    let labelL s := mbqcOriginalRosterSourceDescriptions E C (book s)
    let labelR s := mbqcOriginalRosterSourceDescriptions F D' (book s)
    (∀ s, allowL (labelL s) ↔ allow s) → (∀ s, allowR (labelR s) ↔ allow s) →
    let K' ν := if allowL ν then bellK * K ν else 0
    let L' ν := if allowR ν then bellK * L ν else 0
    let left s : MBQCOriginalRosterCoherentSide P.n p S 0 := ⟨bellK * K (labelL s),ψ,fun _ _ => (0,0)⟩
    let right s : MBQCOriginalRosterCoherentSide P.n p S 0 := ⟨bellK * L (labelR s),φ,fun _ _ => (0,0)⟩
    let e := mbqcPlanEdgeRounds p
    let cap := front.msgBound x
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p S cap mode step
    let m (j : ℕ) := (D j).width
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let Frames := MBQCOriginalCopyChoices (fun _ => Bool) 0 e
    let pad (s : Seed p) := mbqcOriginalRosterSeedTerminalPads P p S front x start hCols edge s ∘ selected
    let pass (s : Seed p) :=
      validateCopies p 0 (List.ofFn s.1) (List.ofFn s.2) front x
        (originalGraphSeedHistory P p front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)) = true
    (∀ seed, pass seed → observe (pad seed) = read seed) →
    let G := mbqcOriginalRosterSourceFourierSide E C K' ψ
    let H := mbqcOriginalRosterSourceFourierSide F D' L' φ
    (Fintype.card (Seed p) : ℂ)⁻¹ • (∑ s : Seed p, if allow s then
      read s (mbqcOriginalRosterSeedCoherentDensity P p S front x start edge terminal aux (left s) (right s) s)
      else 0) =
    ∑ ν : Labels e₁ z₁, ∑ μ : Labels e₂ z₂,
      (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
        ∑ q : FutureUseMasks m 0 e, ∑ l : Frames, ∑ b : Frames,
          (Fintype.card (Rows p → ZMod 4) : ℂ)⁻¹ • ∑ τ : Rows p → ZMod 4,
            let r := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := S) (cap := cap)
              edge terminal f τ (fun _ => false) q
            r.selectedPairedOutput hCols (G ν) (H μ) l b selected aux observe := by
  intro book labelL labelR hAllowL hAllowR K' L' left right e cap mode step D m Public Frames pad pass hRead G H
  refine (originalGraphSeedFourier_guarded P p S front x start hCols edge terminal aux bellK
    E C F D' K L ψ φ selected read observe allow allowL allowR hAllowL hAllowR hRead).trans ?_
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [correctionAverage_comm]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact MBQCOriginalRankedGraphRecord.selectedPairedOutput_literal (cap := cap) edge terminal hCols
    (G ν) (H μ) selected aux observe f τ q l b

end

end QSampVerif.HNTest.NativeMeasurement
