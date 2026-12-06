import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphTerminalGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterSelectedMass
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapBank
import Theorems.Lem_QSampVerif_NativeMBQCOriginalScheduledPlainInput
import Theorems.Lem_QSampVerif_NativeMBQCOriginalPauliSupportGeometry

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 13500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open HNTest.RSPMBQCSharedReplay
open scoped Matrix Classical

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev W := NativeMeasuredWord

private theorem publicPauliLetter_cast {m n u v : ℕ} (h : m = n) (a : m = u) (b : n = v)
    (g : u = v) (x : W u) :
    cast (congrArg W h) ((Equiv.cast (congrArg W a)).symm x) =
      (Equiv.cast (congrArg W b)).symm (cast (congrArg W g) x) := by
  subst n u v
  rfl

private theorem padTape_cast {m m' : ℕ → ℕ} (h : m = m')
    (label : ∀ j, W (m j) × W (m j)) (label' : ∀ j, W (m' j) × W (m' j))
    (hLabel : ∀ j, (cast (congrArg W (congrFun h j)) (label j).1,
      cast (congrArg W (congrFun h j)) (label j).2) = label' j) (k count : ℕ) :
    cast (congrArg (fun m => FutureUseMasks m k count) h) (MBQCOriginalCopyChoices.padTape label k count) =
      MBQCOriginalCopyChoices.padTape label' k count := by
  subst m'
  have he : label = label' := funext fun j => (Prod.eta _).symm.trans (hLabel j)
  subst label'
  rfl

/-- Public Pauli transport at matching physical widths gives exactly
the same finite native Pauli tape after casting to the second roster. -/
theorem mbqcOriginalRosterPublicPauliLift_geometry {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cap : ℕ) (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n)
    (pauli : ∀ j, W (mbqcOriginalRosterGraphWidth p j) × W (mbqcOriginalRosterGraphWidth p j)) (k count : ℕ) :
    let m j := (mbqcOriginalRosterCuts p S cap mp step j).width
    let m' j := (mbqcOriginalRosterCuts q S cap mq step j).width
    let hW : m = m' := funext (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap mp mq step)
    let a := mbqcOriginalRosterPublicPauliLift (S := S) p cap mp step pauli
    let b := mbqcOriginalRosterPublicPauliLift (S := S) q cap mq step (mbqcOriginalRosterGeometryPauli h pauli)
    cast (congrArg (fun m => FutureUseMasks m k count) hW) (MBQCOriginalCopyChoices.padTape a k count) =
      MBQCOriginalCopyChoices.padTape b k count := by
  intro m m' hW a b
  refine padTape_cast hW a b ?_ k count
  intro j
  let aW := mbqcOriginalRosterCuts_public_width p S cap mp step j
  let bW := mbqcOriginalRosterCuts_public_width q S cap mq step j
  let hG := congrFun (mbqcOriginalRosterGraphWidth_geometry h) j
  exact congrArg₂ Prod.mk (publicPauliLetter_cast (congrFun hW j) aW bW hG (pauli j).1)
    (publicPauliLetter_cast (congrFun hW j) aW bW hG (pauli j).2)

/-- The public raw, angle, Pauli and terminal response data at the
physical original preparation cut. Private decoded graph replies
and retained resource pads remain separate in the selected trace. -/
structure MBQCOriginalRankedGraphRecord (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap start : ℕ) where
  raw : ∀ j, Qubits (nativePacketProverStep P (start+j)).outW.length
  angles : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts plans S cap
    (fun i => plans[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds plans)
  pauli : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)
  frame : ℕ → Bool
  terminal : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum
  correction : Rows plans → ZMod 4

namespace MBQCOriginalRankedGraphRecord

variable {P : Prover} {p q : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

private abbrev mode (p : List MBQCCopyPlan) (i : Fin p.length) := p[i].choice.mode
private abbrev step (P : Prover) (start : ℕ) (j : ℕ) := nativePacketProverStep P (start+j)

abbrev cut (_ : MBQCOriginalRankedGraphRecord P p S cap start) :=
  mbqcOriginalRosterCuts p S cap (mode p) (step P start)

abbrev width (r : MBQCOriginalRankedGraphRecord P p S cap start) (j : ℕ) := (r.cut j).width

abbrev accepts (r : MBQCOriginalRankedGraphRecord P p S cap start) (j : ℕ) := (r.cut j).accept

abbrev count (_ : MBQCOriginalRankedGraphRecord P p S cap start) := mbqcPlanEdgeRounds p

abbrev last (r : MBQCOriginalRankedGraphRecord P p S cap start) := physicalReadPathEnd 0 r.count

theorem last_ge (r : MBQCOriginalRankedGraphRecord P p S cap start) : mbqcPlanEdgeRounds p ≤ r.last := by
  simp only [last,count,physicalReadPathEnd_eq_add,Nat.zero_add,le_refl]

def angle (r : MBQCOriginalRankedGraphRecord P p S cap start) :=
  mbqcOriginalRosterAngles r.cut (mbqcOriginalRosterCuts_defaultAngle p S cap (mode p) (step P start)) 0 r.count r.angles

def label (r : MBQCOriginalRankedGraphRecord P p S cap start) :=
  mbqcOriginalRosterPublicPauliLift (S := S) p cap (mode p) (step P start) r.pauli

def masks (r : MBQCOriginalRankedGraphRecord P p S cap start) :=
  MBQCOriginalCopyChoices.padTape r.label 0 r.count

def frames (r : MBQCOriginalRankedGraphRecord P p S cap start) :=
  MBQCOriginalCopyChoices.ofFunction r.frame 0 r.count

def advance (r : MBQCOriginalRankedGraphRecord P p S cap start) :=
  mbqcOriginalRosterCoherentAdvance p cap (mode p) (step P start) r.raw r.angle

def out (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (d : NativeFramedOutcomes r.width r.accepts 0 r.count) :=
  nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d r.frames u

def fixed (r : MBQCOriginalRankedGraphRecord P p S cap start) (u : MBQCOriginalRosterCoherentSide P.n p S 0) :=
  mbqcOriginalDecodedWordsRun r.width r.advance 0 r.count r.masks
    (MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (r.width j))) 0 r.count) r.frames u

def response (r : MBQCOriginalRankedGraphRecord P p S cap start) :=
  mbqcOriginalRosterTerminalOperator P p S cap start (mode p) r.raw r.terminal r.angles r.correction

def matrix (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S r.last) : Matrix (Qubits P.n) ((Rows p → Bool) × S) ℂ :=
  (r.response * u.cipher.submatrix id (mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols).symm) *
    mbqcOriginalTerminalBankUndo r.correction

/-- The actual decoded clear mass through the original graph checks. -/
def clearMass (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) : ℝ :=
  ∑ d : NativeFramedOutcomes r.width r.accepts 0 r.count, bornWeight (r.out u d).clear

/-- The normalized reference of the exact physical terminal ciphertext. -/
def referenceMass (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (Ω : Matrix S S ℂ) : ℝ :=
  refMass (liveReference (Rows p → Bool) Ω) (r.matrix hCols (r.fixed u))

/-- Selected-resource mass using the original decoded graph outcomes
and terminal selected-pad average at the fixed physical record. -/
def selectedTrace {A : Type*} [Fintype A] (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ Rows p) (aux : Matrix S S ℂ) : ℝ :=
  let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
  let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
  ∑ d : NativeFramedOutcomes r.width r.accepts 0 r.count,
    (Fintype.card (A → ZMod 2 × ZMod 2) : ℝ)⁻¹ * ∑ a : A → ZMod 2 × ZMod 2,
      let v := r.out u d
      let G := r.matrix hCols v
      (mbqcOriginalTerminalSelectedCoherentAt selected r.correction a aux G G (v.clear ∘ E.symm)
        (v.clear ∘ E.symm) (F v.charge) (F v.charge)).trace.re

/-- Summing the exact private graph replies and retained pads factors
the original selected trace into its clear and ciphertext masses. -/
theorem selectedTrace_eq {A : Type*} [Fintype A] (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (u : MBQCOriginalRosterCoherentSide P.n p S 0)
    (selected : A ↪ Rows p) (aux : Matrix S S ℂ) (η : S → ℂ) (hη : bornWeight η = 1)
    (hClear : u.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η) :
    r.selectedTrace hCols u selected aux = r.clearMass u * r.referenceMass hCols u (amplitudeDensity (aux *ᵥ η)) := by
  let a (i : Fin p.length) : MBQCOriginalCopyFactor p 0 i := ⟨mbqcOriginalGraphModeInput p i,u.charge i⟩
  exact mbqcOriginalRosterSelectedRecord_meanTrace p cap (mode p) (step P start) r.raw r.angle r.label r.frame
    (by simp only [Nat.zero_add,count,le_refl] : 0+r.count ≤ mbqcPlanEdgeRounds p) r.last_ge hCols u a η hη
    hClear rfl selected r.correction aux r.response

/-- The single reference is transported through the original roster
geometry with the physical terminal commands and all raw replies. -/
def transport (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) : MBQCOriginalRankedGraphRecord P q S cap start where
  raw := r.raw
  angles := cast (congrArg₂ (fun D m => MBQCOriginalCopyChoices D 0 m)
    (funext (mbqcOriginalRosterCuts_angleGeometry (S := S) h cap (mode p) (mode q) (step P start)))
    (congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1)) r.angles
  pauli := mbqcOriginalRosterGeometryPauli h r.pauli
  frame := r.frame
  terminal := cast (congrArg₂ (Path P) (congrArg (start+·) (congrArg List.sum
    (mbqcOriginalRoster_geometry_clocks h).1)) (congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).2)) r.terminal
  correction := r.correction ∘ (mbqcOriginalRosterGeometryRows h).symm

private theorem padTape_cast_count {m : ℕ → ℕ} {a b : ℕ} (h : a = b) (label : ∀ j, W (m j) × W (m j)) :
    cast (congrArg (FutureUseMasks m 0) h) (MBQCOriginalCopyChoices.padTape label 0 a) =
      MBQCOriginalCopyChoices.padTape label 0 b := by
  subst b
  rfl

private theorem frame_cast_count {a b : ℕ} (h : a = b) (frame : ℕ → Bool) :
    cast (congrArg (MBQCOriginalCopyChoices (fun _ => Bool) 0) h) (MBQCOriginalCopyChoices.ofFunction frame 0 a) =
      MBQCOriginalCopyChoices.ofFunction frame 0 b := by
  subst b
  rfl

private theorem referenceMass_at_count (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (Ω : Matrix S S ℂ)
    {count : ℕ} (hc : count = r.count) (hEnd : mbqcPlanEdgeRounds p ≤ physicalReadPathEnd 0 count)
    (mask : FutureUseMasks r.width 0 count) (frame : MBQCOriginalCopyChoices (fun _ => Bool) 0 count)
    (hMask : cast (congrArg (FutureUseMasks r.width 0) hc) mask = r.masks)
    (hFrame : cast (congrArg (MBQCOriginalCopyChoices (fun _ => Bool) 0) hc) frame = r.frames) :
    let v := mbqcOriginalDecodedWordsRun r.width r.advance 0 count mask
      (MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (r.width j))) 0 count) frame u
    let G := (r.response * v.cipher.submatrix id (mbqcOriginalRosterTerminalFlatEquiv p S hEnd hCols).symm) *
      mbqcOriginalTerminalBankUndo r.correction
    refMass (liveReference (Rows p → Bool) Ω) G = r.referenceMass hCols u Ω := by
  subst count
  change mask = r.masks at hMask
  change frame = r.frames at hFrame
  rw [hMask,hFrame]
  rfl

/-- A matched original ciphertext and marked character table retain
exactly the same terminal reference across the actual public geometry. -/
theorem referenceMass_geometry (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (v : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hCipher : u.cipher = v.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S 0))
    (hCharge : mbqcOriginalRosterGeometryCharacters h 0 u.charge = v.charge) (Ω : Matrix S S ℂ) :
    r.referenceMass cp u Ω = (r.transport h).referenceMass cq v Ω := by
  let t := r.transport h
  let hc : r.count = t.count := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  let hw : r.width = t.width :=
    funext (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap (mode p) (mode q) (step P start))
  let mask := cast (congrArg (fun m => FutureUseMasks m 0 r.count) hw) r.masks
  let z := MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (t.width j))) 0 r.count
  let hEnd : mbqcPlanEdgeRounds q ≤ r.last := Eq.mp (congrArg (· ≤ r.last) hc) r.last_ge
  have hMask : cast (congrArg (FutureUseMasks t.width 0) hc) mask = t.masks := by
    have hLift : mask = MBQCOriginalCopyChoices.padTape t.label 0 r.count :=
      mbqcOriginalRosterPublicPauliLift_geometry (S := S) h cap (mode p) (mode q) (step P start) r.pauli 0 r.count
    rw [hLift]
    exact padTape_cast_count hc t.label
  have hFrame : cast (congrArg (MBQCOriginalCopyChoices (fun _ => Bool) 0) hc) r.frames = t.frames :=
    frame_cast_count hc r.frame
  have hBase := (mbqcOriginalRosterGraphTerminal_referenceGeometry P h cap start (mode p) (mode q)
    cp cq r.raw r.terminal u v hCipher hCharge Ω r.angles r.masks
    (MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (r.width j))) 0 r.count) z r.frames r.correction).2.1
  let rhs := mbqcOriginalDecodedWordsRun t.width t.advance 0 r.count mask z r.frames v
  let G := (t.response * rhs.cipher.submatrix id (mbqcOriginalRosterTerminalFlatEquiv q S hEnd cq).symm) *
    mbqcOriginalTerminalBankUndo t.correction
  change r.referenceMass cp u Ω = refMass (liveReference (Rows q → Bool) Ω) G at hBase
  exact hBase.trans (referenceMass_at_count t cq v Ω hc hEnd mask r.frames hMask hFrame)

end MBQCOriginalRankedGraphRecord

end

end QSampVerif
