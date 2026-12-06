import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentHistoryGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalReferenceGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTapeTables

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 14800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection HNTest.RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

private theorem originalRosterAngles_table {n : ℕ} {p : List MBQCCopyPlan} {S : Type*} {s : ℕ → RoundStep n}
    (D : ∀ j, MBQCOriginalRosterCut p S j (s j)) (default : ∀ j, (D j).Angle)
    (k count : ℕ) (f : MBQCOriginalCopyChoices (fun j => (D j).Angle) k count) :
    mbqcOriginalRosterAngles D default k count f = MBQCOriginalCopyChoices.table default k count f := by
  induction count generalizing k with
  | zero => rfl
  | succ count ih =>
    obtain ⟨head,tail⟩ := f
    funext j
    simp only [mbqcOriginalRosterAngles,MBQCOriginalCopyChoices.table,ih]

private theorem originalChoiceTable_geometry {A B : ℕ → Type} (e : A = B) (left : ∀ j, A j) (right : ∀ j, B j)
    {k count count' : ℕ} (hCount : count = count') (f : MBQCOriginalCopyChoices A k count)
    (j : ℕ) (hStart : k ≤ j) (hEnd : j < k+count) :
    MBQCOriginalCopyChoices.table right k count' (cast (congrArg₂ (fun D m => MBQCOriginalCopyChoices D k m) e hCount) f) j =
      cast (congrFun e j) (MBQCOriginalCopyChoices.table left k count f j) := by
  subst B count'
  simp only [cast_eq]
  induction count generalizing k with
  | zero => omega
  | succ count ih =>
    obtain ⟨a,tail⟩ := f
    by_cases h : k = j
    · subst j
      simp [MBQCOriginalCopyChoices.table]
    · simp only [MBQCOriginalCopyChoices.table,dif_neg h]
      exact ih tail (by omega) (by omega)

/-- The exact original finite public angle tape, in the second roster's
native clock and angle types, reads back the same angle on every edge. -/
theorem mbqcOriginalRosterAngles_geometry {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cap : ℕ) (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) :
    let P := mbqcOriginalRosterCuts p S cap mp step
    let Q := mbqcOriginalRosterCuts q S cap mq step
    let eP := mbqcPlanEdgeRounds p
    let eQ := mbqcPlanEdgeRounds q
    let hTime : eP = eQ := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
    let hFamily : (fun j => (P j).Angle) = (fun j => (Q j).Angle) :=
      funext (mbqcOriginalRosterCuts_angleGeometry (S := S) h cap mp mq step)
    ∀ (f : MBQCOriginalCopyChoices (fun j => (P j).Angle) 0 eP),
    let g := cast (congrArg₂ (fun D m => MBQCOriginalCopyChoices D 0 m) hFamily hTime) f
    let angle := mbqcOriginalRosterAngles P (mbqcOriginalRosterCuts_defaultAngle p S cap mp step) 0 eP f
    let angle' := mbqcOriginalRosterAngles Q (mbqcOriginalRosterCuts_defaultAngle q S cap mq step) 0 eQ g
    ∀ j < eP, angle' j = cast (mbqcOriginalRosterCuts_angleGeometry (S := S) h cap mp mq step j) (angle j) := by
  intro P Q eP eQ hTime hFamily f g angle angle' j hJ
  dsimp only [angle,angle']
  rw [originalRosterAngles_table,originalRosterAngles_table]
  exact originalChoiceTable_geometry hFamily _ _ hTime f j (Nat.zero_le _) (by omega)

private theorem mbqcOriginalRosterDecodedWords_congrAngle {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (a a' : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (k count : ℕ) (h : ∀ j, k ≤ j → j < k+count → a j = a' j) :
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    ∀ (p : FutureUseMasks m k count) (d : MBQCOriginalDecodedWords m k count)
      (b : MBQCOriginalCopyChoices (fun _ => Bool) k count) (u : MBQCOriginalRosterCoherentSide n plans S k),
    mbqcOriginalDecodedWordsRun m (mbqcOriginalRosterCoherentAdvance plans cap mode step raw a) k count p d b u =
      mbqcOriginalDecodedWordsRun m (mbqcOriginalRosterCoherentAdvance plans cap mode step raw a') k count p d b u := by
  induction count generalizing k with
  | zero => intro m p d b u; rfl
  | succ count ih =>
    intro m p d b u
    obtain ⟨head,tail⟩ := p
    obtain ⟨reply,replies⟩ := d
    obtain ⟨frame,frames⟩ := b
    have he : a k = a' k := h k (Nat.le_refl _) (by omega)
    have hStep : mbqcOriginalRosterCoherentAdvance plans cap mode step raw a k u head reply frame =
        mbqcOriginalRosterCoherentAdvance plans cap mode step raw a' k u head reply frame := by
      unfold mbqcOriginalRosterCoherentAdvance
      rw [he]
    simp only [mbqcOriginalDecodedWordsRun,hStep]
    exact ih (k+1) (fun j h₀ h₁ => h j (by omega) (by omega)) tail replies frames _

/-- The complete original graph and terminal reference charge agrees
across the two actual rosters on one common public raw record. The
original graph angle, Pauli and terminal correction tapes are carried
in their exact native coordinate charts. -/
theorem mbqcOriginalRosterGraphTerminal_referenceGeometry {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cap start : ℕ) (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (raw : ∀ j, Qubits (nativePacketProverStep P (start+j)).outW.length)
    (tail : Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (v : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hCipher : u.cipher = v.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S 0))
    (hCharge : mbqcOriginalRosterGeometryCharacters h 0 u.charge = v.charge) (Ω : Matrix S S ℂ) :
    let step j := nativePacketProverStep P (start+j)
    let D := mbqcOriginalRosterCuts p S cap mp step
    let D' := mbqcOriginalRosterCuts q S cap mq step
    let eP := mbqcPlanEdgeRounds p
    let eQ := mbqcPlanEdgeRounds q
    let hTime : eP = eQ := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
    let hCount : (mbqcOriginalTerminalSizes p).sum = (mbqcOriginalTerminalSizes q).sum :=
      congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).2
    let tail' := cast (congrArg₂ (Path P) (congrArg (start+·) hTime) hCount) tail
    let m j := (D j).width
    let m' j := (D' j).width
    let hWidths : m = m' := funext (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap mp mq step)
    let hFamily : (fun j => (D j).Angle) = (fun j => (D' j).Angle) :=
      funext (mbqcOriginalRosterCuts_angleGeometry (S := S) h cap mp mq step)
    ∀ (f : MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 eP) (pauli : FutureUseMasks m 0 eP)
      (d : MBQCOriginalDecodedWords m 0 eP) (d' : MBQCOriginalDecodedWords m' 0 eP)
      (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 eP) (τ : Rows p → ZMod 4),
    let g := cast (congrArg₂ (fun D len => MBQCOriginalCopyChoices D 0 len) hFamily hTime) f
    let angle := mbqcOriginalRosterAngles D (mbqcOriginalRosterCuts_defaultAngle p S cap mp step) 0 eP f
    let angle' := mbqcOriginalRosterAngles D' (mbqcOriginalRosterCuts_defaultAngle q S cap mq step) 0 eQ g
    let Pout := mbqcOriginalDecodedWordsRun m (mbqcOriginalRosterCoherentAdvance p cap mp step raw angle) 0 eP pauli d b u
    let Qout := mbqcOriginalDecodedWordsRun m' (mbqcOriginalRosterCoherentAdvance q cap mq step raw angle') 0 eP
      (cast (congrArg (fun m => FutureUseMasks m 0 eP) hWidths) pauli) d' b v
    let endClock := physicalReadPathEnd 0 eP
    let hp : mbqcPlanEdgeRounds p ≤ endClock := by simp only [endClock,physicalReadPathEnd_eq_add,Nat.zero_add,eP,le_refl]
    let hq : mbqcPlanEdgeRounds q ≤ endClock := by
      change eQ ≤ endClock
      exact hTime ▸ (show eP ≤ endClock from hp)
    let row := mbqcOriginalRosterGeometryRows h
    let E := (Equiv.arrowCongr row (Equiv.refl Bool)).prodCongr (Equiv.refl S)
    let A := mbqcOriginalRosterTerminalOperator P p S cap start mp raw tail f τ
    let B := mbqcOriginalRosterTerminalOperator P q S cap start mq raw tail' g (τ ∘ row.symm)
    let G := (A * Pout.cipher.submatrix id (mbqcOriginalRosterTerminalFlatEquiv p S hp cp).symm) * mbqcOriginalTerminalBankUndo (S := S) τ
    let H := (B * Qout.cipher.submatrix id (mbqcOriginalRosterTerminalFlatEquiv q S hq cq).symm) *
      mbqcOriginalTerminalBankUndo (S := S) (τ ∘ row.symm)
    G = H.submatrix id E ∧ refMass (liveReference (Rows p → Bool) Ω) G = refMass (liveReference (Rows q → Bool) Ω) H ∧
      mbqcOriginalRosterGeometryCharacters h endClock Pout.charge = Qout.charge := by
  intro step D D' eP eQ hTime hCount tail' m m' hWidths hFamily f pauli d d' b τ
    g angle angle' Pout Qout endClock hp hq row E A B G H
  let transport j := cast (mbqcOriginalRosterCuts_angleGeometry (S := S) h cap mp mq step j) (angle j)
  let pauli' := cast (congrArg (fun m => FutureUseMasks m 0 eP) hWidths) pauli
  let Qtransport := mbqcOriginalDecodedWordsRun m' (mbqcOriginalRosterCoherentAdvance q cap mq step raw transport)
    0 eP pauli' d' b v
  have hTransport : Pout.cipher = Qtransport.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S endClock) ∧
      mbqcOriginalRosterGeometryCharacters h endClock Pout.charge = Qtransport.charge :=
    mbqcOriginalRosterDecodedWords_geometry h cap mp mq step raw angle 0 eP (by simp only [Nat.zero_add,eP,le_refl])
      u v hCipher hCharge pauli d d' b
  have hAng (j : ℕ) (hJ : j < eP) : angle' j = transport j :=
    mbqcOriginalRosterAngles_geometry (S := S) h cap mp mq step f j hJ
  have hRun : Qtransport = Qout := mbqcOriginalRosterDecodedWords_congrAngle q cap mq step raw transport angle' 0 eP
    (fun j _ hj => (hAng j (by simpa only [Nat.zero_add] using hj)).symm) pauli' d' b v
  rw [hRun] at hTransport
  have hTerminal := mbqcOriginalRosterTerminalCipher_geometry P h cap start endClock mp mq hp hq cp cq raw tail
    Pout.cipher Qout.cipher hTransport.1 Ω f g τ
  exact ⟨hTerminal.1,hTerminal.2,hTransport.2⟩

end

end QSampVerif
