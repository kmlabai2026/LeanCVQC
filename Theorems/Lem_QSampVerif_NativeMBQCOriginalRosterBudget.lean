import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChart
import Theorems.Lem_QSampVerif_RSPAcceptedTerminalBank

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical MatrixOrder ComplexOrder

/-- This is the original terminal dispatcher, which uses the same copy
order as the edge sweep but reads one conversion per retained row. -/
abbrev mbqcOriginalTerminalSizes (plans : List MBQCCopyPlan) : List ℕ :=
  (plans.map MBQCCopyPlan.dimensions).map Prod.fst

private theorem mbqcOriginalTerminalSizes_length (plans : List MBQCCopyPlan) :
    (mbqcOriginalTerminalSizes plans).length = plans.length := by
  simp [mbqcOriginalTerminalSizes]

private theorem mbqcOriginalTerminalSizes_at (plans : List MBQCCopyPlan) (j : Fin plans.length) :
    (mbqcOriginalTerminalSizes plans)[j.val]'(by rw [mbqcOriginalTerminalSizes_length]; exact j.isLt) =
      plans[j].shape.rows := by
  simp only [mbqcOriginalTerminalSizes,List.getElem_map]
  rfl

/-- The retained roster's public terminal dispatcher uses exactly its
original per-copy row count. -/
theorem mbqcOriginalTerminalSizes_actual (plans : List MBQCCopyPlan) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    (mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds = mbqcOriginalTerminalSizes plans := by
  rw [mbqcVerifierCopies_terminalRounds]
  apply List.ext_getElem
  · simp only [List.length_map]
  · intro i hi _
    have hI : i < plans.length := by simpa only [List.length_map] using hi
    have hc := hCols ⟨i,hI⟩
    change 0 < plans[i].shape.columns at hc
    simp only [mbqcOriginalTerminalSizes,List.getElem_map,MBQCDimensions.terminalRounds,MBQCCopyPlan.dimensions,if_pos hc]

/-- The original copy and physical row receiving the next pad conversion. -/
noncomputable def mbqcOriginalTerminalSlot (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : k < (mbqcOriginalTerminalSizes plans).sum) : Σ j : Fin plans.length, Fin plans[j].shape.rows := by
  let sizes := mbqcOriginalTerminalSizes plans
  let slot := mbqcCopyAtRound sizes k
  let h := mbqcCopyAtRound_within (sizes := sizes) hk
  let j := h.choose
  have hj := h.choose_spec.1
  have hRow := h.choose_spec.2
  let i : Fin plans.length := ⟨slot.1,by
    rw [show slot.1 = j.val from hj,← mbqcOriginalTerminalSizes_length]
    exact j.isLt⟩
  have hEq : j = (⟨i.val,by rw [mbqcOriginalTerminalSizes_length]; exact i.isLt⟩ : Fin sizes.length) :=
    Fin.ext hj.symm
  have hRows : slot.2 < plans[i].shape.rows := by
    rw [← mbqcOriginalTerminalSizes_at plans i]
    have hb : slot.2 < sizes[j] := hRow
    exact Eq.mp (congrArg (fun z : Fin sizes.length => slot.2 < sizes[z]) hEq) hb
  exact ⟨i,⟨slot.2,hRows⟩⟩

/-- The physical terminal endpoint uses exactly the original copy and
row read by the verifier at the native terminal offset. -/
theorem mbqcOriginalTerminalSlot_eq (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : k < (mbqcOriginalTerminalSizes plans).sum) :
    let p := mbqcOriginalTerminalSlot plans hk
    (p.1.val,p.2.val) = mbqcCopyAtRound (mbqcOriginalTerminalSizes plans) k := rfl

/-- Parse the physical public downgrade byte at its literal global slot
and place its inverse on the original surviving last-column coordinate. -/
noncomputable def mbqcOriginalRosterTerminalUndo (plans : List MBQCCopyPlan) (S : Type*) [DecidableEq S]
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) (correction : ℕ → ZMod 4) (k : ℕ) :
    Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ :=
  let offset := k-mbqcPlanEdgeRounds plans
  if hk : offset < (mbqcOriginalTerminalSizes plans).sum then
    let p := mbqcOriginalTerminalSlot plans hk
    let e := mbqcOriginalRosterFocus plans S k p.1
    (mbqcOriginalTerminalPlacedUndo (mbqcOriginalCopyProgress plans k p.1) (hCols p.1) p.2
      (MBQCOriginalRosterRest plans S k p.1) (correction k)).submatrix e e
  else 1

theorem mbqcOriginalRosterTerminalUndo_isometry (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) (correction : ℕ → ZMod 4) (k : ℕ) :
    (mbqcOriginalRosterTerminalUndo plans S hCols correction k)ᴴ *
      mbqcOriginalRosterTerminalUndo plans S hCols correction k = 1 := by
  unfold mbqcOriginalRosterTerminalUndo
  dsimp only
  split
  · rename_i hk
    let p := mbqcOriginalTerminalSlot plans hk
    let R := MBQCOriginalRosterRest plans S k p.1
    let _ : Fintype R := Fintype.ofFinite _
    let e := mbqcOriginalRosterFocus plans S k p.1
    let A := mbqcOriginalTerminalPlacedUndo (mbqcOriginalCopyProgress plans k p.1)
      (hCols p.1) p.2 R (correction k)
    change (A.submatrix e e)ᴴ * A.submatrix e e = 1
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      mbqcOriginalTerminalPlacedUndo_isometry,Matrix.submatrix_one_equiv]
  · simp

/-- The entire original arbitrary-prover graph and downgrade clock
has a joint Kraus budget at every prefix, including the last rendered
terminal correction and all unused raw bits in every response. -/
theorem mbqcOriginalRoster_jointKraus {J : Type*} [Fintype J] (P : Prover) (start cap : ℕ)
    (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (angle : ℕ → ZMod 8) (correction : ℕ → ZMod 4) (k : ℕ)
    (next : J → Transcript → Str) (history : J → Transcript)
    (initial : J → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (hInitial : (∑ j, (initial j)ᴴ * initial j) ≤ 1) :
    let step (i : ℕ) := nativePacketProverStep P (start+i)
    let layout := mbqcOriginalRosterReferenceLayout plans S
    let undo (i : ℕ) := if i < mbqcPlanEdgeRounds plans then mbqcOriginalRosterPlacedUndo plans S angle i
      else mbqcOriginalRosterTerminalUndo plans S hCols correction i
    let K j := nativeMBQCInterleavedDirectOperator step cap layout (next j) (history j) (fun i _ => undo i) (initial j) k
    (∑ j : J, ∑ h : NativeMBQCInterleavedHistory step layout k, (K j h)ᴴ * K j h) ≤ 1 := by
  intro step layout undo K
  have hUndo (i : ℕ) : (undo i)ᴴ * undo i = 1 := by
    unfold undo
    split
    · exact mbqcOriginalRosterPlacedUndo_isometry plans S angle i
    · exact mbqcOriginalRosterTerminalUndo_isometry plans S hCols correction i
  exact nativeMBQCInterleavedDirectOperator_jointKraus step cap layout undo hUndo k next history initial hInitial

end QSampVerif
