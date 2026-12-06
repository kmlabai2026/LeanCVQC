import Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedColumn
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalPadColumns
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedFaultCount

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11700

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation TrapCode PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev U (v : ℕ) {jobs : List PreparationTreeKind} {d : ℕ} (a : Leaves d jobs) :=
  Fin (jobs[a.1].resourceRows v)
private abbrev W (plans : List MBQCCopyPlan) (i : Fin plans.length) := Fin plans[i].shape.rows
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i, W plans i
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes

/-- The selected logical columns from an original gauged record with
all unselected terminal coordinates fixed at their recorded values. -/
def originalRosterGraphRecordColumns
    (factor : ∀ i, (W (Plans v d bits π jobs tapes) i → Bool) → ℂ)
    (discarded : Drop R.originalRosterTerminalByLeaf → Bool) :
    ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ :=
  fun j l u => mbqcOriginalSelectedLeafColumn (U v) (W (Plans v d bits π jobs tapes))
    R.originalRosterLeafCopyEmbedding R.originalRosterTerminalByLeaf factor discarded ⟨j,l⟩ ((bitsEquiv _).toFun u)

/-- The same discarded clear coordinates supply the spectator scalar. -/
def originalRosterGraphRecordSpectator {S : Type*}
    (factor : ∀ i, (W (Plans v d bits π jobs tapes) i → Bool) → ℂ)
    (discarded : Drop R.originalRosterTerminalByLeaf → Bool) (η : S → ℂ) : S → ℂ :=
  let E := mbqcOriginalTerminalSelectionBasis R.originalRosterTerminalByLeaf Unit
  fun x => (∏ i : Drop R.originalRosterLeafCopyEmbedding,
    factor i.val (fun r => (E.symm (discarded,(fun _ => false),())).1 ⟨i.val,r⟩)) * η x

/-- This original selected leaf has the expected ideal code column
whenever its gauged factor is the unflipped original real record. -/
theorem originalRosterGraphRecordColumns_clean {k : ℕ} (hv : 1 ≤ v)
    (hk : mbqcPlanEdgeRounds (Plans v d bits π jobs tapes) ≤ k)
    (T : MBQCOriginalRosterRealRecords (Plans v d bits π jobs tapes))
    (factor : ∀ i, (W (Plans v d bits π jobs tapes) i → Bool) → ℂ)
    (discarded : Drop R.originalRosterTerminalByLeaf → Bool) (a : Leaves d jobs) :
    let plans := Plans v d bits π jobs tapes
    let i := R.originalRosterLeafCopyEmbedding a
    let row := mbqcOriginalRosterTerminalVertex plans hk i (T.positiveColumns i)
    T.angles i = (fun r c => plans[i].angles.getD (c*plans[i].shape.rows+r) 0) →
    T.flip i = (fun _ _ => false) → T.input i = MBQCRecordedCopy.plusRows plans[i].shape.rows →
    (∀ b, factor i b = T.factor k i (b ∘ row)) →
    ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
      c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π := by
  exact R.originalRosterSelectedColumn_clean hv hk T factor discarded a

/-- Original selected leaves that may carry arbitrary columns. The
source part uses only the truly marked retained source slots. -/
def originalRosterGraphRecordBad {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j)) :
    Finset (Leaves d jobs) :=
  let plans := Plans v d bits π jobs tapes
  (Finset.univ : Finset (Leaves d jobs)).filter fun a =>
    let i := R.originalRosterLeafCopyEmbedding a
    i ∈ mbqcTouchedCopies plans marks ∨ ∃ j, mbqcOriginalRosterSiteFlip plans q i j = true

theorem originalRosterGraphRecordBad_card_le {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j))
    (bank : Finset (Fin (Plans v d bits π jobs tapes).length))
    (hBank : ∀ a, R.originalRosterLeafCopyEmbedding a ∈ bank) :
    let plans := Plans v d bits π jobs tapes
    (R.originalRosterGraphRecordBad marks q).card ≤
      marks.card + (mbqcOriginalRosterDetectableSupport plans bank (mbqcTouchedCopies plans marks) q).card := by
  intro plans
  have h := mbqcOriginalSelectedFaultCount_le plans R.originalRosterLeafCopyEmbedding bank (mbqcTouchedCopies plans marks) q hBank
  refine h.trans (Nat.add_le_add_right ?_ _)
  exact (Finset.card_le_card Finset.inter_subset_right).trans (mbqcTouchedCopies_card_le plans marks)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
