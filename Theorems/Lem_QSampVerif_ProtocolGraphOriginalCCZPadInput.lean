import Theorems.Lem_QSampVerif_ProtocolGraphOriginalPadColumns

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode CCZInjection PauliBinary
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev CCZLeaves (d : ℕ) (jobs : List PreparationTreeKind) := {l : Leaves d jobs // jobs[l.1] = .ccz}
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Letter := ZMod 2 × ZMod 2

private def cczRow (v d : ℕ) (jobs : List PreparationTreeKind) :
    (Σ a : CCZLeaves d jobs, Fin (jobs[a.val.1].resourceRows v)) ≃ CCZRows v d jobs :=
  ⟨fun ⟨a,r⟩ => ⟨⟨a.val,r⟩,not_not_intro a.property⟩,
    fun a => ⟨⟨a.val.1,not_not.mp a.property⟩,a.val.2⟩,fun _ => rfl,fun _ => rfl⟩

/-- The unopened CCZ complement is the same original collection of
leaf words under its own binary pad table, with the spectator carried. -/
theorem originalRosterCCZGraphComplement_pad {v d : ℕ} {jobs : List PreparationTreeKind}
    {S : Type*} [Fintype S] [DecidableEq S]
    (p : CCZRows v d jobs → Letter) (aux : Matrix S S ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (η : S → ℂ) :
    let padded (j : Fin jobs.length) (l : Fin (jobs[j].realCopies d)) :=
      if h : jobs[j] = .ccz then
        wordPadMatrix ((fun r => (p ⟨⟨⟨j,l⟩,r⟩,not_not_intro h⟩).1),
          (fun r => (p ⟨⟨⟨j,l⟩,r⟩,not_not_intro h⟩).2)) *ᵥ columns j l
      else columns j l
    mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterCCZGraphComplement columns η =
      originalRosterCCZGraphComplement padded (aux *ᵥ η) := by
  intro padded
  let J := CCZLeaves d jobs
  let width (a : J) := jobs[a.val.1].resourceRows v
  let F (a : J) : Word (width a) → ℂ := columns a.val.1 a.val.2
  let rows : (Σ a, Fin (width a)) ≃ CCZRows v d jobs := cczRow v d jobs
  let F' := mbqcOriginalTerminalPaddedColumns width rows p F
  have h := mbqcOriginalTerminalLeafProduct_pad (J := J) (A := CCZRows v d jobs) (S := S) width rows p aux F η
  have hSource : mbqcOriginalTerminalLeafProduct width rows F η = originalRosterCCZGraphComplement columns η := rfl
  have hTarget : mbqcOriginalTerminalLeafProduct width rows F' (aux *ᵥ η) =
      originalRosterCCZGraphComplement padded (aux *ᵥ η) := by
    have hLeaf (a : J) : F' a = padded a.val.1 a.val.2 := by
      unfold padded
      rw [dif_pos a.property]
      rfl
    exact congrArg (fun C => mbqcOriginalTerminalLeafProduct width rows C (aux *ᵥ η)) (funext hLeaf)
  change _ = mbqcOriginalTerminalLeafProduct width rows F' (aux *ᵥ η) at h
  rw [hSource,hTarget] at h
  exact h

/-- The unopened CCZ words use precisely the CCZ half of the selected
graph pad split. The auxiliary vector is carried in the same factor. -/
theorem originalRosterCCZGraphComplement_selectedPads {v d : ℕ} {jobs : List PreparationTreeKind}
    {S : Type*} [Fintype S] [DecidableEq S]
    (p : Rows v d jobs → Letter) (aux : Matrix S S ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (η : S → ℂ) :
    let q := (originalRosterSelectedGraphPadSplit v d jobs p).2
    mbqcOriginalTerminalBankPauli q aux *ᵥ originalRosterCCZGraphComplement columns η =
      originalRosterCCZGraphComplement (originalRosterGraphPaddedColumns p columns) (aux *ᵥ η) := by
  intro q
  let padded (j : Fin jobs.length) (l : Fin (jobs[j].realCopies d)) :=
    if h : jobs[j] = .ccz then
      wordPadMatrix ((fun r => (q ⟨⟨⟨j,l⟩,r⟩,not_not_intro h⟩).1),
        (fun r => (q ⟨⟨⟨j,l⟩,r⟩,not_not_intro h⟩).2)) *ᵥ columns j l
    else columns j l
  have hFirst : mbqcOriginalTerminalBankPauli q aux *ᵥ originalRosterCCZGraphComplement columns η =
      originalRosterCCZGraphComplement padded (aux *ᵥ η) :=
    originalRosterCCZGraphComplement_pad q aux columns η
  refine hFirst.trans ?_
  have hLeaf (a : CCZLeaves d jobs) : padded a.val.1 a.val.2 =
      originalRosterGraphPaddedColumns p columns a.val.1 a.val.2 := by
    unfold padded
    rw [dif_pos a.property]
    rfl
  funext z
  unfold originalRosterCCZGraphComplement
  simp only [hLeaf]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
