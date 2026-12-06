import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadSplit
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalLeafProduct

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode PauliBinary
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Letter := ZMod 2 × ZMod 2

/-- The selected original leaf product with the unchanged spectator. -/
def originalRosterGraphColumnVector {v d : ℕ} {jobs : List PreparationTreeKind} {S : Type*}
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (η : S → ℂ) : ((Rows v d jobs → Bool) × S) → ℂ :=
  mbqcOriginalTerminalLeafProduct (fun a : Leaves d jobs => jobs[a.1].resourceRows v) id
    (fun a => columns a.1 a.2) η

/-- The actual selected per-row Pauli pads collected on each original leaf. -/
def originalRosterGraphPaddedColumns {v d : ℕ} {jobs : List PreparationTreeKind}
    (p : Rows v d jobs → Letter)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ) :
    ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ :=
  fun j l => mbqcOriginalTerminalPaddedColumns (fun a : Leaves d jobs => jobs[a.1].resourceRows v) id p
    (fun a => columns a.1 a.2) ⟨j,l⟩

theorem originalRosterGraphColumnVector_pad {v d : ℕ} {jobs : List PreparationTreeKind} {S : Type*}
    [Fintype S] [DecidableEq S] (p : Rows v d jobs → Letter) (aux : Matrix S S ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ) (η : S → ℂ) :
    mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector (v := v) (d := d) (jobs := jobs) columns η =
      originalRosterGraphColumnVector (v := v) (d := d) (jobs := jobs)
        (originalRosterGraphPaddedColumns p columns) (aux *ᵥ η) := by
  let width (a : Leaves d jobs) := jobs[a.1].resourceRows v
  let f (a : Leaves d jobs) : Word (width a) → ℂ := columns a.1 a.2
  have h := mbqcOriginalTerminalLeafProduct_pad_id (J := Leaves d jobs) (S := S) width p aux f η
  have hColumns : (fun a : Leaves d jobs => originalRosterGraphPaddedColumns p columns a.1 a.2) =
      mbqcOriginalTerminalPaddedColumns width id p f := by
    funext ⟨j,l⟩
    rfl
  unfold originalRosterGraphColumnVector
  rw [hColumns]
  exact h

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
