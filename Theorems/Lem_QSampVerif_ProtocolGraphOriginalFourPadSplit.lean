import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourComplements

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Letter := ZMod 2 × ZMod 2
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : Rows v d jobs // ¬jobs[a.1.1] ≠ .ccz}

/-- Independently average the exact selected binary graph pads on the
original Four words and on the actual unopened CCZ coordinates. -/
def originalRosterSelectedGraphPadSplit (v d : ℕ) (jobs : List PreparationTreeKind) : (Rows v d jobs → Letter) ≃
    (∀ (j : FourJobs jobs), Fin (4^d) → Key (originalRosterWidth jobs v j)) × (CCZRows v d jobs → Letter) :=
  let e := Equiv.piEquivPiSubtypeProd (fun a : Rows v d jobs => jobs[a.1.1] ≠ .ccz) (fun _ => Letter)
  let f := Equiv.arrowCongr (originalRosterFourGraphRows v d jobs).symm (Equiv.refl Letter)
  let pack := (Equiv.piCurry (fun j : FourJobs jobs => fun _ : Fin (4^d) × Fin (originalRosterWidth jobs v j) => Letter)).trans
    (Equiv.piCongrRight (fun j => (Equiv.curry (Fin (4^d)) (Fin (originalRosterWidth jobs v j)) Letter).trans
      (Equiv.piCongrRight (fun _ => Equiv.arrowProdEquivProdArrow _ (fun _ => ZMod 2) (fun _ => ZMod 2)))))
  e.trans ((f.trans pack).prodCongr (Equiv.refl _))

/-- The Four part of the split is the original parser's four-way word
on exactly the graph vertices placed in that selected preparation leaf. -/
theorem originalRosterSelectedGraphPadSplit_four {v d : ℕ} {jobs : List PreparationTreeKind}
    (p : Rows v d jobs → Letter) (j : FourJobs jobs) (l : Fin (4^d)) (r : Fin (originalRosterWidth jobs v j)) :
    let k := (originalRosterSelectedGraphPadSplit v d jobs p).1 j l
    let a := originalRosterJobIndex jobs j
    (k.1 r,k.2 r) = p ⟨⟨a,fourLeafIndex d j l⟩,r⟩ := rfl


/-- The entire original Four leaf word has the componentwise
binary pads at its original selected graph rows. -/
theorem originalRosterSelectedGraphPadSplit_leaf {v d : ℕ} {jobs : List PreparationTreeKind}
    (p : Rows v d jobs → Letter) (j : FourJobs jobs) (l : Fin (4^d)) :
    let a := originalRosterJobIndex jobs j
    (originalRosterSelectedGraphPadSplit v d jobs p).1 j l =
      (fun r => (p ⟨⟨a,fourLeafIndex d j l⟩,r⟩).1, fun r => (p ⟨⟨a,fourLeafIndex d j l⟩,r⟩).2) := rfl

/-- The uniform original selected pad is the uniform unopened CCZ
pad followed by the uniform Four leaf pad on the same physical rows. -/
theorem originalRosterSelectedGraphPadSplit_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (v d : ℕ) (jobs : List PreparationTreeKind) :
    let F := ∀ j : FourJobs jobs, Fin (4^d) → Key (originalRosterWidth jobs v j)
    let C := CCZRows v d jobs → Letter
    let E := originalRosterSelectedGraphPadSplit v d jobs
    ∀ (read : F → C → Y),
    (Fintype.card (Rows v d jobs → Letter) : ℂ)⁻¹ • (∑ p : Rows v d jobs → Letter, read (E p).1 (E p).2) =
      (Fintype.card C : ℂ)⁻¹ • ∑ c : C, (Fintype.card F : ℂ)⁻¹ • ∑ p : F, read p c := by
  intro F C E read
  let output (z : F × C) := read z.1 z.2
  have hCard : Fintype.card (Rows v d jobs → Letter) = Fintype.card F * Fintype.card C :=
    (Fintype.card_congr E).trans (Fintype.card_prod F C)
  change (Fintype.card (Rows v d jobs → Letter) : ℂ)⁻¹ • (∑ p, output (E p)) = _
  rw [E.sum_comp output,Fintype.sum_prod_type,hCard,Nat.cast_mul,mul_inv_rev,← smul_smul]
  simp only [output]
  rw [Finset.sum_comm,Finset.smul_sum]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
