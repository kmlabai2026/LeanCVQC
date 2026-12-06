import Theorems.Lem_QSampVerif_ProtocolGraphOriginalPadColumns

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] originalRosterSelectedGraphSplit originalRosterSelectedGraphPadSplit originalRosterLeafPads

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Letter := ZMod 2 × ZMod 2

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The exact selected terminal Pauli product on the original graph
enters the mixed-width Four fold with every CCZ leaf retained, under
one rectangular ciphertext operator. -/
theorem originalRosterSelectedGraphPadInput
    (V : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i))) (s : FourJobs jobs → ℂ)
    (p : Rows v d jobs → Letter)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    {S O : Type*} [Fintype S] [DecidableEq S] (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O ((Rows v d jobs → Bool) × S) ℂ) :
    let width := originalRosterWidth jobs v
    let pattern (i : FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    let E := originalRosterSelectedGraphSplit v d jobs S
    let padded := originalRosterGraphPaddedColumns p columns
    ∀ (F : FourOriginalRosterClear d width pattern V s 0),
    (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    (originalRosterSelectedGraphPadSplit v d jobs p).1 = R.originalRosterLeafPads →
    G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η) =
      G.submatrix id E.symm *ᵥ F.padded (fun i l => R.originalRosterLeafPads i l.val)
        (originalRosterCCZGraphComplement padded (aux *ᵥ η)) := by
  intro width pattern E padded F hColumns hKeys
  have hPadded : ∀ i l, wordPadMatrix (R.originalRosterLeafPads i l.val) *ᵥ (F i).columns l =
      padded (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val) := by
    intro i l
    have hKey := congrFun (congrFun hKeys i) l.val
    exact congrArg₂ (fun (k : Key (width i)) (u : Word (width i) → ℂ) => wordPadMatrix k *ᵥ u)
      (hKey.symm.trans (originalRosterSelectedGraphPadSplit_leaf p i l.val)) (hColumns i l)
  have hRewrite := congrArg (fun u : ((Rows v d jobs → Bool) × S) → ℂ => G *ᵥ u)
    (originalRosterGraphColumnVector_pad (v := v) (d := d) (jobs := jobs) (S := S) p aux columns η)
  have hFour := R.originalRosterSelectedGraphSplit_cipher V s padded (aux *ᵥ η) G F hPadded
  exact hRewrite.trans hFour

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
