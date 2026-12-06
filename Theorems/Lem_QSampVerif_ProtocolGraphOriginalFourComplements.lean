import Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedColumn
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedWordPads

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev LeafRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev FourRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ j : FourJobs jobs, Fin (4^d) × Fin (originalRosterWidth jobs v j)
private abbrev CczRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : LeafRows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev Word (n : ℕ) := Fin n → ZMod 2

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The input rows of the original Four jobs are exactly their
addresses in the selected graph bank, with the original mixed widths. -/
def originalRosterFourGraphRows (v d : ℕ) (jobs : List PreparationTreeKind) :
    FourRows v d jobs ≃ {a : LeafRows v d jobs // jobs[a.1.1] ≠ .ccz} :=
  let W (a : PreparationRosterLeaf d jobs) := Fin (jobs[a.1].resourceRows v)
  let e := fourRosterLeafEquiv jobs d
  let split := Equiv.sigmaCongrRight (fun j : FourJobs jobs =>
    (Equiv.sigmaEquivProd (Fin (4^d)) (Fin (originalRosterWidth jobs v j))).symm)
  let flat := (Equiv.sigmaAssoc (fun j : FourJobs jobs => fun _ : Fin (4^d) => Fin (originalRosterWidth jobs v j))).symm
  let selected := Equiv.sigmaCongrLeft
    (β := fun a : {l : PreparationRosterLeaf d jobs // jobs[l.1] ≠ .ccz} => W a.val) e
  let attach := (Equiv.subtypeSigmaEquiv W (fun a => jobs[a.1] ≠ .ccz)).symm
  ((split.trans flat).trans selected).trans attach

/-- Split the selected graph rows into the original mixed-width Four
input and the exact unopened CCZ leaf rows, with the same arbitrary
carried spectator. The split uses the ordered roster addresses. -/
def originalRosterSelectedGraphSplit (v d : ℕ) (jobs : List PreparationTreeKind) (S : Type*) :
    ((LeafRows v d jobs → Bool) × S) ≃
      FourOriginalRosterWords d (originalRosterWidth jobs v) 0 × ((CczRows v d jobs → Bool) × S) :=
  let split := Equiv.piEquivPiSubtypeProd (fun a : LeafRows v d jobs => jobs[a.1.1] ≠ .ccz) (fun _ => Bool)
  let words := (Equiv.arrowCongr (originalRosterFourGraphRows v d jobs).symm (Equiv.refl Bool)).trans (fourRosterLeafWords jobs v d)
  ((split.trans (words.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)

def originalRosterCCZGraphComplement {S : Type*}
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (η : S → ℂ) (z : (CczRows v d jobs → Bool) × S) : ℂ :=
  (∏ a : {l : PreparationRosterLeaf d jobs // jobs[l.1] = .ccz},
    columns a.val.1 a.val.2 ((bitsEquiv _).symm (fun r => z.1 ⟨⟨a.val,r⟩,not_not_intro a.property⟩))) * η z.2

/-- The graph bank's exact padded leaf products feed the original Four
frontier, with the unopened CCZ words and arbitrary graph spectator
left in the same tensor. No unused ambient wire is added to the input. -/
theorem originalRosterSelectedGraphSplit_padded
    (V : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i))) (s : FourJobs jobs → ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    {S : Type*} (η : S → ℂ) (z : (LeafRows v d jobs → Bool) × S) :
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    ∀ (F : FourOriginalRosterClear d width pattern V s 0),
    (∀ i l, wordPadMatrix (R.originalRosterLeafPads i l.val) *ᵥ (F i).columns l =
      columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    (∏ l : PreparationRosterLeaf d jobs,
      columns l.1 l.2 ((bitsEquiv _).symm fun r => z.1 ⟨l,r⟩)) * η z.2 =
      F.padded (fun i l => R.originalRosterLeafPads i l.val) (originalRosterCCZGraphComplement columns η)
        (originalRosterSelectedGraphSplit v d jobs S z) := by
  intro width pattern F hColumns
  let chart := originalRosterSelectedGraphSplit v d jobs S z
  let e := fourRosterLeafEquiv jobs d
  let value (l : PreparationRosterLeaf d jobs) := columns l.1 l.2 ((bitsEquiv _).symm fun r => z.1 ⟨l,r⟩)
  let P (i : FourJobs jobs) := (F i).padded (fun l => R.originalRosterLeafPads i l.val) (fun _ : Unit => 1) (chart.1 i,())
  have hProduct (i : FourJobs jobs) : P i = ∏ l : Fin (4^d), value (e ⟨i,l⟩).val := by
    unfold P FourOriginalClearFrontier.padded
    simp only [mul_one]
    rw [← (fourRosterInitialLive d i).symm.prod_comp]
    apply Finset.prod_congr rfl
    intro l _
    rw [hColumns]
    rfl
  have hFour : (∏ i, P i) = ∏ l ∈ Finset.univ.filter (fun l : PreparationRosterLeaf d jobs => jobs[l.1] ≠ .ccz), value l := by
    simp only [hProduct]
    rw [← Fintype.prod_sigma (fun t => value (e t).val),e.prod_comp (fun l => value l.val)]
    exact (Finset.prod_subtype _ (by simp) value).symm
  have hCcz : originalRosterCCZGraphComplement columns η chart.2 =
      (∏ l ∈ Finset.univ.filter (fun l : PreparationRosterLeaf d jobs => ¬jobs[l.1] ≠ .ccz), value l) * η z.2 := by
    unfold originalRosterCCZGraphComplement
    apply congrArg (fun c => c * η z.2)
    have hUnit (a : {l : PreparationRosterLeaf d jobs // jobs[l.1] = .ccz}) :
        columns a.val.1 a.val.2 ((bitsEquiv _).symm (fun r => chart.2.1 ⟨⟨a.val,r⟩,not_not_intro a.property⟩)) = value a.val := rfl
    simp only [hUnit]
    exact (Finset.prod_subtype _ (by simp) value).symm
  change (∏ l, value l) * η z.2 = (∏ i, P i) * originalRosterCCZGraphComplement columns η chart.2
  rw [hFour,hCcz,← mul_assoc,Finset.prod_filter_mul_prod_filter_not]

/-- The original ciphertext operator acts on the graph's selected leaf
product through exactly the Four frontier and its CCZ spectator chart. -/
theorem originalRosterSelectedGraphSplit_cipher
    (V : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i))) (s : FourJobs jobs → ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    {S O : Type*} [Fintype S] (η : S → ℂ)
    (G : Matrix O ((LeafRows v d jobs → Bool) × S) ℂ) :
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let E := originalRosterSelectedGraphSplit v d jobs S
    ∀ (F : FourOriginalRosterClear d width pattern V s 0),
    (∀ i l, wordPadMatrix (R.originalRosterLeafPads i l.val) *ᵥ (F i).columns l =
      columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    G *ᵥ (fun z : (LeafRows v d jobs → Bool) × S => (∏ l : PreparationRosterLeaf d jobs,
      columns l.1 l.2 ((bitsEquiv _).symm fun r => z.1 ⟨l,r⟩)) * η z.2) =
      G.submatrix id E.symm *ᵥ F.padded (fun i l => R.originalRosterLeafPads i l.val)
        (originalRosterCCZGraphComplement columns η) := by
  intro width pattern E F hColumns
  let φ := F.padded (fun i l => R.originalRosterLeafPads i l.val) (originalRosterCCZGraphComplement columns η)
  have hK : (fun z : (LeafRows v d jobs → Bool) × S => (∏ l : PreparationRosterLeaf d jobs,
      columns l.1 l.2 ((bitsEquiv _).symm fun r => z.1 ⟨l,r⟩)) * η z.2) = φ ∘ E :=
    funext fun z => R.originalRosterSelectedGraphSplit_padded V s columns η z F hColumns
  rw [hK]
  funext o
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.submatrix_apply,Function.comp_apply,Matrix.row,id_eq]
  simpa only [Equiv.symm_apply_apply] using E.sum_comp (fun z => G o (E.symm z) * φ z)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
