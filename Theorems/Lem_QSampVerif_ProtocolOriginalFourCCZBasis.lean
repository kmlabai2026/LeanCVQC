import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourComplements
import Theorems.Lem_QSampVerif_ProtocolFourOriginalKeptRoots

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary
open FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ

/-- Every selected elementary row of the original unopened CCZ leaves. -/
abbrev OriginalRosterCCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : (Σ l : PreparationRosterLeaf d jobs, Fin (jobs[l.1].resourceRows v)) // ¬ jobs[a.1.1] ≠ .ccz}

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev AfterFourOutside := {w : Fin ambient // w ∉ Set.range R.originalRosterRootPlace}

private def originalRosterCCZAddress (a : OriginalRosterCCZRows v d jobs) : PreparedRosterAddress v d jobs :=
  ⟨a.1.1.1,a.1.1.2,a.1.2⟩

/-- Each original unopened CCZ row is outside the selected Four roots,
with its original physical address in the honest preparation ambient. -/
def originalRosterCCZAfterFourPlace : OriginalRosterCCZRows v d jobs ↪ R.AfterFourOutside where
  toFun a := ⟨R.originalWirePlacement (originalRosterCCZAddress a),by
    rintro ⟨q,hq⟩
    have he := R.originalWirePlacement.injective hq
    have hj : originalRosterJobIndex jobs q.1 = a.1.1.1 := congrArg Sigma.fst he
    exact originalRosterJobIndex_four q.1
      ((congrArg (fun j : Fin jobs.length => jobs[j]) hj).trans (not_not.mp a.2))⟩
  inj' a b h := by
    have he := R.originalWirePlacement.injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun p : PreparedRosterAddress v d jobs =>
      (⟨⟨p.1,p.2.1⟩,p.2.2⟩ : Σ l : PreparationRosterLeaf d jobs, Fin (jobs[l.1].resourceRows v))) he)

abbrev OriginalRosterAfterFourCCZOutsideWire :=
  {w : R.AfterFourOutside // w ∉ Set.range R.originalRosterCCZAfterFourPlace}

abbrev OriginalRosterAfterFourCCZOutside := R.OriginalRosterAfterFourCCZOutsideWire → Bool

abbrev OriginalRosterAfterFourCCZWords (v d : ℕ) (jobs : List PreparationTreeKind) :=
  FourOriginalRosterWords d (originalRosterWidth jobs v) (Cuts jobs d) × (OriginalRosterCCZRows v d jobs → Bool)

/-- The physical post-Four chart holds the surviving Four words and all
unopened CCZ leaf words, together with the untouched outside wires. -/
def originalRosterAfterFourCCZBasis :
    Qubits ambient ≃ OriginalRosterAfterFourCCZWords v d jobs × R.OriginalRosterAfterFourCCZOutside :=
  let place := R.originalRosterCCZAfterFourPlace
  let ccz := ((Equiv.ofInjective place place.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  let readCCZ := (Equiv.arrowCongr ccz.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  (R.originalRosterRootPhysicalBasis.trans ((Equiv.refl _).prodCongr readCCZ)).trans
    (Equiv.prodAssoc _ _ _).symm

theorem originalRosterAfterFourCCZBasis_four (x : Qubits ambient) :
    (R.originalRosterAfterFourCCZBasis x).1.1 = R.originalRosterTerminalWords x := rfl

theorem originalRosterAfterFourCCZBasis_ccz (x : Qubits ambient) (a : OriginalRosterCCZRows v d jobs) :
    (R.originalRosterAfterFourCCZBasis x).1.2 a =
      x (R.originalWirePlacement ⟨a.1.1.1,a.1.1.2,a.1.2⟩) := rfl

theorem originalRosterAfterFourCCZBasis_outside (x : Qubits ambient)
    (w : {w : R.AfterFourOutside // w ∉ Set.range R.originalRosterCCZAfterFourPlace}) :
    (R.originalRosterAfterFourCCZBasis x).2 w = x w.val.val := rfl

/-- The read of the joint active words depends on the selected wires,
independently of the recorded pads on those wires. -/
theorem originalRosterAfterFourCCZWords_eq_of_wirePlacement {bits' base' sourceRounds' : ℕ}
    {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (Q : FourRosterReplay v d bits' base' ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hPlace : R.originalWirePlacement = Q.originalWirePlacement) (x : Qubits ambient) :
    (R.originalRosterAfterFourCCZBasis x).1 = (Q.originalRosterAfterFourCCZBasis x).1 := by
  apply Prod.ext
  · rw [R.originalRosterAfterFourCCZBasis_four,Q.originalRosterAfterFourCCZBasis_four]
    funext j l
    change R.originalRosterRootWord j x = Q.originalRosterRootWord j x
    simp only [originalRosterRootWord,hPlace]
  · funext a
    simp only [originalRosterAfterFourCCZBasis_ccz,hPlace]

theorem originalRosterAfterFourCCZOutside_disjoint
    (w : {w // w ∉ Set.range R.originalRosterCCZAfterFourPlace}) :
    w.val.val ∉ forestSelectedWires R.originalWirePlacement isPreparedLeaf := by
  rintro ⟨a,ha,hw⟩
  by_cases hc : jobs[a.1] = .ccz
  · let q : OriginalRosterCCZRows v d jobs := ⟨⟨⟨a.1,a.2.1⟩,a.2.2⟩,not_not_intro hc⟩
    exact w.2 ⟨q,Subtype.ext hw⟩
  · let wire := w.val.val
    have hKeep : wire ∈ forestSelectedWires R.originalWirePlacement (fun a => jobs[a.1] ≠ .ccz ∧ a.2.val = 0) :=
      ⟨a,⟨hc,ha.resolve_left hc⟩,hw⟩
    exact w.val.2 ((congrArg (fun t : Set (Fin ambient) => wire ∈ t) R.originalRosterRootPlace_range).mpr hKeep)

/-- Any physical wire outside the selected prepared addresses has its
unchanged coordinate in the final outside chart. -/
def originalRosterAfterFourCCZOutsideIndex (w : Fin ambient)
    (hw : w ∉ forestSelectedWires R.originalWirePlacement isPreparedLeaf) :
    R.OriginalRosterAfterFourCCZOutsideWire := by
  have hFour : w ∉ Set.range R.originalRosterRootPlace := by
    rintro ⟨j,hj⟩
    exact hw ⟨⟨originalRosterJobIndex jobs j.1,originalRosterRootLeaf d j.1,j.2⟩,Or.inr rfl,hj⟩
  let four : R.AfterFourOutside := ⟨w,hFour⟩
  have hCCZ : four ∉ Set.range R.originalRosterCCZAfterFourPlace := by
    rintro ⟨q,hq⟩
    exact hw ⟨⟨q.1.1.1,q.1.1.2,q.1.2⟩,Or.inl (not_not.mp q.2),congrArg Subtype.val hq⟩
  exact ⟨four,hCCZ⟩

theorem originalRosterAfterFourCCZOutsideIndex_val (w : Fin ambient)
    (hw : w ∉ forestSelectedWires R.originalWirePlacement isPreparedLeaf) :
    (R.originalRosterAfterFourCCZOutsideIndex w hw).val.val = w := rfl

/-- The geometric CCZ complement from graph preparation is the same
unopened physical tensor after the Four projections. The carried
spectator is still on its original factor. -/
theorem originalRosterAfterFourCCZComplement (columns : Columns v d jobs) {S : Type*}
    (η : S → ℂ) (x : Qubits ambient) (r : S) :
    originalRosterCCZGraphComplement columns η ((R.originalRosterAfterFourCCZBasis x).1.2,r) =
      forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] = .ccz) columns x * η r := by
  unfold originalRosterCCZGraphComplement forestSelectedProduct
  apply congrArg (· * η r)
  simp only [originalRosterAfterFourCCZBasis_ccz]
  exact (Finset.prod_subtype (p := fun a : PreparationRosterLeaf d jobs => jobs[a.1] = .ccz)
    _ (fun _ => by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
    (fun a => forestColumn R.originalWirePlacement columns a x)).symm

/-- A clean intermediate Four column gives the genuine padded root
column on each physical surviving row, beside the untouched arbitrary
CCZ input and the same spectator. -/
theorem originalRosterAfterFourCCZIdeal
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j))) (s : FourJobs jobs → ℂ)
    (hFrame : ∀ j : FourJobs jobs, let i := originalRosterJobIndex jobs j
      mixedSingleWalsh (publicFrameSplit (jobs[i].distillationOrientation v))
        (jobs[i].plainResourceColumn v (R.originalJobSecret i) π) = cssAmplitudes (V j) (s j))
    (columns : Columns v d jobs) {S : Type*} (η : S → ℂ) (x : Qubits ambient) (r : S) :
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let z := (R.originalRosterAfterFourCCZBasis x).1
    (fourOriginalRosterIdealRoots d width pattern V s).padded
        (fun j _ => R.originalRosterKeyTape.1 j) (originalRosterCCZGraphComplement columns η) (z.1,(z.2,r)) =
      ((∏ j : FourJobs jobs, R.originalRosterPaddedRoot j (R.originalRosterRootWord j x)) *
        forestSelectedProduct R.originalWirePlacement (fun a => jobs[a.1] = .ccz) columns x) * η r := by
  intro width pattern z
  have hRoot := R.originalRosterIdealRoots_onOriginalWords V s hFrame
    (originalRosterCCZGraphComplement columns η) x (z.2,r)
  rw [show z.1 = R.originalRosterTerminalWords x from R.originalRosterAfterFourCCZBasis_four x]
  exact hRoot.trans (by rw [R.originalRosterAfterFourCCZComplement columns η x r,mul_assoc])

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
