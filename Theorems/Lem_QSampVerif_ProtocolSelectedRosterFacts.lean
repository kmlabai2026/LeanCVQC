import Theorems.Lem_QSampVerif_ProtocolSelectedRosterBank
import Theorems.Lem_QSampVerif_ProtocolPreparationReveal
import Theorems.Lem_QSampVerif_RSPAcceptedTerminalBank

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval HNTest

/-- The typed public reveal rows of the actual private plan, with the
selected leaves listed in their original copy order. -/
noncomputable def preparationRosterRevealRows (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) : List PreparationRevealRow :=
  (jobs.zip tapes).map fun p =>
    let plans := preparationRunPlans v π (preparationRunTapeFromWord p.1 ell bits p.2)
    (mbqcRealMask plans,mbqcRealPositions plans)

theorem preparationRosterReveals_eq (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) :
    preparationRosterReveals v ell bits π jobs tapes =
      (preparationRosterRevealRows v ell bits π jobs tapes).map preparationRevealRowCode := by
  simp only [preparationRosterReveals,preparationRosterRevealRows,List.map_map]
  apply List.map_congr_left
  intro p _
  exact preparationRunPlans_revealsEveryReal v π (preparationRunTapeFromWord p.1 ell bits p.2)

theorem preparationRosterRevealRows_length (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) :
    (preparationRosterRevealRows v ell bits π jobs tapes).length = jobs.length := by
  simp [preparationRosterRevealRows,hLen]

private theorem preparationRosterRevealRows_masks (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) :
    (preparationRosterRevealRows v ell bits π jobs tapes).map (fun p => p.1.length) = jobs.map (fun k => k.copies ell) := by
  induction jobs generalizing tapes with
  | nil => rfl
  | cons k ks ih =>
    cases tapes with
    | nil => simp at hLen
    | cons raw rest =>
      have hTail : ks.length = rest.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hLen
      let plans := preparationRunPlans v π (preparationRunTapeFromWord k ell bits raw)
      have hHead : (mbqcRealMask plans).length = k.copies ell := (List.length_map ..).trans List.length_ofFn
      change (mbqcRealMask plans).length :: (preparationRosterRevealRows v ell bits π ks rest).map (fun p => p.1.length) = _
      rw [hHead,ih rest hTail]
      rfl

theorem preparationRevealCopyOffset_eq (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) (i : ℕ) :
    preparationRevealCopyOffset (preparationRosterRevealRows v ell bits π jobs tapes) i =
      ((jobs.take i).map fun k => k.copies ell).sum := by
  unfold preparationRevealCopyOffset
  rw [List.map_take,preparationRosterRevealRows_masks v ell bits π jobs tapes hLen,← List.map_take]

/-- A selected copy stays within its own original preparation job. -/
theorem preparationRosterRevealRows_selected (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length)
    (i : Fin jobs.length) (j : ℕ)
    (hj : j ∈ ((preparationRosterRevealRows v ell bits π jobs tapes).getD i.val ([],[])).2) :
    j < jobs[i].copies ell := by
  have hi : i.val < tapes.length := hLen ▸ i.isLt
  let qp := preparationRunPlans v π (preparationRunTapeFromWord jobs[i] ell bits tapes[i.val])
  have hZip : (jobs.zip tapes)[i.val]? = some (jobs[i],tapes[i.val]) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem hi⟩
  have hRow : (preparationRosterRevealRows v ell bits π jobs tapes).getD i.val ([],[]) = (mbqcRealMask qp,mbqcRealPositions qp) := by
    rw [List.getD_eq_getElem?_getD]
    simp only [preparationRosterRevealRows,List.getElem?_map,hZip]
    rfl
  rw [hRow] at hj
  have hRange := List.mem_range.mp (List.mem_filter.mp hj).1
  exact hRange.trans_le (show qp.length ≤ jobs[i].copies ell from List.length_ofFn.le)

private theorem preparationGeometry_length (v ell : ℕ) (jobs : List PreparationTreeKind) :
    (preparationGeometry v ell jobs).length = (jobs.map fun k => k.copies ell).sum := by
  simp only [preparationGeometry,List.length_flatMap,List.length_replicate]

/-- A local leaf index maps to the correct public copy geometry even when
other resource kinds occupy the preceding runs. -/
theorem preparationGeometry_at_run (v ell : ℕ) (jobs : List PreparationTreeKind) (i : Fin jobs.length)
    (j : ℕ) (hj : j < jobs[i].copies ell) :
    (preparationGeometry v ell jobs)[((jobs.take i.val).map fun k => k.copies ell).sum+j]? = some (jobs[i].dimensions v) := by
  let start := ((jobs.take i.val).map fun k => k.copies ell).sum
  let earlier := preparationGeometry v ell (jobs.take i.val)
  let this := List.replicate (jobs[i].copies ell) (jobs[i].dimensions v)
  let later := preparationGeometry v ell (jobs.drop (i.val+1))
  have hJobs : jobs.take i.val ++ jobs[i] :: jobs.drop (i.val+1) = jobs := by
    calc
      _ = jobs.take (i.val+1) ++ jobs.drop (i.val+1) := by
        rw [List.take_succ_eq_append_getElem i.isLt,List.append_assoc,List.singleton_append]
        rfl
      _ = jobs := List.take_append_drop ..
  have hParts : preparationGeometry v ell jobs = earlier ++ this ++ later := by
    conv_lhs => rw [← hJobs]
    simp only [earlier,this,later,preparationGeometry,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have hBefore : earlier.length = start := preparationGeometry_length v ell (jobs.take i.val)
  have hThis : this.length = jobs[i].copies ell := List.length_replicate
  change (preparationGeometry v ell jobs)[start+j]? = _
  rw [hParts,List.append_assoc,List.getElem?_append_right (by omega),hBefore,Nat.add_sub_cancel_left,
    List.getElem?_append_left (hThis.symm ▸ hj)]
  simp only [this,List.getElem?_replicate,if_pos hj]

private theorem mbqcVerifierCopies_dimensions (start : ℕ) (plans : List MBQCCopyPlan) :
    (mbqcVerifierCopies 0 0 start plans).map (fun p => (p.layout.rows,p.layout.columns)) = plans.map MBQCCopyPlan.dimensions := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < plans.length := by simpa only [List.length_map,mbqcVerifierCopies_length] using hi
    simp only [List.getElem_map]
    rw [mbqcVerifierCopies_at _ _ _ _ _ h]
    rfl

private theorem terminalSlice_fits {copies : List MBQCVerifierCopy} (i : ℕ) (hi : i < copies.length)
    (hCol : 0 < copies[i].layout.columns) :
    mbqcTerminalKeyIndex copies i 0+copies[i].layout.rows ≤ (copies.map MBQCVerifierCopy.terminalRounds).sum := by
  let ns := copies.map MBQCVerifierCopy.terminalRounds
  have hN : i < ns.length := by simpa only [ns,List.length_map] using hi
  have hAt : ns[i] = copies[i].layout.rows := by
    simp only [ns,List.getElem_map,MBQCVerifierCopy.terminalRounds,if_pos hCol]
  have hSum : (ns.take (i+1)).sum ≤ ns.sum := by
    conv_rhs => rw [← List.take_append_drop (i+1) ns]
    rw [List.sum_append]
    exact Nat.le_add_right _ _
  rw [List.take_succ_eq_append_getElem hN,List.sum_append,List.sum_singleton,hAt] at hSum
  simpa only [mbqcTerminalKeyIndex,Nat.add_zero] using hSum

/-- Every announced leaf has the right shape, physical address space,
and slice in the chronological terminal Pauli bank. -/
theorem preparationRosterSelected_fits (v ell bits base n start : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base + mbqcPlanVertices (preparationRosterPlans v ell bits π jobs tapes) ≤ n)
    (hKeys : ((mbqcVerifierCopies 0 0 start (preparationRosterPlans v ell bits π jobs tapes)).map
        MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) :
    let plans := preparationRosterPlans v ell bits π jobs tapes
    let copies := mbqcVerifierCopies 0 0 start plans
    let rows := preparationRosterRevealRows v ell bits π jobs tapes
    ∀ (i : Fin jobs.length) j, j ∈ (rows.getD i.val ([],[])).2 →
      let pos := preparationRevealCopyOffset rows i.val+j
      ∃ h : pos < copies.length,
        let p := copies[pos]'h
        (p.layout.rows,p.layout.columns) = jobs[i].dimensions v ∧
        base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n ∧
        mbqcTerminalKeyIndex copies pos 0+p.layout.rows ≤ keys.length := by
  intro plans copies rows i j hj pos
  have hLocal := preparationRosterRevealRows_selected v ell bits π jobs tapes hLen i j hj
  have hOffset := preparationRevealCopyOffset_eq v ell bits π jobs tapes hLen i.val
  have hGeometry := preparationGeometry_at_run v ell jobs i j hLocal
  rw [← hOffset] at hGeometry
  have hDims : copies.map (fun p => (p.layout.rows,p.layout.columns)) = preparationGeometry v ell jobs :=
    (mbqcVerifierCopies_dimensions start plans).trans (preparationRosterPlans_geometry v ell bits π jobs tapes hLen)
  have hAt : (copies.map (fun p => (p.layout.rows,p.layout.columns)))[pos]? = some (jobs[i].dimensions v) := by
    rw [hDims]
    exact hGeometry
  obtain ⟨h' ,hShape⟩ := List.getElem?_eq_some_iff.mp hAt
  have h : pos < copies.length := by simpa only [List.length_map] using h'
  have hp : copies[pos] ∈ copies := List.getElem_mem h
  have hb : copies[pos].layout.firstVertex+copies[pos].layout.columns*copies[pos].layout.rows ≤ mbqcPlanVertices plans :=
    (mbqcVerifierCopies_bounded start plans _ hp).1
  have hShape' : (copies[pos].layout.rows,copies[pos].layout.columns) = jobs[i].dimensions v := by
    simpa only [List.getElem_map] using hShape
  have hCols : 0 < copies[pos].layout.columns := by
    rw [show copies[pos].layout.columns = (jobs[i].dimensions v).2 from congrArg Prod.snd hShape']
    simp [PreparationTreeKind.dimensions]
  have hSpace : base+mbqcPlanVertices plans ≤ n := hData
  have hFit := (Nat.add_le_add_left hb base).trans hSpace
  exact ⟨h,hShape',by simpa only [Nat.add_assoc] using hFit,(terminalSlice_fits pos h hCols).trans hKeys⟩

end QSampVerif
