import Theorems.Lem_QSampVerif_ProtocolSelectedResourceHandoff

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private theorem take_sum_mono (xs : List ℕ) {i j : ℕ} (h : i ≤ j) : (xs.take i).sum ≤ (xs.take j).sum := by
  have hTake : (xs.take j).take i = xs.take i := by rw [List.take_take,Nat.min_eq_left h]
  conv_rhs => rw [← List.take_append_drop i (xs.take j)]
  rw [hTake,List.sum_append]
  exact Nat.le_add_right _ _

/-- Distinct chronological preparation copies have disjoint vertex intervals. -/
theorem mbqcVerifierCopies_separated (start : ℕ) (plans : List MBQCCopyPlan)
    (i j : Fin (mbqcVerifierCopies 0 0 start plans).length) (h : i.val < j.val) :
    let p := (mbqcVerifierCopies 0 0 start plans)[i]
    let q := (mbqcVerifierCopies 0 0 start plans)[j]
    p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ q.layout.firstVertex := by
  dsimp only
  rw [mbqcVerifierCopies_at_zero start plans i,mbqcVerifierCopies_at_zero start plans j]
  let xs := (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices
  have hi : i.val < xs.length := by simpa [xs] using (show i.val < plans.length by simpa using i.isLt)
  change mbqcPlanVertices (plans.take i.val) + _ ≤ mbqcPlanVertices (plans.take j.val)
  have hL : mbqcPlanVertices (plans.take i.val) = (xs.take i.val).sum := by
    simp only [xs,mbqcPlanVertices,List.map_take]
  have hR : mbqcPlanVertices (plans.take j.val) = (xs.take j.val).sum := by
    simp only [xs,mbqcPlanVertices,List.map_take]
  have hSize := take_sum_mono xs (show i.val+1 ≤ j.val from h)
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton] at hSize
  rw [hL,hR]
  simpa only [xs,List.getElem_map,Fin.getElem_fin,MBQCCopyPlan.dimensions,MBQCDimensions.vertices] using hSize

/-- Each selected resource wire lies inside its original preparation copy's vertex interval. -/
theorem preparationResourceWire_interval {ambient : ℕ} (k : PreparationTreeKind) (v base : ℕ)
    (p : MBQCVerifierCopy) (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ ambient)
    (r : Fin (k.resourceRows v)) :
    base+p.layout.firstVertex ≤ (preparationResourceWire k v base p hShape hFit r).val ∧
      (preparationResourceWire k v base p hShape hFit r).val <
        base+p.layout.firstVertex+p.layout.columns*p.layout.rows := by
  have hRows := (k.resourceRows_le v).trans_eq (congrArg Prod.fst hShape).symm
  have hc : 0 < p.layout.columns := by
    rw [show p.layout.columns = (k.dimensions v).2 from congrArg Prod.snd hShape]
    simp [PreparationTreeKind.dimensions]
  have hSize : (p.layout.columns-1)*p.layout.rows+p.layout.rows = p.layout.columns*p.layout.rows := by
    rw [← Nat.succ_mul,show (p.layout.columns-1).succ = p.layout.columns from Nat.sub_add_cancel hc]
  change base+p.layout.firstVertex ≤ base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val ∧
    base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val <
      base+p.layout.firstVertex+p.layout.columns*p.layout.rows
  have hr := r.isLt.trans_le hRows
  omega

/-- All the information needed to place the selected leaf bank on the
preparation prover's existing core. Each index was selected by the
disclosure of that run and has the bank's common resource shape. -/
structure PreparationLeafPlacement (k : PreparationTreeKind) (v base ambient sourceRounds : ℕ)
    (plans : List MBQCCopyPlan) where
  selected : List ℕ
  first : ℕ
  distinct : selected.Nodup
  fits : ∀ (j : ℕ), j ∈ selected →
    ∃ hi : first+j < (mbqcVerifierCopies 0 0 sourceRounds plans).length,
      let p := (mbqcVerifierCopies 0 0 sourceRounds plans)[first+j]'hi
      (p.layout.rows,p.layout.columns) = k.dimensions v ∧
      base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ ambient

namespace PreparationLeafPlacement

variable {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)

noncomputable def copyIndex (i : Fin L.selected.length) : Fin (mbqcVerifierCopies 0 0 sourceRounds plans).length :=
  ⟨L.first+L.selected[i],(L.fits L.selected[i] (List.getElem_mem i.isLt)).choose⟩

noncomputable def wire (i : Fin L.selected.length) : Fin (k.resourceRows v) ↪ Fin ambient :=
  let h := (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec
  preparationResourceWire k v base ((mbqcVerifierCopies 0 0 sourceRounds plans)[L.copyIndex i]) h.1 h.2

private theorem copyIndex_injective : Function.Injective L.copyIndex := by
  intro i j h
  have hValue : L.first+L.selected[i] = L.first+L.selected[j] := congrArg Fin.val h
  exact List.nodup_iff_injective_getElem.mp L.distinct (Nat.add_left_cancel hValue)

private theorem wire_lt (i j : Fin L.selected.length) (h : (L.copyIndex i).val < (L.copyIndex j).val)
    (r s : Fin (k.resourceRows v)) : (L.wire i r).val < (L.wire j s).val := by
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let p := copies[L.copyIndex i]
  let q := copies[L.copyIndex j]
  have hLayout : p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ q.layout.firstVertex :=
    mbqcVerifierCopies_separated sourceRounds plans (L.copyIndex i) (L.copyIndex j) h
  have hpShape := (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec
  have hqShape := (L.fits L.selected[j] (List.getElem_mem j.isLt)).choose_spec
  have hp : (L.wire i r).val < base+p.layout.firstVertex+p.layout.columns*p.layout.rows :=
    (preparationResourceWire_interval k v base p hpShape.1 hpShape.2 r).2
  have hq : base+q.layout.firstVertex ≤ (L.wire j s).val :=
    (preparationResourceWire_interval k v base q hqShape.1 hqShape.2 s).1
  omega

/-- The selected preparation ciphertexts occupy a single injectively
addressed bank in their disclosed leaf order and native row order. -/
noncomputable def placement : Fin L.selected.length × Fin (k.resourceRows v) ↪ Fin ambient where
  toFun a := L.wire a.1 a.2
  inj' := by
    intro a b he
    have hv : (L.wire a.1 a.2).val = (L.wire b.1 b.2).val := congrArg Fin.val he
    have hIndex : L.copyIndex a.1 = L.copyIndex b.1 := by
      apply Fin.ext
      rcases lt_trichotomy (L.copyIndex a.1).val (L.copyIndex b.1).val with h | h | h
      · exact False.elim ((Nat.ne_of_lt (L.wire_lt a.1 b.1 h a.2 b.2)) hv)
      · exact h
      · exact False.elim ((Nat.ne_of_lt (L.wire_lt b.1 a.1 h b.2 a.2)) hv.symm)
    have hFirst := L.copyIndex_injective hIndex
    apply Prod.ext hFirst
    change L.wire a.1 a.2 = L.wire b.1 b.2 at he
    exact (L.wire a.1).injective (by rwa [← hFirst] at he)

/-- Tie the typed placement to the exact wire field in the accepted
preparation record, preserving the matching terminal Pauli key field. -/
theorem record_eq (keys : List Str) (i : Fin L.selected.length) :
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let firstKey := mbqcTerminalKeyIndex copies (L.copyIndex i).val 0
    (preparationSelectedRunBank k v base L.first copies keys L.selected)[i.val]'(by simp [preparationSelectedRunBank]) =
      tup [wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (i,r)),
        tup ((keys.drop firstKey).take (k.resourceRows v))] := by
  intro copies firstKey
  let p := copies[L.copyIndex i]
  have hp := (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec
  have h := preparationSelectedResourceRecord_eq k v base firstKey p keys hp.1 hp.2
  simp only [preparationSelectedRunBank,List.getElem_map]
  change preparationSelectedResourceRecord k v base firstKey
    (copies.getD (L.copyIndex i).val ⟨⟨0,0,0,0,0⟩,.trap false⟩) keys = _
  rw [List.getD_eq_getElem _ _ (L.copyIndex i).isLt]
  exact h

end PreparationLeafPlacement

private theorem preparationRevealRow_leaves (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) (i : Fin jobs.length) :
    let row := (preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[])
    row.2.Nodup ∧ row.2.length = jobs[i].realCopies depth := by
  intro row
  have hi : i.val < tapes.length := hLen ▸ i.isLt
  let q := preparationRunPlans v π (preparationRunTapeFromWord jobs[i] depth bits tapes[i.val])
  have hZip : (jobs.zip tapes)[i.val]? = some (jobs[i],tapes[i.val]) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem hi⟩
  have hRow : row = (mbqcRealMask q,mbqcRealPositions q) := by
    change (preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[]) = _
    rw [List.getD_eq_getElem?_getD]
    simp only [preparationRosterRevealRows,List.getElem?_map,hZip]
    rfl
  rw [hRow]
  exact ⟨(List.nodup_range).filter _,preparationRunPlans_realPositions v π _⟩

/-- Take the exact disclosed row of one roster job and retain its original
wire addresses, from the same chronological layout as the terminal keys. -/
noncomputable def preparationRosterLeafPlacement (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) (i : Fin jobs.length) :
    PreparationLeafPlacement jobs[i] v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes) where
  selected := ((preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[])).2
  first := preparationRevealCopyOffset (preparationRosterRevealRows v depth bits π jobs tapes) i.val
  distinct := (preparationRevealRow_leaves v depth bits π jobs tapes hLen i).1
  fits j hj := by
    obtain ⟨h,hShape,hFit,_⟩ := preparationRosterSelected_fits v depth bits base ambient sourceRounds π jobs tapes keys
      hLen hData hKeys i j hj
    exact ⟨h,hShape,hFit⟩

theorem preparationRosterLeafPlacement_count (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) (i : Fin jobs.length) :
    (preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i).selected.length =
      jobs[i].realCopies depth :=
  (preparationRevealRow_leaves v depth bits π jobs tapes hLen i).2

end QSampVerif
