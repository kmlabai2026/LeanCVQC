import Theorems.Lem_QSampVerif_NativeDistillationKeyColumn

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.PreparationLeafPlacement

open QAlgorithms QAlgorithms.Complexity Distillation

variable {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)

/-- Use the same wire table and matching Pauli slice as the selected
resource record. In particular, neither bank is renumbered at handoff. -/
noncomputable def distillationBank (keys : List Str) : List (Str × List Str) :=
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  List.ofFn fun j : Fin L.selected.length =>
    (wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (j,r)),
      (keys.drop (mbqcTerminalKeyIndex copies (L.copyIndex j).val 0)).take (k.resourceRows v))

@[simp] theorem distillationBank_length (keys : List Str) :
    (L.distillationBank keys).length = L.selected.length := List.length_ofFn

/-- The typed terminal pads are read directly from the serialized private
bank in the accepted preparation handoff. -/
theorem distillationBank_encode (keys : List Str) :
    distillationKeyRecords (L.distillationBank keys) =
      tup (preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected) := by
  apply congrArg tup
  apply List.ext_getElem
  · simp [preparationSelectedRunBank]
  · intro i hi hj
    let j : Fin L.selected.length := ⟨i,by simpa only [List.length_map,distillationBank_length] using hi⟩
    rw [List.getElem_map]
    have hI : i < (L.distillationBank keys).length := by
      simpa only [L.distillationBank_length] using j.isLt
    change tup [((L.distillationBank keys)[i]'hI).1,
      tup ((L.distillationBank keys)[i]'hI).2] = _
    simp only [distillationBank,List.getElem_ofFn]
    exact (L.record_eq keys j).symm

theorem distillationBank_enough (keys : List Str)
    (hKeys : ∀ j : Fin L.selected.length,
      mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0+k.resourceRows v ≤ keys.length) :
    ∀ leaf ∈ L.distillationBank keys, k.resourceRows v ≤ leaf.2.length := by
  intro leaf hLeaf
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hLeaf
  change k.resourceRows v ≤ ((keys.drop
    (mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0)).take (k.resourceRows v)).length
  rw [List.length_take,List.length_drop,Nat.min_eq_left]
  exact Nat.le_sub_of_add_le' (hKeys j)

theorem distillationBank_digits (keys : List Str) (hKeys : ∀ w ∈ keys, w.length ≤ 2) :
    ∀ leaf ∈ L.distillationBank keys, ∀ w ∈ leaf.2, w.length ≤ 2 := by
  intro leaf hLeaf
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hLeaf
  intro w hw
  exact hKeys w (List.mem_of_mem_drop (List.mem_of_mem_take hw))

/-- Replay the live X/Z pad at any coordinate of a selected subtree using
the terminal records actually emitted by MBQC. -/
theorem distillationKeyColumnFromRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement k v base ambient sourceRounds plans) (keys : List Str)
      (pattern : Fin (k.resourceRows v) → Bool) (first height : ℕ) (i : Fin (k.resourceRows v)),
      first+4^height ≤ L.selected.length →
      (∀ j : Fin L.selected.length,
        mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0+k.resourceRows v ≤ keys.length) →
      (∀ w ∈ keys, w.length ≤ 2) →
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let bank := preparationSelectedRunBank k v base L.first copies keys L.selected
      let key := distillationReplayKey pattern (terminalDistillationLeaves (L.distillationBank keys)) first height
      f (tup [unary first,unary (4^height),unary i.val,tup bank,[pattern i]]) =
        [decide (key.1 i = 1),decide (key.2 i = 1)] := by
  obtain ⟨f,hf,h⟩ := nativeDistillationReplayKeyColumn_polytime
  refine ⟨f,hf,?_⟩
  intro k v base ambient sourceRounds plans L keys pattern first height i hFit hKeys hDigits copies bank key
  have hEnc : distillationKeyRecords (L.distillationBank keys) = tup bank := L.distillationBank_encode keys
  have hLeaves : first+4^height ≤ (L.distillationBank keys).length := by rwa [L.distillationBank_length]
  rw [← hEnc]
  exact h pattern (L.distillationBank keys) first height i hLeaves
    (L.distillationBank_enough keys hKeys) (L.distillationBank_digits keys hDigits)

end QSampVerif.PreparationLeafPlacement

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Every real copy has all resource key rows inside the matching
terminal slice of the accepted preparation log. -/
theorem preparationRosterLeafPlacement_keyWidth (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) (i : Fin jobs.length) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
    ∀ j : Fin L.selected.length,
      mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes))
        (L.copyIndex j).val 0+jobs[i].resourceRows v ≤ keys.length := by
  intro L j
  have hSelected : L.selected[j] ∈ ((preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[])).2 :=
    List.getElem_mem j.isLt
  obtain ⟨hPos,hShape,_,hSize⟩ :=
    preparationRosterSelected_fits v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i _ hSelected
  have hWidth := (jobs[i].resourceRows_le v).trans_eq (congrArg Prod.fst hShape).symm
  exact (Nat.add_le_add_left hWidth _).trans hSize

/-- The selected wire and key record appears at that same job index in
the original accepted preparation roster. -/
theorem preparationRosterLeafPlacement_at (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) (i : Fin jobs.length) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
    let copies := mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    (preparationSelectedRosterBank v base jobs reveals copies keys)[i.val]? =
      some (tup (preparationSelectedRunBank jobs[i] v base L.first copies keys L.selected)) := by
  intro L copies reveals
  change ((List.range jobs.length).map _)[i.val]? = _
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_range] using i.isLt),
    List.getElem_range]
  change some (tup (preparationSelectedRunBank (jobs.getD i.val .zero) v base
    (preparationRevealCopyOffset reveals i.val) copies keys (reveals.getD i.val ([],[])).2)) = _
  rw [List.getD_eq_getElem _ _ i.isLt]
  rfl

theorem PreparationTreeKind.realCopies_of_four (k : PreparationTreeKind) (depth : ℕ) (h : k ≠ .ccz) :
    k.realCopies depth = 4^depth := by
  cases k <;> simp_all [PreparationTreeKind.realCopies,PreparationTreeKind.arity]

end QSampVerif
