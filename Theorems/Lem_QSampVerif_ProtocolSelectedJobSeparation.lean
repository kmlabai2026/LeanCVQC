import Theorems.Lem_QSampVerif_ProtocolSelectedLeafPlacement

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private theorem take_sum_mono (xs : List ℕ) {i j : ℕ} (h : i ≤ j) : (xs.take i).sum ≤ (xs.take j).sum := by
  have hTake : (xs.take j).take i = xs.take i := by rw [List.take_take,Nat.min_eq_left h]
  conv_rhs => rw [← List.take_append_drop i (xs.take j)]
  rw [hTake,List.sum_append]
  exact Nat.le_add_right _ _

/-- The selected copies keep the chronological order of their original jobs. -/
theorem preparationRosterLeafPlacement_copyIndex_lt
    (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (i j : Fin jobs.length) (hij : i.val < j.val) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
    let K := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
    ∀ (a : Fin L.selected.length) (b : Fin K.selected.length), (L.copyIndex a).val < (K.copyIndex b).val := by
  let plans := preparationRosterPlans v depth bits π jobs tapes
  let reveals := preparationRosterRevealRows v depth bits π jobs tapes
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
  let K := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  change ∀ (a : Fin L.selected.length) (b : Fin K.selected.length), (L.copyIndex a).val < (K.copyIndex b).val
  intro a b
  have hSelected : L.selected[a] < jobs[i].copies depth :=
    preparationRosterRevealRows_selected v depth bits π jobs tapes hLen i L.selected[a] (List.getElem_mem a.isLt)
  let widths := jobs.map (fun k => k.copies depth)
  have hFirst : L.first = (widths.take i.val).sum := by
    change preparationRevealCopyOffset reveals i.val = _
    rw [preparationRevealCopyOffset_eq v depth bits π jobs tapes hLen i.val, List.map_take]
  have hSecond : K.first = (widths.take j.val).sum := by
    change preparationRevealCopyOffset reveals j.val = _
    rw [preparationRevealCopyOffset_eq v depth bits π jobs tapes hLen j.val, List.map_take]
  have hWidths : i.val < widths.length := by simpa only [widths,List.length_map] using i.isLt
  have hPrefix := take_sum_mono widths (show i.val+1 ≤ j.val by omega)
  rw [List.take_succ_eq_append_getElem hWidths,List.sum_append,List.sum_singleton,← hFirst,← hSecond] at hPrefix
  have hWidth : widths[i.val] = jobs[i].copies depth := by simp only [widths,List.getElem_map]; rfl
  rw [hWidth] at hPrefix
  change L.first+L.selected[a] < K.first+K.selected[b]
  omega

/-- Original physical wire intervals are strictly ordered across
distinct preparation jobs, even after independently selecting leaves
and retaining the first root of each four-ary run. -/
theorem preparationRosterLeafPlacement_wire_lt
    (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (i j : Fin jobs.length) (hij : i.val < j.val) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
    let K := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
    ∀ (a : Fin L.selected.length) (b : Fin K.selected.length)
      (r : Fin (jobs[i].resourceRows v)) (s : Fin (jobs[j].resourceRows v)),
      (L.wire a r).val < (K.wire b s).val := by
  let plans := preparationRosterPlans v depth bits π jobs tapes
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  intro L K a b r s
  have hOrder : (L.copyIndex a).val < (K.copyIndex b).val :=
    preparationRosterLeafPlacement_copyIndex_lt v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i j hij a b
  let p := copies[L.copyIndex a]
  let q := copies[K.copyIndex b]
  have hCopies : p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ q.layout.firstVertex :=
    mbqcVerifierCopies_separated sourceRounds plans (L.copyIndex a) (K.copyIndex b) hOrder
  have hL := (L.fits L.selected[a] (List.getElem_mem a.isLt)).choose_spec
  have hK := (K.fits K.selected[b] (List.getElem_mem b.isLt)).choose_spec
  have hp : (L.wire a r).val < base+p.layout.firstVertex+p.layout.columns*p.layout.rows :=
    (preparationResourceWire_interval jobs[i] v base p hL.1 hL.2 r).2
  have hq : base+q.layout.firstVertex ≤ (K.wire b s).val :=
    (preparationResourceWire_interval jobs[j] v base q hK.1 hK.2 s).1
  omega

/-- Logical location of an authenticated physical address in the
original accepted jobs, their selected leaves and within-copy rows. -/
abbrev PreparedRosterAddress (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth) × Fin (jobs[j].resourceRows v)

/-- Exact original wire embedding on the entire accepted preparation
roster. No assumption of address disjointness is needed beyond the
verified source geometry and selected-copy records. -/
noncomputable def preparationRosterWirePlacement
    (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) : PreparedRosterAddress v depth jobs ↪ Fin ambient := by
  let L (j : Fin jobs.length) :=
    preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  let count (j : Fin jobs.length) := preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π
    jobs tapes keys hLen hData hKeys j
  let within j := ((finCongr (count j).symm).toEmbedding.prodMap (Function.Embedding.refl _)).trans (L j).placement
  refine ⟨fun a => within a.1 a.2,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hSame : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · have ht := preparationRosterLeafPlacement_wire_lt v depth bits base ambient sourceRounds π jobs tapes keys
        hLen hData hKeys i j hij (Fin.cast (count i).symm a.1) (Fin.cast (count j).symm b.1) a.2 b.2
      exact (Nat.ne_of_lt ht (congrArg Fin.val h)).elim
    · exact hij
    · have ht := preparationRosterLeafPlacement_wire_lt v depth bits base ambient sourceRounds π jobs tapes keys
        hLen hData hKeys j i hji (Fin.cast (count j).symm b.1) (Fin.cast (count i).symm a.1) b.2 a.2
      exact (Nat.ne_of_lt ht (congrArg Fin.val h.symm)).elim
  subst j
  exact congrArg (Sigma.mk i) ((within i).injective h)

end QSampVerif
