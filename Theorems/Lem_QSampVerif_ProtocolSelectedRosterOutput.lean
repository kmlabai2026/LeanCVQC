import Theorems.Lem_QSampVerif_ProtocolSelectedJobSeparation
import Theorems.Lem_QSampVerif_RSPMBQCSelectedOutput

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest HNTest.RSPMBQCSharedReplay HNTest.NativeMeasurement
open NativeFixedTranscript MBQCPadWord MBQCSharedRecords MBQCRecordedCopy MBQCCopyOutputMarginal
open scoped Matrix

noncomputable section

private theorem preparationRunPlans_selected {k : PreparationTreeKind} {depth bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k depth bits) (j : ℕ)
    (h : j ∈ mbqcRealPositions (preparationRunPlans v π tape)) :
    (preparationRunPlans v π tape)[j]? = some (fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none) := by
  let plans := preparationRunPlans v π tape
  let real := fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none
  obtain ⟨hIdx,hFlag⟩ := List.mem_filter.mp h
  have hIn : j < plans.length := List.mem_range.mp hIdx
  have hj : j < k.copies depth := by simpa only [plans,preparationRunPlans,mbqcPrivateCopyPlans,List.length_ofFn] using hIn
  let a : Fin (k.copies depth) := ⟨j,hj⟩
  have hPlan : plans[j] = mbqcPrivateCopyPlan real.shape.rows real.shape.columns real.angles (tape.trapMask.val a) (tape.colors a) := by
    simp only [plans,preparationRunPlans,mbqcPrivateCopyPlans,List.getElem_ofFn]
    rfl
  have hValid : plans[j].choice.isReal = true := by
    change (mbqcRealMask plans).getD j false = true at hFlag
    dsimp only [mbqcRealMask] at hFlag
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]),List.getElem_map] at hFlag
    exact hFlag
  change plans[j]? = some real
  rw [List.getElem?_eq_getElem hIn,hPlan]
  cases ht : tape.trapMask.val a
  · rfl
  · rw [hPlan,ht] at hValid
    cases hValid

/-- The copy index obtained by adding the real leaf's local position to
its job offset selects the literal privately generated plan. -/
theorem preparationRosterPlans_at_run (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length)
    (i : Fin jobs.length) (j : ℕ) (hj : j < jobs[i].copies depth) :
    let localTape := preparationRunTapeFromWord jobs[i] depth bits (tapes[i.val]'(hLen ▸ i.isLt))
    let start := preparationRevealCopyOffset (preparationRosterRevealRows v depth bits π jobs tapes) i.val
    (preparationRosterPlans v depth bits π jobs tapes)[start+j]? = (preparationRunPlans v π localTape)[j]? := by
  intro localTape start
  let pairs := jobs.zip tapes
  let render (p : PreparationTreeKind × Str) := preparationRunPlans v π (preparationRunTapeFromWord p.1 depth bits p.2)
  have hPairs : pairs.length = jobs.length := by simp [pairs,hLen]
  have hi : i.val < pairs.length := hPairs.symm ▸ i.isLt
  have hAt : pairs[i.val] = (jobs[i],tapes[i.val]'(hLen ▸ i.isLt)) := List.getElem_zip ..
  have hSplit : pairs = pairs.take i.val ++ pairs[i.val] :: pairs.drop (i.val+1) := by
    calc
      _ = pairs.take (i.val+1) ++ pairs.drop (i.val+1) := (List.take_append_drop ..).symm
      _ = _ := by rw [List.take_succ_eq_append_getElem hi,List.append_assoc,List.singleton_append]
  have hSize : ((pairs.take i.val).flatMap render).length = start := by
    have hRender (p : PreparationTreeKind × Str) : (render p).length = p.1.copies depth := List.length_ofFn
    unfold start
    rw [List.length_flatMap,preparationRevealCopyOffset_eq v depth bits π jobs tapes hLen i.val]
    simp only [hRender]
    rw [show (fun p : PreparationTreeKind × Str => p.1.copies depth) = (fun k => k.copies depth) ∘ Prod.fst from rfl,
      ← List.map_map,List.map_take,List.map_fst_zip hLen.le]
  have hWidth : (render pairs[i.val]).length = jobs[i].copies depth := by rw [hAt]; exact List.length_ofFn
  change (pairs.flatMap render)[start+j]? = _
  conv_lhs => rw [hSplit]
  rw [List.flatMap_append,List.flatMap_cons,List.getElem?_append_right (by rw [hSize]; omega),hSize,
    Nat.add_sub_cancel_left,List.getElem?_append_left (hWidth.symm ▸ hj),hAt]

/-- Only the exact original real-plan recipe survives the disclosed leaf
selection. The private pair order and shared permutation are unchanged. -/
theorem preparationRosterPlans_selected (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length)
    (i : Fin jobs.length) (j : ℕ) (hj : j ∈ ((preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[])).2) :
    let localTape := preparationRunTapeFromWord jobs[i] depth bits (tapes[i.val]'(hLen ▸ i.isLt))
    let start := preparationRevealCopyOffset (preparationRosterRevealRows v depth bits π jobs tapes) i.val
    (preparationRosterPlans v depth bits π jobs tapes)[start+j]? =
      some (fixedGateSlotCopyPlan (jobs[i].preparationSlots v π localTape.order) none) := by
  intro localTape start
  have hTape : i.val < tapes.length := hLen ▸ i.isLt
  have hZip : (jobs.zip tapes)[i.val]? = some (jobs[i],tapes[i.val]'hTape) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem hTape⟩
  have hReal : j ∈ mbqcRealPositions (preparationRunPlans v π localTape) := by
    unfold preparationRosterRevealRows at hj
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,hZip] at hj
    exact hj
  rw [preparationRosterPlans_at_run v depth bits π jobs tapes hLen i j
    (preparationRosterRevealRows_selected v depth bits π jobs tapes hLen i j hj)]
  exact preparationRunPlans_selected v π localTape j hReal

/-- The selected real leaves retain their job number and the original
ordered leaf position within that job. -/
abbrev PreparationRosterLeaf (depth : ℕ) (jobs : List PreparationTreeKind) :=
  Σ i : Fin jobs.length, Fin (jobs[i].realCopies depth)

/-- Locate every original distillation leaf in the compact MBQC copy list. -/
def preparationRosterCopyEmbedding (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) :
    PreparationRosterLeaf depth jobs ↪ Fin (dimensions (preparationRosterPlans v depth bits π jobs tapes)).length := by
  let plans := preparationRosterPlans v depth bits π jobs tapes
  let L (i : Fin jobs.length) := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
  let count (i : Fin jobs.length) := preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys
    hLen hData hKeys i
  let ix (i : Fin jobs.length) (j : Fin (jobs[i].realCopies depth)) := Fin.cast (count i).symm j
  let cast := finCongr (show (mbqcVerifierCopies 0 0 sourceRounds plans).length = (dimensions plans).length by
    rw [mbqcVerifierCopies_length,List.length_map])
  refine ⟨fun a => cast ((L a.1).copyIndex (ix a.1 a.2)),?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hIndex := cast.injective h
  have he : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hLt | hEq | hGt
    · have hNe := preparationRosterLeafPlacement_copyIndex_lt v depth bits base ambient sourceRounds π jobs tapes keys
        hLen hData hKeys i j hLt (ix i a) (ix j b)
      exact False.elim (hNe.ne (congrArg Fin.val hIndex))
    · exact hEq
    · have hNe := preparationRosterLeafPlacement_copyIndex_lt v depth bits base ambient sourceRounds π jobs tapes keys
        hLen hData hKeys j i hGt (ix j b) (ix i a)
      exact False.elim (hNe.ne (congrArg Fin.val hIndex.symm))
  subst j
  have hLeaf := (L i).copyIndex_injective hIndex
  have hab : a = b := Fin.cast_injective _ hLeaf
  subst b
  rfl

/-- The compact selected copy is the actual fixed-slot ideal gate recipe
with the recorded private order for that original job. -/
theorem preparationRosterCopyEmbedding_plan (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) (a : PreparationRosterLeaf depth jobs) :
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let select := preparationRosterCopyEmbedding v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys
    let tape := preparationRunTapeFromWord jobs[a.1] depth bits (tapes[a.1.val]'(hLen ▸ a.1.isLt))
    planAt plans (select a) = fixedGateSlotCopyPlan (jobs[a.1].preparationSlots v π tape.order) none := by
  intro plans select tape
  obtain ⟨i,a⟩ := a
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
  let ix := Fin.cast (preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys
    hLen hData hKeys i).symm a
  have hAt := preparationRosterPlans_selected v depth bits π jobs tapes hLen i L.selected[ix] (List.getElem_mem ix.isLt)
  have hValue : (select ⟨i,a⟩).val = L.first+L.selected[ix] := rfl
  have hFit : (select ⟨i,a⟩).val < plans.length := by
    have h := (select ⟨i,a⟩).isLt
    simpa only [dimensions,List.length_map] using h
  have hSlot : plans[(select ⟨i,a⟩).val]? = some (fixedGateSlotCopyPlan (jobs[i].preparationSlots v π tape.order) none) := by
    rw [hValue]
    exact hAt
  rw [List.getElem?_eq_getElem hFit] at hSlot
  exact Option.some.inj hSlot

/-- An original authenticated leaf wire is the same terminal column row
as the compact MBQC copy output. The values differ by the physical base
of the graph allocation. -/
theorem PreparationLeafPlacement.wire_eq_compactTerminal {kind : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement kind v base ambient sourceRounds plans)
    (a : Fin L.selected.length) (row : Fin (kind.resourceRows v)) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let j : Fin copies.length := Fin.cast (by
      rw [mbqcVerifierCopies_length]
      change plans.length = (plans.map MBQCCopyPlan.dimensions).length
      rw [List.length_map]) (L.copyIndex a)
    let d := copies[j]
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    ∀ hCol : 0 < d.2, ∀ r : Fin d.1, r.val = row.val →
      (L.wire a row).val = base+(bank j (terminalAddress d hCol r)).val := by
  intro copies m P j d bank hCol r hRow
  let p := (mbqcVerifierCopies 0 0 sourceRounds plans)[L.copyIndex a]
  have pEq := mbqcVerifierCopies_at_zero sourceRounds plans (L.copyIndex a)
  have hIdx : (L.copyIndex a).val < plans.length :=
    (L.copyIndex a).isLt.trans_le (mbqcVerifierCopies_length ..).le
  have hDims : d = (plans[(L.copyIndex a).val]'hIdx).dimensions := by
    change (plans.map MBQCCopyPlan.dimensions)[j.val]'j.isLt = _
    rw [List.getElem_map]
    rfl
  have hRows : p.layout.rows = d.1 := by rw [hDims]; exact congrArg (fun a : MBQCVerifierCopy => a.layout.rows) pEq
  have hCols : p.layout.columns = d.2 := by rw [hDims]; exact congrArg (fun a : MBQCVerifierCopy => a.layout.columns) pEq
  have hBase : p.layout.firstVertex = mbqcVertexCount (copies.take j.val) := by
    rw [show p.layout.firstVertex = mbqcPlanVertices (plans.take (L.copyIndex a).val) from
      congrArg (fun a : MBQCVerifierCopy => a.layout.firstVertex) pEq]
    change (((plans.take (L.copyIndex a).val).map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices).sum =
      (((plans.map MBQCCopyPlan.dimensions).take j.val).map MBQCDimensions.vertices).sum
    rw [List.map_take]
    rfl
  have hTerm : (terminalAddress d hCol r).val = r.val+d.1*(d.2-1) := rfl
  have hInside : (terminalAddress d hCol r).val < d.vertices := by
    unfold MBQCDimensions.vertices
    rw [hTerm,mul_comm d.1 (d.2-1)]
    have he : (d.2-1)*d.1+d.1 = d.2*d.1 := by
      rw [← Nat.succ_mul,show (d.2-1).succ = d.2 from Nat.sub_add_cancel hCol]
    have hRowBound := r.isLt
    omega
  change base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+row.val =
    base+(MBQCCopyBanks.bank 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl j (terminalAddress d hCol r)).val
  rw [MBQCCopyBanks.bank_val,if_pos hInside,hTerm,hRows,hCols,hBase,hRow,mul_comm d.1 (d.2-1)]
  omega

/-- The literal accepted real leaves of all preparation jobs jointly
have their exact keyed fixed-slot product state on every physical copy
record. The scalar carries the mass of all the original reports. -/
theorem preparationRoster_compactSelectedOutput (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    {K : ℕ} (leaf : Fin K ≃ PreparationRosterLeaf depth jobs)
    (initialKeys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (next : Transcript → Str)
    (sourceTrace : Transcript) :
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let selected := leaf.toEmbedding.trans (preparationRosterCopyEmbedding v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys)
    let gates (j : Fin K) := jobs[(leaf j).1].preparationSlots v π
      (preparationRunTapeFromWord jobs[(leaf j).1] depth bits (tapes[(leaf j).1.val]'(hLen ▸ (leaf j).1.isLt))).order
    let hPlan (j : Fin K) : planAt plans (selected j) = fixedGateSlotCopyPlan (gates j) none :=
      preparationRosterCopyEmbedding_plan v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys (leaf j)
    let hD (j : Fin K) : copies[selected j] = (fixedGateSlotCopyPlan (gates j) none).dimensions :=
      (dimensions_at plans (selected j)).trans (congrArg MBQCCopyPlan.dimensions (hPlan j))
    let localOut (j : Fin K) := terminalAddress copies[selected j]
      (by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan])
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let hSep := MBQCCopyBanks.bank_disjoint (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    ∀ {total : ℕ} (order : Fin total ≃ (j : Fin K) × Fin copies[selected j].1) (k : ℕ) (a : Path P 0 k),
      let actual := adaptiveRecords P next 0 k a sourceTrace
      let B := replay plans sourceTrace.length initialKeys mask V x (sourceTrace++actual.map Prod.snd)
      let out := outputWires bank hSep selected localOut order
      let result := outputProduct order (fun j => fixedTarget copies[selected j] (by rw [hD]; rfl) (B (selected j)) (gates j))
      let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans initialKeys)
      let final := (adaptivePath P next 0 k a sourceTrace initial).2
      actual = placedRecords bank (MBQCSharedRecords.jobs copies B) →
      referenceMarginal out (Matrix.vecMulVec final (star final)) =
        (bornWeight final : ℂ) • Matrix.vecMulVec result (star result) := by
  intro plans copies m P selected gates hPlan hD localOut bank hSep total order k a actual B out result initial final hRecords
  exact compact_selected_output_dependent (width := fun j => jobs[(leaf j).1].physicalWires v)
    plans initialKeys mask V x next sourceTrace selected gates hPlan order k a hRecords

end

end QSampVerif
