import Theorems.Lem_QSampVerif_ProtocolFourOriginalLeafState
import Theorems.Lem_QSampVerif_ProtocolSelectedAuthenticatedOutput
import Theorems.Lem_QSampVerif_RSPCanonicalCompactTerminalLaw

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open RSPMBQCSharedReplay MBQCSharedRecords MBQCRecordedCopy MBQCCopyOutputMarginal Distillation PauliBinary
open scoped Classical Matrix

noncomputable section

variable {r : ℕ} [NeZero r]

private theorem resourceOutputWires_at {I : Type*} {K total active n : ℕ}
    {width : I → ℕ} {rows kept : Fin K → ℕ} (take : Fin K ↪ I)
    (bank : ∀ i, Fin (width i) ↪ Fin n)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b)
    (localOut : ∀ j, Fin (rows j) ↪ Fin (width (take j)))
    (pick : ∀ j, Fin (kept j) ↪ Fin (rows j))
    (order : Fin total ≃ (j : Fin K) × Fin (rows j))
    (suborder : Fin active ≃ (j : Fin K) × Fin (kept j))
    (j : Fin K) (q : Fin (kept j)) :
    ((outputSubrows order suborder pick).trans (outputWires bank hSep take localOut order))
        (suborder.symm ⟨j,q⟩) = bank (take j) (localOut j (pick j q)) := by
  let f (a : (j : Fin K) × Fin (kept j)) :=
    (fun b : (j : Fin K) × Fin (rows j) => bank (take b.1) (localOut b.1 b.2))
      (order (order.symm ⟨a.1,pick a.1 a.2⟩))
  change f (suborder (suborder.symm ⟨j,q⟩)) = _
  rw [suborder.apply_symm_apply]
  unfold f
  rw [order.apply_symm_apply]

/-- On every canonical ideal Bell and copy branch, the whole selected
resource bank has the exact authenticated product that the original
four-ary and CCZ stages read. The physical bank uses the private selected
copy indices and the original serialized terminal key log. -/
theorem retainedRoster_compactDistillationInput (v depth bits base ambient : ℕ) (hv : 1 ≤ v)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    {K : ℕ} (leaf : Fin K ≃ PreparationRosterLeaf depth jobs)
    (V : ClassicalVerifier) (x keyTape mask : Str) (prior : Transcript) (hCap : 1 ≤ V.msgBound x)
    (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Str) :
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let log := rspTagLabelLog r axes labels
    let keys := rspMBQCKeyList log m keyTape
    let next := retainedNext plans keys mask V x
    let start := prior.length
    let originals := mbqcVerifierCopies 0 0 start plans
    ∀ (hM : m ≤ r*r)
      (_hModes : ∀ i : Fin m, ∃ choice : Fin 4,
        axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice)
      (_hCols : ∀ i : Fin copies.length, 0 < copies[i].2) (a : Path P 0 P.steps.length),
      let records := adaptiveRecords P next 0 P.steps.length a []
      let post := records.map Prod.snd
      let words := (List.range (originals.map MBQCVerifierCopy.terminalRounds).sum).map
        (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) originals keys mask V x (prior++post))
      let hKeys : (originals.map MBQCVerifierCopy.terminalRounds).sum ≤ words.length := by simp [words]
      let L (j : Fin K) := preparationRosterLeafPlacement v depth bits base ambient start π jobs tapes words
        hLen hData hKeys (leaf j).1
      let index (j : Fin K) := Fin.cast (preparationRosterLeafPlacement_count v depth bits base ambient start π jobs tapes
        words hLen hData hKeys (leaf j).1).symm (leaf j).2
      let selected := leaf.toEmbedding.trans (preparationRosterCopyEmbedding v depth bits base ambient start π jobs tapes
        words hLen hData hKeys)
      let kind (j : Fin K) := jobs[(leaf j).1]
      let privateOrder (j : Fin K) := (preparationRunTapeFromWord (kind j) depth bits
        (tapes[(leaf j).1.val]'(hLen ▸ (leaf j).1.isLt))).order
      let gates (j : Fin K) := (kind j).preparationSlots v π (privateOrder j)
      let hPlan (j : Fin K) : planAt plans (selected j) = fixedGateSlotCopyPlan (gates j) none :=
        preparationRosterCopyEmbedding_plan v depth bits base ambient start π jobs tapes words hLen hData hKeys (leaf j)
      let hD (j : Fin K) : copies[selected j] = (fixedGateSlotCopyPlan (gates j) none).dimensions :=
        (dimensions_at plans (selected j)).trans (congrArg MBQCCopyPlan.dimensions (hPlan j))
      let hRows (j : Fin K) : (kind j).physicalWires v+2 = copies[selected j].1 := by rw [hD]; rfl
      let localOut (j : Fin K) := terminalAddress copies[selected j]
        (by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan])
      let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
      let hSep := MBQCCopyBanks.bank_disjoint (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
      let pick (j : Fin K) := ((kind j).resourceEmbedding v).trans (finCongr (hRows j)).toEmbedding
      ∀ {total active : ℕ} (order : Fin total ≃ (j : Fin K) × Fin copies[selected j].1)
        (suborder : Fin active ≃ (j : Fin K) × Fin ((kind j).resourceRows v)),
        let out := (outputSubrows order suborder pick).trans (outputWires bank hSep selected localOut order)
        let cipher (j : Fin K) : QState ((kind j).resourceRows v) :=
          (wordPadMatrix (terminalDistillationLeaves ((L j).distillationBank words) (index j).val) *ᵥ
            (kind j).plainResourceColumn v (privateOrder j) π) ∘ (bitsEquiv _).symm
        let result := outputProduct suborder cipher
        let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
        let final := (adaptivePath P next 0 P.steps.length a [] initial).2
        (referenceMarginal out (Matrix.vecMulVec final (star final)) =
          (bornWeight final : ℂ) • Matrix.vecMulVec result (star result)) ∧
        ∀ (j : Fin K) (q : Fin ((kind j).resourceRows v)),
          ((L j).wire (index j) q).val = base+(out (suborder.symm ⟨j,q⟩)).val ∧
          (out (suborder.symm ⟨j,q⟩)).val < m := by
  intro plans copies m P log keys next start originals hM hModes hCols a records post words hKeys L index selected kind
    privateOrder gates hPlan hD hRows localOut bank hSep pick total active order suborder out cipher result initial final
  have hRecords : records = placedRecords bank (MBQCSharedRecords.jobs copies (replay plans 0 keys mask V x post)) :=
    retainedNext_compact_fullRecords plans keys mask V x hCap hCols a
  have hInitial : initial = TrapCopy.wireProduct (inputKet (n := P.n) plans keys) :=
    (retainedTagLog_compactInput plans hM keyTape axes labels hModes).1
  let original (j : Fin K) : QState ((kind j).resourceRows v) :=
    (kind j).terminalResourceState v (privateOrder j) π
      (fun q => (replay plans 0 keys mask V x post (selected j)).outputKey copies[selected j].2 q.val)
  have hCipher (j : Fin K) : original j = cipher j := by
    funext u
    let i := (L j).compactCopyIndex (index j)
    have hIndex : selected j = i := rfl
    have hReplay : replay plans start keys mask V x (prior++post) i =
        replay plans 0 keys mask V x post (selected j) := by
      rw [hIndex]
      exact replay_append plans keys mask V x prior post i
    have hLeaf := (L j).terminalResourceState_distillationBank keys mask V x (prior++post) (index j)
      (privateOrder j) π ((bitsEquiv _).symm u)
    rw [Equiv.apply_symm_apply] at hLeaf
    rw [hReplay] at hLeaf
    exact hLeaf
  have hOld := preparationRoster_compactAuthenticatedOutput v depth bits base ambient start hv π jobs tapes words
    hLen hData hKeys leaf keys mask V x next [] order suborder P.steps.length a hRecords
  change referenceMarginal out (Matrix.vecMulVec
    (adaptivePath P next 0 P.steps.length a [] (TrapCopy.wireProduct (inputKet (n := P.n) plans keys))).2
    (star (adaptivePath P next 0 P.steps.length a [] (TrapCopy.wireProduct (inputKet (n := P.n) plans keys))).2)) =
      (bornWeight (adaptivePath P next 0 P.steps.length a [] (TrapCopy.wireProduct (inputKet (n := P.n) plans keys))).2 : ℂ) •
        Matrix.vecMulVec (outputProduct suborder original) (star (outputProduct suborder original)) at hOld
  rw [← hInitial,funext hCipher] at hOld
  refine ⟨hOld,fun j q => ?_⟩
  have hWire : out (suborder.symm ⟨j,q⟩) = bank (selected j) (localOut j (pick j q)) :=
    resourceOutputWires_at selected bank hSep localOut pick order suborder j q
  have hPhysical : ((L j).wire (index j) q).val = base+(out (suborder.symm ⟨j,q⟩)).val := by
    rw [hWire]
    exact (L j).wire_eq_compactTerminal (index j) q (hCols (selected j)) (pick j q) rfl
  refine ⟨hPhysical,?_⟩
  let p := originals[(L j).copyIndex (index j)]
  have hFit := ((L j).fits (L j).selected[index j] (List.getElem_mem (index j).isLt)).choose_spec
  have hLocal : ((L j).wire (index j) q).val < base+p.layout.firstVertex+p.layout.columns*p.layout.rows :=
    (preparationResourceWire_interval (kind j) v base p hFit.1 hFit.2 q).2
  have hRange : p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ m :=
    (mbqcVerifierCopies_bounded start plans p (List.getElem_mem ((L j).copyIndex (index j)).isLt)).1
  omega

end

end QSampVerif.HNTest.NativeMeasurement
