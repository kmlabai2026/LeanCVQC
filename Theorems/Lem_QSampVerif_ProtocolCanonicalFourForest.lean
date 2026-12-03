import Theorems.Lem_QSampVerif_ProtocolFourCanonicalInput
import Theorems.Lem_QSampVerif_ProtocolFourRosterFactor
import Theorems.Lem_QSampVerif_ProtocolFourRosterForest
import Theorems.Lem_QSampVerif_RSPPlacedInputState
import Theorems.Lem_QSampVerif_GadgetHonestCiphertext

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open RSPMBQCSharedReplay MBQCSharedRecords MBQCRecordedCopy MBQCCopyOutputMarginal Distillation PauliBinary
open scoped Classical Matrix

noncomputable section

variable {r : ℕ} [NeZero r]

attribute [local irreducible] NativeFixedTranscript.Path Fintype.equivFin

/-- The selected column forest is the exact compact copy branch placed
on the original core. This includes all original CCZ leaves, with the
same private selected order and serialized terminal pads. -/
theorem retainedRoster_compactForestInput (v depth bits base ambient gates reports : ℕ) (hv : 1 ≤ v)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hSlots : ∀ kind : PreparationTreeKind, 6*kind.resourceRows v ≤ gates ∧ 3*kind.resourceRows v ≤ reports)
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
      let R : FourRosterReplay v depth bits base ambient start gates reports π jobs tapes words :=
        ⟨hLen,hData,hKeys,fun _ hw => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw; exact le_rfl,hSlots⟩
      let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
      let final := (adaptivePath P next 0 P.steps.length a [] initial).2
      ∀ (place : Fin P.n ↪ Fin ambient)
        (_hPlace : ∀ i : Fin P.n, i.val < m → (place i).val = base+i.val),
        ∃ ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ,
          placeZeroSpectators place final = fourForestState R.originalWirePlacement R.originalColumns ref := by
  intro plans copies m P log keys next start originals hM hModes hCols a records post words hKeys R initial final place hPlace
  let leaf := (Fintype.equivFin (PreparationRosterLeaf depth jobs)).symm
  let K := Fintype.card (PreparationRosterLeaf depth jobs)
  let selected := leaf.toEmbedding.trans (preparationRosterCopyEmbedding v depth bits base ambient start π jobs tapes
    words hLen hData hKeys)
  let kind (l : Fin K) := jobs[(leaf l).1]
  let order := (Fintype.equivFin ((l : Fin K) × Fin copies[selected l].1)).symm
  let suborder := (Fintype.equivFin ((l : Fin K) × Fin ((kind l).resourceRows v))).symm
  let L (l : Fin K) := preparationRosterLeafPlacement v depth bits base ambient start π jobs tapes words
    hLen hData hKeys (leaf l).1
  let index (l : Fin K) := Fin.cast (preparationRosterLeafPlacement_count v depth bits base ambient start π jobs tapes
    words hLen hData hKeys (leaf l).1).symm (leaf l).2
  let privateOrder (l : Fin K) := (preparationRunTapeFromWord (kind l) depth bits
    (tapes[(leaf l).1.val]'(hLen ▸ (leaf l).1.isLt))).order
  let sourceGates (l : Fin K) := (kind l).preparationSlots v π (privateOrder l)
  have hPlan (l : Fin K) : planAt plans (selected l) = fixedGateSlotCopyPlan (sourceGates l) none :=
    preparationRosterCopyEmbedding_plan v depth bits base ambient start π jobs tapes words hLen hData hKeys (leaf l)
  have hD (l : Fin K) : copies[selected l] = (fixedGateSlotCopyPlan (sourceGates l) none).dimensions :=
    (dimensions_at plans (selected l)).trans (congrArg MBQCCopyPlan.dimensions (hPlan l))
  have hRows (l : Fin K) : (kind l).physicalWires v+2 = copies[selected l].1 := by rw [hD]; rfl
  let localOut (l : Fin K) := terminalAddress copies[selected l]
    (by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan])
  let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
  let hSep := MBQCCopyBanks.bank_disjoint (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
  let pick (l : Fin K) := ((kind l).resourceEmbedding v).trans (finCongr (hRows l)).toEmbedding
  let out := (outputSubrows order suborder pick).trans (outputWires bank hSep selected localOut order)
  let cipher (l : Fin K) : QState ((kind l).resourceRows v) :=
    (wordPadMatrix (terminalDistillationLeaves ((L l).distillationBank words) (index l).val) *ᵥ
      (kind l).plainResourceColumn v (privateOrder l) π) ∘ (bitsEquiv _).symm
  have hSelected :
      (referenceMarginal out (Matrix.vecMulVec final (star final)) =
        (bornWeight final : ℂ) • Matrix.vecMulVec (outputProduct suborder cipher) (star (outputProduct suborder cipher))) ∧
      ∀ (l : Fin K) (q : Fin ((kind l).resourceRows v)),
        ((L l).wire (index l) q).val = base+(out (suborder.symm ⟨l,q⟩)).val ∧ (out (suborder.symm ⟨l,q⟩)).val < m :=
    retainedRoster_compactDistillationInput v depth bits base ambient hv π jobs tapes
      hLen hData leaf V x keyTape mask prior hCap axes labels hM hModes hCols a order suborder
  obtain ⟨hMarginal,hAddress⟩ := hSelected
  let ket := outputProduct suborder (fun l => R.originalColumns (leaf l).1 (leaf l).2 ∘ (bitsEquiv _).symm)
  have hCipher (l : Fin K) : cipher l = R.originalColumns (leaf l).1 (leaf l).2 ∘ (bitsEquiv _).symm := by
    have hNode : (index l).val = (leaf l).2.val := rfl
    have hSecret : R.originalJobSecret (leaf l).1 = privateOrder l := by
      unfold FourRosterReplay.originalJobSecret FourRosterReplay.secrets privateOrder preparationRunTapeFromWord
      exact List.getElem_map (fun w : Str => w.getD 0 false) (l := tapes) (i := (leaf l).1.val)
    unfold cipher FourRosterReplay.originalColumns FourRosterReplay.originalLeafPads
    rw [hNode,hSecret]
  have hKets : outputProduct suborder cipher = ket := congrArg (outputProduct suborder) (funext hCipher)
  rw [hKets] at hMarginal
  have hOn (l : Fin K) (q : Fin ((kind l).resourceRows v)) :
      (out.trans place) (suborder.symm ⟨l,q⟩) = R.originalWirePlacement ⟨(leaf l).1,((leaf l).2,q)⟩ := by
    obtain ⟨hWire,hIn⟩ := hAddress l q
    apply Fin.ext
    exact (hPlace _ hIn).trans hWire.symm
  have hWeight (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) :
      vectorWeight (R.originalColumns j l) = 1 :=
    (wordPad_weight _ _).trans (jobs[j].plainResourceColumn_weight v _ π)
  have hKet : referenceMarginal (out.trans place) (Matrix.vecMulVec (placeZeroSpectators place final)
      (star (placeZeroSpectators place final))) =
      (bornWeight final : ℂ) • Matrix.vecMulVec ket (star ket) := by
    rw [← referenceMarginal_trans,referenceMarginal_placeZeroSpectators]
    exact hMarginal
  let active := Fintype.card ((l : Fin K) × Fin ((kind l).resourceRows v))
  obtain ⟨ref,hFactor⟩ := @resourceRoster_factor_of_marginal (Fin jobs.length) _
    (fun j => jobs[j].realCopies depth) (fun j => jobs[j].resourceRows v) K active ambient
    leaf suborder (out.trans place) R.originalWirePlacement hOn R.originalColumns hWeight
    (placeZeroSpectators place final) (bornWeight final : ℂ) hKet
  refine ⟨ref,?_⟩
  funext x
  exact hFactor x

end

end QSampVerif.HNTest.NativeMeasurement
