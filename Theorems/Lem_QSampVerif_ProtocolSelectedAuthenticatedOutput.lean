import Theorems.Lem_QSampVerif_ProtocolPreparationResourceMarginal
import Theorems.Lem_QSampVerif_ProtocolSelectedRosterOutput
import Theorems.Lem_QSampVerif_MBQCReducedOutputProduct
import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest HNTest.RSPMBQCSharedReplay HNTest.NativeMeasurement
open NativeFixedTranscript MBQCSharedRecords MBQCRecordedCopy MBQCCopyOutputMarginal
open scoped Classical Matrix

noncomputable section

private theorem referenceMarginal_scalar {n m : ℕ} (e : Fin n ↪ Fin m) (c : ℂ)
    (D : Matrix (Qubits m) (Qubits m) ℂ) : referenceMarginal e (c • D) = c • referenceMarginal e D := by
  ext x y
  simp only [referenceMarginal,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

/-- The selected real preparation leaves jointly have the authenticated
resource-bank density, with the actual terminal keys and addressing. -/
theorem preparationRoster_compactAuthenticatedOutput (v depth bits base ambient sourceRounds : ℕ) (hv : 1 ≤ v)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    {K : ℕ} (leaf : Fin K ≃ PreparationRosterLeaf depth jobs)
    (initialKeys : List MBQCPadWord.Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (next : Transcript → Str)
    (sourceTrace : Transcript) :
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let selected := leaf.toEmbedding.trans (preparationRosterCopyEmbedding v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys)
    let kind (j : Fin K) := jobs[(leaf j).1]
    let privateOrder (j : Fin K) := (preparationRunTapeFromWord (kind j) depth bits
      (tapes[(leaf j).1.val]'(hLen ▸ (leaf j).1.isLt))).order
    let gates (j : Fin K) := (kind j).preparationSlots v π (privateOrder j)
    let hPlan (j : Fin K) : planAt plans (selected j) = fixedGateSlotCopyPlan (gates j) none :=
      preparationRosterCopyEmbedding_plan v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys (leaf j)
    let hD (j : Fin K) : copies[selected j] = (fixedGateSlotCopyPlan (gates j) none).dimensions :=
      (dimensions_at plans (selected j)).trans (congrArg MBQCCopyPlan.dimensions (hPlan j))
    let hRows (j : Fin K) : (kind j).physicalWires v+2 = copies[selected j].1 := by rw [hD]; rfl
    let localOut (j : Fin K) := terminalAddress copies[selected j] (by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan])
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let hSep := MBQCCopyBanks.bank_disjoint (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let pick (j : Fin K) := ((kind j).resourceEmbedding v).trans (finCongr (hRows j)).toEmbedding
    ∀ {total active : ℕ} (order : Fin total ≃ (j : Fin K) × Fin copies[selected j].1)
      (suborder : Fin active ≃ (j : Fin K) × Fin ((kind j).resourceRows v)) (k : ℕ) (a : Path P 0 k),
      let actual := adaptiveRecords P next 0 k a sourceTrace
      let B := replay plans sourceTrace.length initialKeys mask V x (sourceTrace++actual.map Prod.snd)
      let out := (outputSubrows order suborder pick).trans (outputWires bank hSep selected localOut order)
      let result := outputProduct suborder (fun j => (kind j).terminalResourceState v (privateOrder j) π
        (fun r => (B (selected j)).outputKey copies[selected j].2 r.val))
      let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans initialKeys)
      let final := (adaptivePath P next 0 k a sourceTrace initial).2
      actual = placedRecords bank (MBQCSharedRecords.jobs copies B) →
      referenceMarginal out (Matrix.vecMulVec final (star final)) =
        (bornWeight final : ℂ) • Matrix.vecMulVec result (star result) := by
  intro plans copies m P selected kind privateOrder gates hPlan hD hRows localOut bank hSep pick total active order suborder k a actual B out result initial final hRecords
  let e := outputWires bank hSep selected localOut order
  let sub := outputSubrows order suborder pick
  let full (j : Fin K) := fixedTarget copies[selected j] (hRows j) (B (selected j)) (gates j)
  let prepared (j : Fin K) := (kind j).terminalResourceState v (privateOrder j) π (fun r => (B (selected j)).outputKey copies[selected j].2 r.val)
  let spare (j : Fin K) (u : Qubits copies[selected j].1) := (kind j).terminalSpareState v
    (fun r => (B (selected j)).outputKey copies[selected j].2 r.val) (u ∘ finCongr (hRows j))
  have hFactor (j : Fin K) (u : Qubits copies[selected j].1) :
      full j u = prepared j (u ∘ pick j) * spare j u :=
    (kind j).fixedTarget_resourceFactor v hv (privateOrder j) π _ (hRows j) (B (selected j)) u
  have hSpare (j : Fin K) (u w : Qubits copies[selected j].1) (h : ∀ r, r ∉ Set.range (pick j) → u r = w r) : spare j u = spare j w :=
    (kind j).fixedTarget_spares_dependOff v _ (hRows j) _ u w h
  have hFull (j : Fin K) : bornWeight (full j) = 1 :=
    (kind j).fixedTarget_normalized v (privateOrder j) π _ (hRows j) (B (selected j))
  have hNorm (j : Fin K) : bornWeight (prepared j) = 1 := (kind j).terminalResourceState_normalized v (privateOrder j) π _
  have hSelected : referenceMarginal e (Matrix.vecMulVec final (star final)) =
      (bornWeight final : ℂ) • Matrix.vecMulVec (outputProduct order full) (star (outputProduct order full)) :=
    preparationRoster_compactSelectedOutput v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys leaf
      initialKeys mask V x next sourceTrace order k a hRecords
  change referenceMarginal (sub.trans e) (Matrix.vecMulVec final (star final)) =
    (bornWeight final : ℂ) • Matrix.vecMulVec (outputProduct suborder prepared) (star (outputProduct suborder prepared))
  rw [← referenceMarginal_trans,hSelected,referenceMarginal_scalar,
    outputProduct_reduced order suborder pick full prepared spare hFactor hSpare hFull hNorm]

end

end QSampVerif
