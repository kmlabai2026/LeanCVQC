import Theorems.Lem_QSampVerif_ProtocolTargetInitializedBank
import Theorems.Lem_QSampVerif_ProtocolPreparedRosterSelection
import Theorems.Lem_QSampVerif_ProtocolPreparedBinaryResource

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ CCZInjection NativeEvalProgram HNTest.NativeMeasurement PauliBinary
open scoped Classical Matrix

noncomputable section

/-- The accepted target chart gives the original Four forest on exactly
the same selected packet addresses and terminal key log. -/
theorem TargetAcceptedLayout.fourReplay {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports) :
    FourRosterReplay v depth B.bits B.base ambient B.sourceRounds gates reports B.perm
      (protocolPreparationJobs lam C) B.tapes B.keys :=
  ⟨B.tapesLength,B.dataFits,B.keysFit,B.keyDigits,hSlots⟩

def flatRootColumn (kind : PreparationTreeKind) (v depth : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (bank : List (Str × List Str)) (order : Bool)
    (word : Qubits (kind.resourceRows v)) : ℂ :=
  (wordPadMatrix (distillationReplayKey (kind.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth) *ᵥ
    kind.plainResourceColumn v order π) ((bitsEquiv _).symm word)

private theorem flatRootColumn_cast {kind k : PreparationTreeKind} (h : kind = k) (v depth : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (bank : List (Str × List Str)) (order : Bool)
    (word : Qubits (kind.resourceRows v)) :
    flatRootColumn kind v depth π bank order word = flatRootColumn k v depth π bank order
      (fun j => word (Fin.cast (congrArg (fun z : PreparationTreeKind => z.resourceRows v) h.symm) j)) := by
  cases h
  rfl

theorem HNTest.NativeMeasurement.FourRosterReplay.preparedRoot_onBits {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)
    (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) (kind : PreparationTreeKind)
    (hKind : jobs[j] = kind) (hCCZ : kind ≠ .ccz) (hCNOT : kind ≠ .cnotPair) (x : Qubits ambient) :
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount j
    forestColumn R.originalWirePlacement R.preparedLeaf ⟨j,l⟩ x =
      flatRootColumn kind v depth π (L.distillationBank keys) (R.originalJobSecret j) (fun row =>
        x (R.originalWirePlacement ⟨j,l,Fin.cast (congrArg (fun z : PreparationTreeKind => z.resourceRows v) hKind.symm) row⟩)) := by
  intro L
  unfold forestColumn FourRosterReplay.preparedLeaf
  dsimp only
  rw [dif_neg (fun e => hCNOT (hKind.symm.trans e)),if_neg (fun e => hCCZ (hKind.symm.trans e)),
    if_neg (fun e => hCCZ (hKind.symm.trans e))]
  exact flatRootColumn_cast hKind v depth π _ _ _

theorem flatRootColumn_vec {kind : PreparationTreeKind} (v : ℕ) (word : Qubits (kind.resourceRows v))
    (i : Fin kind.logicalWires) (p : Positions v) :
    kind.resourceReportEquiv v (bitsEquiv _ ((bitsEquiv _).symm word)) i p =
      packetBit (word (kind.flattenedResource v (i,p))) := by
  rw [(bitsEquiv (kind.resourceRows v)).apply_symm_apply]
  rfl

private theorem reportPerm_of_flat {v : ℕ} {π : Equiv.Perm (Positions v)} {flat : Equiv.Perm (Fin (3*7^v))}
    (h : flat = flatTrapPermutation π) : PreparationTreeKind.reportPerm v flat = π := by
  rw [h]
  apply Equiv.ext
  intro p
  simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]

private theorem preparationLeaf_castBank {kind other : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : kind = other) (L : PreparationLeafPlacement kind v base ambient sourceRounds plans)
    (keys : List Str) :
    ((h ▸ L : PreparationLeafPlacement other v base ambient sourceRounds plans).distillationBank keys) = L.distillationBank keys := by
  cases h
  rfl

/-- The original zero job's surviving physical column is the exact
authenticated logical zero at the corresponding initial target wire. -/
theorem targetOriginalZeroColumn {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (π : Equiv.Perm (Positions v)) (hPerm : B.perm = flatTrapPermutation π)
    (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) :
    let R := B.fourReplay gates reports hSlots
    let jobs := protocolPreparationJobs lam C
    let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
    let addr := targetInitialPreparedAddress v depth lam C q ⟨0,by positivity⟩
    let place := (targetInitialLiveGeometry v depth lam C).place.trans B.place
    (∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
    ∀ x : Qubits ambient, forestColumn R.originalWirePlacement R.preparedLeaf ⟨addr.1,addr.2.1⟩ x =
      cipherBasis v π (pads q) false ((ambientPacketBasis place x).1 q) := by
  intro R jobs plans addr place hZero x
  obtain ⟨L,hRecord,hPad⟩ := hZero
  let j := addr.1
  let l := addr.2.1
  have hKind : jobs[j] = .zero := (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
  let raw := preparationRosterLeafPlacement v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
    B.tapesLength B.dataFits B.keysFit j
  have hBank : raw.distillationBank B.keys = L.distillationBank B.keys := by
    have hRaw := preparationRosterLeafPlacement_at v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
      B.tapesLength B.dataFits B.keysFit j
    change B.roster[q.val]? = some (tup (preparationSelectedRunBank jobs[j] v B.base raw.first
      (mbqcVerifierCopies 0 0 B.sourceRounds plans) B.keys raw.selected)) at hRaw
    rw [← raw.distillationBank_encode B.keys,hRecord] at hRaw
    exact targetDistillationKeyRecords_injective (Option.some.inj hRaw.symm)
  let word (row : Fin (PreparationTreeKind.zero.resourceRows v)) : Bool :=
    x (B.place ⟨j,l,Fin.cast (congrArg (fun z : PreparationTreeKind => z.resourceRows v) hKind.symm) row⟩)
  have hCol : forestColumn R.originalWirePlacement R.preparedLeaf ⟨j,l⟩ x =
      flatRootColumn .zero v depth B.perm (L.distillationBank B.keys) (R.originalJobSecret j) word := by
    rw [← hBank]
    exact FourRosterReplay.preparedRoot_onBits R j l .zero hKind (by decide) (by decide) x
  have hBasis :
      (PreparationTreeKind.zero.resourceReportEquiv v (bitsEquiv _ ((bitsEquiv _).symm word))) ⟨0,by decide⟩ =
        (ambientPacketBasis place x).1 q := by
    funext p
    rw [flatRootColumn_vec,ambientPacketBasis_used]
    apply congrArg (packetBit ∘ x)
    change B.place _ = B.place _
    apply B.place.injective.eq_iff.mpr
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · apply heq_of_eq
      apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        change (finProdFinEquiv p).val+(3*7^v)*0 = (finProdFinEquiv p).val
        simp
  rw [hCol]
  unfold flatRootColumn
  rw [PreparationTreeKind.wordPad_plainResourceColumn_zero,PreparationTreeKind.binaryResourcePads_replayed]
  erw [hBasis,reportPerm_of_flat hPerm,← hPad]

/-- The original H job's surviving physical column is the exact
authenticated two-packet column used at its compiled instruction. -/
theorem targetOriginalHadamardColumn {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (π : Equiv.Perm (Positions v)) (hPerm : B.perm = flatTrapPermutation π)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (pads : RegisterKeys v 2) :
    let R := B.fourReplay gates reports hSlots
    let jobs := protocolPreparationJobs lam C
    let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
    let addr := targetHadamardResourceAddress v depth lam C i q hGate (0,⟨0,by positivity⟩)
    let place := (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place
    (∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
      B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
      ∀ r : Fin 2, pads r = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth r) →
    ∀ x : Qubits ambient, forestColumn R.originalWirePlacement R.preparedLeaf ⟨addr.1,addr.2.1⟩ x =
      encryptedHadamardResource v π (pads 0) (pads 1) ((ambientPacketBasis place x).1 0) ((ambientPacketBasis place x).1 1) := by
  intro R jobs plans addr place hPads x
  let j := addr.1
  let l := addr.2.1
  have hKind : jobs[j] = .hadamard :=
    (List.getElem?_eq_some_iff.mp (targetHadamardRosterJob lam C i q hGate)).choose_spec
  let raw := preparationRosterLeafPlacement v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
    B.tapesLength B.dataFits B.keysFit j
  let L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans := hKind ▸ raw
  have hBank : L.distillationBank B.keys = raw.distillationBank B.keys := preparationLeaf_castBank hKind raw B.keys
  have hRecord : B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) := by
    have hRaw := preparationRosterLeafPlacement_at v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
      B.tapesLength B.dataFits B.keysFit j
    change B.roster[targetInstructionRosterBase lam C i.val]? = some (tup (preparationSelectedRunBank jobs[j] v B.base raw.first
      (mbqcVerifierCopies 0 0 B.sourceRounds plans) B.keys raw.selected)) at hRaw
    rwa [← raw.distillationBank_encode B.keys,← hBank] at hRaw
  let word (row : Fin (PreparationTreeKind.hadamard.resourceRows v)) : Bool :=
    x (B.place ⟨j,l,Fin.cast (congrArg (fun z : PreparationTreeKind => z.resourceRows v) hKind.symm) row⟩)
  have hCol : forestColumn R.originalWirePlacement R.preparedLeaf ⟨j,l⟩ x =
      flatRootColumn .hadamard v depth B.perm (L.distillationBank B.keys) (R.originalJobSecret j) word := by
    rw [hBank]
    exact FourRosterReplay.preparedRoot_onBits R j l .hadamard hKind (by decide) (by decide) x
  have hBasis :
      (PreparationTreeKind.hadamard.resourceReportEquiv v (bitsEquiv _ ((bitsEquiv _).symm word))) =
        (ambientPacketBasis place x).1 := by
    funext r p
    rw [flatRootColumn_vec]
    erw [ambientPacketBasis_used]
    apply congrArg (packetBit ∘ x)
    change B.place _ = B.place _
    apply B.place.injective.eq_iff.mpr
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · apply heq_of_eq
      apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        rfl
  rw [hCol]
  unfold flatRootColumn
  rw [PreparationTreeKind.wordPad_plainResourceColumn_hadamard,PreparationTreeKind.binaryResourcePads_replayed]
  erw [hBasis,reportPerm_of_flat hPerm,← hPads L hRecord 0,← hPads L hRecord 1]

end

end QSampVerif
