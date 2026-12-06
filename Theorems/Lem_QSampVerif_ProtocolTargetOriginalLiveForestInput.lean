import Theorems.Lem_QSampVerif_ProtocolTargetOriginalDecoderRootChart
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZForestIndexMass
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCleanPlacement
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPadTape

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12300
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open HNTest.NativeMeasurement CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
variable (R : NativeCCZRun (V lam C) (D lam C) ambient)
variable (hJobs : R.jobs = Jobs lam C) (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))

/-- The clean original decoder column on its actual retained triple, in the original ledger order. -/
def targetOriginalLiveForestRootColumn (j : Fin (cczRootJobIndices R.jobs).length) (x : Qubits ambient) : ℂ :=
  let L := R.originalCCZReplayBlock B hJobs j
  let node := cczTreeRoot hDepth
  let member := cczStateMembers (depth := D lam C) (j.val*cczDistillationNodes (D lam C)) s.verifierState
  let key r := L.liveTreePad B.keyDigits s (node.retainedPacket member r)
  originalDecoderLiveMagicColumn R.π key (fun _ : Unit => 1) ((L.originalNodeDecoderActiveRead node member x).1,())

/-- The untouched target-only supplies, on the original physical packet wires and order. -/
def targetOriginalLiveForestFreshColumn (initial : RegisterKeys (V lam C) (Width lam C))
    (order : Fin (Last lam C) → Fin 3 → Bool) (i : TargetCCZIndex lam C) (x : Qubits ambient) : ℂ :=
  let input := B.selectedPhysicalInput R hJobs hDepth s
  let key := B.selectedPadInput R hJobs hDepth s initial
  targetCCZFreshResource R.π (order i.val) (padComponents (Positions (V lam C)) ∘ (key.ccz i).2) (input.auxiliary i) x

/-- Each original target CCZ resource is the literal clean retained Section 10 triple and its unchanged fresh supply. -/
theorem targetOriginalLiveForest_resource (hRoster : B.roster = R.roster)
    (initial : RegisterKeys (V lam C) (Width lam C)) (order : Fin (Last lam C) → Fin 3 → Bool)
    (i : TargetCCZIndex lam C) (resource : QState ambient) (support : Set (Fin ambient))
    (hFrozen : TargetFrozenResourceAt i.val B R hJobs hDepth s (order i.val) resource support)
    (x : Qubits ambient) :
    resource x = targetOriginalLiveForestRootColumn B R hJobs hDepth s (targetOriginalCCZRootEquiv R hJobs i) x *
      targetOriginalLiveForestFreshColumn B R hJobs hDepth s initial order i x := by
  let v := V lam C
  let d := D lam C
  let j := targetOriginalCCZRootEquiv R hJobs i
  let root := R.rootAt j
  let P := root.layout
  let L := R.originalCCZReplayBlock B hJobs j
  let first := j.val*cczDistillationNodes d
  let node := cczTreeRoot hDepth
  let member := cczStateMembers (depth := d) first s.verifierState
  let retained (r : Fin 3) := L.liveTreePad B.keyDigits s (node.retainedPacket member r)
  let input := B.selectedPhysicalInput R hJobs hDepth s
  let key := B.selectedPadInput R hJobs hDepth s initial
  let place := targetCCZRootPlacement P hDepth first s
  obtain ⟨bank,hResource,_⟩ := targetFrozenResource_ccz_rootIndex i B R hJobs hDepth s (order i.val) resource support hFrozen
  let aux (p : TargetCCZAuxPacket) := let o := bank.keyOrigin p; nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  have hRaw (r : Fin 3) : s.live (targetCCZRootPlacement L hDepth first s)
      (targetCCZRootOrigin L hDepth first s B.keyDigits) r = retained r :=
    L.targetCCZRootPad_eq_liveTreePad hDepth first s B.keyDigits r
  have hChart := B.selectedDecoderRoot_fromLedger R hJobs hRoster hDepth s initial i retained (funext hRaw)
  change input.root i = L.originalNodeDecoderActivePlace node member ∧
    input.auxiliary i = L.targetUseFreshPlacement ∧ padComponents (Positions v) ∘ (key.ccz i).1 = retained at hChart
  have hPlace := B.selectedPhysicalInput_ccz R hJobs hDepth s i
  change input.root i = place ∧ input.auxiliary i = P.targetUseFreshPlacement at hPlace
  have hPads := B.selectedPadInput_ccz R hJobs hDepth s initial i
  have hKey : s.live place (targetCCZRootOrigin P hDepth first s root.keyDigits) = retained :=
    (funext hPads.1).trans hChart.2.2
  have hAux : aux = padComponents (Positions v) ∘ (key.ccz i).2 := funext (hPads.2 bank)
  have hRead : (ambientPacketBasis place x).1 = (L.originalNodeDecoderActiveRead node member x).1 := by
    have hFirst : (ambientPacketBasis place x).1 = (ambientPacketBasis (L.originalNodeDecoderActivePlace node member) x).1 := by
      funext r p
      rw [ambientPacketBasis_used,ambientPacketBasis_used]
      exact congrArg (packetBit ∘ x) (congrFun (hPlace.1.symm.trans hChart.1) (r,finProdFinEquiv p))
    exact hFirst.trans (L.originalNodeDecoderTerminalBasis_active node member x).symm
  rw [hResource]
  change authenticatedMagicColumn R.π (s.live place (targetCCZRootOrigin P hDepth first s root.keyDigits))
      (ambientPacketBasis place x).1 * targetCCZFreshResource R.π (order i.val) aux P.targetUseFreshPlacement x =
    (authenticatedMagicColumn R.π retained (L.originalNodeDecoderActiveRead node member x).1 * 1) *
      targetCCZFreshResource R.π (order i.val) (padComponents (Positions v) ∘ (key.ccz i).2) (input.auxiliary i) x
  rw [hKey,hRead,hAux,← hPlace.2,mul_one]

/-- Reindex the exact frozen original CCZ resources into the same clean product on original ledger roots. -/
theorem targetOriginalLiveForest_product (hRoster : B.roster = R.roster)
    (initial : RegisterKeys (V lam C) (Width lam C)) (order : Fin (Last lam C) → Fin 3 → Bool)
    (resources : Fin (Last lam C) → QState ambient) (support : Fin (Last lam C) → Set (Fin ambient))
    (hFrozen : ∀ i, TargetFrozenResourceAt i B R hJobs hDepth s (order i) (resources i) (support i))
    (x : Qubits ambient) :
    (∏ i : TargetCCZIndex lam C, resources i.val x) =
      (∏ j, targetOriginalLiveForestRootColumn B R hJobs hDepth s j x) *
        ∏ i, targetOriginalLiveForestFreshColumn B R hJobs hDepth s initial order i x := by
  let e := targetOriginalCCZRootEquiv R hJobs
  let root j := targetOriginalLiveForestRootColumn B R hJobs hDepth s j x
  let fresh := fun i => targetOriginalLiveForestFreshColumn B R hJobs hDepth s initial order i x
  have h : (∏ i : TargetCCZIndex lam C, resources i.val x) = ∏ i : TargetCCZIndex lam C, root (e i) * fresh i := by
    exact Finset.prod_congr rfl (fun i _ => targetOriginalLiveForest_resource B R hJobs hDepth s hRoster initial order i
      (resources i.val) (support i.val) (hFrozen i.val) x)
  rw [h,Finset.prod_mul_distrib]
  exact congrArg (fun z => z * ∏ i, fresh i) (e.prod_comp root)

end

end QSampVerif
