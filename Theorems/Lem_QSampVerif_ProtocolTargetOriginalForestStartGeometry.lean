import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZStartReference
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPadTape
import Theorems.Lem_QSampVerif_MBQCMeasuredKeyReindex

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 11000
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection NativeFixedTranscript
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Four (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Letter := ZMod 2 × ZMod 2
private abbrev PadTable (lam : ℕ) (C : TargetCircuit) :=
  ((OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → Letter) × TargetOriginalFourRootPads (V lam C) lam C)
private abbrev StartWords (lam : ℕ) (C : TargetCircuit) := OriginalRosterAfterFourCCZWords (V lam C) (D lam C) (Jobs lam C)

private def pairedRootWordEquiv (jobs : List PreparationTreeKind) (v : ℕ) :
    (∀ i : Four jobs, Word (originalRosterWidth jobs v i) × Word (originalRosterWidth jobs v i)) ≃
      ((∀ i : Four jobs, Word (originalRosterWidth jobs v i)) × (∀ i : Four jobs, Word (originalRosterWidth jobs v i))) where
  toFun p := (fun i => (p i).1,fun i => (p i).2)
  invFun p i := (p.1 i,p.2 i)
  left_inv p := funext fun i => Prod.eta (p i)
  right_inv p := Prod.eta p

private def startWordsPadPairEquiv (lam : ℕ) (C : TargetCircuit) : PadTable lam C ≃ StartWords lam C × StartWords lam C :=
  let word := fourOriginalRosterTerminalWordEquiv (Jobs lam C) (V lam C) (D lam C)
  let bits : Letter ≃ Bool × Bool := ((mbqcReportDecodeEquiv 0).symm).prodCongr (mbqcReportDecodeEquiv 0).symm
  let cc := (Equiv.arrowCongr (Equiv.refl _) bits).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  let four := (pairedRootWordEquiv (Jobs lam C) (V lam C)).trans (word.prodCongr word)
  (cc.prodCongr four).trans
    ⟨fun p => ((p.2.1,p.1.1),(p.2.2,p.1.2)),fun p => ((p.1.2,p.2.2),(p.1.1,p.2.1)),fun _ => rfl,fun _ => rfl⟩

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun (V lam C) (D lam C) ambient)
variable (hJobs : R.jobs = Jobs lam C)
variable (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))

include hJobs in
/-- The original initial root and leaf pad banks have exactly the dimension of the complete physical forest register. -/
theorem targetOriginalCCZForestStart_card :
    let S := R.originalCCZForestSlots lam C 0 member
    let _ : Fintype S := R.originalCCZForestSlotsFintype S
    Fintype.card (StartWords lam C) = Fintype.card (RegisterBasis (V lam C) (Fintype.card S)) := by
  intro S _
  let A := R.OriginalCCZForestSlot lam C
  let e : S ≃ A :=
    ⟨Subtype.val,fun a => ⟨a,by rw [show S = Set.univ from R.originalCCZForestSlots_zero lam C member]; trivial⟩,
      fun a => Subtype.ext rfl,fun _ => rfl⟩
  let full := (targetOriginalForestPadBanks R hJobs).trans (targetOriginalForestPhysicalPadEquiv R)
  let law := full.trans (Equiv.arrowCongr e.symm (Equiv.refl _))
  let packed : (S → Pad (Positions (V lam C))) ≃
      RegisterBasis (V lam C) (Fintype.card S) × RegisterBasis (V lam C) (Fintype.card S) :=
    (Equiv.arrowCongr (Fintype.equivFin S) (padComponents (Positions (V lam C))).symm).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  have hCard := Fintype.card_congr ((startWordsPadPairEquiv lam C).symm.trans (law.trans packed))
  apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  simpa only [pow_two,Fintype.card_prod] using hCard

variable (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C) (hRoster : B.roster = R.roster)
variable (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))

private theorem targetOriginalFreshPacketPlacement_prepared
    (z : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C)) :
    targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s z ∈ forestSelectedWires B.place isPreparedLeaf := by
  let v := V lam C
  let d := D lam C
  let input := B.selectedPhysicalInput R hJobs hDepth s
  rcases z with ⟨(q | ⟨i,b⟩) | ⟨i,b⟩,u⟩
  · exact ⟨targetInitialPreparedAddress v d lam C q u,Or.inr rfl,rfl⟩
  · let h := targetHadamardOperand_gate i
    let a := targetHadamardResourceAddress v d lam C i.val (targetHadamardOperand i) h (finTwoEquiv.symm b,u)
    refine ⟨a,Or.inr rfl,?_⟩
    exact (congrFun (B.selectedPhysicalInput_hadamard R hJobs hDepth s i.val (targetHadamardOperand i) h)
      (finTwoEquiv.symm b,u)).symm
  · let j := targetOriginalCCZRootEquiv R hJobs i
    let root := R.rootAt j
    let P := root.layout
    let jobs := cczGlobalJobs d root.before root.after
    let hChart : jobs = Jobs lam C := root.jobsEq.symm.trans hJobs
    let a := targetCCZFreshPreparedAddress v d root.before root.after b u
    let addr := transportPreparedRosterAddress hChart a
    have hZero : addr.2.1.val = 0 := (transportPreparedRosterAddress_coordinates hChart a).1
    refine ⟨addr,Or.inr hZero,?_⟩
    have hWire := preparationRosterWire_transport v d ambient hChart P.bits P.base P.sourceRounds B.bits B.base B.sourceRounds
      P.π B.perm P.tapes P.keys B.tapes B.keys P.tapes_length B.tapesLength P.dataFits B.dataFits P.keysFit B.keysFit
      (root.rosterEq.trans hRoster.symm) a
    have hChosen := congrFun (B.selectedPhysicalInput_ccz R hJobs hDepth s i).2 (b,u)
    exact hWire.symm.trans hChosen.symm

private theorem targetOriginalCCZForestStart_subset :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    Set.range place ⊆ forestSelectedWires B.place isPreparedLeaf := by
  intro place w hw
  rcases hw with ⟨⟨⟨j,a⟩ | b,u⟩,rfl⟩
  · let e := targetOriginalCCZRootEquiv R hJobs
    obtain ⟨i,rfl⟩ := e.surjective j
    let root := R.rootAt (e i)
    obtain ⟨hStart,hEnd⟩ := targetCCZRootIndex_run_bounds i R hJobs
    obtain ⟨p,⟨hp,_⟩,he⟩ := B.originalCCZBlock_place_in_interval (hJobs.symm.trans root.jobsEq) i hStart hEnd
      ⟨(a,u),rfl⟩
    exact ⟨p,hp,he⟩
  · exact R.targetOriginalFreshPacketPlacement_prepared hJobs B hRoster hDepth s (b,u)

/-- The original CCZ entry uses every selected post-Four live wire and keeps all other wires in its fixed outside state. -/
theorem targetOriginalCCZForestStart_range {gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports) :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let start := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C 0 member)
    let F := B.fourReplay gates reports hSlots
    Set.range start = forestSelectedWires F.originalWirePlacement isPreparedLeaf := by
  intro place start F
  apply F.originalRosterAfterFourCCZ_range_of_subset_card start _ (R.targetOriginalCCZForestStart_card hJobs member)
  have hSubset := R.targetOriginalCCZForestStart_subset hJobs B hRoster hDepth s
  rw [R.originalCCZForestPlaceOn_range]
  rintro w ⟨p,_,u,h⟩
  exact hSubset ⟨(p,u),h⟩

/-- The first original CCZ cut carries exactly the normalized post-Four reference, before applying its first high check. -/
theorem targetOriginalCCZForestStart_reference {gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports) :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let S := R.originalCCZForestSlots lam C 0 member
    let roles := @Fintype.card S (R.originalCCZForestSlotsFintype S)
    let start := R.originalCCZForestPlaceOn place S
    let F := B.fourReplay gates reports hSlots
    let L := F.originalRosterAfterFourCCZPlacement
    let A := ambientPacketBasis start
    let ξ (r : AmbientPacketReference start) : ℂ := if r = (fun _ => false) then 1 else 0
    L * nativePacketUniformReference (StartWords lam C) * Lᴴ =
      (liveReference (RegisterBasis (V lam C) roles) (amplitudeDensity ξ)).submatrix A A := by
  intro place S roles start F L A ξ
  exact F.originalRosterAfterFourCCZPlacement_frontierReference start
    (R.targetOriginalCCZForestStart_range hJobs member B hRoster hDepth s hSlots)

/-- The first normalized forest charge is exactly the reference mass of the same original ambient operator at the Four cut. -/
theorem targetOriginalCCZForestStart_mass {n gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (K : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let S := R.originalCCZForestSlots lam C 0 member
    let roles := @Fintype.card S (R.originalCCZForestSlotsFintype S)
    let start := R.originalCCZForestPlaceOn place S
    let F := B.fourReplay gates reports hSlots
    let L := F.originalRosterAfterFourCCZPlacement
    let A := ambientPacketBasis start
    let ξ (r : AmbientPacketReference start) : ℂ := if r = (fun _ => false) then 1 else 0
    refMass (L * nativePacketUniformReference (StartWords lam C) * Lᴴ) K =
      refMass ((liveReference (RegisterBasis (V lam C) roles) (amplitudeDensity ξ)).submatrix A A) K := by
  intro place S roles start F L A ξ
  exact congrArg (fun Ω : Matrix (Qubits ambient) (Qubits ambient) ℂ => refMass Ω K)
    (R.targetOriginalCCZForestStart_reference hJobs member B hRoster hDepth s hSlots)

/-- The complete original forest starts with the same blank outside column as the post-Four physical placement. -/
theorem targetOriginalCCZForestStart_blank {gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (x : Qubits ambient) :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let start := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C 0 member)
    let F := B.fourReplay gates reports hSlots
    F.originalRosterAfterFourCCZBlank x =
      if (ambientPacketBasis start x).2 = (fun _ => false) then 1 else 0 := by
  intro place start F
  exact F.originalRosterAfterFourCCZBlank_frontier start
    (R.targetOriginalCCZForestStart_range hJobs member B hRoster hDepth s hSlots) x

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
