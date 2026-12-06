import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestNodeCells
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureNativeRead

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 15100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Label := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

/-- At each admissible original node the remaining round count is the
node itself followed by the exact original CCZ and target suffix. -/
theorem originalForest_nodeRemaining
    {prior beforeCCZ : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {ambient : ℕ}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (j : Roots R) (node : CCZTreeNode (D lam C))
    (hClock : beforeCCZ.rounds (commonInput lam C)+R.horizon = prior.rounds (commonInput lam C)) :
    let x := commonInput lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := beforeCCZ.rounds x+k*Rounds
    let next := beforeCCZ.rounds x+(k+1)*Rounds
    let remain := (targetReadRounds lam C).length
    Rounds+(prior.rounds x-next+remain) = prior.rounds x-clock+remain := by
  intro x k clock next remain
  have hNext : next = clock+Rounds := by dsimp only [next,clock]; rw [Nat.succ_mul,Nat.add_assoc]
  have hRank : k+1 ≤ R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  have hLe : next ≤ prior.rounds x := by
    rw [← hClock]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hRank) _
  omega

/-- Split the exact original target-decoded forest read into the real
node outcomes, physical public members, and original next-pad average.
Each local reader carries its authentic next boundary and is positive. -/
theorem protocolNativeOriginalForest_nodeAverage
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} (P : Prover)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (member : Roots R → CCZPublicMembers (D lam C))
    (j : Roots R) (node : CCZTreeNode (D lam C))
    (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C) :
    let x := commonInput lam C
    let v := V lam C
    let d := D lam C
    let ambient := (Pprep lam C).n
    let start := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := start+k*Rounds
    let next := start+(k+1)*Rounds
    let remain := prior.rounds x-next+(targetReadRounds lam C).length
    let S := R.originalCCZForestSlots lam C k member → Pad (Positions v)
    let chosen (m : Pick) := currentMember R member j node m
    let T (m : Pick) := R.originalCCZForestSlots lam C (k+1) (chosen m) → Pad (Positions v)
    ∀ (L : OriginalCCZPhysicalBoundaryFamily R member k Vfy x start g r split tracks lam C),
    let A (m : Pick) := selectedFamily R member j node L m
    let z (m : Pick) : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W (m : Pick) (a : Path P clock Rounds) := onNode R (chosen m) j node (A m) (z m) a
    let E (m : Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    let Q := (R.rootAt j).layout
    L.HasGeometry →
    (∀ p : S, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) →
    (∀ n, (cczUseReadWord n).length*(3*7^v) ≤ r) → 36*(3*7^v) ≤ r → 2*(3*7^v) ≤ r →
    (∀ p : S, (L.witness p).run.orders = secrets (L.witness p).layout.tapes) →
    (∀ p q : S, secrets (L.witness p).layout.tapes = secrets (L.witness q).layout.tapes) →
    ∀ (cells : ∀ (a : Path P clock Rounds) (m : Pick),
        OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
          R member j node L place orders slots a m)
      (clear : Roots R → MagicSource d → RegisterBasis v 3 → ℂ)
      (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
      (retired : Roots R → QState ambient) (blank : QState ambient),
    (∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place)) →
    (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix k i) (retired i)) →
    (∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
    ∀ G : Matrix (Qubits P.n) (Qubits ambient) ℂ,
      let cipher (p : S) := G *ᵥ R.originalCCZForestPureKet (L.witness p).layout L.originalJobs k
        member g r slots clear (occupiedPadValue p) orders fresh retired blank
      let child (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (a i)
      let _ : Fintype S := Fintype.ofFinite _
      let _ (m : Pick) : Fintype (T m) := Fintype.ofFinite _
      (Fintype.card S : ℂ)⁻¹ • ∑ p : S,
        nativeAcceptedOutputLinear P (L.witness p).next (protocolOriginalForestTargetOutput (L.witness p))
          clock (Rounds+remain) (L.witness p).prior (amplitudeDensity (cipher p)) =
      ∑ a : Path P clock Rounds, ∑ m : Pick, ∑ b : Label, if (W m a).selected b then
        (Fintype.card (T m) : ℂ)⁻¹ • ∑ q : T m,
          (cells a m).read q (Q.originalNodePhysicalOutsideExpansion node (chosen m j) split tracks R.π (Vfy.msgBound x)
            (W m a).publicFields b G (E m q).1 child
            (pureNodeOutside R (chosen m) j node (A m) (z m) slots clear orders fresh retired blank (E m q).2))
        else 0 := by
  intro x v d ambient start g r k clock next remain S chosen T L A z W E Q hGeom hData hUse hSyn hBell hTape hOrder
    cells clear fresh retired blank hFresh hRet hBlank G cipher child inst₀ inst₁
  let read (a : Path P clock Rounds) (m : Pick) := (cells a m).read
  have hReject := protocolOriginalForestTarget_nodeReject (P := P) R member j node L hPrior place orders slots hData
  have hRead := protocolOriginalForestTarget_selectedReader (prior := prior) R member j node L read
    (fun a m p s hs hm => (cells a m).reads p s ⟨hs,hm⟩)
  have hCode (p : S) : (L.witness p).layout.perm = flatTrapPermutation R.π :=
    (hData p).view.perm.trans (congrArg flatTrapPermutation (hGeom p).perm.symm)
  exact nativeReadout_average_pureNode R member j node L hGeom P remain (fun p => protocolOriginalForestTargetOutput (L.witness p))
    slots hUse hSyn hBell hCode hTape hOrder clear orders fresh retired blank hFresh hRet hBlank G read hReject hRead

end

end QSampVerif.HNTest.NativeMeasurement
