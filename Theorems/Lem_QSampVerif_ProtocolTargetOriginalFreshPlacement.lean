import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPadTape
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalDecoderTargetBasis
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZForestIndexMass

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 13200
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

private def targetOriginalFreshGate {lam : ℕ} {C : TargetCircuit} (p : TargetOriginalFreshPacket lam C) :
    Option (Fin (Last lam C)) := match p with
  | .inl (.inl _) => none
  | .inl (.inr (i,_)) => some i.val
  | .inr (i,_) => some i.val

def TargetSelectedPhysicalInput.originalFreshWire {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) : TargetOriginalFreshPacket lam C × Fin (3*7^v) → Fin ambient
  | (.inl (.inl q),w) => input.initial (q,w)
  | (.inl (.inr (i,r)),w) => input.hadamard i (finTwoEquiv.symm r,w)
  | (.inr (i,r),w) => input.auxiliary i (r,w)

private def targetOriginalFreshInInterval {lam : ℕ} {C : TargetCircuit} (origin : Option (Fin (Last lam C))) (j : ℕ) : Prop :=
  match origin with
  | none => j < targetInstructionRosterBase lam C 0
  | some i => targetInstructionRosterBase lam C i.val ≤ j ∧ j < targetInstructionRosterBase lam C (i.val+1)

private theorem targetOriginalFreshInInterval_unique {lam : ℕ} {C : TargetCircuit}
    {a b : Option (Fin (Last lam C))} {j : ℕ}
    (ha : targetOriginalFreshInInterval a j) (hb : targetOriginalFreshInInterval b j) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some i =>
      change j < targetInstructionRosterBase lam C 0 at ha
      change targetInstructionRosterBase lam C i.val ≤ j ∧ _ at hb
      exact (Nat.not_lt_of_ge ((targetInstructionRosterBase_mono lam C (Nat.zero_le i.val)).trans hb.1) ha).elim
  | some i =>
    cases b with
    | none =>
      change j < targetInstructionRosterBase lam C 0 at hb
      change targetInstructionRosterBase lam C i.val ≤ j ∧ _ at ha
      exact (Nat.not_lt_of_ge ((targetInstructionRosterBase_mono lam C (Nat.zero_le i.val)).trans ha.1) hb).elim
    | some k => exact congrArg some (Fin.ext (targetInstructionRosterInterval_eq ha.1 ha.2 hb.1 hb.2))

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
variable (R : NativeCCZRun (V lam C) (D lam C) ambient)
variable (hJobs : R.jobs = Jobs lam C) (hRoster : B.roster = R.roster)
variable (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))

include hRoster in
private theorem targetOriginalFreshWire_interval (p : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C)) :
    ∃ a : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C),
      B.place a = (B.selectedPhysicalInput R hJobs hDepth s).originalFreshWire p ∧
      targetOriginalFreshInInterval (targetOriginalFreshGate p.1) a.1.val := by
  let v := V lam C
  let d := D lam C
  let input := B.selectedPhysicalInput R hJobs hDepth s
  obtain ⟨resources,support,hAt,hWithin,_⟩ := targetFrozenResources_exists B R hJobs hRoster.symm hDepth s (fun _ _ => false)
  rcases p with ⟨(q | ⟨i,r⟩) | ⟨i,r⟩,w⟩
  · exact ⟨targetInitialPreparedAddress v d lam C q w,rfl,(targetInitialLiveGeometry v d lam C).earlier q w⟩
  · apply Exists.imp (fun a ⟨h₀,h₁,h₂⟩ => ⟨h₂, h₀,h₁⟩) (hWithin i.val (input.hadamard i (finTwoEquiv.symm r,w)) ?_)
    rcases hAt i.val with ⟨q,hGate,pads,hSupport,_,_⟩ | ⟨op,hGate,bank,hResource,hSupport⟩
    · have hPlace : input.hadamard i = (targetHadamardResourceAddress v d lam C i.val q hGate).trans B.place :=
        B.selectedPhysicalInput_hadamard R hJobs hDepth s i.val q hGate
      rw [hSupport,← hPlace]
      exact ⟨_,rfl⟩
    · exact Bool.noConfusion (i.property.symm.trans ((congrArg PhysicalEmitter.gateTag hGate).trans rfl))
  · apply Exists.imp (fun a ⟨h₀,h₁,h₂⟩ => ⟨h₂,h₀,h₁⟩) (hWithin i.val (input.auxiliary i (r,w)) ?_)
    obtain ⟨A,_,hSupport⟩ := targetFrozenResource_ccz_rootIndex i B R hJobs hDepth s (fun _ => false)
      (resources i.val) (support i.val) (hAt i.val)
    rw [hSupport,(B.selectedPhysicalInput_ccz R hJobs hDepth s i).2]
    exact Or.inr ⟨_,rfl⟩

include hRoster in
private theorem targetOriginalFreshWire_injective :
    Function.Injective (B.selectedPhysicalInput R hJobs hDepth s).originalFreshWire := by
  intro a b hab
  let input := B.selectedPhysicalInput R hJobs hDepth s
  obtain ⟨p,hp,hpRange⟩ := targetOriginalFreshWire_interval B R hJobs hRoster hDepth s a
  obtain ⟨q,hq,hqRange⟩ := targetOriginalFreshWire_interval B R hJobs hRoster hDepth s b
  have hCoord : p = q := B.place.injective (hp.trans (hab.trans hq.symm))
  have hg := targetOriginalFreshInInterval_unique hpRange (hCoord.symm ▸ hqRange)
  have hH (i : TargetHadamardIndex lam C) : Function.Injective (input.hadamard i) := by
    have hq := targetHadamardOperand_gate i
    change Function.Injective ((B.selectedPhysicalInput R hJobs hDepth s).hadamard i)
    rw [B.selectedPhysicalInput_hadamard R hJobs hDepth s i.val (targetHadamardOperand i) hq]
    exact Function.Embedding.injective _
  have hC (i : TargetCCZIndex lam C) : Function.Injective (input.auxiliary i) := by
    rw [(B.selectedPhysicalInput_ccz R hJobs hDepth s i).2]
    exact Function.Embedding.injective _
  rcases a with ⟨(a | ⟨i,r⟩) | ⟨i,r⟩,w⟩ <;> rcases b with ⟨(b | ⟨k,z⟩) | ⟨k,z⟩,u⟩
  · have h : (a,w) = (b,u) := ((targetInitialLiveGeometry (V lam C) (D lam C) lam C).place.trans B.place).injective hab
    cases h
    rfl
  · cases hg
  · cases hg
  · cases hg
  · have hi : i = k := Subtype.ext (Option.some.inj hg)
    subst k
    have h : (finTwoEquiv.symm r,w) = (finTwoEquiv.symm z,u) := hH i hab
    have hr := finTwoEquiv.symm.injective (congrArg Prod.fst h)
    have hw : w = u := congrArg Prod.snd h
    subst z u
    rfl
  · have he : i.val = k.val := Option.some.inj hg
    exact (k.property (he ▸ i.property)).elim
  · cases hg
  · have he : k.val = i.val := (Option.some.inj hg).symm
    exact (i.property (he ▸ k.property)).elim
  · have hi : i = k := Subtype.ext (Option.some.inj hg)
    subst k
    have h : (r,w) = (z,u) := hC i hab
    cases h
    rfl

/-- The target's original zero, H and fresh CCZ packets on the same physical wires read by its literal controller. -/
def targetOriginalFreshPacketPlacement : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient :=
  ⟨(B.selectedPhysicalInput R hJobs hDepth s).originalFreshWire,targetOriginalFreshWire_injective B R hJobs hRoster hDepth s⟩

/-- The target's unconsumed zero, H and CCZ supply addresses are
independent of the original foreground CCZ state. -/
theorem targetOriginalFreshPacketPlacement_eq_of_state (t : NativeCCZKeyState (V lam C)) :
    targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s =
      targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth t := by
  apply Function.Embedding.ext
  rintro ⟨(q|⟨i,b⟩)|⟨i,p⟩,u⟩
  · rfl
  · let H := (targetHadamardResourceAddress (V lam C) (D lam C) lam C i.val
      (targetHadamardOperand i) (targetHadamardOperand_gate i)).trans B.place
    have hS : (B.selectedPhysicalInput R hJobs hDepth s).hadamard i = H :=
      B.selectedPhysicalInput_hadamard R hJobs hDepth s i.val (targetHadamardOperand i) (targetHadamardOperand_gate i)
    have hT : (B.selectedPhysicalInput R hJobs hDepth t).hadamard i = H :=
      B.selectedPhysicalInput_hadamard R hJobs hDepth t i.val (targetHadamardOperand i) (targetHadamardOperand_gate i)
    exact congrFun (hS.trans hT.symm) (finTwoEquiv.symm b,u)
  · exact congrFun ((B.selectedPhysicalInput_ccz R hJobs hDepth s i).2.trans
      (B.selectedPhysicalInput_ccz R hJobs hDepth t i).2.symm) (p,u)

/-- Every unopened target packet is physically outside every original Section 10 tree bank. -/
theorem targetOriginalFreshPacketPlacement_disjoint (j : Fin (cczRootJobIndices R.jobs).length) :
    Disjoint (Set.range (targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s))
      (Set.range (R.originalCCZReplayBlock B hJobs j).place) := by
  let e := targetOriginalCCZRootEquiv R hJobs
  obtain ⟨i,rfl⟩ := e.surjective j
  let L := R.originalCCZReplayBlock B hJobs (e i)
  let root := R.rootAt (e i)
  let f := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
  let input := B.selectedPhysicalInput R hJobs hDepth s
  obtain ⟨hStart,hEnd⟩ := targetCCZRootIndex_run_bounds i R hJobs
  have hFoot := B.originalCCZBlock_place_in_interval (hJobs.symm.trans root.jobsEq) i hStart hEnd
  apply Set.disjoint_left.mpr
  rintro w ⟨rfl₀,hw⟩ hTree
  have hIn : w ∈ Set.range L.place := hTree
  obtain ⟨q,⟨_,hq⟩,hQ⟩ := hFoot hIn
  obtain ⟨p,hP,hp⟩ := targetOriginalFreshWire_interval B R hJobs hRoster hDepth s rfl₀
  have hAddress : p = q := B.place.injective (hP.trans (hw.trans hQ.symm))
  have hiRange : targetOriginalFreshInInterval (lam := lam) (C := C) (some i.val) q.1.val := ⟨hq.1,hq.2⟩
  have hp' := hAddress ▸ hp
  have hg := targetOriginalFreshInInterval_unique hp' hiRange
  rcases rfl₀ with ⟨(a | ⟨k,r⟩) | ⟨k,r⟩,u⟩
  · cases hg
  · have he : k.val = i.val := Option.some.inj hg
    exact i.property (he ▸ k.property)
  · have hi : k = i := Subtype.ext (Option.some.inj hg)
    subst k
    let first := (e i).val*cczDistillationNodes (D lam C)
    let retained := s.live (targetCCZRootPlacement L hDepth first s) (targetCCZRootOrigin L hDepth first s B.keyDigits)
    have hPlace : input.auxiliary i = L.targetUseFreshPlacement :=
      (B.selectedDecoderRoot_fromLedger R hJobs hRoster hDepth s (fun _ => ⟨0,0⟩) i retained rfl).2.1
    have he : input.auxiliary i (r,u) = w := hw
    exact L.targetUseFresh_not_tree r u ((he.symm.trans (congrFun hPlace (r,u))) ▸ hIn)

end

end QSampVerif
