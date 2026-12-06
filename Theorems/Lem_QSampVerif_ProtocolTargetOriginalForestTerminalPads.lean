import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPadTape

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8400
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode
  Distillation TriorthogonalCCZ CCZInjection
open scoped Classical

noncomputable section

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Magic (v lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C → Fin 3 → Report v × Report v
private abbrev Packet (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C ⊕ (TargetCCZIndex lam C × Fin 3)

/-- Read the three original fresh banks from the physical input at the target cut. -/
def TargetPhysicalPadInput.originalFreshBanks {v lam : ℕ} {C : TargetCircuit} (key : TargetPhysicalPadInput v lam C) :
    TargetOriginalFourPadBanks v lam C :=
  ((key.initial,key.hadamard),fun p => (key.ccz p.1).2 p.2)

/-- The target reader's complete input uses each fresh bank and each original retained root key exactly once. -/
def targetOriginalRetainedPadInputEquiv (v lam : ℕ) (C : TargetCircuit) :
    TargetOriginalFourPadBanks v lam C × Magic v lam C ≃ TargetPhysicalPadInput v lam C where
  toFun p := p.1.targetInput p.2
  invFun key := (key.originalFreshBanks,fun i => (key.ccz i).1)
  left_inv p := by rcases p with ⟨⟨⟨initial,hadamard⟩,aux⟩,magic⟩; rfl
  right_inv key := by cases key; rfl

namespace TriorthogonalCCZ.NativeCCZRun

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun (V lam C) (D lam C) ambient)
variable (hJobs : R.jobs = Jobs lam C) (hDepth : 0 < D lam C)
variable (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))

/-- The last forest packet set is indexed by the original target input roles and actual selected root triples. -/
def targetOriginalCCZForestTerminalSlotsEquiv :
    Packet lam C ≃ {q // q ∈ R.originalCCZForestSlots lam C R.nodes member} := by
  let e := targetOriginalCCZRootEquiv R hJobs
  let root := cczTreeRoot hDepth
  let place (p : Packet lam C) : R.OriginalCCZForestSlot lam C :=
    match p with
    | .inl a => .inr a
    | .inr (i,r) => .inl (e i,root.retainedPacket (member (e i)) r)
  have hMem (p : Packet lam C) : place p ∈ R.originalCCZForestSlots lam C R.nodes member := by
    rcases p with a | ⟨i,r⟩
    · trivial
    · exact (R.originalCCZForestSlots_complete hDepth member (e i) _).mpr ⟨r,rfl⟩
  apply Equiv.ofBijective (fun p => ⟨place p,hMem p⟩)
  constructor
  · rintro (a | ⟨i,r⟩) (b | ⟨j,q⟩) he
    · exact congrArg Sum.inl (Sum.inr.inj (congrArg Subtype.val he))
    · cases congrArg Subtype.val he
    · cases congrArg Subtype.val he
    · have he : (e i,root.retainedPacket (member (e i)) r) =
          (e j,root.retainedPacket (member (e j)) q) := Sum.inl.inj (congrArg Subtype.val he)
      have hi := e.injective (congrArg Prod.fst he)
      subst j
      have hr := (cczRetainedPacket root (member (e i))).injective (congrArg Prod.snd he)
      subst q
      rfl
  · rintro ⟨⟨j,a⟩ | p,hm⟩
    · obtain ⟨r,hr⟩ := (R.originalCCZForestSlots_complete hDepth member j a).mp hm
      refine ⟨.inr (e.symm j,r), Subtype.ext ?_⟩
      change Sum.inl (e (e.symm j),root.retainedPacket (member (e (e.symm j))) r) = Sum.inl (j,a)
      rw [e.apply_symm_apply,hr]
    · exact ⟨.inl p,rfl⟩

theorem targetOriginalCCZForestTerminalSlotsEquiv_root (i : TargetCCZIndex lam C) (r : Fin 3) :
    ((R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member (.inr (i,r))).val) =
      .inl (targetOriginalCCZRootEquiv R hJobs i,
        (cczTreeRoot hDepth).retainedPacket (member (targetOriginalCCZRootEquiv R hJobs i)) r) := rfl

theorem targetOriginalCCZForestTerminalSlotsEquiv_fresh (a : TargetOriginalFreshPacket lam C) :
    ((R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member (.inl a)).val) = .inr a := rfl

/-- The exact uniform final forest key is the original physical target key including all fresh supplies. -/
def targetOriginalCCZForestTerminalPadEquiv :
    ((R.originalCCZForestSlots lam C R.nodes member) → Pad (Positions (V lam C))) ≃ TargetPhysicalPadInput (V lam C) lam C :=
  let A := Pad (Positions (V lam C))
  let slots := R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member
  let separate := (Equiv.arrowCongr slots.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ A)
  let magic := ((Equiv.curry (TargetCCZIndex lam C) (Fin 3) A).trans
    (Equiv.piCongrRight fun _ : TargetCCZIndex lam C => Equiv.arrowCongr (Equiv.refl _) (padComponents _).symm))
  (separate.trans ((targetOriginalFreshPacketPadEquiv (V lam C) lam C).symm.prodCongr magic)).trans
    (targetOriginalRetainedPadInputEquiv (V lam C) lam C)

theorem targetOriginalCCZForestTerminalPadEquiv_magic
    (p : (R.originalCCZForestSlots lam C R.nodes member) → Pad (Positions (V lam C)))
    (i : TargetCCZIndex lam C) (r : Fin 3) :
    let key := R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member p
    padComponents _ ((key.ccz i).1 r) = p (R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member (.inr (i,r))) := by
  intro key
  exact (padComponents _).apply_symm_apply _

theorem targetOriginalCCZForestTerminalPadEquiv_fresh
    (p : (R.originalCCZForestSlots lam C R.nodes member) → Pad (Positions (V lam C)))
    (a : TargetOriginalFreshPacket lam C) :
    let key := R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member p
    targetOriginalFreshPacketPadEquiv (V lam C) lam C key.originalFreshBanks a =
      p (R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member (.inl a)) := by
  intro key
  exact congrFun ((targetOriginalFreshPacketPadEquiv (V lam C) lam C).apply_symm_apply _) a

/-- Reindex the uniform final original forest key average into the literal target pad law. -/
theorem targetOriginalCCZForestTerminalPad_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (read : TargetPhysicalPadInput (V lam C) lam C → Y) :
    let S := R.originalCCZForestSlots lam C R.nodes member
    let _ : Fintype S := R.originalCCZForestSlotsFintype S
    let E := R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member
    (Fintype.card (S → Pad (Positions (V lam C))) : ℂ)⁻¹ • ∑ p, read (E p) =
      (Fintype.card (TargetPhysicalPadInput (V lam C) lam C) : ℂ)⁻¹ • ∑ k, read k := by
  intro S _ E
  rw [E.sum_comp,Fintype.card_congr E]

end TriorthogonalCCZ.NativeCCZRun

end

end QSampVerif
