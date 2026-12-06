import Theorems.Lem_QSampVerif_ProtocolTargetOriginalGraphCCZLeafRecords
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZLedgerPads

set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 11700
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical BigOperators

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Roots (jobs : List PreparationTreeKind) := Fin (cczRootJobIndices jobs).length
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : Rows v d jobs // ¬jobs[a.1.1] ≠ .ccz}
private abbrev Letter := ZMod 2 × ZMod 2
private abbrev GraphPads (lam : ℕ) (C : TargetCircuit) := CCZRows (V lam C) (D lam C) (Jobs lam C) → Letter
private abbrev RootPads (lam : ℕ) (C : TargetCircuit) := TargetOriginalFourRootPads (V lam C) lam C
private abbrev FreshPads (lam : ℕ) (C : TargetCircuit) := TargetOriginalFourPadBanks (V lam C) lam C

variable {ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun (V lam C) (D lam C) ambient)

/-- Split the original joint pad tape into the initial CCZ leaves, the fresh target bank, and all original CCZ node supplies. -/
def targetOriginalForestPadBanks (hJobs : R.jobs = Jobs lam C) :
    GraphPads lam C × RootPads lam C ≃ R.OriginalCCZForestLeafKeys × (FreshPads lam C × TargetOriginalCCZLedgerPads R) :=
  (R.originalGraphCCZLeafKeyEquiv hJobs).prodCongr
    ((targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C).trans
      ((Equiv.refl _).prodCongr (targetOriginalCCZLedgerPadEquiv R hJobs)))

/-- The uniformly retained graph and Four tapes give three independent uniform physical pad tables for the later original protocol. -/
theorem targetOriginalForestPadBanks_average {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
    (hJobs : R.jobs = Jobs lam C) (read : R.OriginalCCZForestLeafKeys → FreshPads lam C → TargetOriginalCCZLedgerPads R → Y) :
    let E := targetOriginalForestPadBanks R hJobs
    (Fintype.card (GraphPads lam C × RootPads lam C) : ℂ)⁻¹ •
      (∑ p : GraphPads lam C × RootPads lam C, read (E p).1 (E p).2.1 (E p).2.2) =
    (Fintype.card R.OriginalCCZForestLeafKeys : ℂ)⁻¹ • ∑ l : R.OriginalCCZForestLeafKeys,
      (Fintype.card (FreshPads lam C) : ℂ)⁻¹ • ∑ t : FreshPads lam C,
        (Fintype.card (TargetOriginalCCZLedgerPads R) : ℂ)⁻¹ • ∑ a : TargetOriginalCCZLedgerPads R, read l t a := by
  intro E
  let output (p : R.OriginalCCZForestLeafKeys × (FreshPads lam C × TargetOriginalCCZLedgerPads R)) := read p.1 p.2.1 p.2.2
  change (Fintype.card (GraphPads lam C × RootPads lam C) : ℂ)⁻¹ • ∑ p, output (E p) = _
  rw [E.sum_comp output,Fintype.card_congr E,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_prod]
  simp only [output,Nat.cast_mul,mul_inv_rev]
  rw [show (Fintype.card (TargetOriginalCCZLedgerPads R) : ℂ)⁻¹ * (Fintype.card (FreshPads lam C) : ℂ)⁻¹ *
      (Fintype.card R.OriginalCCZForestLeafKeys : ℂ)⁻¹ = (Fintype.card R.OriginalCCZForestLeafKeys : ℂ)⁻¹ *
        ((Fintype.card (FreshPads lam C) : ℂ)⁻¹ * (Fintype.card (TargetOriginalCCZLedgerPads R) : ℂ)⁻¹) from by ac_rfl,
    ← smul_smul,Finset.smul_sum]
  refine congrArg ((_ : ℂ) • ·) (Finset.sum_congr rfl fun l _ => ?_)
  rw [Fintype.sum_prod_type,← smul_smul,Finset.smul_sum]

/-- The first and third projections are the actual original leaf and node pads used by the CCZ forest controller. -/
theorem TargetAcceptedLayout.targetOriginalForestPadBanks_recorded {gates reports : ℕ}
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = Jobs lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports) :
    let F := B.fourReplay gates reports hSlots
    let p := ((originalRosterSelectedGraphPadSplit (V lam C) (D lam C) (Jobs lam C) F.originalRosterSelectedGraphPadTable).2,
      F.originalRosterKeyTape.1)
    let read := targetOriginalForestPadBanks R hJobs p
    read.1 = R.originalCCZForestLeaf B hJobs ∧ read.2.2 = R.originalCCZForestAux B hJobs := by
  intro F p read
  exact ⟨R.originalGraphCCZLeafKeyEquiv_recorded B hJobs hSlots,B.actualFourPadBanks_cczLedger R hSlots hJobs⟩

/-- The physical target supplies consist of the initial packets, both H endpoints, and the actual CCZ auxiliary packets. -/
abbrev TargetOriginalFreshPacket (lam : ℕ) (C : TargetCircuit) :=
  (Fin (ambientWidth C.n (targetTicketBits lam C)) ⊕ (TargetHadamardIndex lam C × Bool)) ⊕
    (TargetCCZIndex lam C × TargetCCZAuxPacket)

private def pairedEndpoints (A : Type) : A × A ≃ (Bool → A) where
  toFun p := fun b => if b then p.2 else p.1
  invFun f := (f false,f true)
  left_inv _ := rfl
  right_inv f := funext fun b => by cases b <;> rfl

def targetOriginalFreshPacketPadEquiv (v lam : ℕ) (C : TargetCircuit) :
    TargetOriginalFourPadBanks v lam C ≃ (TargetOriginalFreshPacket lam C → Pad (Positions v)) :=
  let h := (Equiv.piCongrRight fun _ : TargetHadamardIndex lam C => pairedEndpoints (Report v × Report v)).trans
    (Equiv.curry _ _ _).symm
  let e := ((Equiv.refl _).prodCongr h).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm
  ((e.prodCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
    (Equiv.arrowCongr (Equiv.refl _) (padComponents (Positions v)))

/-- One pad table on the exact disjoint original forest and target packet coordinates. -/
abbrev TargetOriginalForestPadSlot := (Roots R.jobs × CCZTreePacket (D lam C)) ⊕ TargetOriginalFreshPacket lam C

/-- Join the independently retained banks on their original physical packet coordinates. -/
def targetOriginalForestPhysicalPadEquiv :
    R.OriginalCCZForestLeafKeys × (FreshPads lam C × TargetOriginalCCZLedgerPads R) ≃
      (TargetOriginalForestPadSlot R → Pad (Positions (V lam C))) :=
  let A := Pad (Positions (V lam C))
  let leaf := Equiv.piCongrRight fun _ : Roots R.jobs => (Equiv.curry (Fin (14^D lam C)) (Fin 3) A).symm
  let aux := Equiv.piCongrRight fun _ : Roots R.jobs => (Equiv.curry (CCZTreeNode (D lam C)) CCZNodeAuxPacket A).symm
  let atRoot := (leaf.prodCongr aux).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
      (Equiv.piCongrRight (fun _ : Roots R.jobs => (Equiv.sumArrowEquivProdArrow _ _ A).symm)))
  let original := ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  original.trans (((atRoot.trans (Equiv.curry (Roots R.jobs) (CCZTreePacket (D lam C)) A).symm).prodCongr
    (targetOriginalFreshPacketPadEquiv (V lam C) lam C)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm)

theorem targetOriginalForestPhysicalPadEquiv_apply (leaf : R.OriginalCCZForestLeafKeys)
    (fresh : FreshPads lam C) (aux : TargetOriginalCCZLedgerPads R) :
    let f := targetOriginalForestPhysicalPadEquiv R (leaf,fresh,aux)
    (∀ j l r, f (.inl (j,.inl (l,r))) = leaf j l r) ∧
    (∀ j n a, f (.inl (j,.inr (n,a))) = aux j n a) ∧
    (∀ t, f (.inr t) = targetOriginalFreshPacketPadEquiv (V lam C) lam C fresh t) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl⟩

end

end QSampVerif
