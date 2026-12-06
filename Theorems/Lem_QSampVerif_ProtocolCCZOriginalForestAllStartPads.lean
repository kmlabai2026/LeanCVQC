import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPadFibre
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartPadWitness
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPadTransport

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 12600
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Graph (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2

/-- The source graph word and retained Four root word represented by
an original occupied physical pad table at the initial CCZ boundary. -/
def originalGraphFourStartPadWord {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))
    (p : R.originalCCZForestSlots lam C 0 member → Pad (Positions (V lam C))) :
    Graph lam C × TargetOriginalFourRootPads (V lam C) lam C :=
  ((targetOriginalForestPadBanks R hJobs).trans (targetOriginalForestPhysicalPadEquiv R)).symm
    (fun a => p ⟨a,by
      change a ∈ R.originalCCZForestSlots lam C 0 member
      rw [R.originalCCZForestSlots_zero]
      trivial⟩)

/-- Realizations at every original retained graph/Four pad pair give
the unrestricted uniform physical input family at the zero boundary.
Both independent unopened target and Section 10 pads are retained. -/
theorem originalCCZPhysicalBoundaryFamily_zero_of_startPads_with
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (keep : Graph lam C → TargetOriginalFourRootPads (V lam C) lam C →
      OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks → Prop)
    (hStart : ∀ (graph : Graph lam C) (root : TargetOriginalFourRootPads (V lam C) lam C),
      ∃ w : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks,
        w.seed = NativeCCZKeyState.initial ambient w.run.nodes ∧
        w.run.originalCCZForestStartPads w.layout w.jobs hSlots =
          targetOriginalForestPhysicalPadEquiv w.run (targetOriginalForestPadBanks w.run w.jobs (graph,root)) ∧ keep graph root w) :
    let Occupied := R.originalCCZForestSlots lam C 0 member
    let word (p : Occupied → Pad (Positions (V lam C))) := originalGraphFourStartPadWord R hJobs member p
    ∃ L : OriginalCCZPhysicalBoundaryFamily R member 0 Vfy x start gates reports split tracks lam C,
      (∀ p, keep (word p).1 (word p).2 (L.witness p)) ∧
      ∀ p, L.fresh p = targetOriginalFreshPacketPadEquiv (V lam C) lam C
        (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C
          ((L.witness p).layout.fourReplay gates reports hSlots).originalRosterKeyTape.1).1 := by
  intro Occupied word
  let pad (p : Occupied → Pad (Positions (V lam C))) (a : R.OriginalCCZForestSlot lam C) :=
    p ⟨a,by
      change a ∈ R.originalCCZForestSlots lam C 0 member
      rw [R.originalCCZForestSlots_zero]
      trivial⟩
  let E := (targetOriginalForestPadBanks R hJobs).trans (targetOriginalForestPhysicalPadEquiv R)
  have hW (p : Occupied → Pad (Positions (V lam C))) := hStart (word p).1 (word p).2
  let witness (p : Occupied → Pad (Positions (V lam C))) := (hW p).choose
  let fresh (p : Occupied → Pad (Positions (V lam C))) :=
    let F := (witness p).layout.fourReplay gates reports hSlots
    targetOriginalFreshPacketPadEquiv (V lam C) lam C
      (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1
  refine ⟨⟨hJobs,witness,fresh,fun _ _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩,?_,fun _ => rfl⟩
  · intro p a
    let W := witness p
    let slot := R.originalCCZForestSlotTransport W.run (hJobs.trans W.jobs.symm) a.val
    have hSeed : W.seed = NativeCCZKeyState.initial ambient W.run.nodes := (hW p).choose_spec.1
    have hActual : W.physicalPad (fresh p) = W.run.originalCCZForestStartPads W.layout W.jobs hSlots := W.physicalPad_start hSeed hSlots
    have hWitness : W.run.originalCCZForestStartPads W.layout W.jobs hSlots =
        targetOriginalForestPhysicalPadEquiv W.run (targetOriginalForestPadBanks W.run W.jobs (word p)) :=
      (hW p).choose_spec.2.1
    change W.physicalPad (fresh p) slot = p a
    calc
      _ = W.run.originalCCZForestStartPads W.layout W.jobs hSlots slot := congrFun hActual slot
      _ = targetOriginalForestPhysicalPadEquiv W.run (targetOriginalForestPadBanks W.run W.jobs (word p)) slot :=
        congrFun hWitness slot
      _ = E (word p) a.val := targetOriginalForestPhysicalPadEquiv_of_jobs R W.run hJobs W.jobs (word p).1 (word p).2 a.val
      _ = p a := congrFun (E.apply_symm_apply (pad p)) a.val
  · intro p
    exact (hW p).choose_spec.2.2

/-- Starting boundary witnesses for all retained graph and Four
key pairs give the original uniform physical input family. -/
theorem originalCCZPhysicalBoundaryFamily_zero_of_startPads
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (hStart : ∀ (graph : Graph lam C) (root : TargetOriginalFourRootPads (V lam C) lam C),
      ∃ w : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks,
        w.seed = NativeCCZKeyState.initial ambient w.run.nodes ∧
        w.run.originalCCZForestStartPads w.layout w.jobs hSlots =
          targetOriginalForestPhysicalPadEquiv w.run (targetOriginalForestPadBanks w.run w.jobs (graph,root))) :
    Nonempty (OriginalCCZPhysicalBoundaryFamily R member 0 Vfy x start gates reports split tracks lam C) := by
  have hActual (graph : Graph lam C) (root : TargetOriginalFourRootPads (V lam C) lam C) :
      ∃ w : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks,
        w.seed = NativeCCZKeyState.initial ambient w.run.nodes ∧
        w.run.originalCCZForestStartPads w.layout w.jobs hSlots =
          targetOriginalForestPhysicalPadEquiv w.run (targetOriginalForestPadBanks w.run w.jobs (graph,root)) ∧ True := by
    obtain ⟨w,hSeed,hPad⟩ := hStart graph root
    exact ⟨w,hSeed,hPad,True.intro⟩
  obtain ⟨L,_⟩ := originalCCZPhysicalBoundaryFamily_zero_of_startPads_with R hJobs member hSlots
    (fun _ _ _ => True) hActual
  exact ⟨L⟩

end

end QSampVerif.TriorthogonalCCZ
