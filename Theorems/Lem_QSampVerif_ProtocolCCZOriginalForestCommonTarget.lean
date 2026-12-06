import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPadFibre
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalInternalCCZGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetPublicCommands

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- All physical pad assignments at the completed original ledger use
one target wire chart for the disclosed original members. -/
theorem selectedPhysicalInput_eq_of_terminal
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (member : Roots R → CCZPublicMembers (D lam C))
    (L M : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x start gates reports split tracks lam C)
    (hDepth : 0 < D lam C)
    (p q : R.originalCCZForestSlots lam C R.nodes member → Pad (Positions (V lam C)))
    (hPlace : (L.witness p).layout.place = (M.witness q).layout.place) :
    (L.witness p).layout.selectedPhysicalInput (L.witness p).run (L.witness p).jobs hDepth (L.witness p).seed =
      (M.witness q).layout.selectedPhysicalInput (M.witness q).run (M.witness q).jobs hDepth (M.witness q).seed := by
  let A := L.witness p
  let B := M.witness q
  refine A.layout.selectedPhysicalInput_eq_of_place B.layout A.run B.run A.jobs B.jobs hDepth A.seed B.seed
    hPlace A.roster B.roster ?_
  intro i first
  let j := targetOriginalCCZLedgerIndex R L.originalJobs i
  have hMember (N : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x start gates reports split tracks lam C)
      (u : R.originalCCZForestSlots lam C R.nodes member → Pad (Positions (V lam C))) :
      cczStateMembers (depth := D lam C) first (N.witness u).seed.verifierState = member j := by
    let W := N.witness u
    let hJobs := N.originalJobs.trans W.jobs.symm
    let k := R.originalCCZRootIndexEquiv W.run hJobs j
    have hClock : k.val*cczDistillationNodes (D lam C) = first := rfl
    funext n
    have hRank := R.literalForestNodeEquiv_of_jobs W.run hJobs j n
    have hDone := (R.literalForestNodeEquiv (j,n)).isLt
    have hUsed : (W.run.literalForestNodeEquiv (k,n)).val < R.nodes := hRank.symm ▸ hDone
    have hEq := (W.frontier.usedMembers k n hUsed).trans (N.selected u j n hDone)
    rw [hClock] at hEq
    exact hEq
  exact (hMember L p).trans (hMember M q).symm

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
