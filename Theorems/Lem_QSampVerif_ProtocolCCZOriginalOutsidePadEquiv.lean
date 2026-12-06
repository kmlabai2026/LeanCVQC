import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOutsideGroups

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 8600
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun v depth ambient)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length

/-- The unopened original pad tape uses exactly the normalized outside
packet coordinates of the current physical forest cut. -/
noncomputable def originalCCZOutsidePadEquiv
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth) :
    ((R.OriginalCCZForestOutside (lam := lam) (C := C) member j node) → Pad (Positions v)) ≃
      RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node) :=
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
  Equiv.arrowCongr (R.originalCCZForestSlotsIndex J) (Equiv.refl _)

theorem originalCCZOutsidePadEquiv_at
    (member : R.Roots → CCZPublicMembers depth) (j : R.Roots) (node : CCZTreeNode depth)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v)) :
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let E := R.originalCCZForestOutsideGroupIndex (lam := lam) (C := C) member j node
    ∀ r, R.originalCCZOutsidePadEquiv (lam := lam) (C := C) member j node (fun a : J => pad a.val) r =
      pad (R.originalCCZForestOutsideGroupSlot (E.symm r)) := by
  intro J E r
  let F := R.originalCCZForestOutsideGroupEquiv (lam := lam) (C := C) member j node
  let W := R.originalCCZForestSlotsIndex J
  have h := congrArg (fun a : J => pad a.val) (F.apply_symm_apply (W.symm r)).symm
  exact h

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
