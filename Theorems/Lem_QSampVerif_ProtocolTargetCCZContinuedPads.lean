import Theorems.Lem_QSampVerif_ProtocolTargetCCZGateBoundaryPads
import Theorems.Lem_QSampVerif_ProtocolTargetGatePadOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadPair (v : ℕ) := Report v × Report v

/-- The last original CCZ pad, including the lower and unopened keys,
is exactly the next whole-gate boundary pad in its local output chart. -/
theorem targetGateCCZOutput_pad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .ccz x y z) (operand : Fin 3 ↪ Fin (Width lam C))
    (T : Matrix R R ℂ) (live : Fin 3 → PadPair v) (outside : OutsideSelection operand → Pad (Positions v))
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (i.val+1)
      ((compiledTargetWord lam C).length-(i.val+1)))
    (new : targetReadRetiredPads v lam C i) (past : targetGatePastKeys v lam C i) :
    let hTag : (compiledTargetWord lam C)[i.val]? = some (.ccz x y z) :=
      (List.getElem?_eq_getElem i.isLt).trans (congrArg some hGate)
    let keys := (selectedRegister operand (Pad (Positions v))).symm (padComponents _ ∘ live,outside)
    let rest := targetGateFuturePad π split tracks b (i.val+1) _ future ⊗ₖ targetGatePastPad π T i past
    let retired : UseDiscardedPads (PadPair v) × TargetCCZInactivePads v :=
      cast (by rw [targetReadRetiredPads,hTag]) new
    let I : Matrix (Fin 3 → GadgetMemberEndpoint 2 → Report v) (Fin 3 → GadgetMemberEndpoint 2 → Report v) ℂ :=
      (packetBankPadMatrix π (fun u : Fin 3 × GadgetMemberEndpoint 2 => padComponents _ (retired.2 u.1 u.2))).submatrix
        (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
    let E := targetGateCCZOutput R i x y z hGate operand split tracks
    (targetGateBoundaryPad π split tracks b (i.val+1) T ((padComponents _).symm ∘ keys) future (new,past)).submatrix E E =
      targetCCZLocalFinalPad split tracks π live retired.1 (I ⊗ₖ (packetBankPadMatrix π outside ⊗ₖ rest)) := by
  intro hTag keys rest retired I E
  let K := (padComponents (Positions v)).symm ∘ keys
  let opened := targetGateBoundaryClose R (v := v) i
  let chart := targetCCZSelectedRegisterOutput v operand split tracks (TargetGateOutside v lam C R i)
  let move := Equiv.cast (targetGateRetired_ccz v i x y z hGate)
  let P := targetGateBoundaryPad π split tracks b (i.val+1) T K future (new,past)
  let Q := targetCCZLocalFinalPad split tracks π live retired.1 (I ⊗ₖ (packetBankPadMatrix π outside ⊗ₖ rest))
  let old := targetGateRetiredPad π i new
  let next := targetCCZGateRetiredPad π retired
  have hRetired : old.submatrix move.symm move.symm = next := by
    have hProof : targetGateRetired_ccz v i x y z hGate = congrArg (targetGateRetiredBasisAt v) hTag :=
      Subsingleton.elim _ _
    unfold move
    rw [hProof]
    exact targetGateRetiredPad_ccz (C := C) π hTag new
  have hKeys : padComponents _ ∘ K = keys := by funext j; exact (padComponents _).apply_symm_apply _
  have hOpen : P.submatrix opened opened = packetBankPadMatrix π keys ⊗ₖ (old ⊗ₖ rest) := by
    have h := targetGateBoundaryPad_close π split tracks b i T K future new past
    rw [hKeys] at h
    exact h
  have hQ : Q.submatrix chart.symm chart.symm = packetBankPadMatrix π keys ⊗ₖ (next ⊗ₖ rest) :=
    targetCCZSelectedRegisterOutput_pad operand split tracks π live retired.1 retired.2 outside rest
  ext a d
  have he (u : NativeUseRegister v split tracks 10 (TargetCCZGateOutside v lam C R i operand)) :
      E u = opened ((chart u).1,move.symm (chart u).2.1,(chart u).2.2) := rfl
  rw [Matrix.submatrix_apply,he,he]
  have hPEntry := congrArg (fun M => M ((chart a).1,move.symm (chart a).2.1,(chart a).2.2)
    ((chart d).1,move.symm (chart d).2.1,(chart d).2.2)) hOpen
  have hQEntry := congrArg (fun M => M (chart a) (chart d)) hQ
  have hOldEntry := congrArg (fun M => M (chart a).2.1 (chart d).2.1) hRetired
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Equiv.symm_apply_apply] at hPEntry hQEntry hOldEntry
  change P _ _ = Q _ _
  rw [hPEntry,hQEntry,hOldEntry]

end QSampVerif
