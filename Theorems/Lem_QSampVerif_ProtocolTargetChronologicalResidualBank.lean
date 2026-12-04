import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalBorn
import Theorems.Lem_QSampVerif_ProtocolTargetRetiredPadBank

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev End (lam : ℕ) (C : TargetCircuit) := Start lam C+C.outW.length

abbrev TargetResidualPacketIndex (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) :=
  Fin (targetGoodWorkWidth lam C hOut) ⊕ targetGatePastPacketIndex lam C (Last lam C)

private theorem noRemainingOutput {lam : ℕ} {C : TargetCircuit}
    (i : {i : Fin C.outW.length // End lam C ≤ Start lam C+i.val}) : False := by
  have hAt := Nat.le_of_add_le_add_left i.property
  exact (Nat.not_le_of_gt i.val.isLt) hAt

private def targetTerminalEndDelete {v lam : ℕ} {C : TargetCircuit} (R : Type) :
    TargetTerminalDeleteBasis v lam C R (End lam C) ≃ R where
  toFun := Prod.snd
  invFun r := (fun j => (noRemainingOutput j).elim,r)
  left_inv _x := Prod.ext (funext fun j => (noRemainingOutput j).elim) rfl
  right_inv _ := rfl

/-- After the last original target reply the carried coordinates are
exactly the compiler work packets, every retired packet, and the same
outside reference. -/
noncomputable def targetChronologicalResidualBankBasis (v lam : ℕ) (C : TargetCircuit) (R : Type)
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    targetChronologicalBasis v lam C R hOut split tracks (End lam C) ≃ (TargetResidualPacketIndex lam C hOut → Report v) × R :=
  let chart := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks (End lam C) (Nat.le_add_right ..)
  let del := targetTerminalEndDelete (v := v) (lam := lam) (C := C) (TargetTerminalGateReference v lam C hOut R)
  let past := targetGatePastPacketBasis v lam C R (Last lam C)
  let combine := (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.sumArrowEquivProdArrow _ _ (Report v)).symm.prodCongr (Equiv.refl _))
  chart.trans (del.trans (((Equiv.refl _).prodCongr past).trans combine))

def targetChronologicalResidualBankKeys (v lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) :
    OriginalTargetResidualPads v lam C hOut ≃ (TargetResidualPacketIndex lam C hOut → Pad (Positions v)) :=
  let past := (targetGatePastOfRetiredEquiv v lam C).trans (targetGatePastPacketPads v lam C (Last lam C))
  let work := Equiv.arrowCongr (Equiv.refl _) (padComponents (Positions v))
  (work.prodCongr past).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- The original complete residual pad is a product mask on the
actual work and retired packets, with the outside operator unchanged. -/
theorem targetChronologicalResidualPad_packetBank {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (T : Matrix R R ℂ) (p : OriginalTargetResidualPads v lam C hOut) :
    let E := targetChronologicalResidualBankBasis v lam C R hOut split tracks
    targetChronologicalResidualPad hOut π split tracks T p (End lam C) =
      (packetBankPadMatrix π (targetChronologicalResidualBankKeys v lam C hOut p) ⊗ₖ T).submatrix E E := by
  intro E
  rw [targetChronologicalResidualPad,dif_pos (Nat.le_add_right (Start lam C) C.outW.length)]
  let chart := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks (End lam C) (Nat.le_add_right ..)
  let work := padComponents (Positions v) ∘ p.1
  let old := targetGatePastOfRetired v lam C p.2
  let past := targetGatePastPacketPads v lam C (Last lam C) old
  let Q := targetGatePastPacketBasis v lam C R (Last lam C)
  let combine := (Equiv.sumArrowEquivProdArrow (Fin (targetGoodWorkWidth lam C hOut))
    (targetGatePastPacketIndex lam C (Last lam C)) (Report v)).symm
  let keys := targetChronologicalResidualBankKeys v lam C hOut p
  have hKeys : keys = Sum.elim work past := by
    funext j
    cases j with
    | inl j => rfl
    | inr j =>
      change targetGatePastPacketPads v lam C (Last lam C) (targetGatePastOfRetiredEquiv v lam C p.2) j = _
      rw [targetGatePastOfRetiredEquiv_apply]
      rfl
  change (targetTerminalDeletePad (lam := lam) π (fun _ => ⟨0,0⟩)
    (packetBankPadMatrix π work ⊗ₖ targetGatePastPad π T (Last lam C) old) (End lam C)).submatrix chart chart =
    (packetBankPadMatrix π keys ⊗ₖ T).submatrix E E
  rw [targetGatePastPad_packetBank π T (Last lam C) old,hKeys]
  ext a d
  let x := (chart a).2
  let y := (chart d).2
  let X := Q x.2
  let Y := Q y.2
  have hEmpty : IsEmpty {i : Fin C.outW.length // End lam C ≤ Start lam C+i.val} := ⟨noRemainingOutput⟩
  letI := hEmpty
  have hz : (packetBankPadMatrix π (fun _ : {i : Fin C.outW.length // End lam C ≤ Start lam C+i.val} => ⟨0,0⟩))
      (chart a).1 (chart d).1 = 1 := by
    rw [packetBankPadMatrix_entry_prod,Finset.univ_eq_empty,Finset.prod_empty]
  change (packetBankPadMatrix π (fun _ : {i : Fin C.outW.length // End lam C ≤ Start lam C+i.val} => ⟨0,0⟩))
      (chart a).1 (chart d).1 * (packetBankPadMatrix π work x.1 y.1 *
        (packetBankPadMatrix π past X.1 Y.1 * T X.2 Y.2)) =
    packetBankPadMatrix π (Sum.elim work past) (combine (x.1,X.1)) (combine (y.1,Y.1)) * T X.2 Y.2
  rw [hz,one_mul,← mul_assoc]
  congr 1
  exact (congrArg (fun M => M (x.1,X.1) (y.1,Y.1)) (packetBankPadMatrix_sum π work past)).symm

end QSampVerif
