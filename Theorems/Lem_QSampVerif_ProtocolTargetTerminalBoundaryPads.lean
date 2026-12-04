import Theorems.Lem_QSampVerif_ProtocolTargetTerminalDeletion
import Theorems.Lem_QSampVerif_ProtocolTargetGatePadOperators
import Theorems.Lem_QSampVerif_ProtocolTargetCCZGateBoundaryPads
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalOriginal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev Full (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

abbrev TargetTerminalGateReference (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (R : Type) :=
  RegisterBasis v (targetGoodWorkWidth lam C h) × targetGatePastBasis v lam C R (Last lam C)

private def targetTerminalGateOutputIndex (lam : ℕ) (C : TargetCircuit) :
    Fin C.outW.length ≃ {i : Fin C.outW.length // Start lam C ≤ Start lam C+i.val} where
  toFun i := ⟨i,Nat.le_add_right ..⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private def targetTerminalGateFuture (v lam : ℕ) (C : TargetCircuit) :
    targetGateFutureBasis v lam C (Last lam C) (Last lam C-Last lam C) ≃ Unit :=
  Equiv.cast (congrArg (targetGateFutureBasis v lam C (Last lam C)) (Nat.sub_self _))

/-- At the last gate boundary the unopened resource basis is empty. The
terminal delete chart keeps precisely the actual nonoutput live packets
and the previously retired/external reference. -/
def targetTerminalGateBasis (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (R : Type) :
    TargetGateBoundaryBasis v lam C R (Last lam C) ≃
      TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C h R) (Start lam C) :=
  let split := (selectedRegister (targetOutputSelection lam C h) (Report v)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr (targetWorkNumbering lam C h) (Equiv.refl _)))
  let dropUnit : Unit × targetGatePastBasis v lam C R (Last lam C) ≃
      targetGatePastBasis v lam C R (Last lam C) :=
    ⟨Prod.snd, fun x => ((),x), by rintro ⟨⟨⟩, x⟩; rfl, fun _ => rfl⟩
  let discard := ((targetTerminalGateFuture v lam C).prodCongr (Equiv.refl _)).trans dropUnit
  ((split.prodCongr discard).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.arrowCongr (targetTerminalGateOutputIndex lam C) (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem targetTerminalGateBasis_at (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (R : Type)
    (x : TargetGateBoundaryBasis v lam C R (Last lam C)) :
    targetTerminalGateBasis v lam C h R x =
      (fun i => x.1 (targetOutputSelection lam C h i.val),
        targetTerminalWorkBasis lam C h (fun j => x.1 j.val), x.2.2) := rfl

private theorem targetTerminalGateFuturePad_one {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i j : ℕ) (hj : j = 0)
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i j)
    (x y : targetGateFutureBasis v lam C i j) :
    targetGateFuturePad π split tracks b i j p x y = 1 := by
  subst j
  change (if x = y then (1 : ℂ) else 0) = 1
  split
  · rfl
  · next h => exact (h (@Subsingleton.elim Unit _ x y)).elim

/-- The final whole-gate pad becomes the exact original output pad on the
terminal delete chart and the untouched work/retired pad on its reference. -/
theorem targetTerminalGateBoundaryPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (T : Matrix R R ℂ) (keys : Fin (Full lam C) → Report v × Report v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (Last lam C) (Last lam C-Last lam C))
    (past : targetGatePastKeys v lam C (Last lam C)) :
    let e := targetTerminalGateBasis v lam C h R
    let k := padComponents (Positions v) ∘ keys
    let out := packetBankPadMatrix π (fun i : {i : Fin C.outW.length // Start lam C ≤ Start lam C+i.val} =>
      k (targetOutputSelection lam C h i.val))
    let work := packetBankPadMatrix π (targetTerminalWorkKeys lam C h k)
    let old := targetGatePastPad π T (Last lam C) past
    (targetGateBoundaryPad π split tracks b (Last lam C) T keys future past).submatrix e.symm e.symm =
      out ⊗ₖ (work ⊗ₖ old) := by
  intro e k out work old
  let o := targetOutputSelection lam C h
  let E := targetTerminalGateOutputIndex lam C
  let W := targetWorkNumbering lam C h
  let F := selectedRegister o (Report v)
  have hLive (x y : RegisterBasis v (Full lam C)) : packetBankPadMatrix π k x y =
      packetBankPadMatrix π (k ∘ o) (F x).1 (F y).1 *
        packetBankPadMatrix π (fun j : OutsideSelection o => k j.val) (F x).2 (F y).2 := by
    have hb := congrArg (fun M => M (F x) (F y)) (targetPacketBankPadMatrix_focus o π k)
    simpa only [F, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply] using hb
  have hOut (x y : RegisterBasis v C.outW.length) :
      out (x ∘ E.symm) (y ∘ E.symm) = packetBankPadMatrix π (k ∘ o) x y := by
    change packetBankPadMatrix π ((k ∘ o) ∘ E.symm) (x ∘ E.symm) (y ∘ E.symm) = _
    have h := congrArg (fun M => M (x ∘ E.symm) (y ∘ E.symm)) (packetBankPadMatrix_relabel E.symm π (k ∘ o))
    simpa only [Matrix.submatrix_apply, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id] using h.symm
  have hWork (x y : OutsideSelection o → Report v) :
      work (x ∘ W.symm) (y ∘ W.symm) = packetBankPadMatrix π (fun j : OutsideSelection o => k j.val) x y := by
    change packetBankPadMatrix π ((fun j : OutsideSelection o => k j.val) ∘ W.symm)
      (x ∘ W.symm) (y ∘ W.symm) = _
    have h := congrArg (fun M => M (x ∘ W.symm) (y ∘ W.symm))
      (packetBankPadMatrix_relabel W.symm π (fun j : OutsideSelection o => k j.val))
    simpa only [Matrix.submatrix_apply, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id] using h.symm
  ext a c
  obtain ⟨x,r⟩ := e.surjective a
  obtain ⟨y,s⟩ := e.surjective c
  subst a; subst c
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change packetBankPadMatrix π k x.1 y.1 *
      (targetGateFuturePad π split tracks b (Last lam C) _ future x.2.1 y.2.1 * old x.2.2 y.2.2) = _
  rw [targetTerminalGateFuturePad_one π split tracks b _ _ (Nat.sub_self _), one_mul, hLive]
  rw [show e x = ((F x.1).1 ∘ E.symm,(F x.1).2 ∘ W.symm,x.2.2) from rfl,
    show e y = ((F y.1).1 ∘ E.symm,(F y.1).2 ∘ W.symm,y.2.2) from rfl]
  simp only [Matrix.kronecker_apply, hOut, hWork, mul_assoc]

end

end QSampVerif
