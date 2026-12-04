import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalPads

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

/-- The complete original target tape uses the same live and fresh key
coordinates for every strict refinement and every trap permutation. -/
def targetInitialPadRefinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) :
    OriginalTargetPadTape π split tracks b ≃ OriginalTargetPadTape π' split tracks d :=
  (Equiv.refl _).prodCongr (targetGateFutureRefinementEquiv π π' split tracks b d 0 (compiledTargetWord lam C).length)

/-- The initial target ciphertext carries one fixed independent key
tape. Every later strict refinement starts with the same pad operator. -/
theorem targetChronologicalPad_initial_refinementEquiv {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b d : TargetPadRefinement lam C) (T : Matrix R R ℂ)
    (p : OriginalTargetPadTape π split tracks b) :
    targetChronologicalPad hOut π split tracks b T p 0 =
      targetChronologicalPad hOut π split tracks d T (targetInitialPadRefinementEquiv π π split tracks b d p) 0 := by
  let p' := targetInitialPadRefinementEquiv π π split tracks b d p
  let n := (compiledTargetWord lam C).length
  have hZero : targetReadGateStart lam C 0 = 0 := rfl
  let E : targetChronologicalBasis v lam C R hOut split tracks 0 ≃ TargetGateBoundaryBasis v lam C R 0 :=
    Equiv.cast ((congrArg (targetChronologicalBasis v lam C R hOut split tracks) hZero.symm).trans
      (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le n)))
  have hB : targetChronologicalPad hOut π split tracks b T p 0 =
      (targetGateBoundaryPad π split tracks b 0 T p.1 p.2 ()).submatrix E E :=
    targetChronologicalPad_gateAt hOut π split tracks b T p 0 (Nat.zero_le n) 0 hZero
  have hD : targetChronologicalPad hOut π split tracks d T p' 0 =
      (targetGateBoundaryPad π split tracks d 0 T p'.1 p'.2 ()).submatrix E E :=
    targetChronologicalPad_gateAt hOut π split tracks d T p' 0 (Nat.zero_le n) 0 hZero
  rw [hB,show targetChronologicalPad hOut π split tracks d T (targetInitialPadRefinementEquiv π π split tracks b d p) 0 = _ from hD]
  apply congrArg (fun D : Matrix (TargetGateBoundaryBasis v lam C R 0) (TargetGateBoundaryBasis v lam C R 0) ℂ =>
    D.submatrix E E)
  change packetBankPadMatrix π (padComponents _ ∘ p.1) ⊗ₖ
      (targetGateFuturePad π split tracks b 0 n p.2 ⊗ₖ T) =
    packetBankPadMatrix π (padComponents _ ∘ p.1) ⊗ₖ
      (targetGateFuturePad π split tracks d 0 n (targetGateFutureRefinementEquiv π π split tracks b d 0 n p.2) ⊗ₖ T)
  rw [targetGateFuturePad_refinementEquiv π split tracks b d 0 n p.2]

end QSampVerif
