import Theorems.Lem_QSampVerif_ProtocolTargetCompleteCCZPads
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalOriginal
import Theorems.Lem_QSampVerif_ProtocolTargetRoundSchedule

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout

private abbrev TargetWidth (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev TargetPadRows (v lam : ℕ) (C : TargetCircuit) := Fin (TargetWidth lam C) → Report v × Report v

/-- The private reports and member orders that specify one fixed
refinement of the compiled target replay. -/
structure TargetPadRefinement (lam : ℕ) (C : TargetCircuit) where
  hadamard : Fin (compiledTargetWord lam C).length → BellLabel
  ccz : Fin (compiledTargetWord lam C).length → UseDecodedRecord
  order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool

private noncomputable def targetCompiledGatePadCutAt {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) :
    (g : RealInstr (TargetWidth lam C)) → (compiledTargetWord lam C)[i] = g → TargetGatePadCut (TargetPadRows v lam C)
  | .h wire, _ => targetHadamardPadCut π wire (b.hadamard i)
  | .ccz a d e, hGate =>
    targetCCZCompletePadCut (targetCCZOperandEmbedding lam C i ![a,d,e] hGate) split tracks π (b.order i) (b.ccz i)

/-- Select the pad cut of the actual compiled instruction at this clock.
The CCZ cut includes the whole original prepared input bank. -/
noncomputable def targetCompiledGatePadCut {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) : TargetGatePadCut (TargetPadRows v lam C) :=
  if hi : i < (compiledTargetWord lam C).length then
    targetCompiledGatePadCutAt π split tracks b ⟨i,hi⟩ (compiledTargetWord lam C)[i] rfl
  else ⟨Unit,Unit,inferInstance,inferInstance,Equiv.refl _⟩

private theorem targetCompiledGatePadCutAt_get {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (g : RealInstr (TargetWidth lam C)) (hGate : (compiledTargetWord lam C)[i] = g) :
    targetCompiledGatePadCutAt π split tracks b i (compiledTargetWord lam C)[i] rfl =
      targetCompiledGatePadCutAt π split tracks b i g hGate :=
  let f := targetCompiledGatePadCutAt π split tracks b i
  Eq.rec (motive := fun g h => f (compiledTargetWord lam C)[i] rfl = f g h) rfl hGate

theorem targetCompiledGatePadCut_hadamard {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (wire : Fin (TargetWidth lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire) :
    targetCompiledGatePadCut π split tracks b i.val = targetHadamardPadCut π wire (b.hadamard i) := by
  rw [targetCompiledGatePadCut,dif_pos i.isLt]
  change targetCompiledGatePadCutAt π split tracks b i (compiledTargetWord lam C)[i] rfl = _
  exact targetCompiledGatePadCutAt_get π split tracks b i (.h wire) hGate

theorem targetCompiledGatePadCut_ccz {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (op : Fin 3 → Fin (TargetWidth lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2)) :
    targetCompiledGatePadCut π split tracks b i.val =
      targetCCZCompletePadCut (targetCCZOperandEmbedding lam C i op hGate) split tracks π (b.order i) (b.ccz i) := by
  rw [targetCompiledGatePadCut,dif_pos i.isLt]
  change targetCompiledGatePadCutAt π split tracks b i (compiledTargetWord lam C)[i] rfl = _
  have hOp : ![op 0,op 1,op 2] = op := by
    funext j
    fin_cases j <;> rfl
  rw [targetCompiledGatePadCutAt_get π split tracks b i (.ccz (op 0) (op 1) (op 2)) hGate]
  change targetCCZCompletePadCut (targetCCZOperandEmbedding lam C i ![op 0,op 1,op 2] hGate)
    split tracks π (b.order i) (b.ccz i) = _
  congr 1
  exact Function.Embedding.ext_iff.mpr (congrFun hOp)

/-- Reindex the original input pads and fresh pads of the entire compiled
word. The final fields distinguish the actual output masks, compiler work
masks, and every measured or retired packet of the preceding gates. -/
noncomputable def targetCompiledPadTapeEquiv {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) :
    let cut := targetCompiledGatePadCut π split tracks b
    let count := (compiledTargetWord lam C).length
    (TargetPadRows v lam C × targetFreshPadSuffix cut 0 count) ≃
      ((Fin C.outW.length → Report v × Report v) ×
        (Fin (targetGoodWorkWidth lam C hOut) → Report v × Report v)) × targetSpentPadSuffix cut 0 count :=
  (targetOriginalPadTapeEquiv (targetCompiledGatePadCut π split tracks b) 0
    (compiledTargetWord lam C).length).trans ((targetTerminalPadSplit v lam C hOut).prodCongr (Equiv.refl _))

end QSampVerif
