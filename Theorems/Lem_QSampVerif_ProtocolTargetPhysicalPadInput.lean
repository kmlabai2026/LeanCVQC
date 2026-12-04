import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadTrace
import Theorems.Lem_QSampVerif_ProtocolTargetStrictRefinement

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadPair (v : ℕ) := Report v × Report v

/-- The absolute original keys before target feedback: the initialized
live packets, both H endpoints, and every physical CCZ packet. -/
structure TargetPhysicalPadInput (v lam : ℕ) (C : TargetCircuit) where
  initial : Fin (Width lam C) → PadPair v
  hadamard : TargetHadamardIndex lam C → PadPair v × PadPair v
  ccz : TargetCCZIndex lam C → TargetCCZPhysicalFreshPads v

namespace TargetPhysicalPadInput

variable {v lam : ℕ} {C : TargetCircuit}

private noncomputable def freshFor (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) :
    (g : RealInstr (Width lam C)) → (compiledTargetWord lam C)[i] = g → (targetCompiledGatePadCut π split tracks b i).Fresh
  | .h q,hGate =>
    let h : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by rw [hGate]; rfl
    (Equiv.cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i q hGate))).symm
      (input.hadamard ⟨i,h⟩)
  | .ccz a d e,hGate =>
    let h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by simp [hGate,PhysicalEmitter.gateTag]
    (Equiv.cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i (![a,d,e] : Fin 3 → Fin (Width lam C)) hGate))).symm
      (input.ccz ⟨i,h⟩)

private noncomputable def freshAt (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) : (targetCompiledGatePadCut π split tracks b i).Fresh :=
  input.freshFor π split tracks b i (compiledTargetWord lam C)[i] rfl

private theorem freshAt_eq (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) (g : RealInstr (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = g) :
    input.freshAt π split tracks b i = input.freshFor π split tracks b i g hGate := by
  cases hGate
  rfl

private noncomputable def future (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (k : ℕ) :
    targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) k (Last lam C-k) :=
  if h : k < Last lam C then
    (Equiv.cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) k)
      (targetGateRemaining_succ ⟨k,h⟩))).symm
      (input.freshAt π split tracks b ⟨k,h⟩,input.future π split tracks b (k+1))
  else cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) k)
    (Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)).symm) ()
termination_by Last lam C-k
decreasing_by exact Nat.sub_lt_sub_left h (Nat.lt_succ_self _)

/-- Assemble the original private tape in compiler order, without
changing its keys when a later strict refinement is specified. -/
noncomputable def tape (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) : OriginalTargetPadTape π split tracks b :=
  (input.initial,input.future π split tracks b 0)

private theorem future_succ (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) :
    (Equiv.cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i))) (input.future π split tracks b i.val) =
      (input.freshAt π split tracks b i,input.future π split tracks b (i.val+1)) := by
  rw [future,dif_pos i.isLt,Equiv.apply_symm_apply]

private theorem tape_future (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (k : ℕ) (hk : k ≤ Last lam C) :
    (targetGatePadStateAt π split tracks b (input.tape π split tracks b) k hk).future =
      input.future π split tracks b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin (Last lam C) := ⟨k,hk⟩
    let s := targetGatePadStateAt π split tracks b (input.tape π split tracks b) k i.isLt.le
    change (s.openFuture i).2 = _
    have h := input.future_succ π split tracks b i
    change cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) k) (targetGateRemaining_succ i))
      (input.future π split tracks b k) = _ at h
    simp only [TargetGatePadState.openFuture,show s.future = input.future π split tracks b k from ih i.isLt.le,h]
    rfl

private theorem tape_fresh (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) :
    ((targetGatePadStateAt π split tracks b (input.tape π split tracks b) i.val i.isLt.le).openFuture i).1 =
      input.freshAt π split tracks b i := by
  unfold TargetGatePadState.openFuture
  rw [input.tape_future π split tracks b]
  exact congrArg Prod.fst (input.future_succ π split tracks b i)

theorem tape_hadamard (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) (q : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i q hGate))
      ((targetGatePadStateAt π split tracks b (input.tape π split tracks b) i.val i.isLt.le).openFuture i).1 =
      input.hadamard ⟨i,by rw [hGate]; rfl⟩ := by
  rw [input.tape_fresh π split tracks b i,input.freshAt_eq π split tracks b i (.h q) hGate]
  exact (Equiv.cast _).apply_symm_apply _

theorem tape_ccz (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : TargetCCZIndex lam C) (a d e : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz a d e) :
    cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz π split tracks b i.val ![a,d,e] hGate))
      ((targetGatePadStateAt π split tracks b (input.tape π split tracks b) i.val.val i.val.isLt.le).openFuture i.val).1 = input.ccz i := by
  rw [input.tape_fresh π split tracks b i.val,input.freshAt_eq π split tracks b i.val (.ccz a d e) hGate]
  exact (Equiv.cast _).apply_symm_apply _

end TargetPhysicalPadInput

end QSampVerif
