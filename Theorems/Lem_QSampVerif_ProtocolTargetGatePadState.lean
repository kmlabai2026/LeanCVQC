import Theorems.Lem_QSampVerif_ProtocolTargetGatePadOperators

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- The live, unopened, and retired coordinates of the actual uniform
target key tape at an original compiled gate boundary. -/
structure TargetGatePadState {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (i : ℕ) where
  live : Fin (Width lam C) → Report v × Report v
  future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i (Last lam C-i)
  past : targetGatePastKeys v lam C i

def TargetGatePadState.openFuture {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (Last lam C)) (s : TargetGatePadState π split tracks b i) :
    (targetCompiledGatePadCut π split tracks b i).Fresh ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (i.val+1) (Last lam C-(i.val+1)) :=
  cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
    (targetGateRemaining_succ i)) s.future

noncomputable def TargetGatePadState.cut {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (Last lam C)) (s : TargetGatePadState π split tracks b i) :
    (Fin (Width lam C) → Report v × Report v) × (targetCompiledGatePadCut π split tracks b i).Spent :=
  (targetCompiledGatePadCut π split tracks b i).reindex (s.live,(s.openFuture i).1)

noncomputable def TargetGatePadState.advance {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (Last lam C)) (s : TargetGatePadState π split tracks b i) : TargetGatePadState π split tracks b (i.val+1) :=
  ⟨(s.cut i).1,(s.openFuture i).2,((targetCompiledGateSpentReadEquiv π split tracks b i (s.cut i).2).2,s.past)⟩

/-- Read the exact pad state at every boundary from one original input
and fresh key tape. Every call advances the actual compiled cut. -/
noncomputable def targetGatePadStateAt {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (p : (Fin (Width lam C) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (Last lam C)) :
    (i : ℕ) → i ≤ Last lam C → TargetGatePadState π split tracks b i
  | 0, _ => ⟨p.1,p.2,()⟩
  | i+1,h => (targetGatePadStateAt π split tracks b p i ((Nat.le_succ _).trans h)).advance ⟨i,h⟩

noncomputable def TargetGatePadState.matrix {v lam : ℕ} {C : TargetCircuit} {R : Type}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {b : TargetPadRefinement lam C} {i : ℕ} (s : TargetGatePadState π split tracks b i) (T : Matrix R R ℂ) :
    Matrix (TargetGateBoundaryBasis v lam C R i) (TargetGateBoundaryBasis v lam C R i) ℂ :=
  targetGateBoundaryPad π split tracks b i T s.live s.future s.past

/-- Equality of cuts transports both the actual fresh keys and the full
spent coordinate. The outgoing live table itself requires no cast. -/
theorem targetGatePadCut_reindex_cast {K : Type} {a b : TargetGatePadCut K} (h : a = b)
    (keys : K) (fresh : a.Fresh) :
    let x := a.reindex (keys,fresh)
    (x.1,cast (congrArg TargetGatePadCut.Spent h) x.2) =
      b.reindex (keys,cast (congrArg TargetGatePadCut.Fresh h) fresh) := by
  cases h
  rfl

private theorem targetOriginalPadTapeEquiv_lengthCast {K : Type} (cut : ℕ → TargetGatePadCut K)
    (i a d : ℕ) (h : a = d) (keys : K) (future : targetFreshPadSuffix cut i a) :
    let out := targetOriginalPadTapeEquiv cut i a (keys,future)
    targetOriginalPadTapeEquiv cut i d (keys,cast (congrArg (targetFreshPadSuffix cut i) h) future) =
      (out.1,cast (congrArg (targetSpentPadSuffix cut i) h) out.2) := by
  cases h
  rfl

noncomputable def TargetGatePadState.remaining {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    {i : ℕ} (s : TargetGatePadState π split tracks b i) :
    (Fin (Width lam C) → Report v × Report v) ×
      targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i (Last lam C-i) :=
  targetOriginalPadTapeEquiv (targetCompiledGatePadCut π split tracks b) i (Last lam C-i) (s.live,s.future)

theorem TargetGatePadState.remaining_advance {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (Last lam C)) (s : TargetGatePadState π split tracks b i) :
    (s.remaining.1,cast (congrArg (targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i)) s.remaining.2) =
      ((s.advance i).remaining.1,(s.cut i).2,(s.advance i).remaining.2) :=
  (targetOriginalPadTapeEquiv_lengthCast (targetCompiledGatePadCut π split tracks b) i.val
    (Last lam C-i.val) ((Last lam C-(i.val+1))+1) (targetGateRemaining_succ i) s.live s.future).symm

theorem TargetGatePadState.remaining_live_final {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (s : TargetGatePadState π split tracks b (Last lam C)) :
    s.remaining.1 = s.live := by
  unfold TargetGatePadState.remaining
  have h {h : ℕ} (e : h = 0)
      (f : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (Last lam C) h) :
      (targetOriginalPadTapeEquiv (targetCompiledGatePadCut π split tracks b) (Last lam C) h (s.live,f)).1 = s.live := by
    cases e
    rfl
  exact h (Nat.sub_self _) s.future

theorem targetGatePadStateAt_remaining_live {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (p : (Fin (Width lam C) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (Last lam C))
    (i : ℕ) (hi : i ≤ Last lam C) :
    (targetGatePadStateAt π split tracks b p i hi).remaining.1 =
      (targetOriginalPadTapeEquiv (targetCompiledGatePadCut π split tracks b) 0 (Last lam C) p).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Fin (Last lam C) := ⟨i,hi⟩
    let s := targetGatePadStateAt π split tracks b p i j.isLt.le
    change (s.advance j).remaining.1 = _
    have h := congrArg Prod.fst (s.remaining_advance j)
    change s.remaining.1 = (s.advance j).remaining.1 at h
    exact h.symm.trans (ih j.isLt.le)

end QSampVerif
