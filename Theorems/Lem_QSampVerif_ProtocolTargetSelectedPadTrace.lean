import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalLiteralGuard
import Theorems.Lem_QSampVerif_ProtocolTargetGatePadState
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalBornTape

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private theorem targetOriginalPadTapePasses_cast {K : Type} (cut : ℕ → TargetGatePadCut K)
    (test : ∀ i, K → (cut i).Fresh → Prop) (i h h' : ℕ) (e : h = h') (live : K) (fresh : targetFreshPadSuffix cut i h) :
    targetOriginalPadTapePasses cut test i h (live,fresh) ↔
      targetOriginalPadTapePasses cut test i h' (live,cast (congrArg (targetFreshPadSuffix cut i) e) fresh) := by
  cases e
  rfl

/-- The strict gate decoder tests the live keys produced by exactly
the preceding original gate updates, and the original fresh entry at
this cut. -/
theorem targetOriginalPadTapePasses_at {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (test : ∀ i, (Fin (Width lam C) → Report v × Report v) → (targetCompiledGatePadCut π split tracks b i).Fresh → Prop)
    (accepted : targetOriginalPadTapePasses (targetCompiledGatePadCut π split tracks b) test 0 (Last lam C) p)
    (i : Fin (Last lam C)) :
    let s := targetGatePadStateAt π split tracks b p i.val i.isLt.le
    test i.val s.live (s.openFuture i).1 := by
  intro s
  let cut := targetCompiledGatePadCut π split tracks b
  have hSplit (k : Fin (Last lam C)) (t : TargetGatePadState π split tracks b k.val) :
      targetOriginalPadTapePasses cut test k.val (Last lam C-k.val) (t.live,t.future) ↔
        test k.val t.live (t.openFuture k).1 ∧ targetOriginalPadTapePasses cut test (k.val+1)
          (Last lam C-(k.val+1)) ((t.advance k).live,(t.advance k).future) :=
    targetOriginalPadTapePasses_cast cut test k.val _ _ (targetGateRemaining_succ k) t.live t.future
  have hRemain (k : ℕ) (hk : k ≤ Last lam C) :
      let t := targetGatePadStateAt π split tracks b p k hk
      targetOriginalPadTapePasses cut test k (Last lam C-k) (t.live,t.future) := by
    induction k with
    | zero => exact accepted
    | succ k ih =>
      let j : Fin (Last lam C) := ⟨k,hk⟩
      let pre := targetGatePadStateAt π split tracks b p k j.isLt.le
      exact ((hSplit j pre).mp (ih j.isLt.le)).2
  exact ((hSplit i s).mp (hRemain i.val i.isLt.le)).1

/-- Prescribing the strict check at every reached key-tape boundary
is equivalent to passing the entire original gate tape. -/
theorem targetOriginalPadTapePasses_iff_at {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (test : ∀ i, (Fin (Width lam C) → Report v × Report v) → (targetCompiledGatePadCut π split tracks b i).Fresh → Prop) :
    targetOriginalPadTapePasses (targetCompiledGatePadCut π split tracks b) test 0 (Last lam C) p ↔
      ∀ i : Fin (Last lam C), let s := targetGatePadStateAt π split tracks b p i.val i.isLt.le
        test i.val s.live (s.openFuture i).1 := by
  refine ⟨fun h i => targetOriginalPadTapePasses_at π split tracks b p test h i,?_⟩
  intro hAll
  let cut := targetCompiledGatePadCut π split tracks b
  let valid (k : ℕ) (hk : k ≤ Last lam C) :=
    let s := targetGatePadStateAt π split tracks b p k hk
    targetOriginalPadTapePasses cut test k (Last lam C-k) (s.live,s.future)
  have hLast : valid (Last lam C) le_rfl := by
    let s := targetGatePadStateAt π split tracks b p (Last lam C) le_rfl
    refine (targetOriginalPadTapePasses_cast cut test (Last lam C) _ _ (Nat.sub_self _) s.live s.future).mpr ?_
    trivial
  have hPrior (k : ℕ) (hk : k < Last lam C) (hNext : valid (k+1) hk) : valid k hk.le := by
    let i : Fin (Last lam C) := ⟨k,hk⟩
    let s := targetGatePadStateAt π split tracks b p k hk.le
    exact (targetOriginalPadTapePasses_cast cut test k _ _ (targetGateRemaining_succ i) s.live s.future).mpr
      ⟨hAll i,hNext⟩
  exact Nat.decreasingInduction (motive := valid) hPrior hLast (Nat.zero_le _)

theorem targetCompiledLiteralGateCheck_at {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (Last lam C)) (s : TargetGatePadState π split tracks b i.val)
    (g : RealInstr (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = g) :
    targetCompiledLiteralGateCheck π split tracks cap b step raw i.val s.live (s.openFuture i).1 =
      targetCompiledLiteralGateCheckAt π split tracks cap b step raw i s.live (s.openFuture i).1 g hGate := by
  cases hGate
  rw [targetCompiledLiteralGateCheck,dif_pos i.isLt]
  cases i
  rfl

/-- The successful original H test is the literal Bell decoder, and
its pad-tape successor writes the old chart's exact corrected frame. -/
theorem targetGatePadState_hadamard {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (s : TargetGatePadState π split tracks b i.val)
    (hCheck : targetCompiledLiteralGateCheck π split tracks cap b step raw i.val s.live (s.openFuture i).1) :
    let fresh : (Report v × Report v) × (Report v × Report v) := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)) (s.openFuture i).1
    let r := (List.ofFn (raw (targetReadGateStart lam C i.val))).take cap
    let label := b.hadamard i
    decodeBell v π (padComponents _ (s.live wire)) (padComponents _ fresh.1)
      (nativeBellRawPair (pairs := 1) (fun j => r.getD j.val false) 0) = some label ∧
    padComponents _ ∘ (s.advance i).live = Function.update (padComponents _ ∘ s.live) wire
      (absorbLogicalFrame π (padComponents _ fresh.2) label.1 label.2) := by
  intro fresh r label
  have h := targetCompiledLiteralGateCheck_at π split tracks cap b step raw i s (.h wire) hGate
  have hDecode := h.mp hCheck
  refine ⟨hDecode,?_⟩
  let e := targetCompiledGatePadCut_hadamard π split tracks b i wire hGate
  have hLive := congrArg Prod.fst (targetGatePadCut_reindex_cast e s.live (s.openFuture i).1)
  change (s.advance i).live = (targetHadamardOriginalPadEquiv v π wire label (s.live,fresh)).1 at hLive
  rw [hLive]
  exact targetHadamardOriginalPadEquiv_live v π wire label s.live fresh.1 fresh.2

/-- The complete original CCZ strict decoder reads the physical fresh
key entry at its own gate, in the selected member's native role order. -/
theorem targetGatePadState_ccz {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (s : TargetGatePadState π split tracks b i.val)
    (hCheck : targetCompiledLiteralGateCheck π split tracks cap b step raw i.val s.live (s.openFuture i).1) :
    let op := ![a,d,e]
    let operand := targetCCZOperandEmbedding lam C i op hGate
    let cut := targetCCZCompletePadCut operand split tracks π (b.order i) (b.ccz i)
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i op hGate)) (s.openFuture i).1
    let member := orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)
    let keys := targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (padComponents _ ∘ s.live) fresh)
    let k := targetReadGateStart lam C i.val
    decodeNativeUse split tracks π (originalNativeUseAux keys) (originalNativeUseKeys keys)
      (targetCCZNativeRawTape v cap (fun j => (step (k+j.val)).outW.length) (fun j => raw (k+j.val))) = some (b.ccz i) ∧
      (s.advance i).live = (cut.reindex (s.live,fresh)).1 := by
  intro op operand cut fresh member keys k
  have h := targetCompiledLiteralGateCheck_at π split tracks cap b step raw i s (.ccz a d e) hGate
  refine ⟨h.mp hCheck,?_⟩
  exact congrArg Prod.fst (targetGatePadCut_reindex_cast
    (targetCompiledGatePadCut_ccz π split tracks b i op hGate) s.live (s.openFuture i).1)

end QSampVerif
