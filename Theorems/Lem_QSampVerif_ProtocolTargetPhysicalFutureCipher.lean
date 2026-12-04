import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalReadBasis
import Theorems.Lem_QSampVerif_ProtocolTargetResourceProduct
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalBornTape

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

private theorem targetFutureCipher_cast {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (order : ℕ → Fin 3 → Bool) (i : ℕ) {h h' : ℕ} (e : h = h')
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h)
    (row : targetGateFutureBasis v lam C i h) :
    let p' := cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i) e) p
    let row' := cast (congrArg (targetGateFutureBasis v lam C i) e) row
    (targetGateFuturePad π split tracks b i h p *ᵥ targetClearGateFuture v lam C order i h) row =
      (targetGateFuturePad π split tracks b i h' p' *ᵥ targetClearGateFuture v lam C order i h') row' := by
  cases e
  rfl

private theorem targetPhysicalFutureRead_cast {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x : Qubits ambient)
    (i : ℕ) {h h' : ℕ} (e : h = h') (fit : i+h ≤ Last lam C) (fit' : i+h' ≤ Last lam C) :
    cast (congrArg (targetGateFutureBasis v lam C i) e) (targetPhysicalFutureRead input x i h fit) =
      targetPhysicalFutureRead input x i h' fit' := by
  cases e
  rfl

/-- The original collection of future encrypted resource columns
coincides with the independent pad product in the gate chart. -/
theorem targetPhysicalFutureCipher_product {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (order : ℕ → Fin 3 → Bool)
    (resource : Fin (Last lam C) → QState ambient) (x : Qubits ambient)
    (hGate : ∀ i : Fin (Last lam C),
      let s := targetGatePadStateAt π split tracks b p i.val i.isLt.le
      (targetGateFreshPad π split tracks b i (s.openFuture i).1 *ᵥ targetClearGateFresh v lam C order i)
        (targetPhysicalFreshRead input i x) = resource i x) :
    ∀ i (hi : i ≤ Last lam C),
      let s := targetGatePadStateAt π split tracks b p i hi
      (targetGateFuturePad π split tracks b i (Last lam C-i) s.future *ᵥ targetClearGateFuture v lam C order i (Last lam C-i))
          (targetPhysicalFutureRead input x i (Last lam C-i) (Nat.add_sub_of_le hi).le) =
        targetRemainingResources resource i x := by
  let n := Last lam C
  let good (i : ℕ) (hi : i ≤ n) :=
    let s := targetGatePadStateAt π split tracks b p i hi
    (targetGateFuturePad π split tracks b i (n-i) s.future *ᵥ targetClearGateFuture v lam C order i (n-i))
      (targetPhysicalFutureRead input x i (n-i) (Nat.add_sub_of_le hi).le) = targetRemainingResources resource i x
  have hLast : good n le_rfl := by
    let s := targetGatePadStateAt π split tracks b p n le_rfl
    have h := targetFutureCipher_cast π split tracks b order n (Nat.sub_self n) s.future
      (targetPhysicalFutureRead input x n (n-n) (Nat.add_sub_of_le (le_refl n)).le)
    change _ = (targetGateFuturePad π split tracks b n 0 _ *ᵥ targetClearGateFuture v lam C order n 0) _ at h
    refine h.trans ?_
    have hClear : targetClearGateFuture v lam C order n 0 = 1 := by
      funext a
      rw [targetClearGateFuture.eq_def]
      rfl
    rw [targetGateFuturePad,hClear,Matrix.one_mulVec,targetRemainingResources_end]
    rfl
  have hStep (i : ℕ) (hi : i < n) (h : good (i+1) hi) : good i hi.le := by
    let j : Fin n := ⟨i,hi⟩
    let s := targetGatePadStateAt π split tracks b p i hi.le
    let e := targetGateRemaining_succ j
    have hFit : i+(n-i) ≤ Last lam C := (Nat.add_sub_of_le hi.le).le
    have hFit' : i+((n-(i+1))+1) ≤ Last lam C := e ▸ hFit
    have hTail : (i+1)+(n-(i+1)) ≤ Last lam C := (Nat.add_sub_of_le hi).le
    let row := targetPhysicalFutureRead input x i (n-i) hFit
    have hCast := targetFutureCipher_cast π split tracks b order i e s.future row
    have hRow := targetPhysicalFutureRead_cast input x i e hFit hFit'
    let next := targetPhysicalFutureRead input x (i+1) (n-(i+1)) hTail
    have hSplit : cast (congrArg (targetGateFutureBasis v lam C i) e) row =
        (targetPhysicalFreshRead input j x,next) := hRow
    have hHead : cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i) e) s.future = s.openFuture j := rfl
    dsimp only at hCast
    rw [hHead,hSplit] at hCast
    refine hCast.trans ?_
    have hFactor := targetGateFuturePad_clear_succ π split tracks b order i (n-(i+1)) (s.openFuture j)
      (targetPhysicalFreshRead input j x,next)
    refine hFactor.trans ?_
    rw [hGate j]
    change (targetGateFuturePad π split tracks b (i+1) (n-(i+1)) (s.openFuture j).2 *ᵥ
        targetClearGateFuture v lam C order (i+1) (n-(i+1))) next = targetRemainingResources resource (i+1) x at h
    rw [h,← targetRemainingResources_succ resource j x]
  exact fun i hi => Nat.decreasingInduction (motive := good) hStep hLast hi

end QSampVerif
