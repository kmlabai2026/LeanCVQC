import Theorems.Lem_QSampVerif_NativeTerminalReadChart

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms CCZInjection Distillation
open scoped Classical Matrix

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)

private theorem chronoWord_cast {m : ℕ → ℕ} (word : ∀ k, Word m k) {a b : ℕ} (h : a = b) :
    (Equiv.cast (congrArg (Word m) h)) (word a) = word b := by
  cases h
  rfl

/-- A clear row can be evaluated on its original absolute
trajectory. The shifted strict outcome table records exactly which
component of each native preparation to use. -/
theorem loadedSuffixPlain_of_trajectory {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (m : ℕ → ℕ) (U : ∀ k, Matrix (Word m k × V (k+1)) (V k) ℂ)
    (raw : ∀ k, Word m k) (accept : ∀ k, Word m k → Finset (Word m k))
    (word : ∀ k, Word m k) (ψ : ∀ k, V k → ℂ) (k h : ℕ)
    (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw accept k h)
    (hWord : terminalReadShifted raw accept k h q y = terminalReadWordsEquiv (Word m) k h (fun i => word (k+i.val)))
    (hStep : ∀ j, k ≤ j → j < k+h → (fun x => (U j *ᵥ ψ j) (word j,x)) = ψ (j+1)) :
    loadedSuffixPlain m V U raw accept k h q y (ψ k) = ψ (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = (k+1)+i := by simp only [Fin.val_succ]; omega
    let rest (i : Fin h) := Equiv.cast (congrArg (Word m) (e i)) (word (k+i.succ.val))
    change ((y.1 : Word m k)+q.1.1,terminalReadShifted raw accept (k+1) h q.2 y.2) =
      (word k, terminalReadWordsEquiv (Word m) (k+1) h rest) at hWord
    have hHead := (Prod.mk.inj hWord).1
    have hTail := (Prod.mk.inj hWord).2
    have hRest : rest = fun i : Fin h => word (k+1+i.val) := funext fun i => chronoWord_cast word (e i)
    rw [hRest] at hTail
    rw [loadedSuffixPlain]
    have hCut : measuredWordSlice ((y.1 : Word m k)+q.1.1) *ᵥ (U k *ᵥ ψ k) = ψ (k+1) := by
      funext x
      rw [nativeMeasuredWordSlice_mulVec,hHead]
      exact congrFun (hStep k le_rfl (by omega)) x
    rw [hCut]
    exact ih (k+1) q.2 y.2 hTail (fun j h₁ h₂ => hStep j (by omega) (by omega))

end QSampVerif.NativeFixedTranscript
