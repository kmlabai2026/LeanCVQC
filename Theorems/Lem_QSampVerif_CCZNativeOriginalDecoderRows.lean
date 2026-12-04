import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLiteral
import Theorems.Lem_QSampVerif_NativePacketAbsoluteWords

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)

/-- The exact oriented clear Bell record selected by a native
computational word in an original decoder round. -/
def originalDecoderClearBell {v : ℕ} (π : Equiv.Perm (Positions v)) (w : Word v) : BellRecord v :=
  let r := (packBellWords v 1).symm w 0
  (r.1 ∘ π,r.2 ∘ π)

private theorem originalDecoderPrepareAt_mulVec {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (k : ℕ) (hk : k < 11)
    (ξ : OriginalDecoderBasis v Ref k → ℂ) (w : Word v) (r : OriginalDecoderBasis v Ref (k+1)) :
    (originalDecoderPrepareAt v Ref π k *ᵥ ξ) (w,r) =
      measureRawPair (fun x z u => ξ ((originalDecoderBasisSplit v Ref k hk).symm (fun _ => (x,z),u)))
        (originalDecoderClearBell π w) r := by
  rw [originalDecoderPrepareAt,dif_pos hk,preparePhysicalBellRead_apply,← sequentialBellReads_eq_measureRawPairs]
  simp only [sequentialBellReads]
  congr 1
  funext x z u
  rw [originalDecoderSplitMatrix_apply]
  congr 2
  refine Prod.ext ?_ (by rfl)
  funext i
  rw [show i = 0 from Subsingleton.elim i 0]
  rfl

private noncomputable def decoderRowSuffix {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (word : ℕ → Word v) :
    (k h : ℕ) → (OriginalDecoderBasis v Ref k → ℂ) →
      OriginalDecoderBasis v Ref (physicalReadPathEnd k h) → ℂ
  | _,0,ξ => ξ
  | k,h+1,ξ => decoderRowSuffix π word (k+1) h
      (fun r => (originalDecoderPrepareAt v Ref π k *ᵥ ξ) (word k,r))

private theorem decoderRowSuffix_timeline {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (word : ℕ → Word v) (ξ : OriginalDecoderBasis v Ref 0 → ℂ)
    (k h : ℕ) :
    decoderRowSuffix π word k h (loadedClearTimeline (originalDecoderPrepareAt v Ref π) word ξ k) =
      loadedClearTimeline (originalDecoderPrepareAt v Ref π) word ξ (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    rw [decoderRowSuffix]
    exact ih (k+1)

private def decoderRowIndex (k h : ℕ) (he : k+h = 11) : Fin h ≃ OriginalDecoderRemaining k where
  toFun i := ⟨⟨k+i.val,by have := i.isLt; omega⟩,by change k ≤ k+i.val; omega⟩
  invFun a := ⟨a.1.val-k,by have := a.1.isLt; have := a.2; omega⟩
  left_inv i := Fin.ext (by change k+i.val-k = i.val; omega)
  right_inv a := Subtype.ext (Fin.ext (by
    change k+(a.1.val-k) = a.1.val
    have := a.2
    omega))

private theorem decoderRowIndex_cons {v : ℕ} {Ref : Type*} {k h : ℕ} (he : k+(h+1) = 11)
    (hk : k < 11) (b : BellRecord v) (a : Fin h → BellRecord v) (r : Ref) :
    (originalDecoderBasisSplit v Ref k hk).symm
        (fun _ => b,(a ∘ (decoderRowIndex (k+1) h (by omega)).symm,r)) =
      ((Fin.cons b a) ∘ (decoderRowIndex k (h+1) he).symm,r) := by
  refine Prod.ext ?_ (by rfl)
  funext i
  unfold originalDecoderBasisSplit
  change (if hi : i.1.val = k then b else a ((decoderRowIndex (k+1) h (by omega)).symm
      ⟨i.1,by have := i.2; omega⟩)) =
    Fin.cons (α := fun _ => BellRecord v) b a ((decoderRowIndex k (h+1) he).symm i)
  by_cases hi : i.1.val = k
  · rw [dif_pos hi]
    have h0 : (decoderRowIndex k (h+1) he).symm i = 0 := Fin.ext (by change i.1.val-k = 0; omega)
    rw [h0,Fin.cons_zero]
  · rw [dif_neg hi]
    have hs : (decoderRowIndex k (h+1) he).symm i =
        ((decoderRowIndex (k+1) h (by omega)).symm ⟨i.1,by have := i.2; omega⟩).succ := by
      apply Fin.ext
      change i.1.val-k = i.1.val-(k+1)+1
      have := i.2
      omega
    rw [hs,Fin.cons_succ]

private theorem decoderRowSuffix_parallel {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (w : ℕ → Word v) (k h : ℕ) (he : k+h = 11)
    (ξ : OriginalDecoderBasis v Ref k → ℂ) (r : OriginalDecoderBasis v Ref (physicalReadPathEnd k h)) :
    decoderRowSuffix π w k h ξ r =
      sequentialBellReads v h (fun a z => ξ (a ∘ (decoderRowIndex k h he).symm,z))
        (fun i => originalDecoderClearBell π (w (k+i.val))) r.2 := by
  induction h generalizing k with
  | zero =>
    simp only [decoderRowSuffix,sequentialBellReads]
    refine congrArg ξ (Prod.ext ?_ rfl)
    funext i
    exact ((decoderRowIndex k 0 he).symm i).elim0
  | succ h ih =>
    have hk : k < 11 := by omega
    change OriginalDecoderBasis v Ref (physicalReadPathEnd (k+1) h) at r
    rw [decoderRowSuffix,ih (k+1) (by omega),sequentialBellReads]
    have hRaw : (fun i : Fin h => originalDecoderClearBell π (w (k+1+i.val))) =
        Fin.tail (fun i : Fin (h+1) => originalDecoderClearBell π (w (k+i.val))) := by
      funext i
      change originalDecoderClearBell π (w (k+1+i.val)) =
        originalDecoderClearBell π (w (k+(i.val+1)))
      rw [show k+1+i.val = k+(i.val+1) by omega]
    rw [hRaw]
    congr 1
    funext a z
    rw [originalDecoderPrepareAt_mulVec π k hk]
    let entry (x y : Report v) (u : Ref) := ξ ((originalDecoderBasisSplit v Ref k hk).symm
      (fun _ => (x,y),(a ∘ (decoderRowIndex (k+1) h (by omega)).symm,u)))
    change measureRawPair entry (originalDecoderClearBell π (w k)) z =
      measureRawPair (fun x y u => ξ (Fin.cons (x,y) a ∘ (decoderRowIndex k (h+1) he).symm,u))
        (originalDecoderClearBell π (w k)) z
    apply congrArg (fun f : Report v → Report v → Ref → ℂ =>
      measureRawPair f (originalDecoderClearBell π (w k)) z)
    funext x y u
    exact congrArg ξ (decoderRowIndex_cons he hk (x,y) a u)

/-- All eleven selected native clear rows give the literal parallel
Bell contraction on the same full incoming paired chart. -/
theorem originalDecoderClearTimeline_eq_measureRawPairs {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (word : ℕ → Word v) (ξ : OriginalDecoderBasis v Ref 0 → ℂ)
    (r : OriginalDecoderBasis v Ref 11) :
    loadedClearTimeline (originalDecoderPrepareAt v Ref π) word ξ 11 r =
      measureRawPairs v 11 (fun a z => ξ (a ∘ Subtype.val,z))
        (fun i => originalDecoderClearBell π (word i)) r.2 := by
  rw [← sequentialBellReads_eq_measureRawPairs]
  have h := (congrFun (decoderRowSuffix_timeline π word ξ 0 11) r).symm.trans
    (decoderRowSuffix_parallel π word 0 11 rfl ξ r)
  exact h

/-- The native twirl's strict original outcome and Pauli tapes give
the exact corresponding shifted and oriented eleven Bell records. -/
theorem originalDecoderLoadedSuffixPlain_eq_measureRawPairs {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (raw : ℕ → Word v)
    (accept : ℕ → Word v → Finset (Word v))
    (q : ℕ → Word v × Word v) (y : FutureUseOutcomes (fun _ => Width v) raw accept 0 11)
    (ξ : OriginalDecoderBasis v Ref 0 → ℂ) (r : OriginalDecoderBasis v Ref 11) :
    let m : ℕ → ℕ := fun _ => Width v
    let U := originalDecoderPrepareAt v Ref π
    loadedSuffixPlain m (OriginalDecoderBasis v Ref) U raw accept 0 11
        (futureUseMasksEquiv m 0 11 fun i => q i) y ξ r =
      measureRawPairs v 11 (fun a z => ξ (a ∘ Subtype.val,z))
        (fun i => originalDecoderClearBell π (nativePacketAbsoluteOutcomes raw accept 11 y i+(q i).1)) r.2 := by
  intro m U
  rw [show (fun i : Fin 11 => q i.val) = fun i => q (0+i.val) by
    funext i; rw [Nat.zero_add]]
  rw [loadedSuffixPlain_absoluteOutcomes m U raw accept 11 q y ξ]
  exact originalDecoderClearTimeline_eq_measureRawPairs π _ ξ r

end QSampVerif.TriorthogonalCCZ
