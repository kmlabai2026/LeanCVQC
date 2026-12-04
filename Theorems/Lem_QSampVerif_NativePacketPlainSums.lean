import Theorems.Lem_QSampVerif_NativePacketPlainComposition

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9500

namespace QSampVerif.NativeFixedTranscript

open CCZInjection Distillation
open scoped Matrix

private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- Pair the exact chronological label windows at a designated native clock
and express their joined tape at the original complete schedule length. -/
def nativePacketLabelConcatAt (m : ℕ → ℕ) (start gateReads outReads : ℕ)
    {cut total : ℕ} (cutEq : cut = physicalReadPathEnd start gateReads)
    (totalEq : outReads+gateReads = total) :
    (FutureUseMasks m start gateReads × FutureUseMasks m cut outReads) ≃ FutureUseMasks m start total :=
  ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => FutureUseMasks m j outReads) cutEq))).trans
    ((nativePacketLabelConcat m start gateReads outReads).trans
      (Equiv.cast (congrArg (FutureUseMasks m start) totalEq)))

private abbrev Label (m : ℕ → ℕ) (j : ℕ) := Word m j × Word m j

private theorem globalLabel_cast {m : ℕ → ℕ} (q : ∀ j, Label m j) {a b : ℕ}
    (e : a = b) : Equiv.cast (congrArg (Label m) e) (q a) = q b := by
  cases e
  rfl

private theorem futureUseMasksEquiv_from_global_succ (m : ℕ → ℕ) (q : ∀ j, Label m j)
    (k h : ℕ) :
    futureUseMasksEquiv m k (h+1) (fun i => q (k+i.val)) =
      (q k,futureUseMasksEquiv m (k+1) h (fun i => q (k+1+i.val))) := by
  let E (i : Fin h) : k+i.succ.val = k+1+i.val := by simp only [Fin.val_succ]; omega
  change (q k,futureUseMasksEquiv m (k+1) h
    (fun i => Equiv.cast (congrArg (Label m) (E i)) (q (k+i.succ.val)))) = _
  rw [show (fun i : Fin h => Equiv.cast (congrArg (Label m) (E i)) (q (k+i.succ.val))) =
    (fun i : Fin h => q (k+1+i.val)) from funext fun i => globalLabel_cast q (E i)]

/-- Splitting the absolute table and joining its two tapes retains the
same Fourier label at every original native read. -/
theorem nativePacketLabelConcatAt_table (m : ℕ → ℕ) (q : ∀ j, Label m j) (start gateReads outReads : ℕ)
    {cut total : ℕ} (cutEq : cut = physicalReadPathEnd start gateReads)
    (totalEq : outReads+gateReads = total) :
    nativePacketLabelConcatAt m start gateReads outReads cutEq totalEq
      (futureUseMasksEquiv m start gateReads (fun i => q (start+i.val)),
        futureUseMasksEquiv m cut outReads (fun i => q (cut+i.val))) =
    futureUseMasksEquiv m start total (fun i => q (start+i.val)) := by
  cases totalEq
  cases cutEq
  change nativePacketLabelConcat m start gateReads outReads _ = _
  induction gateReads generalizing start with
  | zero => rfl
  | succ g ih =>
    rw [futureUseMasksEquiv_from_global_succ]
    change (q start,nativePacketLabelConcat m (start+1) g outReads
      (futureUseMasksEquiv m (start+1) g fun i => q (start+1+i.val),
        futureUseMasksEquiv m (physicalReadPathEnd (start+1) g) outReads fun i =>
          q (physicalReadPathEnd (start+1) g+i.val))) = _
    rw [ih]
    exact (futureUseMasksEquiv_from_global_succ m q start (outReads+g)).symm

/-- The total clear mass splits exactly at the designated cut, including
its original strict prefix and suffix outcome sums. -/
theorem nativePacketPlainConcat_sum {B : ℕ → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (m : ℕ → ℕ) (U : ∀ j, Matrix (Word m j × B (j+1)) (B j) ℂ)
    (raw : ∀ j, Word m j) (accept : ∀ j, Word m j → Finset (Word m j))
    (start gateReads outReads : ℕ) {cut total : ℕ} (cutEq : cut = physicalReadPathEnd start gateReads)
    (totalEq : outReads+gateReads = total)
    (q : FutureUseMasks m start gateReads) (p : FutureUseMasks m cut outReads) (ψ : B start → ℂ) :
    (∑ y : FutureUseOutcomes m raw accept start total,
      nativePlainMass (loadedSuffixPlain m B U raw accept start total
        (nativePacketLabelConcatAt m start gateReads outReads cutEq totalEq (q,p)) y ψ)) =
    ∑ y : FutureUseOutcomes m raw accept start gateReads,
      ∑ z : FutureUseOutcomes m raw accept cut outReads,
        nativePlainMass (loadedSuffixPlain m B U raw accept cut outReads p z
          (loadedSuffixPlain m B U raw accept start gateReads q y ψ ∘ Equiv.cast (congrArg B cutEq))) := by
  cases totalEq
  cases cutEq
  rw [← Equiv.sum_comp (nativePacketOutcomeConcat m raw accept start gateReads outReads)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  change nativePlainMass (loadedSuffixPlain m B U raw accept start (outReads+gateReads)
    (nativePacketLabelConcat m start gateReads outReads (q,p))
    (nativePacketOutcomeConcat m raw accept start gateReads outReads (y,z)) ψ) = _
  rw [nativePacketPlainConcat_eq,nativePlainMass_comp_equiv]
  rfl

end QSampVerif.NativeFixedTranscript
