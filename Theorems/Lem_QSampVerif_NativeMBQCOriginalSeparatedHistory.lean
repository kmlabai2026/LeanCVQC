import Theorems.Lem_QSampVerif_NativePacketCoherentHistories
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentClearHistory

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev W (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev Bits := MBQCOriginalCopyChoices (fun _ => Bool)
private abbrev Masks := FutureUseMasks
private abbrev Strict (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j)) := NativeFramedOutcomes m accept

private abbrev Separated (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j)) (k h : ℕ) :=
  Masks m k h × Bits k h × Bits k h × Strict m accept k h

private def separateStep {P B C D T U V Z : Type} :
    ((P × D × B × C) × T × U × V × Z) ≃ (P × T) × (B × U) × (C × V) × (D × Z) where
  toFun x := ((x.1.1,x.2.1),(x.1.2.2.1,x.2.2.1),(x.1.2.2.2,x.2.2.2.1),(x.1.2.1,x.2.2.2.2))
  invFun x := ((x.1.1,x.2.2.2.1,x.2.1.1,x.2.2.1.1),x.1.2,x.2.1.2,x.2.2.1.2,x.2.2.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Split each chronological original refinement history into its
shared measured Pauli tape, independent Fourier choices and one shared
strict decoded tape. The clocks and their actual variable widths stay fixed. -/
def mbqcOriginalCoherentHistorySeparate (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j)) :
    (k h : ℕ) → NativeCoherentHistory m accept Bool Bool k h ≃ Separated m accept k h
  | _,0 => by
    change Unit ≃ Unit × Unit × Unit × Unit
    let _ : Unique (Unit × Unit × Unit × Unit) := uniqueOfSubsingleton ((),(),(),())
    exact Equiv.ofUnique _ _
  | k,h+1 => ((Equiv.refl _).prodCongr (mbqcOriginalCoherentHistorySeparate m accept (k+1) h)).trans separateStep

private theorem end_separated {X Y : ℕ → Type*} (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j))
    (left : ∀ j, X j → W m j × W m j → W m j → Bool → X (j+1))
    (right : ∀ j, Y j → W m j × W m j → W m j → Bool → Y (j+1))
    (k h : ℕ) (t : NativeCoherentHistory m accept Bool Bool k h) (u : X k) (v : Y k) :
    let p := mbqcOriginalCoherentHistorySeparate m accept k h t
    nativeCoherentHistory_end m accept left right k h t u v =
      (nativeOriginalCoherentSidePath m accept left k h p.1 p.2.2.2 p.2.1 u,
       nativeOriginalCoherentSidePath m accept right k h p.1 p.2.2.2 p.2.2.1 v) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨⟨q,d,b,c⟩,tail⟩ := t
    exact ih (k+1) tail (left k u q d.val b) (right k v q d.val c)

/-- The complete original graph has two independent Fourier sums and a
shared strict decoded record conditional on the same physical Pauli tape.
This separates the private record sum for the selected terminal endpoint. -/
theorem mbqcOriginalCoherentFramedSuffix_separated {n : ℕ} {X Y : ℕ → Type*}
    (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j))
    (left : ∀ j, X j → W m j × W m j → W m j → Bool → X (j+1))
    (right : ∀ j, Y j → W m j × W m j → W m j → Bool → Y (j+1))
    (finish : ∀ j, X j → Y j → Matrix (Qubits n) (Qubits n) ℂ)
    (k h : ℕ) (u : X k) (v : Y k) :
    nativeCoherentFramedSuffix m accept left right finish k h u v =
      ∑ q : Masks m k h, ∑ b : Bits k h, ∑ c : Bits k h, ∑ d : Strict m accept k h,
        finish (physicalReadPathEnd k h) (nativeOriginalCoherentSidePath m accept left k h q d b u)
          (nativeOriginalCoherentSidePath m accept right k h q d c v) := by
  let value (p : Separated m accept k h) :=
    finish (physicalReadPathEnd k h) (nativeOriginalCoherentSidePath m accept left k h p.1 p.2.2.2 p.2.1 u)
      (nativeOriginalCoherentSidePath m accept right k h p.1 p.2.2.2 p.2.2.1 v)
  rw [nativeCoherentFramedSuffix_complete_histories]
  calc
    _ = ∑ t : NativeCoherentHistory m accept Bool Bool k h, value (mbqcOriginalCoherentHistorySeparate m accept k h t) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      unfold value
      rw [end_separated m accept left right k h t u v]
    _ = ∑ p : Separated m accept k h, value p := (mbqcOriginalCoherentHistorySeparate m accept k h).sum_comp value
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      rw [Fintype.sum_prod_type]

end

end QSampVerif
