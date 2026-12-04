import Theorems.Lem_QSampVerif_NativeFourFramedSuffix
import Theorems.Lem_QSampVerif_CCZLoadedSuffixReplay

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8250

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Matrix Classical

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Label (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k

/-- The refinement of the original mixed-width graph density into its
complete Pauli histories and compatible private decoded outcomes. -/
abbrev NativeFramedOutcomes (m : ℕ → ℕ) (accept : ∀ k, Finset (Word m k)) (k h : ℕ) :=
  FutureUseOutcomes m (fun _ => 0) (fun j _ => accept j) k h

/-- The carried ciphertext operator sees only the complete original
public history and measured Pauli labels, independent of decoded rows. -/
noncomputable def nativeFramedOuterPath {n : ℕ} {C : ℕ → Type*} {m : ℕ → ℕ}
    (outer : ∀ k, Matrix (Qubits n) (C k) ℂ → Label m k → Matrix (Qubits n) (C (k+1)) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (Qubits n) (C k) ℂ →
      Matrix (Qubits n) (C (physicalReadPathEnd k h)) ℂ
  | _,0,_,G => G
  | k,h+1,q,G => nativeFramedOuterPath outer (k+1) h q.2 (outer k G q.1)

/-- The plaintext follows precisely the strict outcomes accepted at
each original graph cut. -/
def nativeFramedClearPath {S : ℕ → Type*} {m : ℕ → ℕ} (accept : ∀ k, Finset (Word m k))
    (clear : ∀ k, S k → Label m k → Word m k → S (k+1)) :
    (k h : ℕ) → FutureUseMasks m k h → NativeFramedOutcomes m accept k h → S k → S (physicalReadPathEnd k h)
  | _,0,_,_,ψ => ψ
  | k,h+1,q,d,ψ => nativeFramedClearPath accept clear (k+1) h q.2 d.2 (clear k ψ q.1 d.1.val)

/-- Index every accepted term by one independent mixed-width outer
Pauli tape, then by its private strict outcome history. -/
theorem nativeFramedSuffix_complete_histories {n : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    {m : ℕ → ℕ} (accept : ∀ k, Finset (Word m k))
    (outer : ∀ k, Matrix (Qubits n) (C k) ℂ → Label m k → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → Label m k → Word m k → S (k+1)) (finish : ∀ k, S k → C k → ℂ)
    (k h : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : S k) :
    nativeFourFramedSuffix m accept (fun k A _ q => outer k A q) clear finish k h G ψ =
      ∑ q : FutureUseMasks m k h, ∑ d : NativeFramedOutcomes m accept k h,
        amplitudeDensity (nativeFramedOuterPath outer k h q G *ᵥ
          finish (physicalReadPathEnd k h) (nativeFramedClearPath accept clear k h q d ψ)) := by
  induction h generalizing k with
  | zero =>
    change amplitudeDensity (G *ᵥ finish k ψ) = ∑ _ : Unit, ∑ _ : Unit, amplitudeDensity (G *ᵥ finish k ψ)
    simp
  | succ h ih =>
    let Q := FutureUseMasks m (k+1) h
    let Y := NativeFramedOutcomes m accept (k+1) h
    let D := Matrix (Qubits n) (Qubits n) ℂ
    let F (q : Label m k) (y : Word m k) (p : Q) (t : Y) : D :=
      amplitudeDensity (nativeFramedOuterPath outer (k+1) h p (outer k G q) *ᵥ
        finish (physicalReadPathEnd (k+1) h) (nativeFramedClearPath accept clear (k+1) h p t (clear k ψ q y)))
    have hLeft : nativeFourFramedSuffix m accept (fun k A _ q => outer k A q) clear finish k (h+1) G ψ =
        ∑ q : Label m k, ∑ y ∈ accept k, ∑ p : Q, ∑ t : Y, F q y p t := by
      rw [nativeFourFramedSuffix]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro y _
      exact ih (k+1) _ _
    rw [hLeft]
    change _ = ∑ p : Label m k × Q, ∑ t : ↥(accept k) × Y, F p.1 t.1 p.2 t.2
    rw [Fintype.sum_prod_type (fun p : Label m k × Q => ∑ t : ↥(accept k) × Y, F p.1 t.1 p.2 t.2)]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_coe_sort (accept k) (fun y => ∑ p : Q, ∑ t : Y, F q y p t),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact (Fintype.sum_prod_type (fun t : ↥(accept k) × Y => F q t.1 p t.2)).symm

end QSampVerif.Distillation
