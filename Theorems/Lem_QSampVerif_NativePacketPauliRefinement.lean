import Theorems.Lem_QSampVerif_NativePacketPauliComposition
import Theorems.Lem_QSampVerif_NativePreparedPacketPauliHistory
import Theorems.Lem_QSampVerif_CCZNativeAdaptivePlainBudget

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection Distillation
open scoped Matrix Kronecker Classical MatrixOrder ComplexOrder

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Label (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k

/-- The actual ciphertext operator of one complete native Pauli path.
Its inputs include every recorded original prover reply and no selected
strict plaintext word. -/
noncomputable def NativePacketReadPath.fixedPauliOperator {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (W : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (Qubits n) (C k) ℂ →
      Matrix (Qubits n) (C (physicalReadPathEnd k h)) ℂ
  | _,0,_,K => K
  | k,h+1,q,K =>
    let K' := nativePreparedPacketPauliBranch (R.step k) (R.select k) (R.msg k) (physical k) (W k) K (R.raw k) q.1
    R.fixedPauliOperator physical W (k+1) h q.2 K'

/-- Follow one complete raw and Pauli path on the original native prover
without introducing a measured-packet factor in its workspace. -/
noncomputable def NativePacketReadPath.fixedDirectPauliOperator {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (Qubits n) (C k) ℂ →
      Matrix (Qubits n) (C (physicalReadPathEnd k h)) ℂ
  | _,0,_,K => K
  | k,h+1,q,K =>
    let K' := nativePacketResponsePauli (R.step k) (R.select k) (R.msg k) (K * (W k)ᴴ) (R.raw k) q.1
    R.fixedDirectPauliOperator W (k+1) h q.2 K'

theorem NativePacketReadPath.fixedPauliOperator_eq_direct {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (W : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (k h : ℕ) (q : FutureUseMasks m k h) (K : Matrix (Qubits n) (C k) ℂ) :
    R.fixedPauliOperator physical W k h q K = R.fixedDirectPauliOperator W k h q K := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    simp only [NativePacketReadPath.fixedPauliOperator,NativePacketReadPath.fixedDirectPauliOperator,ih,
      nativePreparedPacketPauliBranch, nativePacketResponsePauli_eq_factored (R.step _) (R.select _) (R.msg _) (physical _)]

private theorem fixedPathLabel_cast {m : ℕ → ℕ} (q : ∀ k, Label m k) {a b : ℕ} (e : a = b) :
    (Equiv.cast (congrArg (Label m) e)) (q a) = q b := by
  cases e
  rfl

/-- Identify the exact outer operator from the fixed original transcript
with an independently accumulated prefix history, using its true full
raw and Pauli coefficients at every cut. -/
theorem NativePacketReadPath.fixedDirectPauliOperator_eq_prefix {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (q : ∀ k, Label m k) (K : ∀ k, Matrix (Qubits n) (C k) ℂ) (k h : ℕ)
    (hStep : ∀ j, k ≤ j → j < k+h → K (j+1) =
      nativePacketResponsePauli (R.step j) (R.select j) (R.msg j) ((K j) * (W j)ᴴ) (R.raw j) (q j)) :
    R.fixedDirectPauliOperator W k h (futureUseMasksEquiv m k h (fun i => q (k+i.val))) (K k) =
      K (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let tape := futureUseMasksEquiv m k (h+1) (fun i => q (k+i.val))
    have hTail : tape.2 = futureUseMasksEquiv m (k+1) h (fun i => q (k+1+i.val)) := by
      dsimp only [tape,futureUseMasksEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
        Fin.consEquiv_symm_apply,Fin.tail,Equiv.piCongrRight_apply,Pi.map_apply]
      apply congrArg (futureUseMasksEquiv m (k+1) h)
      funext i
      exact fixedPathLabel_cast q (by simp only [Fin.val_succ]; omega)
    change R.fixedDirectPauliOperator W (k+1) h tape.2
      (nativePacketResponsePauli (R.step k) (R.select k) (R.msg k) ((K k) * (W k)ᴴ) (R.raw k) (q k)) = _
    rw [hTail,← hStep k le_rfl (by omega)]
    exact ih (k+1) (fun j hlo hhi => hStep j (by omega) (by omega))

/-- Identify the exact outer operator from the fixed original transcript
with an independently accumulated prefix history, using its true full
raw and Pauli coefficients at every cut. -/
theorem NativePacketReadPath.fixedPauliOperator_eq_prefix {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (W : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (q : ∀ k, Label m k) (K : ∀ k, Matrix (Qubits n) (C k) ℂ) (k h : ℕ)
    (hStep : ∀ j, k ≤ j → j < k+h → K (j+1) =
      nativePreparedPacketPauliBranch (R.step j) (R.select j) (R.msg j) (physical j) (W j) (K j) (R.raw j) (q j)) :
    R.fixedPauliOperator physical W k h (futureUseMasksEquiv m k h (fun i => q (k+i.val))) (K k) =
      K (physicalReadPathEnd k h) := by
  rw [R.fixedPauliOperator_eq_direct]
  apply R.fixedDirectPauliOperator_eq_prefix
  intro j hj ht
  rw [nativePacketResponsePauli_eq_factored (R.step j) (R.select j) (R.msg j) (physical j)]
  exact hStep j hj ht

/-- The exact fixed-original-path Born expansion has a separate
outer physical Pauli history and a finite fiber of its compatible
strict clear rows. -/
theorem NativePacketReadPath.directTwirledSuffix_complete_histories {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ)
    (k h : ℕ) (K : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    let raw (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : Word m j) := R.accept j
    nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun k => (W k)ᴴ) endPad k h K ψ =
      ∑ q : FutureUseMasks m k h, ∑ y : FutureUseOutcomes m raw accept k h,
        amplitudeDensity (R.fixedDirectPauliOperator W k h q K *ᵥ
          (endPad (physicalReadPathEnd k h) *ᵥ loadedSuffixPlain m C U raw accept k h q y ψ)) := by
  intro raw accept
  induction h generalizing k with
  | zero =>
    change amplitudeDensity (K *ᵥ (endPad k *ᵥ ψ)) = ∑ _ : Unit, ∑ _ : Unit, amplitudeDensity (K *ᵥ (endPad k *ᵥ ψ))
    simp
  | succ h ih =>
    let Q := FutureUseMasks m (k+1) h
    let Y := FutureUseOutcomes m raw accept (k+1) h
    let D := Matrix (Qubits n) (Qubits n) ℂ
    let F (q : Label m k) (y : Word m k) (p : Q) (t : Y) : D :=
      let K' := nativePacketResponsePauli (R.step k) (R.select k) (R.msg k) (K * (W k)ᴴ) (R.raw k) q
      let ψ' := fun c => (U k *ᵥ ψ) (y+q.1,c)
      amplitudeDensity (R.fixedDirectPauliOperator W (k+1) h p K' *ᵥ
        (endPad (physicalReadPathEnd (k+1) h) *ᵥ loadedSuffixPlain m C U raw accept (k+1) h p t ψ'))
    have hLeft : nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U
        (fun k => (W k)ᴴ) endPad k (h+1) K ψ =
        ∑ q : Label m k, ∑ y ∈ R.accept k, ∑ p : Q, ∑ t : Y, F q y p t := by
      rw [nativePacketDirectTwirledSuffix]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro y _
      exact ih (k+1) _ _
    rw [hLeft]
    trans (∑ p : Label m k × Q, ∑ t : ↥(R.accept k) × Y, F p.1 t.1 p.2 t.2)
    swap
    · apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro t _
      simp only [F,NativePacketReadPath.fixedDirectPauliOperator,loadedSuffixPlain]
      have hSlice : (measuredWordSlice ((t.1 : Word m k)+p.1.1) *ᵥ (U k *ᵥ ψ)) =
          fun c => (U k *ᵥ ψ) ((t.1 : Word m k)+p.1.1,c) :=
        funext (nativeMeasuredWordSlice_mulVec _ _)
      rw [hSlice]
      rfl
    rw [Fintype.sum_prod_type (fun p : Label m k × Q => ∑ t : ↥(R.accept k) × Y, F p.1 t.1 p.2 t.2)]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_coe_sort (R.accept k) (fun y => ∑ p : Q, ∑ t : Y, F q y p t),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact (Fintype.sum_prod_type (fun t : ↥(R.accept k) × Y => F q t.1 p t.2)).symm

/-- The exact fixed-original-path Born expansion has a separate
outer physical Pauli history and a finite fiber of its compatible
strict clear rows. -/
theorem NativePacketReadPath.twirledSuffix_complete_histories {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (W U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ)
    (k h : ℕ) (K : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    let raw (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : Word m j) := R.accept j
    nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U (fun k => (W k)ᴴ) endPad k h K ψ =
      ∑ q : FutureUseMasks m k h, ∑ y : FutureUseOutcomes m raw accept k h,
        amplitudeDensity (R.fixedPauliOperator physical W k h q K *ᵥ
          (endPad (physicalReadPathEnd k h) *ᵥ loadedSuffixPlain m C U raw accept k h q y ψ)) := by
  simpa only [R.fixedPauliOperator_eq_direct,nativePacketTwirledSuffix_eq_direct] using
    R.directTwirledSuffix_complete_histories W U endPad k h K ψ

/-- The compatible strict inner rows of one fixed raw and Pauli path
have at most the incoming clear-state mass. This works with every
contractive physical preparation and any of its strict fibers. -/
theorem nativePacket_strictRows_mass_le {C : ℕ → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (m : ℕ → ℕ) (U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (raw : ∀ k, Word m k) (accept : ∀ k, Word m k → Finset (Word m k))
    (k h : ℕ) (hU : ∀ j, k ≤ j → j < k+h → (U j)ᴴ * U j ≤ 1)
    (q : FutureUseMasks m k h) (ψ : C k → ℂ) :
    (∑ y : FutureUseOutcomes m raw accept k h, nativePlainMass (loadedSuffixPlain m C U raw accept k h q y ψ)) ≤
      nativePlainMass ψ := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, nativePlainMass ψ) ≤ nativePlainMass ψ
    simp
  | succ h ih =>
    let Y := FutureUseOutcomes m raw accept (k+1) h
    let row (w : Word m k) := measuredWordSlice (A := C (k+1)) (w+q.1.1) *ᵥ (U k *ᵥ ψ)
    change (∑ y : ↥(accept k (raw k)) × Y,
      nativePlainMass (loadedSuffixPlain m C U raw accept (k+1) h q.2 y.2 (row y.1))) ≤ nativePlainMass ψ
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ w : ↥(accept k (raw k)), nativePlainMass (row w) := by
        apply Finset.sum_le_sum
        intro w _
        exact ih (k+1) (fun j hj hlt => hU j (by omega) (by omega)) q.2 (row w)
      _ ≤ ∑ w : Word m k, nativePlainMass (row w) := by
        rw [Finset.sum_coe_sort (accept k (raw k)) (fun w => nativePlainMass (row w))]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ =>
          Finset.sum_nonneg fun c _ => sq_nonneg ‖row w c‖)
      _ = nativePlainMass (U k *ᵥ ψ) := nativePlainMass_rows (U k) ψ q.1.1
      _ ≤ nativePlainMass ψ := nativePlainMass_contraction (U k) (hU k le_rfl (by omega)) ψ

end QSampVerif.NativeFixedTranscript
