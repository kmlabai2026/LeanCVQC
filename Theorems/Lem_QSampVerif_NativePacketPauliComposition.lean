import Theorems.Lem_QSampVerif_NativePacketOriginalPadReplay

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation CCZInjection
open scoped Matrix Kronecker Classical

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev WordPad (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k

/-- Sum the chronological Pauli branches of a fixed original path before
evaluating the original surviving ciphertext map and clear state. -/
noncomputable def NativePacketReadPath.foldPauliRows {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {D : Type*} [AddCommMonoid D]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (W : ∀ k, Matrix (C k) (Word m k × C (k+1)) ℂ)
    (finish : ∀ k, Matrix (Qubits n) (C k) ℂ → (C k → ℂ) → D) :
    (k h : ℕ) → Matrix (Qubits n) (C k) ℂ → (C k → ℂ) → D
  | k,0,G,ψ => finish k G ψ
  | k,h+1,G,ψ =>
    let actual := nativePacketRawRound (R.step k) (R.select k) (R.msg k) (physical k) (R.raw k) *
      ((G * W k).submatrix (physical k) id)
    ∑ q : WordPad m k, ∑ y ∈ R.accept k,
      R.foldPauliRows physical U W finish (k+1) h (measuredPauliCoeff actual q)
        (fun c => (U k *ᵥ ψ) (y+q.1,c))

/-- Concatenate consecutive original Pauli blocks while preserving their
full ciphertext continuation and under-pad state at the common boundary. -/
theorem NativePacketReadPath.foldPauliRows_append {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {D : Type*} [AddCommMonoid D]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (W : ∀ k, Matrix (C k) (Word m k × C (k+1)) ℂ)
    (finish : ∀ k, Matrix (Qubits n) (C k) ℂ → (C k → ℂ) → D)
    (k left right : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    R.foldPauliRows physical U W finish k (left+right) G ψ =
      R.foldPauliRows physical U W (fun j => R.foldPauliRows physical U W finish j right) k left G ψ := by
  induction left generalizing k with
  | zero => simp only [Nat.zero_add,NativePacketReadPath.foldPauliRows]
  | succ left ih =>
    rw [Nat.succ_add]
    simp only [NativePacketReadPath.foldPauliRows]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro y _
    exact ih (k+1) _ _

/-- The native Born dyad is the evaluation of the exact chronological
branch sum on the original terminal pad and carried state. -/
theorem NativePacketReadPath.twirledSuffix_foldPauliRows {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (W : ∀ k, Matrix (C k) (Word m k × C (k+1)) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ)
    (k h : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U W endPad k h G ψ =
      R.foldPauliRows physical U W (fun j K u => amplitudeDensity (K *ᵥ (endPad j *ᵥ u))) k h G ψ := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    simp only [nativePacketTwirledSuffix,NativePacketReadPath.foldPauliRows]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro y _
    exact ih (k+1) _ _

/-- Separate any two consecutive read blocks of a fixed physical native
suffix by evaluating the second block on the exact carried Pauli rows
of the first. The physical operator retains every original reply. -/
theorem NativePacketReadPath.twirledSuffix_append {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (W : ∀ k, Matrix (C k) (Word m k × C (k+1)) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ)
    (k left right : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U W endPad k (left+right) G ψ =
      R.foldPauliRows physical U W (fun j =>
        nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U W endPad j right) k left G ψ := by
  simp only [R.twirledSuffix_foldPauliRows,R.foldPauliRows_append]
  apply congrArg (fun finish => R.foldPauliRows physical U W finish k left G ψ)
  funext j K u
  exact (R.twirledSuffix_foldPauliRows physical U W endPad j right K u).symm

private theorem originalKey_at_cast {m : ℕ → ℕ} (key : ∀ i, WordPad m i)
    {a d : ℕ} (e : a = d) :
    Equiv.cast (congrArg (WordPad m) e) (key a) = key d := by
  cases e
  rfl

/-- Every original local pad-transport identity and the terminal key
identity can be read back from the chronological tape certificate. -/
theorem nativePacketTransportAlong_table_iff {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (W U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (P terminal : ∀ k, Matrix (C k) (C k) ℂ) (key : ∀ i, WordPad m i) (k h : ℕ) :
    loadedPadTransportAlong m C W U P terminal k h (futureUseMasksEquiv m k h (fun i => key (k+i))) ↔
      P (k+h) = terminal (k+h) ∧
      ∀ i, k ≤ i → i < k+h → ∃ phase : ZMod 2,
        W i * P i = PauliBinary.sign phase • ((wordPadMatrix (key i) ⊗ₖ P (i+1)) * U i) := by
  refine ⟨?_,fun hok => loadedPadTransportAlong_of_table m W U P terminal key k h hok.1 hok.2⟩
  induction h generalizing k with
  | zero =>
    intro hok
    exact ⟨by simpa only [Nat.add_zero,loadedPadTransportAlong] using hok, fun i h₁ h₂ => (by omega : False).elim⟩
  | succ h ih =>
    have hTail : (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).2 =
        futureUseMasksEquiv m (k+1) h (fun i => key (k+1+i)) := by
      dsimp only [futureUseMasksEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
        Fin.consEquiv_symm_apply,Fin.tail,Equiv.piCongrRight_apply,Pi.map_apply]
      apply congrArg (futureUseMasksEquiv m (k+1) h)
      funext i
      exact originalKey_at_cast key (by simp only [Fin.val_succ]; omega)
    intro hok
    change (∃ phase : ZMod 2, W k * P k = PauliBinary.sign phase • ((wordPadMatrix (key k) ⊗ₖ P (k+1)) * U k)) ∧
      loadedPadTransportAlong m C W U P terminal (k+1) h
        (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).2 at hok
    rw [hTail] at hok
    have hEnd := ih (k+1) hok.2
    refine ⟨?_,?_⟩
    · rw [show k+(h+1) = k+1+h by omega]
      exact hEnd.1
    · intro i hlo hhi
      by_cases eq : i = k
      · exact eq ▸ hok.1
      · exact hEnd.2 i (by omega) (by omega)

/-- Join the physical pad transports of adjacent original read blocks.
The first block ends on the same live physical key matrix with which
the second block begins. -/
theorem nativePacketTransportAlong_append {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (W U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (P terminal : ∀ k, Matrix (C k) (C k) ℂ) (key : ∀ i, WordPad m i) (k left right : ℕ)
    (hLeft : loadedPadTransportAlong m C W U P P k left (futureUseMasksEquiv m k left (fun i => key (k+i))))
    (hRight : loadedPadTransportAlong m C W U P terminal (k+left) right
      (futureUseMasksEquiv m (k+left) right (fun i => key (k+left+i)))) :
    loadedPadTransportAlong m C W U P terminal k (left+right) (futureUseMasksEquiv m k (left+right) (fun i => key (k+i))) := by
  obtain ⟨_,hL⟩ := (nativePacketTransportAlong_table_iff m W U P P key k left).mp hLeft
  obtain ⟨hEnd,hR⟩ := (nativePacketTransportAlong_table_iff m W U P terminal key (k+left) right).mp hRight
  apply loadedPadTransportAlong_of_table m W U P terminal key k (left+right)
  · rwa [← Nat.add_assoc]
  · intro i h₁ h₂
    by_cases hj : i < k+left
    · exact hL i h₁ hj
    · exact hR i (Nat.le_of_not_lt hj) (by omega)

end QSampVerif.NativeFixedTranscript
