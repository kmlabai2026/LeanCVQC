import Theorems.Lem_QSampVerif_NativeFourFramedSuffix

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Key (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k

private noncomputable def fourVariableChronologicalSum {A : ℕ → Type*} [∀ k, Fintype (A k)] {M : Type*}
    [AddCommMonoid M] {S : ℕ → Type*} (next : ∀ k, S k → A k → S (k+1))
    (accept : ∀ k, A k → Prop) (value : ∀ k, S k → M) : (k h : ℕ) → S k → M
  | k,0,F => value k F
  | k,h+1,F => ∑ a : A k, if accept k a then fourVariableChronologicalSum next accept value (k+1) h (next k F a) else 0

/-- Follow the exact original variable-width chronological record. -/
def fourVariableChronologicalPath {A S : ℕ → Type*} (next : ∀ k, S k → A k → S (k+1))
    (F : S 0) : (k : ℕ) → (∀ i : Fin k, A i.val) → S k
  | 0,_ => F
  | k+1,a => next k (fourVariableChronologicalPath next F k (fun i => a i.castSucc)) (a (Fin.last k))

private theorem fourVariableChronologicalSum_last {A : ℕ → Type*} [∀ k, Fintype (A k)] {M : Type*}
    [AddCommMonoid M] {S : ℕ → Type*} (next : ∀ k, S k → A k → S (k+1)) (accept : ∀ k, A k → Prop)
    (value : ∀ k, S k → M) (k h : ℕ) (F : S k) :
    fourVariableChronologicalSum next accept value k (h+1) F =
      fourVariableChronologicalSum next accept
        (fun j G => ∑ a : A j, if accept j a then value (j+1) (next j G a) else 0) k h F := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    conv_lhs => rw [fourVariableChronologicalSum]
    conv_rhs => rw [fourVariableChronologicalSum]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]

private theorem fourVariableChronologicalSum_eq_histories {A : ℕ → Type*} [∀ k, Fintype (A k)] {M : Type*}
    [AddCommMonoid M] {S : ℕ → Type*} (next : ∀ k, S k → A k → S (k+1)) (accept : ∀ k, A k → Prop)
    (value : ∀ k, S k → M) (h : ℕ) (F : S 0) :
    fourVariableChronologicalSum next accept value 0 h F =
      ∑ t : ∀ i : Fin h, A i.val, if ∀ j : Fin h, accept j.val (t j) then value h (fourVariableChronologicalPath next F h t) else 0 := by
  induction h generalizing value with
  | zero => simp [fourVariableChronologicalSum,fourVariableChronologicalPath]
  | succ h ih =>
    rw [fourVariableChronologicalSum_last,ih]
    let Tape := ∀ j : Fin h, A j.val
    let E := (Equiv.prodComm Tape (A h)).trans (Fin.snocEquiv (fun i : Fin (h+1) => A i.val))
    rw [← E.sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    have hInit (a : A h) : (fun i : Fin h => E (t,a) i.castSucc) = t := by
      funext i
      change Fin.snoc (α := fun j : Fin (h+1) => A j.val) t a i.castSucc = t i
      exact Fin.snoc_castSucc _ _ _
    have hLast (a : A h) : E (t,a) (Fin.last h) = a := by
      change Fin.snoc (α := fun j : Fin (h+1) => A j.val) t a (Fin.last h) = a
      exact Fin.snoc_last _ _
    have hAccept (a : A h) : (∀ j : Fin (h+1), accept j.val (E (t,a) j)) ↔
        (∀ j : Fin h, accept j.val (t j)) ∧ accept h a := by
      constructor
      · intro ha
        exact ⟨fun i => congrFun (hInit a) i ▸ ha i.castSucc, hLast a ▸ ha (Fin.last h)⟩
      · rintro ⟨hT,hA⟩ j
        exact Fin.lastCases ((hLast a).symm ▸ hA) (fun i => (congrFun (hInit a) i).symm ▸ hT i) j
    have hPath (a : A h) : fourVariableChronologicalPath next F (h+1) (E (t,a)) =
        next h (fourVariableChronologicalPath next F h t) a := by
      rw [fourVariableChronologicalPath,hInit,hLast]
    simp only [hAccept,hPath]
    by_cases ht : ∀ j : Fin h, accept j.val (t j)
    · rw [if_pos ht]
      exact Finset.sum_congr rfl (fun a _ => if_congr (and_iff_right ht).symm rfl rfl)
    · have hNo (a : A h) : ¬ ((∀ j : Fin h, accept j.val (t j)) ∧ accept h a) := fun h => ht h.1
      simp only [if_neg ht,if_neg (hNo _),Finset.sum_const_zero]

/-- Expose the complete paired native Pauli and clear paths even when
the original Four roster changes the packet width between jobs. -/
theorem nativeFourFramedSuffix_complete_variableHistories {n : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (Word m k))
    (outer : ∀ k, Matrix (Qubits n) (C k) ℂ → S k → Key m k → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → Key m k → Word m k → S (k+1)) (finish : ∀ k, S k → C k → ℂ)
    (N : ℕ) (G : Matrix (Qubits n) (C 0) ℂ) (F : S 0) :
    let next (k : ℕ) (X : Matrix (Qubits n) (C k) ℂ × S k) (p : Key m k × Word m k) :=
      (outer k X.1 X.2 p.1,clear k X.2 p.1 p.2)
    nativeFourFramedSuffix m accept outer clear finish 0 N G F =
      ∑ q : ∀ i : Fin N, Key m i.val, ∑ y : ∀ i : Fin N, Word m i.val,
        if ∀ j : Fin N, y j ∈ accept j.val then
          let X := fourVariableChronologicalPath next (G,F) N (fun i => (q i,y i))
          amplitudeDensity (X.1 *ᵥ finish N X.2)
        else 0 := by
  intro next
  let allowed (k : ℕ) (p : Key m k × Word m k) := p.2 ∈ accept k
  let value (k : ℕ) (X : Matrix (Qubits n) (C k) ℂ × S k) := amplitudeDensity (X.1 *ᵥ finish k X.2)
  have hSum (k h : ℕ) (A : Matrix (Qubits n) (C k) ℂ) (ψ : S k) :
      nativeFourFramedSuffix m accept outer clear finish k h A ψ =
        fourVariableChronologicalSum next allowed value k h (A,ψ) := by
    induction h generalizing k with
    | zero => rfl
    | succ h ih =>
      rw [nativeFourFramedSuffix,fourVariableChronologicalSum]
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      simp only [next,allowed,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact Finset.sum_congr rfl (fun y _ => ih (k+1) (outer k A ψ q) (clear k ψ q y))
  rw [hSum,fourVariableChronologicalSum_eq_histories]
  let E : ((∀ i : Fin N, Key m i.val) × (∀ i : Fin N, Word m i.val)) ≃ (∀ i : Fin N, Key m i.val × Word m i.val) :=
    { toFun := fun q i => (q.1 i,q.2 i)
      invFun := fun t => (fun i => (t i).1,fun i => (t i).2)
      left_inv := fun _ => rfl
      right_inv := fun t => funext (fun i => Prod.eta (t i)) }
  rw [← E.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : ∀ j : Fin N, y j ∈ accept j.val
  · simp only [E,Equiv.coe_fn_mk,allowed,value,if_pos h]
  · simp only [E,Equiv.coe_fn_mk,allowed,value,if_neg h]

end QSampVerif.Distillation
