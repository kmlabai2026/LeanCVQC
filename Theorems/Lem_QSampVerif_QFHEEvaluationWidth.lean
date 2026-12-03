import Definitions.Def_QSampVerif_CorrectWithin
import Theorems.Lem_QSampVerif_NativePacketTransfer

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix ComplexOrder

private theorem expR_identity {n r : ℕ} (φ : JVec n r) :
    expR φ 1 = ∑ x : Qubits n, ∑ u : Qubits r, ‖φ (x, u)‖ ^ 2 := by
  unfold expR
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single u]
  · have hu : (1 : Matrix (Qubits r) (Qubits r) ℂ) u u = 1 := Matrix.one_apply_eq u
    rw [hu, mul_one, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  · intro v _ hv
    simp [Matrix.one_apply_ne hv.symm]
  · simp

private theorem traced_branch_sum {n : ℕ} (circ : Layered n) (w : List (Fin n)) (ψ : QState n) :
    (∑ a : Qubits w.length, expR (jproject w a (liftRun (r := 0) circ (fun p => ψ p.1))) 1) = bornWeight ψ := by
  have hSum (f : ℝ) : (∑ _ : Qubits 0, f) = f := by simp
  calc
    _ = ∑ a : Qubits w.length, bornWeight (project w a (runLayered circ ψ)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [expR_identity]
      exact Finset.sum_congr rfl fun x _ => hSum (‖project w a (runLayered circ ψ) x‖ ^ 2)
    _ = bornWeight (runLayered circ ψ) := bornWeight_sum_project _ _
    _ = _ := runLayered_preserves_born_weight _ _

private def zeroAux (k : ℕ) : Qubits k × Qubits 0 → ℂ := fun p => zeroState k p.1

private theorem zeroAux_norm (k : ℕ) : (∑ p, ‖zeroAux k p‖ ^ 2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [zeroAux, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    pow_zero, one_nsmul]
  exact bornWeight_zeroState _

private theorem initIdeal_zeroAux (C : COCircuit) (h : C.Valid) (x : Str) :
    initIdeal C x (zeroAux C.k) = fun p => basisAmplitudes (xmask C.inW x) p.1 := by
  classical
  funext p
  let w := p.1
  let aux : Qubits C.k := fun j => w ⟨j.val, lt_of_lt_of_le j.isLt h.1⟩
  let supplied := (∀ j : Fin C.inW.length, w (C.inW.get j) = x.getD j.val false)
  let blank := (∀ i : Fin C.N, C.k ≤ i.val → i ∉ C.inW → w i = false)
  have hEq : w = xmask C.inW x ↔ (supplied ∧ blank) ∧ aux = (fun _ => false) := by
    constructor
    · intro he
      refine ⟨⟨fun j => (congrFun he _).trans (loadMask_at _ h.2.1 _ _), ?_⟩, ?_⟩
      · intro i hi hn
        exact (congrFun he i).trans (loadMask_off _ _ _ (fun ⟨j, hj⟩ => hn (hj ▸ List.get_mem C.inW j)))
      · funext j
        let i : Fin C.N := ⟨j.val, lt_of_lt_of_le j.isLt h.1⟩
        exact (congrFun he i).trans (loadMask_off _ _ _ (fun ⟨l, hl⟩ => by
          have hn := h.2.2.1 i (hl ▸ List.get_mem C.inW l)
          have hj := j.isLt
          change C.k ≤ j.val at hn
          omega))
    · rintro ⟨⟨hIn, hBlank⟩, hAux⟩
      funext i
      by_cases hReg : ∃ j, C.inW.get j = i
      · obtain ⟨j, rfl⟩ := hReg
        exact (hIn j).trans (loadMask_at _ h.2.1 _ _).symm
      · rw [loadMask_off _ _ _ hReg]
        by_cases hi : i.val < C.k
        · exact congrFun hAux ⟨i.val, hi⟩
        · exact hBlank i (Nat.le_of_not_gt hi) (fun hm => hReg (List.mem_iff_get.mp hm))
  simp only [initIdeal, dif_pos h.1, zeroAux, zeroState, basisAmplitudes]
  change (if supplied ∧ blank then if aux = (fun _ => false) then (1 : ℂ) else 0 else 0) = _
  simp only [show p.1 = w by rfl, hEq]
  by_cases hs : supplied ∧ blank <;> by_cases ha : aux = (fun _ => false) <;> simp [hs, ha]

private theorem initEval_zeroAux (E : EvalCircuit) (k : ℕ) :
    initEval E k (zeroAux k) = fun p => if k ≤ E.N then zeroState E.N p.1 else 0 := by
  funext p
  by_cases hk : k ≤ E.N
  · let aux : Qubits k := fun j => p.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
    let blank := ∀ i : Fin E.N, k ≤ i.val → p.1 i = false
    have hEq : p.1 = (fun _ => false) ↔ blank ∧ aux = (fun _ => false) := by
      constructor
      · intro h
        exact ⟨fun i _ => congrFun h i, funext fun j => congrFun h _⟩
      · rintro ⟨hb, ha⟩
        funext i
        by_cases hi : i.val < k
        · exact congrFun ha ⟨i.val, hi⟩
        · exact hb i (Nat.le_of_not_gt hi)
    simp only [initEval, dif_pos hk, if_pos hk, zeroAux, zeroState]
    change (if blank then if aux = (fun _ => false) then (1 : ℂ) else 0 else 0) = _
    simp only [hEq]
    by_cases hb : blank <;> by_cases ha : aux = (fun _ => false) <;> simp [hb, ha]
  · simp [initEval, hk]

private theorem ideal_test_mass (C : COCircuit) (h : C.Valid) (x : Str) :
    idealTest C x (zeroAux C.k) (fun _ => 1) = 1 := by
  unfold idealTest
  rw [initIdeal_zeroAux C h x, traced_branch_sum]
  unfold bornWeight
  rw [Finset.sum_eq_single (xmask C.inW x)]
  · simp [basisAmplitudes]
  · intro y _ hy
    simp [basisAmplitudes, hy]
  · simp

private theorem eval_test_mass (S : QFHEScheme) (E : EvalCircuit) (k : ℕ) (sk : Str) :
    evalTest S E k (zeroAux k) sk (fun _ => 1) = if k ≤ E.N then 1 else 0 := by
  unfold evalTest
  rw [initEval_zeroAux]
  by_cases hk : k ≤ E.N
  · simp only [if_pos hk]
    rw [traced_branch_sum, bornWeight_zeroState]
  · simp only [if_neg hk]
    exact (traced_branch_sum E.circ E.outW (fun _ => 0)).trans (by simp [bornWeight])

/-- A QFHE evaluator with too few wires contributes at most the correctness
error in total over key generation and encryption. The identity effect reads
only the lost mass from such branches. -/
theorem QFHEScheme.CorrectWithin.undersized_probability_le {S : QFHEScheme} {κ L : ℕ} {σ ε : ℝ}
    (hS : S.CorrectWithin κ L σ ε) (C : COCircuit) (hC : C.Valid) (hDepth : depth C.circ ≤ L)
    (hSize : (C.size : ℝ) ≤ σ) (x : Str) (hLen : x.length = C.inW.length) :
    ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
      ((2 : ℝ) ^ S.encCoins κ x.length)⁻¹ * ∑ e : Qubits (S.encCoins κ x.length),
        (if (S.eval (S.gen κ L (List.ofFn g)).2 C.code
            (S.enc κ (S.gen κ L (List.ofFn g)).1 x (List.ofFn e))).N < C.k then 1 else 0) ≤ ε := by
  have h := hS C hC hDepth hSize x hLen 0 (zeroAux C.k) (zeroAux_norm C.k) (fun _ => 1)
    (fun _ => ⟨Matrix.PosSemidef.one, by simpa only [sub_self] using Matrix.PosSemidef.zero⟩)
  rw [ideal_test_mass C hC x] at h
  have hMass := (abs_le.mp h).1
  unfold QFHEScheme.realTest at hMass
  simp only [eval_test_mass] at hMass
  have hNorm (n : ℕ) : ((2 : ℝ) ^ n)⁻¹ * ∑ _ : Qubits n, (1 : ℝ) = 1 := by
    simp [Fintype.card_fin]
  have hTotal : ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
      ((2 : ℝ) ^ S.encCoins κ x.length)⁻¹ * ∑ e : Qubits (S.encCoins κ x.length), (1 : ℝ) = 1 := by
    simp only [hNorm]
  have hIdentity (N : ℕ) : (if N < C.k then (1 : ℝ) else 0) = 1 - (if C.k ≤ N then 1 else 0) := by
    by_cases hk : C.k ≤ N <;> simp [hk, not_lt_of_ge, Nat.lt_of_not_ge]
  simp only [hIdentity, Finset.sum_sub_distrib, mul_sub] at hTotal ⊢
  linarith

end QSampVerif
