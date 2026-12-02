import Theorems.Lem_QSampVerif_DistillationKeys
import Theorems.Lem_QSampVerif_TrapCodeReportAggregation
import Mathlib.Analysis.Matrix.Order

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Measured (n : ℕ) := Fin 3 → Word n

private theorem binaryWalsh_preserves_weight {n : ℕ} (ψ : Word n → ℂ) :
    (∑ y, ‖binaryWalsh ψ y‖ ^ 2) = ∑ y, ‖ψ y‖ ^ 2 := by
  have hScale : TrapCode.plusTrapScale (Fin n) = plusTrapAmplitude n := by
    simp [TrapCode.plusTrapScale, plusTrapAmplitude]
  have h := TrapCode.fourier_preserves_weight (ι := Fin n) (Ref := Unit) (fun y _ => ψ y) ()
  simpa only [TrapCode.fourier, binaryWalsh, hScale] using h

private def measuredEquiv (n : ℕ) : Word n × (Word n × Word n) ≃ Measured n where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, (v 1, v 2))
  left_inv _ := rfl
  right_inv v := by funext j; fin_cases j <;> rfl

private def copiesEquiv (n : ℕ) : Word n × Measured n ≃ Copies n where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, fun j => v j.succ)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext j
      simp
  right_inv v := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

private theorem update_middle {n : ℕ} (a b c y : Word n) :
    Function.update (![a, b, c] : Measured n) 1 y = ![a, y, c] := by
  funext j
  fin_cases j <;> simp [Function.update, Fin.isValue]

private theorem rotate_middle_weight {n : ℕ} (ψ : Copies n → ℂ) (u : Word n) :
    (∑ v : Measured n, ‖binaryWalsh (fun y => ψ (Fin.cons u (Function.update v 1 y))) (v 1)‖ ^ 2) =
      ∑ v : Measured n, ‖ψ (Fin.cons u v)‖ ^ 2 := by
  simp_rw [← Equiv.sum_comp (measuredEquiv n)]
  simp only [Fintype.sum_prod_type]
  have hMid (p : Word n) :
      (∑ b : Word n, ∑ c : Word n,
        ‖binaryWalsh (fun y => ψ (Fin.cons u (Function.update
          (measuredEquiv n (p, b, c)) 1 y))) ((measuredEquiv n (p, b, c)) 1)‖ ^ 2) =
      ∑ b : Word n, ∑ c : Word n, ‖ψ (Fin.cons u (measuredEquiv n (p, b, c)))‖ ^ 2 := by
    have hFun (b c : Word n) :
        (fun y => ψ (Fin.cons u (Function.update (measuredEquiv n (p, b, c)) 1 y))) =
          fun y => ψ (Fin.cons u (measuredEquiv n (p, y, c))) := by
      funext y
      exact congrArg (fun v => ψ (Fin.cons u v)) (update_middle p b c y)
    have hParam (b c : Word n) : (measuredEquiv n (p, b, c)) 1 = b := rfl
    simp only [hFun, hParam]
    rw [Finset.sum_comm]
    calc
      _ = ∑ c : Word n, ∑ b : Word n, ‖ψ (Fin.cons u (measuredEquiv n (p, b, c)))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro c _
        exact binaryWalsh_preserves_weight (fun y => ψ (Fin.cons u (measuredEquiv n (p, y, c))))
      _ = _ := Finset.sum_comm
  exact Finset.sum_congr rfl fun p _ => hMid p

private theorem acceptedPhysicalCSS_weight_le {n : ℕ} (V : AddSubgroup (Word n)) (ψ : Copies n → ℂ) :
    (∑ u : Word n, ∑ v : Measured n, ‖acceptedPhysicalCSS V ψ u v‖ ^ 2) ≤
      ∑ x : Copies n, ‖ψ x‖ ^ 2 := by
  classical
  have he : (∑ x : Copies n, ‖ψ x‖ ^ 2) = ∑ u : Word n, ∑ v : Measured n, ‖ψ (Fin.cons u v)‖ ^ 2 := by
    rw [← Equiv.sum_comp (copiesEquiv n), Fintype.sum_prod_type]
    rfl
  rw [he]
  apply Finset.sum_le_sum
  intro u _
  rw [← rotate_middle_weight ψ u]
  apply Finset.sum_le_sum
  intro v _
  unfold acceptedPhysicalCSS
  split
  · exact le_rfl
  · simp

private theorem norm_sign (t : ZMod 2) : ‖PauliBinary.sign t‖ = 1 := by
  obtain h | h := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) t
  all_goals simp [h]

private theorem pauliCopies_weight {n : ℕ} (a z : Copies n) (ψ : Copies n → ℂ) :
    (∑ x, ‖pauliCopies a z ψ x‖ ^ 2) = ∑ x, ‖ψ x‖ ^ 2 := by
  simp only [pauliCopies, norm_mul, norm_prod, norm_sign, Finset.prod_const_one, one_mul]
  exact Equiv.sum_comp (Equiv.addRight a) (fun x : Copies n => ‖ψ x‖ ^ 2)

theorem cssWithPauli_weight {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (a z : Word n) :
    (∑ x, ‖cssWithPauli V s a z x‖ ^ 2) = ∑ x, ‖cssAmplitudes V s x‖ ^ 2 := by
  simp only [cssWithPauli, norm_mul, norm_sign, one_mul]
  exact Equiv.sum_comp (Equiv.addRight a) (fun x : Word n => ‖cssAmplitudes V s x‖ ^ 2)

/-- The physical accepted node is contractive on arbitrary joint four-copy amplitudes. -/
theorem physicalCSS_node_weight_le {n : ℕ} (V : AddSubgroup (Word n)) (ψ : Copies n → ℂ)
    (qx qz : Copies n) :
    (∑ u : Word n, ∑ v : Measured n,
      ‖acceptedPhysicalCSS V (pauliCopies qx qz (ψ ∘ transversalBackward)) u v‖ ^ 2) ≤
        ∑ x : Copies n, ‖ψ x‖ ^ 2 := by
  have h := acceptedPhysicalCSS_weight_le V (pauliCopies qx qz (ψ ∘ transversalBackward))
  rw [pauliCopies_weight] at h
  change _ ≤ ∑ x : Copies n, ‖ψ (transversalBackward x)‖ ^ 2 at h
  rwa [sum_transversalBackward (fun x => ‖ψ x‖ ^ 2)] at h

private theorem oneFaultInput_weight {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (i : Fin 4)
    (bad : Word n → ℂ) (h : (∑ x, ‖cssAmplitudes V s x‖ ^ 2) = 1) :
    (∑ x : Copies n, ‖oneFaultInput V s i bad x‖ ^ 2) = ∑ x, ‖bad x‖ ^ 2 := by
  simp only [oneFaultInput, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun j x =>
    ‖if j = i then bad x else cssAmplitudes V s x‖ ^ 2)]
  have hev (j : Fin 4) :
      (∑ x, ‖if j = i then bad x else cssAmplitudes V s x‖ ^ 2) =
        if j = i then (∑ x, ‖bad x‖ ^ 2) else 1 := by
    by_cases hj : j = i <;> simp [hj, h]
  simp_rw [hev]
  exact Fintype.prod_ite_eq' i (fun _ => ∑ x, ‖bad x‖ ^ 2)

/-- The measured residual is a trace-nonincreasing branch on one arbitrary faulty input.
Every measured outcome is included in the bound after its coherent amplitude is formed. -/
theorem physicalCSS_oneBad_mass {n : ℕ} (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : (∑ x, ‖cssAmplitudes V s x‖ ^ 2) = 1) (i : Fin 4) (bad : Word n → ℂ)
    (qx qz : Copies n) (hx : qx 0 = 0) (hz : qz 0 = 0) :
    let r := replacementLabels i qx qz
    let branch := acceptedPhysicalCSS V (pauliCopies qx qz (oneFaultInput V s i bad ∘ transversalBackward))
    ∃ measured : Measured n → ℂ,
      (∀ u v, branch u v = cssWithPauli V s r.1 r.2 u * measured v) ∧
      (∑ v, ‖measured v‖ ^ 2) ≤ ∑ x, ‖bad x‖ ^ 2 := by
  dsimp only
  let r := replacementLabels i qx qz
  let branch := acceptedPhysicalCSS V (pauliCopies qx qz (oneFaultInput V s i bad ∘ transversalBackward))
  obtain ⟨measured, hMeas⟩ := physicalCSS_oneBad V s hs i bad qx qz hx hz
  refine ⟨measured, hMeas, ?_⟩
  have hWeight : (∑ u : Word n, ∑ v : Measured n, ‖branch u v‖ ^ 2) = ∑ v, ‖measured v‖ ^ 2 := by
    simp only [branch, hMeas, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, cssWithPauli_weight,
      hNorm, one_mul]
  have hBound := acceptedPhysicalCSS_weight_le V (pauliCopies qx qz
    (oneFaultInput V s i bad ∘ transversalBackward))
  change (∑ u : Word n, ∑ v : Measured n, ‖branch u v‖ ^ 2) ≤ _ at hBound
  rw [hWeight, pauliCopies_weight] at hBound
  change _ ≤ ∑ x : Copies n, ‖oneFaultInput V s i bad (transversalBackward x)‖ ^ 2 at hBound
  rwa [sum_transversalBackward (fun x => ‖oneFaultInput V s i bad x‖ ^ 2),
    oneFaultInput_weight V s i bad hNorm] at hBound

open scoped Matrix MatrixOrder ComplexOrder

/-- A correlated inner family retains its joint budget when the accepted one-bad block
is removed. The same effect on untouched copies is used for every report refinement. -/
theorem physicalCSS_oneBad_spectators {n : ℕ} {α A B : Type*} [Fintype α] [Fintype A] [Fintype B]
    [DecidableEq A] (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : (∑ x, ‖cssAmplitudes V s x‖ ^ 2) = 1) (i : Fin 4)
    (bad : α → Word n → ℂ) (C : α → Matrix B A ℂ)
    (qx qz : Copies n) (hx : qx 0 = 0) (hz : qz 0 = 0)
    (hBudget : (∑ a, (∑ x, ‖bad a x‖ ^ 2) • ((C a)ᴴ * C a)) ≤ 1) :
    let r := replacementLabels i qx qz
    let branch := fun a =>
      acceptedPhysicalCSS V (pauliCopies qx qz (oneFaultInput V s i (bad a) ∘ transversalBackward))
    ∃ measured : α → Measured n → ℂ,
      (∀ a u v, branch a u v = cssWithPauli V s r.1 r.2 u * measured a v) ∧
      (∑ a, ∑ v, ‖measured a v‖ ^ 2 • ((C a)ᴴ * C a)) ≤ 1 := by
  dsimp only
  choose measured hFact hWeight using fun a : α =>
    physicalCSS_oneBad_mass V s hs hNorm i (bad a) qx qz hx hz
  refine ⟨measured, hFact, ?_⟩
  simp only [← Finset.sum_smul]
  refine (Finset.sum_le_sum fun a _ => ?_).trans hBudget
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact (Matrix.posSemidef_conjTranspose_mul_self (C a)).smul (sub_nonneg.mpr (hWeight a))

end QSampVerif.Distillation
