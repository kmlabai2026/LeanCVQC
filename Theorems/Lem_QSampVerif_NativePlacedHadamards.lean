import Theorems.Lem_QSampVerif_TriorthogonalNativeClifford

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators

private def qubitsConsEquiv (n : ℕ) : Bool × Qubits n ≃ Qubits (n+1) where
  toFun a := Fin.cons a.1 a.2
  invFun x := (x 0,Fin.tail x)
  left_inv a := by cases a; simp
  right_inv x := by
    funext i
    cases i using Fin.cases <;> simp [Fin.tail]

private def headOmitted {n ambient : ℕ} (e : Fin (n+1) ↪ Fin ambient) : Fin n ↪ Fin ambient :=
  ⟨fun i => e i.succ,fun _ _ h => Fin.succ_inj.mp (e.injective h)⟩

private theorem replaceTail_head {n ambient : ℕ} (e : Fin (n+1) ↪ Fin ambient) (x : Qubits ambient) (b : Qubits n) :
    Steane.replaceBits (headOmitted e) x b (e 0) = x (e 0) :=
  Steane.replaceBits_outside _ _ _ _ (fun ⟨i,h⟩ => Fin.succ_ne_zero i (e.injective h))

private theorem replaceHeadTail {n ambient : ℕ} (e : Fin (n+1) ↪ Fin ambient) (x : Qubits ambient)
    (h : Bool) (b : Qubits n) :
    Function.update (Steane.replaceBits (headOmitted e) x b) (e 0) h = Steane.replaceBits e x (Fin.cons h b) := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hj
    cases i using Fin.cases with
    | zero => rw [Function.update_self,Steane.replaceBits_inside,Fin.cons_zero]
    | succ i =>
      rw [Function.update_of_ne (fun he => Fin.succ_ne_zero i (e.injective he)),Steane.replaceBits_inside,Fin.cons_succ]
      exact Steane.replaceBits_inside (headOmitted e) x b i
  · rw [Function.update_of_ne (fun h => hj ⟨0,h.symm⟩),Steane.replaceBits_outside e _ _ _ hj]
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i,h⟩ => hj ⟨i.succ,h⟩)

/-- Selected Hadamards act by the full product kernel on those wires,
retaining the identical ambient basis indices everywhere else. -/
theorem runPlacedHadamards {n ambient : ℕ} (e : Fin n ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) :
    runLayered (List.ofFn fun i : Fin n => [Instr.h (e i)]) ψ x =
      ∑ b : Qubits n, (∏ i, hMat (x (e i)) (b i)) * ψ (Steane.replaceBits e x b) := by
  classical
  induction n generalizing ψ with
  | zero =>
    have h : ∀ b : Qubits 0, Steane.replaceBits e x b = x := by
      intro b
      funext j
      exact Steane.replaceBits_outside e x b j (fun ⟨i,_⟩ => i.elim0)
    simp [runLayered,h]
  | succ n ih =>
    let next := headOmitted e
    have hLayers : (List.ofFn fun i : Fin (n+1) => [Instr.h (e i)]) =
        [Instr.h (e 0)] :: List.ofFn (fun i : Fin n => [Instr.h (next i)]) := by
      rw [List.ofFn_succ]
      rfl
    rw [hLayers]
    change runLayered (List.ofFn fun i : Fin n => [Instr.h (next i)]) (apply1 hMat (e 0) ψ) x = _
    rw [ih next (apply1 hMat (e 0) ψ),← Equiv.sum_comp (qubitsConsEquiv n),Fintype.sum_prod_type]
    simp only [apply1,qubitsConsEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro t _
    change (∏ i : Fin n, hMat (x (e i.succ)) (t i)) *
      (hMat (Steane.replaceBits (headOmitted e) x t (e 0)) h *
        ψ (Function.update (Steane.replaceBits (headOmitted e) x t) (e 0) h)) = _
    rw [replaceTail_head,replaceHeadTail]
    ring

end QSampVerif.TriorthogonalCCZ
