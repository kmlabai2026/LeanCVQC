import Theorems.Lem_QSampVerif_NativeSourcePolarizationRelease
import Theorems.Lem_QSampVerif_NativeLiteralMatch

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeLiteralMatch
open scoped Classical

/-- A phase arm accepts on a zero postselection control and a true
saved marker. The original score, Bell and output bits are checked
on the same unnormalized branch. -/
def nativeSourcePhaseGuardPattern {n k : ℕ} (control outcome : Fin k → Fin n)
    (other : List (Fin n × Bool)) : List (Fin n × Bool) :=
  (List.ofFn (fun i => (control i,false)) ++ List.ofFn (fun i => (outcome i,true))) ++ other

private def phaseGuardBasis {n : ℕ} (L : Layout n) (x : Qubits n) : Qubits n :=
  Function.update x L.target (xor (x L.target) (patternMatches L x))

private theorem phaseGuardBasis_pattern {n : ℕ} (L : Layout n) (x : Qubits n) :
    patternMatches L (phaseGuardBasis L x) = patternMatches L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches,List.all_eq_true,beq_iff_eq]
  have ht (q : Fin n × Bool) (hq : q ∈ L.pattern) : phaseGuardBasis L x q.1 = x q.1 :=
    Function.update_of_ne (L.pattern_ne_target q hq) _ _
  constructor <;> intro h q hq <;> simpa only [ht q hq] using h q hq

private theorem phaseGuardBasis_involution {n : ℕ} (L : Layout n) :
    Function.Involutive (phaseGuardBasis L) := by
  intro x
  change Function.update (phaseGuardBasis L x) L.target
    (xor (phaseGuardBasis L x L.target) (patternMatches L (phaseGuardBasis L x))) = x
  rw [phaseGuardBasis_pattern L x]
  simp only [phaseGuardBasis,Function.update_self,Function.update_idem]
  rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false,Function.update_eq_self]

/-- A single native literal decision reads the simultaneous successful
phase outcomes and verifier verdicts. Its probability is exactly the
original unnormalized mass on the accepted fibers. -/
theorem nativeSourcePhaseGuard_readout {n k : ℕ} (L : Layout n) (control outcome : Fin k → Fin n)
    (other : List (Fin n × Bool)) (hPattern : L.pattern = nativeSourcePhaseGuardPattern control outcome other)
    (ψ : QState n) (hClean : ∀ x, dirty L x → ψ x = 0) (hTarget : ∀ x, x L.target = true → ψ x = 0) :
    (∑ x : Qubits n, if x L.target then ‖runLayered (circuit L) ψ x‖^2 else 0) =
      ∑ x : Qubits n, if (∀ i, x (control i) = false ∧ x (outcome i) = true) ∧
        (∀ a ∈ other, x a.1 = a.2) then ‖ψ x‖^2 else 0 := by
  let action := phaseGuardBasis L
  have hInv : Function.Involutive action := phaseGuardBasis_involution L
  let e : Qubits n ≃ Qubits n := ⟨action,action,hInv,hInv⟩
  rw [← e.sum_comp (fun x => if x L.target then ‖runLayered (circuit L) ψ x‖^2 else 0)]
  apply Finset.sum_congr rfl
  intro x _
  change (if (action x) L.target then ‖runLayered (circuit L) ψ (action x)‖^2 else 0) = _
  have hWire : action x L.target = xor (x L.target) (patternMatches L x) := Function.update_self _ _ _
  rw [run_circuit L ψ hClean (action x)]
  have hArg : Function.update (action x) L.target (xor (action x L.target) (patternMatches L (action x))) = x := hInv x
  rw [hArg,hWire]
  have hx : patternMatches L x = true ↔ (∀ i, x (control i) = false ∧ x (outcome i) = true) ∧
      (∀ a ∈ other, x a.1 = a.2) := by
    have hAll (f : Fin k → Fin n × Bool) :
        ((List.ofFn f).all fun t => x t.1 == t.2) = true ↔ ∀ i, x (f i).1 = (f i).2 := by
      simp only [List.all_eq_true,beq_iff_eq]
      constructor
      · intro h i
        exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      · intro h t ht
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
        exact h i
    simp only [patternMatches,hPattern,nativeSourcePhaseGuardPattern,List.all_append,Bool.and_eq_true,hAll,List.all_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨fun i => ⟨a i,b i⟩,c⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨fun i => (a i).1,fun i => (a i).2⟩,b⟩
  by_cases ht : x L.target = true
  · simp only [hTarget x ht,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),ite_self]
  · have hf : x L.target = false := Bool.eq_false_of_not_eq_true ht
    rw [hf,Bool.false_xor]
    exact if_congr hx rfl rfl

/-- The full readout has linear size in the number of stored phase
outcomes and original verifier predicates. -/
theorem nativeSourcePhaseGuard_size {n k : ℕ} (L : Layout n) (control outcome : Fin k → Fin n)
    (other : List (Fin n × Bool)) (hPattern : L.pattern = nativeSourcePhaseGuardPattern control outcome other) :
    numInstr (circuit L) ≤ 2+35*(126*(2*k+other.length+1)+92) := by
  have h := circuit_numInstr_le L
  simp only [hPattern,nativeSourcePhaseGuardPattern,List.length_append,List.length_ofFn,two_mul] at h ⊢
  exact h

end QSampVerif.HNTest.NativeLabel
