import Definitions.Def_QSampVerif_CorrectWithin

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators

noncomputable section

/-- Ordered report padding is an embedding of the exact ciphertext outcomes. -/
def paddedOutcome {m reports : ℕ} (hFit : m ≤ reports) : Qubits m ↪ Qubits reports where
  toFun := fun a i => if h : i.val < m then a ⟨i.val, h⟩ else false
  inj' := by
    intro a b hab
    funext i
    have h := congrFun hab (Fin.castLEEmb hFit i)
    change (if hm : i.val < m then a ⟨i.val, hm⟩ else false) =
      (if hm : i.val < m then b ⟨i.val, hm⟩ else false) at h
    simpa only [dif_pos i.isLt, Fin.eta] using h

theorem paddedOutcome_take {m reports : ℕ} (hFit : m ≤ reports) (a : Qubits m) :
    (List.ofFn (paddedOutcome hFit a)).take m = List.ofFn a := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hFit]
  · intro i hi hj
    have h : i < m := by simpa using hj
    simp only [List.getElem_take, List.getElem_ofFn]
    change (if hm : i < m then a ⟨i, hm⟩ else false) = a ⟨i, h⟩
    rw [dif_pos h]

/-- Measuring the copy of the Eval report on a padded ciphertext bank induces
this projection on the original joint Eval and reference vector. -/
def paddedProject {reports r : ℕ} (E : EvalCircuit) (hFit : E.outW.length ≤ reports)
    (a : Qubits reports) (φ : JVec E.N r) : JVec E.N r :=
  fun p => if paddedOutcome hFit (fun i => p.1 (E.outW.get i)) = a then φ p else 0

theorem paddedProject_on_image {reports r : ℕ} (E : EvalCircuit) (hFit : E.outW.length ≤ reports)
    (a : Qubits E.outW.length) (φ : JVec E.N r) :
    paddedProject E hFit (paddedOutcome hFit a) φ = jproject E.outW a φ := by
  funext p
  apply if_congr ?_ rfl rfl
  exact (paddedOutcome hFit).injective.eq_iff.trans funext_iff

theorem paddedProject_outside {reports r : ℕ} (E : EvalCircuit) (hFit : E.outW.length ≤ reports)
    (a : Qubits reports) (φ : JVec E.N r) (ha : a ∉ Set.range (paddedOutcome hFit)) :
    paddedProject E hFit a φ = 0 := by
  funext p
  have h : paddedOutcome hFit (fun i => p.1 (E.outW.get i)) ≠ a := fun h => ha ⟨_, h⟩
  exact if_neg h

/-- Removing the fixed zero suffix before decryption exactly preserves each
test on the classical label and retained reference. -/
theorem padded_reference_test {reports r : ℕ} (E : EvalCircuit) (hFit : E.outW.length ≤ reports)
    (φ : JVec E.N r) (M : Str → Matrix (Qubits r) (Qubits r) ℂ) :
    (∑ a : Qubits reports,
      expR (paddedProject E hFit a φ) (M ((List.ofFn a).take E.outW.length))) =
    ∑ a : Qubits E.outW.length, expR (jproject E.outW a φ) (M (List.ofFn a)) := by
  classical
  let F (a : Qubits reports) := expR (paddedProject E hFit a φ) (M ((List.ofFn a).take E.outW.length))
  let image := Finset.univ.map (paddedOutcome hFit)
  change ∑ a, F a = _
  have hSum : (∑ a ∈ image, F a) = ∑ a, F a := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro a _ ha
    have hOutside : a ∉ Set.range (paddedOutcome hFit) := by
      rintro ⟨u, rfl⟩
      exact ha (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩)
    change expR (paddedProject E hFit a φ) _ = 0
    rw [paddedProject_outside E hFit a φ hOutside]
    simp [expR]
  rw [← hSum]
  change (∑ a ∈ Finset.univ.map (paddedOutcome hFit), F a) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  change expR (paddedProject E hFit (paddedOutcome hFit a) φ)
    (M ((List.ofFn (paddedOutcome hFit a)).take E.outW.length)) = _
  rw [paddedProject_on_image, paddedOutcome_take]

/-- Specialize the padding identity to the exact correctness test of a scheme. -/
theorem padded_evalTest {reports k r : ℕ} (S : QFHEScheme) (E : EvalCircuit)
    (hFit : E.outW.length ≤ reports) (ψ : JVec k r) (sk : Str)
    (M : Str → Matrix (Qubits r) (Qubits r) ℂ) :
    (∑ a : Qubits reports,
      expR (paddedProject E hFit a (liftRun E.circ (initEval E k ψ)))
        (M (S.dec sk ((List.ofFn a).take E.outW.length)))) =
    evalTest S E k ψ sk M :=
  padded_reference_test E hFit _ (M ∘ S.dec sk)

end

end QSampVerif.HonestSourceEval
