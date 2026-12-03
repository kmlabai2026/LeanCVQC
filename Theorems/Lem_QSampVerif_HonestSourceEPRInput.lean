import Theorems.Lem_QSampVerif_HonestSourceEvalCorrectness
import Definitions.Def_QSampVerif_CorrectWithin

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeEvalProgram
open scoped BigOperators

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The normalized joint vector shared by the source computation and the
verifier-facing reference tests. -/
def sourceEPR (k : ℕ) : Qubits k × Qubits k → ℂ := fun ij =>
  if ij.1 = ij.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k else 0

theorem sourceEPR_normalized (k : ℕ) : ∑ p, ‖sourceEPR k p‖ ^ 2 = 1 := by
  classical
  let amp := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k
  have hNorm : ‖amp‖ ^ 2 = 1 / (2 : ℝ) ^ k := by
    change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k‖ ^ 2 = _
    rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ticketHadamardWord_amplitude_sq k
  rw [Fintype.sum_prod_type]
  have hRow (a : Qubits k) : (∑ b : Qubits k, ‖sourceEPR k (a, b)‖ ^ 2) = 1 / (2 : ℝ) ^ k := by
    have hOne (b : Qubits k) : ‖sourceEPR k (a, b)‖ ^ 2 =
        if b = a then 1 / (2 : ℝ) ^ k else 0 := by
      by_cases h : b = a
      · subst b
        simpa [sourceEPR, amp] using hNorm
      · simp [sourceEPR, h, Ne.symm h]
    simp [hOne]
  simp only [hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

def RoundBounds.evalInput (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) :
    Fin E.N ↪ Fin (d.width A) :=
  (Fin.castLEEmb hFit).trans ((dataWire (d.pipeline.layout A)).trans (d.evalBank A))

theorem RoundBounds.evalInput_aux (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (hAux : d.source.k ≤ E.N) (i : Fin d.source.k) :
    d.evalInput A E hFit (Fin.castLEEmb hAux i) = d.quantumInput A i := by
  apply Fin.ext
  rfl

private theorem evalInput_off_compiler (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (i : Fin E.N) (j : Fin (2 * d.pipeline.cap)) :
    d.compilerInputBank A j ≠ d.evalInput A E hFit i := by
  intro h
  have he := congrArg Fin.val h
  change (Padded.inputWire A d.pipeline.cap d.pipeline.time j).val = d.pipeline.compilerWidth A + i.val at he
  have hj := (Padded.inputWire A d.pipeline.cap d.pipeline.time j).isLt
  change (Padded.inputWire A d.pipeline.cap d.pipeline.time j).val < d.pipeline.compilerWidth A at hj
  omega

private theorem evalInput_off_reference (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (i : Fin E.N) (j : Fin d.source.k) : d.reference A j ≠ d.evalInput A E hFit i :=
  d.reference_off_eval A j _

/-- An Eval-register sector of the prepared prover state is exactly the joint
vector in QFHE correctness, with the reference left untouched. -/
theorem RoundBounds.initialState_evalFiber (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (x : Qubits (d.width A))
    (hOutside : ∀ j, (¬∃ i, d.evalInput A E hFit i = j) → (¬∃ i, d.reference A i = j) →
      x j = d.loadedBasis A packet j) (y : Qubits E.N) :
    d.initialState A packet (Steane.replaceBits (d.evalInput A E hFit) x y) =
      initEval E d.source.k (sourceEPR d.source.k) (y, x ∘ d.reference A) := by
  classical
  let e := d.evalInput A E hFit
  let z := Steane.replaceBits e x y
  have hIn (i : Fin d.source.k) : z (d.quantumInput A i) = y (Fin.castLEEmb hAux i) := by
    rw [← d.evalInput_aux A E hFit hAux]
    exact Steane.replaceBits_inside _ _ _ _
  have hRef (i : Fin d.source.k) : z (d.reference A i) = x (d.reference A i) :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => evalInput_off_reference A d E hFit j i hj.symm)
  have hEq : (∀ i, z (d.quantumInput A i) = z (d.reference A i)) ↔
      (fun i => y (Fin.castLEEmb hAux i)) = x ∘ d.reference A := by
    simp only [funext_iff, Function.comp_apply, hIn, hRef]
  have hLoaded (i : Fin E.N) : d.loadedBasis A packet (e i) = false :=
    d.loadedBasis_outside A packet _ (fun ⟨j, hj⟩ => evalInput_off_compiler A d E hFit i j hj)
  have hTail :
      (∀ j, (¬∃ i, d.quantumInput A i = j) → (¬∃ i, d.reference A i = j) → z j = d.loadedBasis A packet j) ↔
        ∀ i : Fin E.N, d.source.k ≤ i.val → y i = false := by
    constructor
    · intro hz i hi
      have hOut : ¬∃ j, d.quantumInput A j = e i := by
        rintro ⟨j, hj⟩
        rw [← d.evalInput_aux A E hFit hAux] at hj
        have he := congrArg Fin.val (e.injective hj)
        change j.val = i.val at he
        have hJ := j.isLt
        omega
      have h := hz (e i) hOut (fun ⟨j, hj⟩ => evalInput_off_reference A d E hFit i j hj)
      change Steane.replaceBits e x y (e i) = d.loadedBasis A packet (e i) at h
      rwa [Steane.replaceBits_inside, hLoaded] at h
    · intro hy j hIn hRef
      by_cases hJ : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hJ
        have hI : d.source.k ≤ i.val := by
          by_contra ht
          have hLt : i.val < d.source.k := by omega
          let k : Fin d.source.k := ⟨i.val, hLt⟩
          exact hIn ⟨k, (d.evalInput_aux A E hFit hAux k).symm.trans (congrArg e (Fin.ext rfl))⟩
        change Steane.replaceBits e x y (e i) = d.loadedBasis A packet (e i)
        rw [Steane.replaceBits_inside, hLoaded, hy i hI]
      · exact (Steane.replaceBits_outside e x y j hJ).trans (hOutside j hJ hRef)
  change d.initialState A packet z = _
  have hRun := d.run_beforeEval A packet hPacket z
  change d.initialState A packet z = _ at hRun
  have hBoth := and_congr hEq hTail
  refine hRun.trans ((if_congr hBoth rfl rfl).trans ?_)
  unfold initEval sourceEPR
  rw [dif_pos hAux]
  change (if (fun i => y (Fin.castLEEmb hAux i)) = x ∘ d.reference A ∧
    (∀ i : Fin E.N, d.source.k ≤ i.val → y i = false) then _ else (0 : ℂ)) =
      if ∀ i : Fin E.N, d.source.k ≤ i.val → y i = false then _ else 0
  by_cases hTail : ∀ i : Fin E.N, d.source.k ≤ i.val → y i = false
  · rw [if_pos hTail]
    exact if_congr (and_iff_left hTail) rfl rfl
  · simp only [hTail, and_false, if_false]

end

end QSampVerif.HonestSourceEval
