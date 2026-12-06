import Theorems.Lem_QSampVerif_NativePhysicalSignedComposition

set_option autoImplicit false
set_option maxHeartbeats 2800000

namespace QSampVerif

open QAlgorithms
open scoped Classical

/-- An independent finite average of the original verifier readouts
preserves their individual centered bounds with the same weights. -/
theorem nativePhysicalCentered_average_le {I O : Type*} [Fintype I] [Fintype O]
    (target : O → ℂ) (output : I → O → ℂ) (bound : I → ℝ)
    (hBound : ∀ i, acceptedL1 (centerAccepted target (output i)) ≤ bound i) :
    acceptedL1 (centerAccepted target ((Fintype.card I : ℂ)⁻¹ • ∑ i, output i)) ≤
      (Fintype.card I : ℝ)⁻¹ * ∑ i, bound i := by
  have hNorm : ‖(Fintype.card I : ℂ)⁻¹‖ = (Fintype.card I : ℝ)⁻¹ := by
    simp only [norm_inv,Complex.norm_natCast]
  have hSum := fun o : O => norm_sum_le (s := (Finset.univ : Finset I))
    (f := fun i => centerAccepted target (output i) o)
  simp only [map_smul,map_sum,acceptedL1,Pi.smul_apply,norm_smul,hNorm,← Finset.mul_sum,Finset.sum_apply]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ o : O, ∑ i : I, ‖centerAccepted target (output i) o‖ := Finset.sum_le_sum fun o _ => hSum o
    _ = ∑ i : I, ∑ o : O, ‖centerAccepted target (output i) o‖ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hBound i

/-- Combine the actual marked families, majority sectors, Pauli tape
and physical marked replies in their original source fold. -/
theorem nativePhysicalCanonicalMarkedAnswersCentered_le {O : Type*} [Fintype O]
    (K d t J M distance : ℕ) (h : ℝ) (target : O → ℝ)
    (output : (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → O → ℂ)
    (weight : (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → ℝ)
    (hWeight : ∀ (T : Finset (Fin K)), T.card < d →
      ∀ f b q answers, (∑ sign : Bool, weight T f b q answers sign) ≤ (100 : ℝ)^T.card)
    (hOutput : ∀ (T : Finset (Fin K)), T.card < d → ∀ f b q answers sign,
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (output T f b q answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*weight T f b q answers sign) :
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    let Y := ∑ j ∈ Finset.range d, (scale : ℂ) •
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) • ∑ b : Bool, ∑ q : Fin t → Fin 4,
          ∑ answers : ↥T → Qubits 9, ∑ sign : Bool, (if sign then (-1 : ℂ) else 1) • output T f b q answers sign
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Y o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro scale Y
  let label (j : ℕ) (T : Finset (Fin K)) (answer : Fin j → Qubits 9) : ↥T → Qubits 9 :=
    if h : T.card = j then answer ∘ (T.orderIsoOfFin h).symm else fun _ _ => false
  let active (j : ℕ) : Fin j → Bool := fun _ => false
  let phase (j : ℕ) (_T : Finset (Fin K)) (_b : Bool) (_q : Fin t → Fin 4)
      (_truth : Fin j → Bool) (_answers : Fin j → Qubits 9) (sign : Bool) : ℂ := if sign then -1 else 1
  let W j T f b q truth answers sign :=
    if truth = active j then weight T f b q (label j T answers) sign else 0
  let out j T f b q truth answers sign :=
    if truth = active j then output T f b q (label j T answers) sign else 0
  have hW (j : ℕ) (hj : j < d) (T : Finset (Fin K)) (hT : T.card = j) (f : ↥T → SourceDefectFamily)
      (b : Bool) (q : Fin t → Fin 4) (truth : Fin j → Bool) (answers : Fin j → Qubits 9) :
      (∑ sign : Bool, W j T f b q truth answers sign) ≤ (100 : ℝ)^j := by
    by_cases ht : truth = active j
    · simp only [W,if_pos ht]
      exact hT ▸ hWeight T (hT.symm ▸ hj) f b q (label j T answers)
    · simp only [W,if_neg ht,Finset.sum_const_zero]
      positivity
  have hOut (j : ℕ) (hj : j < d) (T : Finset (Fin K)) (hT : T.card = j) (f : ↥T → SourceDefectFamily)
      (b : Bool) (q : Fin t → Fin 4) (truth : Fin j → Bool) (answers : Fin j → Qubits 9) (sign : Bool) :
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (out j T f b q truth answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*W j T f b q truth answers sign := by
    by_cases ht : truth = active j
    · exact (by simpa only [out,W,if_pos ht] using hOutput T (hT.symm ▸ hj) f b q (label j T answers) sign)
    · simp only [out,W,if_neg ht,map_zero,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,mul_zero,le_refl]
  have hBound := nativePhysicalCanonicalCentered_le K d t J M distance h (fun o => (target o : ℂ)) out
    (fun j T _ => phase j T) W (by intro j _ T _ f b q truth answers sign; cases sign <;> simp [phase]) hW hOut
  dsimp only at hBound
  let term (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (b : Bool) (q : Fin t → Fin 4)
      (answers : ↥T → Qubits 9) :=
    ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
      ∑ sign : Bool, (if sign then (-1 : ℂ) else 1) • output T f b q answers sign
  have hTerm (j : ℕ) (T : Finset (Fin K)) (hT : T.card = j) (b : Bool) (q : Fin t → Fin 4) :
      (∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
        ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
          ∑ sign : Bool, phase j T b q truth answers sign • out j T f b q truth answers sign) =
      ∑ answers : ↥T → Qubits 9, ∑ f : ↥T → SourceDefectFamily, term T f b q answers := by
    rw [Finset.sum_eq_single (active j)]
    · let eq := Equiv.arrowCongr (T.orderIsoOfFin hT).toEquiv (Equiv.refl (Qubits 9))
      have hLabels (answers : Fin j → Qubits 9) : label j T answers = eq answers := by
        simp only [label,dif_pos hT]; rfl
      simpa only [phase,out,if_pos rfl,hLabels,Function.comp_def,term] using eq.sum_comp (fun answers => ∑ f, term T f b q answers)
    · intro truth _ ht
      simp only [out,if_neg ht,smul_zero,Finset.sum_const_zero]
    · simp
  have hFold : (∑ j ∈ Finset.range d, (scale : ℂ) •
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
            ∑ sign : Bool, phase j T b q truth answers sign • out j T f b q truth answers sign) = Y := by
    unfold Y
    refine Finset.sum_congr rfl fun j _ => congrArg ((scale : ℂ) • ·) (Finset.sum_congr rfl fun T hT => ?_)
    have hCard := (Finset.mem_powersetCard.mp hT).2
    let pay (b : Bool) (q : Fin t → Fin 4) (answer : ↥T → Qubits 9) (f : ↥T → SourceDefectFamily) :=
      term T f b q answer
    calc
      _ = ∑ b : Bool, ∑ q : Fin t → Fin 4, ∑ answer : ↥T → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          pay b q answer f :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun q _ => hTerm j T hCard b q))
      _ = ∑ f : ↥T → SourceDefectFamily, ∑ b : Bool, ∑ q : Fin t → Fin 4, ∑ answer : ↥T → Qubits 9,
          pay b q answer f := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (↥T → Qubits 9)))
          (t := (Finset.univ : Finset (↥T → SourceDefectFamily))),
          Finset.sum_comm (s := (Finset.univ : Finset (Fin t → Fin 4)))
            (t := (Finset.univ : Finset (↥T → SourceDefectFamily)))]
        exact Finset.sum_comm
      _ = _ := by simp only [pay,term,Finset.smul_sum]
  rw [show (2 : ℝ)^t / (4 : ℝ)^t = scale from rfl,hFold] at hBound
  exact (acceptedL1_centerAccepted_ofReal_re_le target Y).trans hBound

end QSampVerif
