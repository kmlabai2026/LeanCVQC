import Theorems.Lem_QSampVerif_HNNativeSourceEffects
import Theorems.Lem_QSampVerif_HNNativeConditionalDrift
import Theorems.Lem_QSampVerif_RealGateCompilation

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes
open scoped Matrix

abbrev PayloadSpectators {k d : ℕ} (e : Fin k ↪ Fin d) :=
  {i : Fin d // i ∉ Set.range e} → Bool

private theorem payload_split_spectators {k d : ℕ} (payload : Fin k ↪ Fin d)
    (a : Qubits k) (t : PayloadSpectators payload) (j : {i : Fin d // i ∉ Set.range payload}) :
    (wireSubsetBasisEquiv payload).symm (a, t) j.val = t j := by
  exact congrFun (congrArg Prod.snd ((wireSubsetBasisEquiv payload).apply_symm_apply (a, t))) j

theorem payload_split_data {k d : ℕ} (payload : Fin k ↪ Fin d)
    (a : Qubits k) (t : PayloadSpectators payload) :
    (wireSubsetBasisEquiv payload).symm (a, t) ∘ payload = a :=
  congrArg Prod.fst ((wireSubsetBasisEquiv payload).apply_symm_apply (a, t))

theorem payload_split_replace {k d : ℕ} (payload : Fin k ↪ Fin d) (a z : Qubits k)
    (t : PayloadSpectators payload) :
    Steane.replaceBits payload ((wireSubsetBasisEquiv payload).symm (a, t)) z =
      (wireSubsetBasisEquiv payload).symm (z, t) := by
  apply (wireSubsetBasisEquiv payload).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (funext fun j => Steane.replaceBits_inside _ _ _ j) (funext fun j => ?_)
  change Steane.replaceBits payload ((wireSubsetBasisEquiv payload).symm (a, t)) z j.val = t j
  rw [Steane.replaceBits_outside _ _ _ _ j.property, payload_split_spectators]

theorem sum_payloadFibers {k d : ℕ} (payload : Fin k ↪ Fin d)
    {E : Type*} [AddCommMonoid E] (f : Qubits d → E) :
    (∑ x, f x) = ∑ t : PayloadSpectators payload, ∑ a : Qubits k,
      f ((wireSubsetBasisEquiv payload).symm (a, t)) := by
  classical
  let g (p : Qubits k × PayloadSpectators payload) := f ((wireSubsetBasisEquiv payload).symm p)
  have he := Fintype.sum_equiv (wireSubsetBasisEquiv payload).symm g f (fun _ => rfl)
  exact he.symm.trans ((Fintype.sum_prod_type g).trans Finset.sum_comm)

/-- The physical extent of a payload effect is independent of an arbitrary
entangled reference, with the exact sum over reference fibers. -/
theorem sourceEffectValue_embed {k d : ℕ} (payload : Fin k ↪ Fin d)
    (M : Matrix (Qubits k) (Qubits k) ℂ) (state : QState d) :
    sourceEffectValue (embedOp M payload) state =
      ∑ t : PayloadSpectators payload,
        sourceEffectValue M (fun a => state ((wireSubsetBasisEquiv payload).symm (a, t))) := by
  classical
  simp only [sourceEffectValue_quadratic, Complex.re_sum]
  rw [sum_payloadFibers payload]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
  rw [NativeFirstSuccess.embedOp_mulVec_fiber, payload_split_data]
  simp only [payload_split_replace, Matrix.mulVec, dotProduct]

/-- On a selected physical prefix event, each spectator fiber contributes the
ordinary local effect on its unnormalized payload amplitude. -/
theorem acceptedEffect_eq_fiberSum {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (he : event ∉ Set.range payload) (state : QState d) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (acceptedEffect payload event state M).re =
      ∑ t : PayloadSpectators payload, if t ⟨event, he⟩ then
        sourceEffectValue M (fun a => state ((wireSubsetBasisEquiv payload).symm (a, t))) else 0 := by
  classical
  simp only [acceptedEffect, Complex.re_sum]
  rw [sum_payloadFibers payload]
  refine Finset.sum_congr rfl fun t _ => ?_
  let f (a : Qubits k) := state ((wireSubsetBasisEquiv payload).symm (a, t))
  have hEvent (a : Qubits k) : (wireSubsetBasisEquiv payload).symm (a, t) event = t ⟨event, he⟩ :=
    payload_split_spectators payload a t ⟨event, he⟩
  cases ht : t ⟨event, he⟩
  · simp [hEvent, ht]
  · simp only [hEvent, ht, if_true]
    rw [sourceEffectValue_quadratic, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [NativeFirstSuccess.embedOp_mulVec_fiber, payload_split_data]
    simp only [payload_split_replace, Matrix.mulVec, dotProduct]

theorem eventProbability_eq_fiberSum {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (he : event ∉ Set.range payload) (state : QState d) :
    eventProbability event state =
      ∑ t : PayloadSpectators payload, if t ⟨event, he⟩ then
        bornWeight (fun a => state ((wireSubsetBasisEquiv payload).symm (a, t))) else 0 := by
  classical
  rw [eventProbability, sum_payloadFibers payload]
  apply Finset.sum_congr rfl
  intro t _
  have hEvent (a : Qubits k) : (wireSubsetBasisEquiv payload).symm (a, t) event = t ⟨event, he⟩ :=
    payload_split_spectators payload a t ⟨event, he⟩
  cases ht : t ⟨event, he⟩ <;> simp [bornWeight, hEvent, ht]

/-- The actual win and bad-keep effects stay between zero and one on the
conditional payload and on the repeated experiment's zero fallback. -/
theorem conditionalSourceEffect_bounds {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (state : QState d) (M : Matrix (Qubits k) (Qubits k) ℂ)
    (hEvent : 0 < eventProbability event state)
    (hM : ∀ ψ : QState k, sourceEffectValue M ψ ∈ Set.Icc 0 (bornWeight ψ)) :
    conditionalEffect payload event state M ∈ Set.Icc 0 1 ∧ (fallbackEffect M).re ∈ Set.Icc 0 1 := by
  classical
  have hOutside : event ∉ Set.range payload := fun ⟨j, h⟩ => hSep j h
  have hAccepted := acceptedEffect_eq_fiberSum payload event hOutside state M
  have hTotal := eventProbability_eq_fiberSum payload event hOutside state
  have hLower : 0 ≤ (acceptedEffect payload event state M).re := by
    rw [hAccepted]
    apply Finset.sum_nonneg
    intro t _
    split
    · exact (hM _).1
    · exact le_rfl
  have hUpper : (acceptedEffect payload event state M).re ≤ eventProbability event state := by
    rw [hAccepted, hTotal]
    apply Finset.sum_le_sum
    intro t _
    split
    · exact (hM _).2
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold conditionalEffect
    rw [Complex.div_ofReal_re]
    exact ⟨div_nonneg hLower hEvent.le, (div_le_one hEvent).mpr hUpper⟩
  · rw [fallbackEffect, ← sourceEffectValue_quadratic]
    have h := hM (zeroState k)
    rw [bornWeight_zeroState] at h
    exact h

end QSampVerif.HNTest.NativeLabel
