import Theorems.Lem_QSampVerif_NativeArenaHistoryWeights
import Theorems.Lem_QSampVerif_HNNativeConditionedEffects

set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1450000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical Matrix

/-- A local matrix effect on the measured prover payload commutes
with installing its fixed classical spectator assignment. -/
theorem embedOp_mulVec_spectatorAmplitude {n k m : ℕ} (core : Fin n ↪ Fin k) (live : Fin k ↪ Fin m)
    (x : Qubits m) (φ : QState k) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    embedOp M (core.trans live) *ᵥ Steane.spectatorAmplitude live x φ =
      Steane.spectatorAmplitude live x (embedOp M core *ᵥ φ) := by
  let wire := core.trans live
  funext y
  rw [NativeFirstSuccess.embedOp_mulVec_fiber wire M _ y,Steane.spectatorAmplitude_apply live x (embedOp M core *ᵥ φ) y]
  have hOuter (r : Qubits n) : (∀ j, j ∉ Set.range live → Steane.replaceBits wire y r j = x j) ↔
      ∀ j, j ∉ Set.range live → y j = x j := by
    have hOff (j : Fin m) (hj : j ∉ Set.range live) : j ∉ Set.range wire :=
      fun ⟨u,hu⟩ => hj ⟨core u,hu⟩
    exact ⟨fun h j hj => (Steane.replaceBits_outside wire y r j (hOff j hj)).symm.trans (h j hj),
      fun h j hj => (Steane.replaceBits_outside wire y r j (hOff j hj)).trans (h j hj)⟩
  have hRead (r : Qubits n) : Steane.replaceBits wire y r ∘ live = Steane.replaceBits core (y ∘ live) r := by
    have h := Steane.replaceBits_nested core live y (y ∘ live) r
    rw [Steane.replaceBits_restrict] at h
    exact (congrArg (fun a => a ∘ live) h.symm).trans (funext (Steane.replaceBits_inside live y _))
  by_cases h : ∀ j, j ∉ Set.range live → y j = x j
  · rw [if_pos h,NativeFirstSuccess.embedOp_mulVec_fiber]
    apply Finset.sum_congr rfl
    intro r _
    have hCoeff := congrArg (fun v => M (y ∘ wire) r * v) (congrArg φ (hRead r))
    rw [Steane.spectatorAmplitude_apply,if_pos ((hOuter r).mpr h)]
    exact hCoeff
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro r _
    rw [Steane.spectatorAmplitude_apply,if_neg (fun hr => h ((hOuter r).mp hr)),mul_zero]

private theorem spectatorAmplitude_eventPair {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ χ : QState k)
    (event : Qubits m → Prop) [DecidablePred event]
    (hEvent : ∀ y, (∀ j, j ∉ Set.range live → y j = x j) → (event y ↔ event x)) :
    (∑ y, if event y then star (Steane.spectatorAmplitude live x φ y) * Steane.spectatorAmplitude live x χ y else 0) =
      if event x then ∑ v, star (φ v) * χ v else 0 := by
  let e := wireSubsetBasisEquiv live
  let s := (e x).2
  have hSum : (∑ y, if event y then star (Steane.spectatorAmplitude live x φ y) * Steane.spectatorAmplitude live x χ y else 0) =
      ∑ v : Qubits k, if event x then star (φ v) * χ v else 0 := by
    rw [Fintype.sum_equiv e _ (fun p => if p.2 = s ∧ event x then star (φ p.1) * χ p.1 else 0)]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht
        simp [ht]
      · simp
    · intro y
      have hMatch : (∀ j, j ∉ Set.range live → y j = x j) ↔ (e y).2 = s :=
        ⟨fun h => funext fun j => h j.1 j.2,fun h j hj => congrFun h ⟨j,hj⟩⟩
      by_cases h : ∀ j, j ∉ Set.range live → y j = x j
      · rw [Steane.spectatorAmplitude_apply,Steane.spectatorAmplitude_apply,if_pos h,if_pos h]
        exact if_congr ((hEvent y h).trans (and_iff_right ((hMatch.mp h))).symm) rfl rfl
      · rw [Steane.spectatorAmplitude_apply,Steane.spectatorAmplitude_apply,if_neg h,if_neg h,star_zero,zero_mul,ite_self,
          if_neg (fun z => h (hMatch.mpr z.1))]
  rw [hSum]
  split <;> simp_all

private theorem star_mul_sum_of_distinct_fibers {I X Key : Type*} [Fintype I]
    (read : X → Key) (key : I → Key) (φ χ : I → X → ℂ) (hKey : Function.Injective key)
    (hSupport : ∀ i x, read x ≠ key i → φ i x = 0 ∧ χ i x = 0) (x : X) :
    star (∑ i, φ i x) * (∑ i, χ i x) = ∑ i, star (φ i x) * χ i x := by
  by_cases h : ∃ i, read x = key i
  · obtain ⟨i,hi⟩ := h
    have hZero (j : I) (hj : j ≠ i) := hSupport j x (fun he => hj (hKey (he.symm.trans hi)))
    rw [Finset.sum_eq_single i (fun j _ hj => (hZero j hj).1) (fun h => (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single i (fun j _ hj => (hZero j hj).2) (fun h => (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single i (fun j _ hj => by simp only [(hZero j hj).2,mul_zero])
        (fun h => (h (Finset.mem_univ i)).elim)]
  · push Not at h
    simp only [(hSupport _ x (h _)).1,(hSupport _ x (h _)).2,Finset.sum_const_zero,star_zero,mul_zero]

/-- A counter-conditioned payload effect has the exact sum of its
quantum expectations on the distinguished recorded histories. -/
theorem spectatorHistory_effect {I Key : Type*} [Fintype I] {n m : ℕ}
    (k : I → ℕ) (live : ∀ i, Fin (k i) ↪ Fin m) (log : I → Qubits m) (φ : ∀ i, QState (k i))
    (core : ∀ i, Fin n ↪ Fin (k i)) (payload : Fin n ↪ Fin m) (hCore : ∀ i, (core i).trans (live i) = payload)
    (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key)
    (hTrace : ∀ i y, (∀ j, j ∉ Set.range (live i) → y j = log i j) → read y = key i)
    (event : Qubits m → Prop) [DecidablePred event]
    (hEvent : ∀ i y, (∀ j, j ∉ Set.range (live i) → y j = log i j) → (event y ↔ event (log i)))
    (M : Matrix (Qubits n) (Qubits n) ℂ) :
    let ψ := ∑ i, Steane.spectatorAmplitude (live i) (log i) (φ i)
    (∑ y, if event y then star (ψ y) * (embedOp M payload *ᵥ ψ) y else 0) =
      ∑ i, if event (log i) then ∑ v, star (φ i v) * (embedOp M (core i) *ᵥ φ i) v else 0 := by
  intro ψ
  let α (i : I) := Steane.spectatorAmplitude (live i) (log i) (φ i)
  let β (i : I) := Steane.spectatorAmplitude (live i) (log i) (embedOp M (core i) *ᵥ φ i)
  have hMul (i : I) : embedOp M payload *ᵥ α i = β i :=
    (congrArg (fun p => embedOp M p *ᵥ α i) (hCore i).symm).trans
      (embedOp_mulVec_spectatorAmplitude (core i) (live i) (log i) (φ i) M)
  have hImage : embedOp M payload *ᵥ ψ = ∑ i, β i := by
    change Matrix.toLin' (embedOp M payload) (∑ i, α i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => hMul i)
  have hSupport (i : I) (y : Qubits m) (h : read y ≠ key i) : α i y = 0 ∧ β i y = 0 := by
    have hNot : ¬∀ j, j ∉ Set.range (live i) → y j = log i j := fun a => h (hTrace i y a)
    exact ⟨(Steane.spectatorAmplitude_apply (live i) (log i) _ y).trans (if_neg hNot),
      (Steane.spectatorAmplitude_apply (live i) (log i) _ y).trans (if_neg hNot)⟩
  rw [hImage]
  calc
    _ = ∑ y, ∑ i, if event y then star (α i y) * β i y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      change (if event y then star ((∑ i, α i) y) * (∑ i, β i) y else _) = _
      by_cases h : event y
      · simp only [if_pos h,Finset.sum_apply]
        exact star_mul_sum_of_distinct_fibers read key α β hKey hSupport y
      · simp only [if_neg h,Finset.sum_const_zero]
    _ = ∑ i, ∑ y, if event y then star (α i y) * β i y else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun i _ => spectatorAmplitude_eventPair (live i) (log i) _ _ event (hEvent i))

end QSampVerif.HNTest.NativeLabel
