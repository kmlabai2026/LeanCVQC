import Theorems.Lem_QSampVerif_NativeArenaHistoryEffects

set_option autoImplicit false
set_option maxRecDepth 6750
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedRuntimeAttempt
open scoped BigOperators Classical Matrix

theorem spectatorAmplitude_smul {k m : ℕ} (live : Fin k ↪ Fin m) (log : Qubits m) (a : ℂ) (φ : QState k) :
    Steane.spectatorAmplitude live log (a • φ) = a • Steane.spectatorAmplitude live log φ := by
  funext y
  rw [Pi.smul_apply,Steane.spectatorAmplitude_apply,Steane.spectatorAmplitude_apply]
  split <;> simp only [Pi.smul_apply,smul_zero]

/-- Compose the fair seed preparation and every conditional history
without making a measurement that erases a protected branch label. -/
theorem runPrefix_fairHistory_sum {I Path : Type*} [Fintype I] [Fintype Path] {n rounds extra k : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra)) (t : ℕ)
    (ready : I → Qubits (arenaWidth n rounds extra)) (a : ℂ) (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (log : I → Path → Qubits (arenaWidth n rounds extra)) (state : I → Path → QState k)
    (hPrepass : runLayered prepass (zeroState (arenaWidth n rounds extra)) = ∑ i, a • basisAmplitudes (ready i))
    (hHistory : ∀ i, runLayered (prefixCircuit A [] t) (basisAmplitudes (ready i)) =
      ∑ p, Steane.spectatorAmplitude live (log i p) (state i p)) :
    prefixState A prepass t = ∑ i, ∑ p, Steane.spectatorAmplitude live (log i p) (a • state i p) := by
  let U := nativeCircuitLinear (prefixCircuit A [] t)
  have hRun : prefixState A prepass t = U (runLayered prepass (zeroState (arenaWidth n rounds extra))) := by
    rw [nativeCircuitLinear_apply,prefixCircuit_run_from]
    rfl
  have hStep (i : I) : U (basisAmplitudes (ready i)) = ∑ p, Steane.spectatorAmplitude live (log i p) (state i p) :=
    (nativeCircuitLinear_apply (prefixCircuit A [] t) _).trans (hHistory i)
  calc
    _ = U (∑ i, a • basisAmplitudes (ready i)) := hRun.trans (congrArg U hPrepass)
    _ = ∑ i, U (a • basisAmplitudes (ready i)) := map_sum U _ Finset.univ
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,hStep i,Finset.smul_sum]
      exact Finset.sum_congr rfl (fun p _ => (spectatorAmplitude_smul live (log i p) a (state i p)).symm)

theorem bornWeight_complex_smul {k : ℕ} (a : ℂ) (φ : QState k) : bornWeight (a • φ) = ‖a‖^2 * bornWeight φ := by
  unfold bornWeight
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

theorem sourceEffectValue_complex_smul {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (a : ℂ) (φ : QState k) :
    sourceEffectValue M (a • φ) = ‖a‖^2 * sourceEffectValue M φ := by
  simp only [sourceEffectValue_quadratic, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,star_mul,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hNorm : star a * a = ((‖a‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.sq_norm]
  rw [show star (φ j) * star a * (a * (M *ᵥ φ) j) =
    (star a * a) * (star (φ j) * (M *ᵥ φ) j) by ring, hNorm,Complex.re_ofReal_mul]

theorem onRegister_event {k m : ℕ} (live : Fin k ↪ Fin m) (φ : QState k) (event : Qubits k → Bool) :
    (∑ y, if event (y ∘ live) then ‖Steane.onRegister live φ y‖^2 else 0) =
      ∑ v, if event v then ‖φ v‖^2 else 0 := by
  let e := wireSubsetBasisEquiv live
  let s : {j // j ∉ Set.range live} → Bool := fun _ => false
  rw [Fintype.sum_equiv e _ (fun p => if p.2 = s ∧ event p.1 = true then ‖φ p.1‖^2 else 0)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  · intro y
    have hMatch : Steane.outsideZero live y ↔ (e y).2 = s :=
      ⟨fun h => funext fun j => h j.1 j.2,fun h j hj => congrFun h ⟨j,hj⟩⟩
    by_cases h : Steane.outsideZero live y
    · simp only [Steane.onRegister,if_pos h,hMatch.mp h,true_and]
      rfl
    · rw [Steane.onRegister,if_neg h,norm_zero,zero_pow (by decide : 2 ≠ 0),ite_self,
        if_neg (fun z => h (hMatch.mpr z.1))]

/-- The fair seed amplitudes give one common probability factor on
the distinct histories selected by a classical event. -/
theorem arenaFairHistory_event {I Key : Type*} [Fintype I] {m k : ℕ} (live : Fin k ↪ Fin m)
    (log : I → Qubits m) (φ : I → QState k) (a : ℂ) (read : Qubits m → Key) (key : I → Key)
    (hKey : Function.Injective key) (hTrace : ∀ i y, (∀ j, j ∉ Set.range live → y j = log i j) → read y = key i)
    (event : Qubits m → Prop) [DecidablePred event]
    (hEvent : ∀ i y, (∀ j, j ∉ Set.range live → y j = log i j) → (event y ↔ event (log i))) :
    let ψ := ∑ i, Steane.spectatorAmplitude live (log i) (a • φ i)
    (∑ y, if event y then ‖ψ y‖^2 else 0) = ‖a‖^2 * ∑ i, if event (log i) then bornWeight (φ i) else 0 := by
  intro ψ
  let w (y : Qubits m) : ℝ := if event y then 1 else 0
  have hW (i : I) (y : Qubits m) (hy : ∀ j, j ∉ Set.range live → y j = log i j) : w y = w (log i) :=
    if_congr (hEvent i y hy) rfl rfl
  have h := spectatorHistory_weighted (fun _ => k) (fun _ => live) log (fun i => a • φ i) read key hKey w hTrace hW
  calc
    _ = ∑ y, w y * ‖ψ y‖^2 := Finset.sum_congr rfl (fun y _ => by simp [w,ite_mul])
    _ = ∑ i, w (log i) * bornWeight (a • φ i) := h
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [bornWeight_complex_smul]
      by_cases hi : event (log i) <;> simp [w,hi]

/-- The same fair seed factor applies to a quantum payload effect
on exactly the same selected classical event. -/
theorem arenaFairHistory_effect {I Key : Type*} [Fintype I] {n m k : ℕ} (live : Fin k ↪ Fin m)
    (core : Fin n ↪ Fin k) (log : I → Qubits m) (φ : I → QState k) (a : ℂ)
    (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key)
    (hTrace : ∀ i y, (∀ j, j ∉ Set.range live → y j = log i j) → read y = key i)
    (event : Qubits m → Prop) [DecidablePred event]
    (hEvent : ∀ i y, (∀ j, j ∉ Set.range live → y j = log i j) → (event y ↔ event (log i)))
    (M : Matrix (Qubits n) (Qubits n) ℂ) :
    let ψ := ∑ i, Steane.spectatorAmplitude live (log i) (a • φ i)
    (∑ y, if event y then star (ψ y) * (embedOp M (core.trans live) *ᵥ ψ) y else 0).re =
      ‖a‖^2 * ∑ i, if event (log i) then sourceEffectValue (embedOp M core) (φ i) else 0 := by
  intro ψ
  have h := spectatorHistory_effect (fun _ => k) (fun _ => live) log (fun i => a • φ i) (fun _ => core)
    (core.trans live) (fun _ => rfl) read key hKey hTrace event hEvent M
  refine (congrArg Complex.re h).trans ?_
  rw [Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : event (log i)
  · rw [if_pos hi,if_pos hi,← sourceEffectValue_quadratic,sourceEffectValue_complex_smul]
  · simp only [hi,if_false,Complex.zero_re,mul_zero]

end QSampVerif.HNTest.NativeLabel
