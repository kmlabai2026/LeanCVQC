import Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetCleanRows

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev Selectors (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The normalized target input budget equals the mass of the original
clean physical rows, averaged over their actual keys and private orders.
The outside reference and earlier operator may vary with the physical
selector. -/
theorem targetOriginalInitialPlaced_mass_eq_of_fixedRefinement
    {v ambient lam n : ℕ} {C : TargetCircuit}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (record : TargetStrictDecodedTape lam C)
    (K : Selectors lam C → Matrix (Qubits n) (Qubits ambient) ℂ)
    (η : Selectors lam C → TargetInitialOutside chart → ℂ) (input : TargetPhysicalSecrets v lam C → QState n) :
    let Seeds := TargetPhysicalSecrets v lam C
    let e := targetCCZOrderSelectorsEquiv lam C (record.padRefinement (fun _ => false)).ccz
    let G (o : Selectors lam C) := K o * targetOriginalInitialPlacement chart hOut split tracks (η o)
    (∀ k : Seeds, amplitudeDensity (input k) = amplitudeDensity
      (G (e k.2.1) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks
        (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))) →
    (Fintype.card (Selectors lam C) : ℝ)⁻¹ *
      (∑ o, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G o)) =
      ∑ k : Seeds, (Fintype.card Seeds : ℝ)⁻¹ * bornWeight (input k) := by
  intro Seeds e G hInput
  let P := Equiv.Perm (Positions v)
  let O := Selectors lam C
  let Kt := TargetPhysicalPadInput v lam C
  let mass (o : O) := refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G o)
  have hPad (o : O) (π : P) :
      (Fintype.card Kt : ℝ)⁻¹ * (∑ p : Kt, bornWeight (input (π,o,p))) = mass (e o) := by
    have hBorn (p : Kt) :
        bornWeight (input (π,o,p)) = bornWeight (G (e o) *ᵥ
          p.initialCipherColumn hOut π split tracks (record.padRefinement o) 1 (fun _ : Unit => 1)) := by
      have hv := congrArg (fun ρ : Matrix (Qubits n) (Qubits n) ℂ => ρ.trace.re) (hInput (π,o,p))
      rw [amplitudeDensity_trace_re_nativePlainMass,amplitudeDensity_trace_re_nativePlainMass] at hv
      exact hv
    calc
      _ = (Fintype.card Kt : ℝ)⁻¹ * (∑ p : Kt, bornWeight (G (e o) *ᵥ
          p.initialCipherColumn hOut π split tracks (record.padRefinement o) 1 (fun _ : Unit => 1))) :=
        congrArg ((Fintype.card Kt : ℝ)⁻¹ * ·) (Finset.sum_congr rfl (fun p _ => hBorn p))
      _ = mass (e o) := targetPhysicalInitialClear_refMass hOut π split tracks (record.padRefinement o) (G (e o))
  have hCount : (Fintype.card P : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩))
  calc
    _ = (Fintype.card P : ℝ)⁻¹ *
        ((Fintype.card O : ℝ)⁻¹ * ∑ o : O, ∑ _ : P, mass (e o)) := by
      change ((Fintype.card O : ℝ)⁻¹ * ∑ o : O, mass o) = _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
      rw [e.sum_comp mass]
      calc
        _ = ((Fintype.card P : ℝ)⁻¹ * Fintype.card P) *
            ((Fintype.card O : ℝ)⁻¹ * ∑ o : O, mass o) := by rw [inv_mul_cancel₀ hCount,one_mul]
        _ = _ := by ring
    _ = (Fintype.card P : ℝ)⁻¹ * ((Fintype.card O : ℝ)⁻¹ *
        ∑ o : O, ∑ π : P, (Fintype.card Kt : ℝ)⁻¹ * ∑ p : Kt, bornWeight (input (π,o,p))) := by
      simp only [hPad]
    _ = _ := (targetPhysicalSecrets_uniform_sum (fun k => bornWeight (input k))).symm

end QSampVerif
