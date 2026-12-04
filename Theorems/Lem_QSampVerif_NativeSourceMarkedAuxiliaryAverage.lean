import Theorems.Lem_QSampVerif_NativeSourceMarkedPacketReindex
import Theorems.Lem_QSampVerif_NativeSourceDiagnosticAxes
import Theorems.Lem_QSampVerif_RealGateCompilation

set_option autoImplicit false
set_option maxRecDepth 8900
set_option maxHeartbeats 2950000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical BigOperators

private def markedRestEquiv : Qubits 20 ≃ Qubits 19 × Bool := phaseWireBasisEquiv 19

private def idealMarkedRestEquiv : Qubits 20 ≃ IdealTwirlCoins × Bool :=
  (markedRestEquiv.trans ((phaseWireBasisEquiv 18).prodCongr (Equiv.refl Bool))).trans
    { toFun := fun x => ((x.2,x.1.1),x.1.2)
      invFun := fun x => ((x.1.2,x.2),x.1.1)
      left_inv := fun _ => Prod.ext (Prod.ext rfl rfl) rfl
      right_inv := fun _ => Prod.ext (Prod.ext rfl rfl) rfl }

/-- The physical twenty-bit ideal continuation uses exactly the native
nineteen-bit ideal law. The unused bit is summed out. -/
theorem nativeSourceIdealMarkedRest_average {T : Type*} [AddCommMonoid T] [Module ℝ T] (F : IdealTwirlCoins → T) :
    ((2 : ℝ)^20)⁻¹ • (∑ z : Qubits 20,
      F (z (packetWire 19 1 0),nativeTwirlTapePrefix (18 : Fin 19) (z ∘ coreWire 19 1))) =
      (1/2 : ℝ)^19 • ∑ w : IdealTwirlCoins, F w := by
  change ((2 : ℝ)^20)⁻¹ • (∑ z, F (idealMarkedRestEquiv z).1) = _
  rw [idealMarkedRestEquiv.sum_comp (fun p => F p.1),Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,← two_smul ℝ,← Finset.smul_sum,smul_smul]
  norm_num

/-- The ideal continuation in the marked experiment uses the same
physical word as the native ideal instrument at every selected ticket. -/
theorem nativeIdealMarkedMemoryWord_eq_nativeIdealTwirlWord (n : ℕ) (w : Qubits 19) (phase : Bool) :
    nativeIdealMarkedMemoryWord n w phase = nativeIdealTwirlWord n (phase,nativeTwirlTapePrefix (18 : Fin 19) w) := rfl

private theorem sourceMarkedTwirlMass (T : Type*) [AddCommMonoid T] [Module ℝ T] (F : Qubits 19 → T) :
    ((2 : ℝ)^20)⁻¹ • (∑ z : Qubits 20, F (z ∘ coreWire 19 1)) = (1/2 : ℝ)^19 • ∑ z : Qubits 19, F z := by
  change ((2 : ℝ)^20)⁻¹ • (∑ z, F (markedRestEquiv z).1) = _
  rw [markedRestEquiv.sum_comp (fun p => F p.1),Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,← two_smul ℝ,← Finset.smul_sum,smul_smul]
  norm_num

private theorem sourceDiagnosticExactWeight (a : Fin 8 → Axis) : sourceDiagnosticExactLaw a = ((5 : ℝ)^8)⁻¹ := by
  unfold sourceDiagnosticExactLaw
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,one_div]

/-- On a marked attempt the original twenty continuation bits give
exactly the nineteen-bit twirl average. The separate phase bit is unused
on a paired alternative. Label-only families also ignore the twirl. -/
theorem nativeSourceMarkedRecordFold_auxiliary_average {R T : Type*} [Fintype R] [AddCommMonoid T] [Module ℝ T]
    (force : Option (Fin 19)) (axes : SourceAxisRequest) (read : SourceAxisRequest → R → Qubits 19 → T)
    (hUnforced : force = none → ∀ r w, read axes r w = read axes r (fun _ => false)) :
    nativeSourceMarkedRecordFold force axes (fun _ => Finset.univ) read =
      ∑ fresh : Fin 8 → Axis, sourceDiagnosticExactLaw fresh • ∑ r : R,
        let chosen := force.elim axes (fun i => independentForcedAxes i fresh)
        ((2 : ℝ)^20)⁻¹ • ∑ w : Qubits 20, read chosen r (w ∘ coreWire 19 1) := by
  cases force with
  | none =>
    have hAxes : (∑ fresh : Fin 8 → Axis, sourceDiagnosticExactLaw fresh) = 1 := by
      simp only [sourceDiagnosticExactLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div]
      exact mul_inv_cancel₀ (by positivity)
    have hRest : ((2 : ℝ)^20)⁻¹ * (Fintype.card (Qubits 20) : ℝ) = 1 := by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      exact inv_mul_cancel₀ (by positivity)
    simp only [nativeSourceMarkedRecordFold,Option.elim_none,hUnforced rfl,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hRest,one_smul,← Finset.sum_smul,hAxes]
  | some i =>
    simp only [nativeSourceMarkedRecordFold,sourceDiagnosticExactWeight,Option.elim_some,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro fresh _
    apply Finset.sum_congr rfl
    intro r _
    simp only [← Finset.smul_sum]
    rw [sourceMarkedTwirlMass]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
