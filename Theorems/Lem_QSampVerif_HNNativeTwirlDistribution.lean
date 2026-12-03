import Theorems.Lem_QSampVerif_HNNativeTwirlCpa
import Theorems.Lem_QSampVerif_HNNativeTwirlProjection

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix

abbrev SourceAxisRequest := Fin 9 → Axis

/-- The auxiliary request keeps all other axes and fixes the indicated
site to X, Z or the flag-sensitive Y. -/
def forcedSourceAxes (i : Fin 19) (axes : SourceAxisRequest) : SourceAxisRequest :=
  Function.update axes (sourceTwirlCoordinate i).2 (sourceTwirlCoordinate i).1

def forcedSourceQuestion (i : Fin 19) (axes : SourceAxisRequest) : Question 9 :=
  preparationQuestion 9 (forcedSourceAxes i axes)

private noncomputable def sourceAxisMean {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : SourceAxisRequest → E) : E :=
  (Fintype.card SourceAxisRequest : ℝ)⁻¹ • ∑ a, f a

private theorem sourceAxisWeight_nonneg : 0 ≤ (Fintype.card SourceAxisRequest : ℝ)⁻¹ := by positivity

private theorem sourceAxisWeight_total :
    (Fintype.card SourceAxisRequest : ℝ)⁻¹ * (Fintype.card SourceAxisRequest : ℝ) = 1 := by
  have h : (Fintype.card SourceAxisRequest : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Fintype.card_pos (α := SourceAxisRequest))
  exact inv_mul_cancel₀ h

private theorem sourceAxisMean_constant_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E) (f : SourceAxisRequest → E) : sourceAxisMean (fun a => x - f a) = x - sourceAxisMean f := by
  simp only [sourceAxisMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub]
  have h : (Fintype.card SourceAxisRequest : ℝ)⁻¹ • (Fintype.card SourceAxisRequest • x) = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, sourceAxisWeight_total, one_smul]
  rw [h]

private theorem sourceAxisMean_abs_le (f : SourceAxisRequest → ℝ) (η : ℝ) (h : ∀ a, |f a| ≤ η) :
    |sourceAxisMean f| ≤ η := by
  let w := (Fintype.card SourceAxisRequest : ℝ)⁻¹
  change |w * ∑ a, f a| ≤ η
  rw [abs_mul, abs_of_nonneg sourceAxisWeight_nonneg]
  calc
    _ ≤ w * ∑ a, |f a| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) sourceAxisWeight_nonneg
    _ ≤ w * ∑ _a : SourceAxisRequest, η :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) sourceAxisWeight_nonneg
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, sourceAxisWeight_total, one_mul]

/-- The actual average auxiliary density for the source's alternative
questions. The overwritten coordinate has no effect on the other choices. -/
noncomputable def physicalRetainedForcedDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  sourceAxisMean (fun axes =>
    physicalRetainedSourceDensity S κ L first B prep anchor (forcedSourceQuestion i axes))

noncomputable def physicalRetainedForcedGoodDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19)
    (decode : RSPFirstDecoder) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  sourceAxisMean (fun axes =>
    physicalRetainedGoodDensity S κ L first B prep anchor (forcedSourceAxes i axes) decode)

theorem physicalRetainedForcedGoodDensity_twirlTerm_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (i : Fin 19) (decode : RSPFirstDecoder) :
    sourceTwirlTerm (nativeTwirlGenerator n) i.val
      (physicalRetainedForcedGoodDensity S κ L first B prep anchor i decode) = 0 := by
  simp only [physicalRetainedForcedGoodDensity, sourceAxisMean, map_smul, map_sum]
  have hx (axes : SourceAxisRequest) :
      sourceTwirlTerm (nativeTwirlGenerator n) i.val
        (physicalRetainedGoodDensity S κ L first B prep anchor (forcedSourceAxes i axes) decode) = 0 :=
    physicalRetainedGoodDensity_twirlTerm_zero S κ L first B prep anchor _ decode i
      (Function.update_self _ _ _)
  simp only [hx, Finset.sum_const_zero, smul_zero]

/-- The 20 η residual estimate with the uniformly varying auxiliary
questions from the source proof. -/
theorem nativeTwirlForcedResidual_le {n : ℕ} (S : QFHEScheme) (κ L K N : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (requested reference : Question 9) (hRequested : requested.jointSize ≤ 3) (hReference : reference.jointSize ≤ 3)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSizeReq : (((nativeRetainedSourcePacket first B prep anchor c answer).cpaProver K N
      (true :: requested.fixedCode (Question.frameWidth 9) ++ reference.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSizeAlt : ∀ (i : Fin 19) (axes : SourceAxisRequest) (b : Bool) (bits : Qubits i.val),
      (((nativeRetainedSourcePacket first B prep anchor (nativeTwirlOuterWord n i b bits ++ c) answer).cpaProver K N
        (true :: reference.fixedCode (Question.frameWidth 9) ++
         (forcedSourceQuestion i axes).fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
    |nativeWordReadout c answer ((sourceDensity requested - sourceDensity reference) +
      ∑ i : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) i.val
        (sourceDensity reference - physicalRetainedForcedDensity S κ L first B prep anchor i))| ≤ 20 * η := by
  let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
  let test := nativeWordReadout c answer
  let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
  apply source_hiding_residual_bound test T (sourceDensity requested) (sourceDensity reference) _ η
  · exact nativeRetainedSource_hiding S κ L K N first B prep anchor requested reference
      hRequested hReference c answer σ η hCap hSizeReq hSecure
  · intro i
    change |test (T i (sourceDensity reference -
      sourceAxisMean (fun axes => sourceDensity (forcedSourceQuestion i axes))))| ≤ _
    rw [← sourceAxisMean_constant_sub]
    simp only [sourceAxisMean, map_smul, map_sum]
    apply sourceAxisMean_abs_le
    intro axes
    apply nativeTwirlReadoutGap_le
    intro b bits
    exact nativeRetainedSource_hiding S κ L K N first B prep anchor reference (forcedSourceQuestion i axes)
      hReference (by change 0 ≤ 3; decide) (nativeTwirlOuterWord n i b bits ++ c) answer σ η
      hCap (hSizeAlt i axes b bits) hSecure

end QSampVerif.HNTest
