import Theorems.Lem_QSampVerif_CCZNativeLayerHighMass
import Theorems.Lem_QSampVerif_CCZNativeLayerAcceptedDensity

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 810000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev N := 14*10
private abbrev LP (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DP (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- The actual accepted density at a raw/Fourier history, after averaging
the original terminal pad and summing the actual strict decoded refinements. -/
noncomputable def nativeUseLayerCompleteAcceptedDensity {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : Masks v) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr N Ref) ℂ) : Matrix Out Out ℂ :=
  ∑ b : Fin 14 → UseDecodedRecord,
    ((Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹) •
      ∑ l : LP v, ∑ d : DP v,
        nativeUseLayerCanonicalHistoryDensity v split tr π raw b (fun a r => aux r * η a) q
          (G * nativeUseLayerTerminalPadMatrix v split tr π l d)

/-- On an all-low-weight outer history, the exact accepted density
contains the common ideal parallel CCZ state at every retained refinement.
The coefficient keeps the original trap decisions and the original
terminal pads. -/
theorem nativeUseLayerCompleteAcceptedDensity_ideal {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b₀ : Fin 14 → UseDecodedRecord)
    (q : Masks v) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (originalAux : UseAuxiliaryPads (Pad (Positions v)))
    (G : Matrix Out (NativeUseLayerRegister v split tr N Ref) ℂ)
    (hGood : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = none) :
    let φ := fun a r => aux r * η a
    let ideal := nativeUseClearLayerEncode v split tr b₀ N
      (fun x r => nativeUseLayerIdealCCZ φ (nativeUseLayerFinalBits x) r)
    let w := ((nativeUseLayerIdealTapeWeight v π 0 N q * (1/8 : ℝ)^14 : ℝ) : ℂ)
    nativeUseLayerCompleteAcceptedDensity v split tr π raw q η aux G =
      ∑ _ : Fin 14 → UseDecodedRecord,
        ((Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹) •
          ∑ l : LP v, ∑ d : DP v,
            w • amplitudeDensity ((G * nativeUseLayerTerminalPadMatrix v split tr π l d) *ᵥ ideal) := by
  dsimp only [nativeUseLayerCompleteAcceptedDensity]
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  exact nativeUseLayerLowWeight_idealCCZ_density v split tr π raw b b₀ originalAux (fun a r => aux r * η a)
    q hGood (G * nativeUseLayerTerminalPadMatrix v split tr π l d)

private theorem amplitudeDensity_realTrace {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Complex.re_sum,Pi.star_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,nativePlainMass]

/-- Taking the trace of the exact physical accepted density recovers the
full actual mass used in the first-high-packet comparison. -/
theorem nativeUseLayerCompleteAcceptedDensity_trace {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : Masks v) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr N Ref) ℂ) :
    (nativeUseLayerCompleteAcceptedDensity v split tr π raw q η aux G).trace.re =
      nativeUseLayerAcceptedTrace v split tr π raw q η aux G := by
  let c := (Fintype.card (LP v) : ℝ)⁻¹ * (Fintype.card (DP v) : ℝ)⁻¹
  have hCast : (c : ℂ) = (Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹ := by
    simp only [c,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  simp only [nativeUseLayerCompleteAcceptedDensity,nativeUseLayerAcceptedTrace,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← hCast,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  simp only [Matrix.trace_sum,Complex.re_sum,nativeUseLayerCanonicalHistoryDensity,amplitudeDensity_realTrace]
  rw [← Finset.mul_sum]
  apply congrArg (c * ·)
  let P := nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π
  let F (y : Outcomes v split tr π raw b) (l : LP v) (d : DP v) :=
    nativePlainMass (G *ᵥ (P l d *ᵥ nativeUseLayerCanonicalBranch v split tr π raw b q y (fun a r => aux r * η a)))
  simp only [← Matrix.mulVec_mulVec]
  change (∑ l : LP v, ∑ d : DP v, ∑ y : Outcomes v split tr π raw b, F y l d) =
    ∑ y : Outcomes v split tr π raw b, ∑ l : LP v, ∑ d : DP v, F y l d
  calc
    _ = ∑ l : LP v, ∑ y : Outcomes v split tr π raw b, ∑ d : DP v, F y l d :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- Each exact original accepted density is positive, before applying
any further native terminal measurement or verifier processing. -/
theorem nativeUseLayerCompleteAcceptedDensity_pos {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : Masks v) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr N Ref) ℂ) :
    (nativeUseLayerCompleteAcceptedDensity v split tr π raw q η aux G).PosSemidef := by
  unfold nativeUseLayerCompleteAcceptedDensity
  apply Matrix.posSemidef_sum
  intro b _
  let c := (Fintype.card (LP v) : ℝ)⁻¹ * (Fintype.card (DP v) : ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hCast : (c : ℂ) = (Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹ := by
    simp only [c,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [← hCast]
  have hComplex : (0 : ℂ) ≤ (c : ℂ) := by
    refine RCLike.nonneg_iff.mpr ⟨?_,?_⟩
    · change (0 : ℝ) ≤ (c : ℂ).re
      exact hc
    · rfl
  refine Matrix.PosSemidef.smul ?_ hComplex
  apply Matrix.posSemidef_sum
  intro l _
  apply Matrix.posSemidef_sum
  intro d _
  unfold nativeUseLayerCanonicalHistoryDensity
  dsimp only
  exact Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_vecMulVec_self_star _)

end QSampVerif.CCZInjection
