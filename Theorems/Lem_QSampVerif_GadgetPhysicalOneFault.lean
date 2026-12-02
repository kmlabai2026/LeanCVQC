import Theorems.Lem_QSampVerif_GadgetWholePairPhysicalFrame
import Theorems.Lem_QSampVerif_GadgetPhysicalMeasurement
import Theorems.Lem_QSampVerif_DistillationReplayBudget

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Block (v : ℕ) := 3 * 7 ^ v

theorem wordPadMatrix_apply {w : ℕ} (p : Key w) (ψ : Word w → ℂ) (x : Word w) :
    (wordPadMatrix p *ᵥ ψ) x = PauliBinary.sign (p.2 ⬝ᵥ (x + p.1)) * ψ (x + p.1) := by
  change (∑ y : Word w, wordPadMatrix p x y * ψ y) = _
  simp only [wordPadMatrix_entry, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem bank_wordPad_apply {w : ℕ} (a z : Copies w) (ψ : Copies w → ℂ) :
    measurementBank (fun j => wordPadMatrix (a j, z j)) *ᵥ ψ = pauliCopies a z ψ := by
  classical
  funext x
  change (∑ y : Copies w, (∏ j : Fin 4, wordPadMatrix (a j, z j) (x j) (y j)) * ψ y) = _
  rw [Finset.sum_eq_single (x + a)]
  · simp [pauliCopies, wordPadMatrix_entry]
  · intro y _ hy
    have hj : ∃ j : Fin 4, y j ≠ x j + a j := by
      by_contra! h
      exact hy (funext h)
    obtain ⟨j,hj⟩ := hj
    have h0 : wordPadMatrix (a j, z j) (x j) (y j) = 0 := by
      rw [wordPadMatrix_entry, if_neg hj]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
  · simp

private theorem bank_scaled {w : ℕ} (c : Fin 4 → ℂ) (T : Fin 4 → Matrix (Word w) (Word w) ℂ) :
    measurementBank (fun j => c j • T j) = (∏ j, c j) • measurementBank T := by
  ext x y
  simp only [measurementBank, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

private noncomputable def framePadSign {w : ℕ} (pattern : Fin w → Bool) (p : Key w) : ℂ :=
  let e := publicFrameSplit pattern
  PauliBinary.sign ((e p.2).2 ⬝ᵥ (e p.1).2)

private theorem framePadSign_norm {w : ℕ} (pattern : Fin w → Bool) (p : Key w) :
    ‖framePadSign pattern p‖ = 1 := by
  unfold framePadSign
  dsimp only
  generalize ((publicFrameSplit pattern p.2).2 ⬝ᵥ (publicFrameSplit pattern p.1).2) = a
  obtain ha | ha := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a
  all_goals simp [ha]

private theorem basisRotate_wordPad {w : ℕ} (pattern : Fin w → Bool) (p : Key w) :
    let e := publicFrameSplit pattern
    basisRotate e * wordPadMatrix p =
      framePadSign pattern p • (wordPadMatrix (publicFrameMaskSwap pattern p.1 p.2) * basisRotate e) := by
  dsimp only
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext x
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
    productSplit_word, wordPadMatrix_apply, framePadSign]
  have hp : wordPadMatrix p *ᵥ ψ =
      fun y => PauliBinary.sign (p.2 ⬝ᵥ (y + p.1)) * ψ (y + p.1) :=
    funext fun y => wordPadMatrix_apply p ψ y
  rw [hp]
  exact mixedSingleWalsh_publicFrame_pauli pattern p.1 p.2 ψ x

/-- Conjugating the measured-copy Paulis by the public partial Hadamard neither
factors the incoming state nor loses its correlations among the four copies. -/
theorem mixedFourWalsh_wordPad {w : ℕ} (pattern : Fin w → Bool) (a z : Copies w) (ψ : Copies w → ℂ) :
    let e := publicFrameSplit pattern
    let p := fun j => publicFrameMaskSwap pattern (a j) (z j)
    let c := ∏ j : Fin 4, framePadSign pattern (a j, z j)
    mixedFourWalsh e (pauliCopies a z ψ) =
      c • pauliCopies (fun j => (p j).1) (fun j => (p j).2) (mixedFourWalsh e ψ) := by
  dsimp only
  let e := publicFrameSplit pattern
  let p := fun j => publicFrameMaskSwap pattern (a j) (z j)
  rw [← measurementBank_basisRotate, ← bank_wordPad_apply, Matrix.mulVec_mulVec, measurementBank_mul]
  have he : (fun j : Fin 4 => basisRotate (publicFrameSplit pattern) * wordPadMatrix (a j,z j)) =
      fun j : Fin 4 => framePadSign pattern (a j,z j) • (wordPadMatrix (p j) * basisRotate e) :=
    funext fun j => basisRotate_wordPad pattern (a j,z j)
  rw [he]
  rw [bank_scaled, ← measurementBank_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← measurementBank_basisRotate, bank_wordPad_apply]

private theorem swap_masks_zero {w : ℕ} (p : Fin w → Bool) :
    publicFrameMaskSwap p 0 0 = (0,0) := by
  unfold publicFrameMaskSwap
  simp

/-- Express a measured-only physical Pauli in the public common coordinates. -/
noncomputable def commonFramePaulis {w : ℕ} (p : Fin w → Bool) (Q : MeasuredPaulis w) :
    MeasuredPaulis w where
  x := fun j => (publicFrameMaskSwap p (Q.x j) (Q.z j)).1
  z := fun j => (publicFrameMaskSwap p (Q.x j) (Q.z j)).2
  x_survivor := by simp only [Q.x_survivor, Q.z_survivor, swap_masks_zero]
  z_survivor := by simp only [Q.x_survivor, Q.z_survivor, swap_masks_zero]

private theorem acceptedCommonFrame_smul {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (ψ : Copies w → ℂ) (c : ℂ) (u : Word w) (r : Reports w) :
    acceptedGadgetCommonFrame layout secret targetH (c • ψ) u r =
      c * acceptedGadgetCommonFrame layout secret targetH ψ u r := by
  unfold acceptedGadgetCommonFrame
  split
  · unfold binaryWalsh
    simp only [Pi.smul_apply, smul_eq_mul]
    have h (x : Word w) :
        PauliBinary.sign (r 1 ⬝ᵥ x) * (c * ψ (Fin.cons u (Function.update r 1 x))) =
          c * (PauliBinary.sign (r 1 ⬝ᵥ x) * ψ (Fin.cons u (Function.update r 1 x))) := by ring
    simp only [h, ← Finset.mul_sum]
    ring
  · simp

private theorem mixedSingleWalsh_smul {w a b : ℕ} (e : Word w ≃+ Word a × Word b)
    (c : ℂ) (ψ : Word w → ℂ) : mixedSingleWalsh e (c • ψ) = c • mixedSingleWalsh e ψ := by
  funext x
  rw [← productSplit_word, Matrix.mulVec_smul, Pi.smul_apply, productSplit_word]
  rfl

private theorem mixedSingleWalsh_involutive {w a b : ℕ} (e : Word w ≃+ Word a × Word b)
    (ψ : Word w → ℂ) : mixedSingleWalsh e (mixedSingleWalsh e ψ) = ψ := by
  funext x
  rw [← productSplit_word]
  have h : mixedSingleWalsh e ψ = basisRotate e *ᵥ ψ := funext fun y => (productSplit_word e ψ y).symm
  rw [h, Matrix.mulVec_mulVec, basisRotate_sq, Matrix.one_mulVec]

theorem mixedSingleWalsh_weight {w a b : ℕ} (e : Word w ≃+ Word a × Word b) (ψ : Word w → ℂ) :
    vectorWeight (mixedSingleWalsh e ψ) = vectorWeight ψ := by
  unfold vectorWeight
  rw [← Equiv.sum_comp e.toEquiv.symm (fun x => ‖mixedSingleWalsh e ψ x‖ ^ 2),
    ← Equiv.sum_comp e.toEquiv.symm (fun x => ‖ψ x‖ ^ 2)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have he (y : Word b) :
      mixedSingleWalsh e ψ (e.toEquiv.symm (x,y)) =
        binaryWalsh (fun z => ψ (e.symm (x,z))) y := by
    change binaryWalsh (fun z => ψ (e.symm ((e (e.symm (x,y))).1,z))) (e (e.symm (x,y))).2 = _
    rw [AddEquiv.apply_symm_apply]
  simp only [he]
  change (∑ y : Word b, ‖binaryWalsh (fun z => ψ (e.symm (x,z))) y‖ ^ 2) =
    ∑ y : Word b, ‖ψ (e.symm (x,y))‖ ^ 2
  have hScale : TrapCode.plusTrapScale (Fin b) = plusTrapAmplitude b := by
    simp [TrapCode.plusTrapScale, plusTrapAmplitude]
  simpa only [TrapCode.fourier, binaryWalsh, hScale] using
    TrapCode.fourier_preserves_weight (ι := Fin b) (Ref := Unit) (fun z _ => ψ (e.symm (x,z))) ()

private theorem mixedSingleWalsh_wordPad {w : ℕ} (pattern : Fin w → Bool) (p : Key w) (ψ : Word w → ℂ) :
    let e := publicFrameSplit pattern
    mixedSingleWalsh e (wordPadMatrix p *ᵥ ψ) =
      framePadSign pattern p • (wordPadMatrix (publicFrameMaskSwap pattern p.1 p.2) *ᵥ mixedSingleWalsh e ψ) := by
  dsimp only
  have hp : wordPadMatrix p *ᵥ ψ =
      fun y => PauliBinary.sign (p.2 ⬝ᵥ (y + p.1)) * ψ (y + p.1) :=
    funext fun y => wordPadMatrix_apply p ψ y
  rw [hp]
  funext x
  simp only [framePadSign, Pi.smul_apply, smul_eq_mul, wordPadMatrix_apply]
  exact mixedSingleWalsh_publicFrame_pauli pattern p.1 p.2 ψ x

/-- The actual mixed-control physical protocol reduces one arbitrary faulty
whole gadget pair to the ideal physical output times a fixed public Pauli and
a report-dependent scalar. The fault may entangle every slot. -/
theorem gadgetWholePair_physical_oneFault {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (P : MeasuredPaulis w) (i : Fin 4) (fault : Word w → ℂ) :
    let pattern := gadgetPublicPattern layout targetH
    let e := publicFrameSplit pattern
    let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
    let seed := fun x : Copies w =>
      ∏ j : Fin 4, if j = i then fault (x j) else physical (x j)
    let Q := commonFramePaulis pattern P
    let byproduct := gadgetPhysicalByproduct layout targetH i Q
    let ψ := pauliCopies P.x P.z (seed ∘ mixedControlBackward e)
    ∃ coeff : Reports w → ℂ, (∀ r u,
      acceptedGadgetPhysical layout secret targetH ψ r u =
        (wordPadMatrix byproduct *ᵥ physical) u * coeff r) ∧
      (∑ r, ‖coeff r‖ ^ 2) ≤ vectorWeight fault := by
  dsimp only
  let pattern := gadgetPublicPattern layout targetH
  let e := publicFrameSplit pattern
  let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let common := gadgetWholePairAmplitudes layout secret targetH
  let seed := fun x : Copies w => ∏ j : Fin 4, if j = i then fault (x j) else physical (x j)
  let seed₁ := fun x : Copies w => ∏ j : Fin 4, if j = i then mixedSingleWalsh e fault (x j) else common (x j)
  let Q := commonFramePaulis pattern P
  let q := replacementLabels i Q.x Q.z
  let Δ := ∏ j : Fin 4, framePadSign pattern (P.x j, P.z j)
  let ψ := pauliCopies P.x P.z (seed ∘ mixedControlBackward e)
  let χ := pauliCopies Q.x Q.z (seed₁ ∘ transversalBackward)
  have hBody : mixedFourWalsh e seed = seed₁ := by
    funext x
    have hSeed : seed = fun y : Copies w => ∏ j : Fin 4,
        (fun j : Fin 4 => if j = i then fault else physical) j (y j) := by
      funext y
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i <;> simp [h]
    rw [hSeed, mixedFourWalsh_product]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j = i
    · simp [h]
    · simp only [if_neg h]
      exact gadgetWholePairPhysical_to_common layout secret targetH (x j)
  have hFrame : mixedFourWalsh e ψ = Δ • χ := by
    have h := mixedFourWalsh_wordPad pattern P.x P.z (seed ∘ mixedControlBackward e)
    change mixedFourWalsh e ψ =
      Δ • pauliCopies Q.x Q.z (mixedFourWalsh e (seed ∘ mixedControlBackward e)) at h
    have hc : mixedFourWalsh e (seed ∘ mixedControlBackward e) =
        (mixedFourWalsh e seed) ∘ transversalBackward :=
      funext fun x => mixedFourWalsh_control_covariance e seed x
    rw [hc, hBody] at h
    exact h
  let V := gadgetWholePairSpace layout secret targetH
  let normCoeff := ∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)
  have hCommon : common = cssAmplitudes V normCoeff := gadgetWholePairAmplitudes_css layout secret targetH
  have hNorm : (∑ x, ‖cssAmplitudes V normCoeff x‖ ^ 2) = 1 := by
    rw [← hCommon]
    exact gadgetWholePair_normalized layout secret targetH
  have hs : normCoeff ≠ 0 := by
    intro hz
    simp [hz, cssAmplitudes] at hNorm
  obtain ⟨coeff, hCoeff, hMass⟩ := physicalCSS_oneBad_mass V normCoeff hs hNorm i (mixedSingleWalsh e fault)
    Q.x Q.z Q.x_survivor Q.z_survivor
  have hSeed₁ : seed₁ = oneFaultInput V normCoeff i (mixedSingleWalsh e fault) := by
    funext x
    simp only [seed₁, oneFaultInput, hCommon]
  have hLocal (x : Word w) (r : Reports w) :
      acceptedGadgetCommonFrame layout secret targetH χ x r =
        cssWithPauli V normCoeff q.1 q.2 x * coeff r := by
    unfold χ
    rw [acceptedGadgetCommonFrame_eq, hSeed₁]
    exact hCoeff x r
  have hKept (u : Word w) : (wordPadMatrix q *ᵥ common) u =
      cssWithPauli (gadgetWholePairSpace layout secret targetH)
        (∏ slot : GadgetSlot m, gadgetSlotFrameScale v (gadgetSlotIsH targetH slot)) q.1 q.2 u := by
    rw [wordPadMatrix_apply, show common = _ from gadgetWholePairAmplitudes_css layout secret targetH]
    rfl
  have hPhysicalFrame : mixedSingleWalsh e physical = common :=
    funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x
  have hReturn : mixedSingleWalsh e common = physical := by
    rw [← hPhysicalFrame, mixedSingleWalsh_involutive]
  let rPhys := publicFrameMaskSwap pattern q.1 q.2
  have hKeptReturn : mixedSingleWalsh e (wordPadMatrix q *ᵥ common) =
      framePadSign pattern q • (wordPadMatrix rPhys *ᵥ physical) := by
    exact (mixedSingleWalsh_wordPad pattern q common).trans (by rw [hReturn])
  refine ⟨fun r => Δ * coeff r * framePadSign pattern q, fun r u => ?_, ?_⟩
  swap
  · have hΔ : ‖Δ‖ = 1 := by
      simp only [Δ, norm_prod, framePadSign_norm, Finset.prod_const_one]
    simp only [norm_mul, hΔ, one_mul, framePadSign_norm, mul_one]
    exact hMass.trans_eq (mixedSingleWalsh_weight e fault)
  let out := acceptedGadgetPhysical layout secret targetH ψ r
  have hOut : mixedSingleWalsh e out = (Δ * coeff r) • (wordPadMatrix q *ᵥ common) := by
    funext x
    have h := acceptedGadgetPhysical_frame layout secret targetH ψ r x
    change mixedSingleWalsh e out x = acceptedGadgetCommonFrame layout secret targetH (mixedFourWalsh e ψ) x r at h
    rw [h, hFrame, acceptedCommonFrame_smul]
    simp only [Pi.smul_apply, smul_eq_mul, hKept]
    rw [hLocal]
    ring
  have hRaw := congrArg (mixedSingleWalsh e) hOut
  rw [mixedSingleWalsh_involutive, mixedSingleWalsh_smul, hKeptReturn, smul_smul] at hRaw
  have hu := congrFun hRaw u
  change out u = (wordPadMatrix rPhys *ᵥ physical) u * (Δ * coeff r * framePadSign pattern q)
  rw [hu, Pi.smul_apply, smul_eq_mul, mul_comm]

end QSampVerif.Distillation
