import Theorems.Lem_QSampVerif_GadgetPhysicalOneFault
import Theorems.Lem_QSampVerif_DistillationTreePads

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev Word (w : ℕ) := Fin w → ZMod 2
private abbrev Key (w : ℕ) := Word w × Word w
private abbrev Copies (w : ℕ) := Fin 4 → Word w
private abbrev Reports (w : ℕ) := Fin 3 → Word w
private abbrev Block (v : ℕ) := 3 * 7 ^ v

private theorem binary_cancel (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) x

private theorem sign_norm (x : ZMod 2) : ‖PauliBinary.sign x‖ = 1 := by
  obtain hx | hx := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
  all_goals simp [hx]

theorem publicFrameMaskSwap_eq_measurementPadEquiv {w : ℕ} (p : Fin w → Bool) (k : Key w) :
    publicFrameMaskSwap p k.1 k.2 = measurementPadEquiv p k := by
  apply Prod.ext <;> funext j <;> cases hp : p j <;>
    simp [publicFrameMaskSwap, publicFrameSplit, measurementPadEquiv, hp]

private theorem wordHadamard_wordPad {w : ℕ} (k : Key w) :
    wordHadamard w * wordPadMatrix k =
      PauliBinary.sign (k.1 ⬝ᵥ k.2) • (wordPadMatrix (k.2,k.1) * wordHadamard w) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext x
  have hk : wordPadMatrix k *ᵥ ψ =
      fun y => PauliBinary.sign (k.2 ⬝ᵥ (y + k.1)) * ψ (y + k.1) :=
    funext (wordPadMatrix_apply k ψ)
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
    hk, wordHadamard_apply, wordPadMatrix_apply, binaryWalsh_xz]
  rw [← mul_assoc, ← PauliBinary.sign_add, dotProduct_add, dotProduct_comm x k.1]
  rw [← add_assoc, add_comm (k.1 ⬝ᵥ k.2) (k.1 ⬝ᵥ x), add_assoc, binary_cancel, add_zero]

private theorem basisComplement_wordPad {w : ℕ} (p : Fin w → Bool) (k : Key w) :
    let e := publicFrameSplit p
    let q := measurementPadEquiv p k
    basisComplement e * wordPadMatrix k =
      (framePadSign p k * PauliBinary.sign (q.1 ⬝ᵥ q.2)) •
        (wordPadMatrix (measurementPadEquiv (fun i => !p i) k) * basisComplement e) := by
  dsimp only
  let e := publicFrameSplit p
  let q := measurementPadEquiv p k
  have he := basisRotate_wordPad p k
  dsimp only at he
  rw [publicFrameMaskSwap_eq_measurementPadEquiv] at he
  have hSwap : (q.2,q.1) = measurementPadEquiv (fun i => !p i) k := by
    apply Prod.ext <;> funext i <;> cases hp : p i <;> simp [q, measurementPadEquiv, hp]
  change basisComplement e * wordPadMatrix k =
    (framePadSign p k * PauliBinary.sign (q.1 ⬝ᵥ q.2)) •
      (wordPadMatrix (measurementPadEquiv (fun i => !p i) k) * basisComplement e)
  rw [← wordHadamard_mul_basisRotate e (publicSplit_dot p), Matrix.mul_assoc, he, Matrix.mul_smul,
    ← Matrix.mul_assoc, wordHadamard_wordPad, Matrix.smul_mul, smul_smul, ← Matrix.mul_assoc, hSwap]

private def measurementBasis {w : ℕ} (p : Fin w → Bool) (j : Fin 4) : Fin w → Bool :=
  if j = 0 then fun _ => false else if j = 2 then fun i => !p i else p

private noncomputable def measurementPhase {w : ℕ} (p : Fin w → Bool) (j : Fin 4) (k : Key w) : ℂ :=
  if j = 0 then 1 else if j = 2 then
    let q := measurementPadEquiv p k
    framePadSign p k * PauliBinary.sign (q.1 ⬝ᵥ q.2)
  else framePadSign p k

private theorem measurementPhase_norm {w : ℕ} (p : Fin w → Bool) (j : Fin 4) (k : Key w) :
    ‖measurementPhase p j k‖ = 1 := by
  unfold measurementPhase
  split
  · simp
  · split
    · simp only [norm_mul, framePadSign_norm, sign_norm, mul_one]
    · exact framePadSign_norm p k

set_option maxHeartbeats 800000 in
private theorem mixedBank_wordPad {w : ℕ} (p : Fin w → Bool) (a z : Copies w) (ψ : Copies w → ℂ) :
    let e := publicFrameSplit p
    let q := fun j => measurementPadEquiv (measurementBasis p j) (a j,z j)
    let c := ∏ j, measurementPhase p j (a j,z j)
    mixedPhysicalMeasurement e *ᵥ pauliCopies a z ψ =
      c • pauliCopies (fun j => (q j).1) (fun j => (q j).2) (mixedPhysicalMeasurement e *ᵥ ψ) := by
  dsimp only
  let e := publicFrameSplit p
  let T : Fin 4 → Matrix (Word w) (Word w) ℂ := ![1, basisRotate e, basisComplement e, basisRotate e]
  let q := fun j => measurementPadEquiv (measurementBasis p j) (a j,z j)
  let c := fun j => measurementPhase p j (a j,z j)
  change measurementBank T *ᵥ pauliCopies a z ψ =
    (∏ j, c j) • pauliCopies (fun j => (q j).1) (fun j => (q j).2) (measurementBank T *ᵥ ψ)
  have h (j : Fin 4) : T j * wordPadMatrix (a j,z j) = c j • (wordPadMatrix (q j) * T j) := by
    fin_cases j
    · change 1 * wordPadMatrix (a 0,z 0) = (1 : ℂ) • (wordPadMatrix (a 0,z 0) * 1)
      rw [Matrix.one_mul, Matrix.mul_one, one_smul]
    · have h₁ := basisRotate_wordPad p (a 1,z 1)
      rw [publicFrameMaskSwap_eq_measurementPadEquiv] at h₁
      exact h₁
    · exact basisComplement_wordPad p (a 2,z 2)
    · have h₃ := basisRotate_wordPad p (a 3,z 3)
      rw [publicFrameMaskSwap_eq_measurementPadEquiv] at h₃
      exact h₃
  rw [← bank_wordPad_apply, Matrix.mulVec_mulVec, measurementBank_mul, funext h,
    bank_scaled, ← measurementBank_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, bank_wordPad_apply]

/-- Read a full pad in the actual measured bases, using the same live/consumed
key splitting as the chronological protocol. -/
theorem mixedMeasurement_splitPad {w : ℕ} (p : Fin w → Bool)
    (k : Fin 4 → Key w) (j : Fin 3) :
    let a := mixedDistillationPadUpdate p (fun j => (k j).1, fun j => (k j).2)
    let q := measurementPadEquiv (measurementBasis p j.succ) (a.1 j.succ,a.2 j.succ)
    let b := (distillationMixedKeySplit p k).2
    q = (trapBlock b.1 j,trapBlock b.2 j) := by
  dsimp only
  let a := mixedDistillationPadUpdate p (fun j => (k j).1, fun j => (k j).2)
  apply Prod.ext <;> funext i
  · change (if measurementBasis p j.succ i then a.2 j.succ i else a.1 j.succ i) =
      (if measuredPattern p (finProdFinEquiv (j,i)) then
        trapJoin (fun j => a.2 j.succ) (finProdFinEquiv (j,i))
      else trapJoin (fun j => a.1 j.succ) (finProdFinEquiv (j,i)))
    simp only [measuredPattern, trapJoin, Equiv.symm_apply_apply]
    fin_cases j <;> rfl
  · change (if measurementBasis p j.succ i then a.1 j.succ i else a.2 j.succ i) =
      (if measuredPattern p (finProdFinEquiv (j,i)) then
        trapJoin (fun j => a.1 j.succ) (finProdFinEquiv (j,i))
      else trapJoin (fun j => a.2 j.succ) (finProdFinEquiv (j,i)))
    simp only [measuredPattern, trapJoin, Equiv.symm_apply_apply]
    fin_cases j <;> rfl

/-- The actual report is decoded by the shift masks in the public measurement
basis. This reindexing preserves the full set of measured outcomes. -/
def decodeGadgetReport {w : ℕ} (k : Key (3 * w)) : Equiv.Perm (Reports w) :=
  Equiv.addRight (trapBlock k.1)

/-- Apply the actual mixed CNOT and measurement banks to the four ciphertexts,
then accept or reject from the verifier's strictly decoded physical report. -/
noncomputable def acceptedGadgetPadded {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (k : Fin 4 → Key w) (seed : Copies w → ℂ) (r : Reports w) : Word w → ℂ :=
  open Classical in
  let p := gadgetPublicPattern layout targetH
  let e := publicFrameSplit p
  let decoded := decodeGadgetReport (distillationMixedKeySplit p k).2 r
  if gadgetStrictAccept layout secret targetH decoded then
    fun u => (mixedPhysicalMeasurement e *ᵥ (seed ∘ mixedControlBackward e)) (Fin.cons u r)
  else 0

/-- The physical mixed-basis measurement followed by its chosen strict check. -/
noncomputable def acceptedDistillationBasis {w : ℕ} (p : Fin w → Bool) (check : Reports w → Prop)
    (ψ : Copies w → ℂ) (r : Reports w) : Word w → ℂ :=
  open Classical in
  if check r then fun u => (mixedPhysicalMeasurement (publicFrameSplit p) *ᵥ ψ) (Fin.cons u r) else 0

/-- The corresponding keyed mixed-control round, with its check on decoded
physical reports after using the exact updated consumed mask. -/
noncomputable def acceptedDistillationPadded {w : ℕ} (p : Fin w → Bool) (check : Reports w → Prop)
    (k : Fin 4 → Key w) (seed : Copies w → ℂ) (r : Reports w) : Word w → ℂ :=
  open Classical in
  let decoded := decodeGadgetReport (distillationMixedKeySplit p k).2 r
  let e := publicFrameSplit p
  if check decoded then
    fun u => (mixedPhysicalMeasurement e *ᵥ (seed ∘ mixedControlBackward e)) (Fin.cons u r)
  else 0

set_option maxHeartbeats 800000 in
/-- Arbitrary joint amplitudes give exactly the decrypted accepted branch with
its updated live pad, times a report-dependent unit phase. -/
theorem acceptedDistillationPadded_factor {w : ℕ} (p : Fin w → Bool) (check : Reports w → Prop)
    (k : Fin 4 → Key w) (seed : Copies w → ℂ) (r : Reports w) :
    let e := publicFrameSplit p
    let updated := distillationMixedKeySplit p k
    let decoded := decodeGadgetReport updated.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧
      acceptedDistillationPadded p check k (pauliCopies (fun j => (k j).1) (fun j => (k j).2) seed) r =
        c • (wordPadMatrix updated.1 *ᵥ acceptedDistillationBasis p check
          (seed ∘ mixedControlBackward e) decoded) := by
  classical
  dsimp only
  let e := publicFrameSplit p
  let updated := distillationMixedKeySplit p k
  let d := decodeGadgetReport updated.2 r
  let a := mixedDistillationPadUpdate p (fun j => (k j).1, fun j => (k j).2)
  let q := fun j => measurementPadEquiv (measurementBasis p j) (a.1 j,a.2 j)
  let C := ∏ j, measurementPhase p j (a.1 j,a.2 j)
  let D := ∏ j : Fin 3, PauliBinary.sign ((q j.succ).2 ⬝ᵥ d j)
  let ψ := seed ∘ mixedControlBackward e
  refine ⟨C * D, by simp only [C,D,norm_mul,norm_prod,measurementPhase_norm,sign_norm,Finset.prod_const_one,mul_one], ?_⟩
  unfold acceptedDistillationPadded acceptedDistillationBasis
  by_cases hAccept : check (decodeGadgetReport (distillationMixedKeySplit p k).2 r)
  · simp only [if_pos hAccept]
    have h₁ := pauliCopies_mixedDistillationPadUpdate p
      ((fun j => (k j).1), (fun j => (k j).2)) seed
    change _ = pauliCopies a.1 a.2 ψ at h₁
    rw [h₁, mixedBank_wordPad p a.1 a.2 ψ]
    have hq (j : Fin 3) : q j.succ = (trapBlock updated.2.1 j,trapBlock updated.2.2 j) :=
      mixedMeasurement_splitPad p k j
    have hq0 : q 0 = updated.1 := rfl
    funext u
    have hIndex : Fin.cons u r + (fun j => (q j).1) = Fin.cons (u + updated.1.1) d := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Pi.add_apply, Fin.cons_zero, hq0]
      · change r i + (q i.succ).1 = d i
        rw [hq]
        rfl
    let x : Copies w := Fin.cons (u + updated.1.1) d
    have hPoint (j : Fin 4) : (Fin.cons u r : Copies w) j + (q j).1 = x j := by
      simpa only [Pi.add_apply] using congrFun hIndex j
    let M := mixedPhysicalMeasurement e *ᵥ ψ
    change C * pauliCopies (fun j => (q j).1) (fun j => (q j).2) M (Fin.cons u r) =
      (C * D) * (wordPadMatrix updated.1 *ᵥ (fun y => M (Fin.cons y d))) u
    rw [wordPadMatrix_apply]
    unfold pauliCopies
    simp only [hPoint, hIndex]
    rw [Fin.prod_univ_succ (fun j : Fin 4 =>
      PauliBinary.sign ((q j).2 ⬝ᵥ x j))]
    simp only [x, Fin.cons_zero, Fin.cons_succ, hq0]
    change C * ((PauliBinary.sign (updated.1.2 ⬝ᵥ (u + updated.1.1)) * D) * M (Fin.cons (u + updated.1.1) d)) =
      (C * D) * (PauliBinary.sign (updated.1.2 ⬝ᵥ (u + updated.1.1)) * M (Fin.cons (u + updated.1.1) d))
    ac_rfl
  · simp only [hAccept, ↓reduceIte, Matrix.mulVec_zero, smul_zero]

/-- Specialization of the exact physical pad update to the strict privately
paired whole-gadget acceptance test. -/
theorem acceptedGadgetPadded_factor {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (k : Fin 4 → Key w) (seed : Copies w → ℂ) (r : Reports w) :
    let p := gadgetPublicPattern layout targetH
    let e := publicFrameSplit p
    let updated := distillationMixedKeySplit p k
    let decoded := decodeGadgetReport updated.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧
      acceptedGadgetPadded layout secret targetH k (pauliCopies (fun j => (k j).1) (fun j => (k j).2) seed) r =
        c • (wordPadMatrix updated.1 *ᵥ acceptedGadgetPhysical layout secret targetH
          (seed ∘ mixedControlBackward e) decoded) :=
  acceptedDistillationPadded_factor (gadgetPublicPattern layout targetH) (gadgetStrictAccept layout secret targetH)
    k seed r

end QSampVerif.Distillation
