import Theorems.Lem_QSampVerif_HNNativeDephasingReadout
import Theorems.Lem_QSampVerif_NativePauliTagChart

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePauliTag ExtendedPauli
open scoped Matrix

abbrev regularTagCount := headTagTail 9 + 2

/-- X, G and Z tracks of each source coordinate in the first of the two
native normal-form tags. -/
def regularTagCoordinate (j : Fin 9) : TagCoordinate regularTagCount where
  x := ⟨j.val + 1 + 1, by change _ < 58; omega⟩
  g := ⟨9 + j.val + 1 + 1, by change _ < 58; omega⟩
  z := ⟨9 + (9 + j.val) + 1 + 1, by change _ < 58; omega⟩
  xg h := by
    have h' := congrArg Fin.val h
    change j.val + 1 + 1 = 9 + j.val + 1 + 1 at h'
    omega
  xz h := by
    have h' := congrArg Fin.val h
    change j.val + 1 + 1 = 9 + (9 + j.val) + 1 + 1 at h'
    omega
  gz h := by
    have h' := congrArg Fin.val h
    change 9 + j.val + 1 + 1 = 9 + (9 + j.val) + 1 + 1 at h'
    omega

private def secondTagWire (j : Fin 29) : Fin regularTagCount :=
  ⟨27 + j.val + 1 + 1, by change _ < 58; omega⟩

theorem headedPauliLabels_phase (b : Qubits regularTagCount) :
    (headedPauliLabels 9 b).1.phase = phaseTag ![b 0, b 1] := rfl

theorem headedPauliLabels_letter (b : Qubits regularTagCount) (j : Fin 9) :
    (headedPauliLabels 9 b).1.word j =
      ⟨b (regularTagCoordinate j).x, b (regularTagCoordinate j).g, b (regularTagCoordinate j).z⟩ := rfl

theorem headedPauliLabels_second (b : Qubits regularTagCount) :
    (headedPauliLabels 9 b).2 = normalTag 9 (fun j => b (secondTagWire j)) := rfl

@[simp] theorem flipAt_apply_eq {n : ℕ} (i : Fin n) (b : Qubits n) :
    flipAt i b i = !(b i) := Function.update_self _ _ _

theorem flipAt_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (b : Qubits n) :
    flipAt i b j = b j := Function.update_of_ne h _ _

/-- All three coordinates are separated across sites and away from the phase
bits and the second tag. -/
private theorem firstTag_disjoint (j k : Fin 9) (hjk : j ≠ k) :
    (regularTagCoordinate j).x ≠ (regularTagCoordinate k).x ∧
    (regularTagCoordinate j).g ≠ (regularTagCoordinate k).g ∧
    (regularTagCoordinate j).z ≠ (regularTagCoordinate k).z := by
  have hv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> apply hv
  all_goals
    have he := congrArg Fin.val h
    simp only [regularTagCoordinate] at he
    omega

theorem regularTag_cross_XG (j k : Fin 9) : (regularTagCoordinate j).x ≠ (regularTagCoordinate k).g := by
  intro h
  have he := congrArg Fin.val h
  simp only [regularTagCoordinate] at he
  omega

theorem regularTag_cross_XZ (j k : Fin 9) : (regularTagCoordinate j).x ≠ (regularTagCoordinate k).z := by
  intro h
  have he := congrArg Fin.val h
  simp only [regularTagCoordinate] at he
  omega

theorem regularTag_cross_GZ (j k : Fin 9) : (regularTagCoordinate j).g ≠ (regularTagCoordinate k).z := by
  intro h
  have he := congrArg Fin.val h
  simp only [regularTagCoordinate] at he
  omega

theorem regularTag_X_ne (j k : Fin 9) (h : j ≠ k) :
    (regularTagCoordinate j).x ≠ (regularTagCoordinate k).x := (firstTag_disjoint j k h).1

theorem regularTag_G_ne (j k : Fin 9) (h : j ≠ k) :
    (regularTagCoordinate j).g ≠ (regularTagCoordinate k).g := (firstTag_disjoint j k h).2.1

theorem regularTag_Z_ne (j k : Fin 9) (h : j ≠ k) :
    (regularTagCoordinate j).z ≠ (regularTagCoordinate k).z := (firstTag_disjoint j k h).2.2

private theorem phase_before_XZ (j : Fin 9) (p : Fin 2) :
    p.castLE (by decide : 2 ≤ regularTagCount) ≠ (regularTagCoordinate j).x ∧
      p.castLE (by decide : 2 ≤ regularTagCount) ≠ (regularTagCoordinate j).z := by
  constructor <;> intro h
  all_goals
    have he := congrArg Fin.val h
    simp only [regularTagCoordinate, Fin.val_castLE] at he
    omega

private theorem second_after_XZ (j : Fin 9) (p : Fin 29) :
    secondTagWire p ≠ (regularTagCoordinate j).x ∧ secondTagWire p ≠ (regularTagCoordinate j).z := by
  constructor <;> intro h
  all_goals
    have he := congrArg Fin.val h
    simp only [secondTagWire, regularTagCoordinate] at he
    omega

private theorem left_xTag (j : Fin 9) (b : Qubits regularTagCount) :
    headedPauliLabels 9 (flipAt (regularTagCoordinate j).x b) =
      (xWord (coordinateMask j) * (headedPauliLabels 9 b).1, (headedPauliLabels 9 b).2) := by
  apply Prod.ext
  · apply ExtendedPauli.ext
    · simp only [mul_phase, xWord, ExtendedPauliLetter.phaseTwist, Bool.false_and, Bool.toNat_false,
        mul_zero, add_zero, Nat.cast_zero, zero_add, Finset.sum_const_zero, headedPauliLabels_phase]
      have h₀ : (0 : Fin regularTagCount) ≠ (regularTagCoordinate j).x := (phase_before_XZ j 0).1
      have h₁ : (1 : Fin regularTagCount) ≠ (regularTagCoordinate j).x := (phase_before_XZ j 1).1
      rw [flipAt_apply_ne h₀, flipAt_apply_ne h₁]
    · funext i
      simp only [mul_word, headedPauliLabels_letter, xWord, ExtendedPauliLetter.product, Bool.false_xor,
        Bool.false_and, Bool.xor_false]
      rw [flipAt_apply_ne (regularTag_cross_XG j i).symm, flipAt_apply_ne (regularTag_cross_XZ j i).symm]
      by_cases h : i = j
      · subst i
        simp [coordinateMask]
      · simp [coordinateMask, h, flipAt_apply_ne (regularTag_X_ne i j h)]
  · rw [headedPauliLabels_second, headedPauliLabels_second]
    apply congrArg (normalTag 9)
    funext p
    exact flipAt_apply_ne (second_after_XZ j p).1 b

private theorem zWord_left_phase (j : Fin 9) (g : ExtendedPauli 9) :
    (zWord (coordinateMask j) * g).phase =
      (if xor ((g.word j).x) ((g.word j).g) then 2 else 0) + g.phase := by
  simp only [mul_phase, zWord, zero_add]
  rw [Finset.sum_eq_single j]
  · simp only [coordinateMask, decide_true, ExtendedPauliLetter.phaseTwist, Bool.true_and,
      Bool.false_and, Bool.toNat_false, mul_zero, add_zero]
    cases (g.word j).x <;> cases (g.word j).g <;> norm_num [add_comm]
    exact (show (4 : ZMod 4) = 0 by decide)
  · intro i _ hi
    simp [coordinateMask, hi, ExtendedPauliLetter.phaseTwist]
  · simp

private def zTagCarry (j : Fin 9) (b : Qubits regularTagCount) : Qubits regularTagCount :=
  if xor (b (regularTagCoordinate j).x) (b (regularTagCoordinate j).g) then flipAt 1 b else b

private theorem tags_flip_central (b : Qubits regularTagCount) :
    headedPauliLabels 9 (flipAt 1 b) =
      (central 9 2 * (headedPauliLabels 9 b).1, (headedPauliLabels 9 b).2) := by
  apply Prod.ext
  · rw [central_left_coords]
    apply ExtendedPauli.ext
    · rw [headedPauliLabels_phase]
      change phaseTag ![flipAt 1 b 0, flipAt 1 b 1] = 2 + (headedPauliLabels 9 b).1.phase
      rw [flipAt_apply_ne (show (0 : Fin regularTagCount) ≠ 1 by decide),
        flipAt_apply_eq, headedPauliLabels_phase, add_comm]
      exact phaseTag_flip_high ![b 0, b 1]
    · funext i
      change (headedPauliLabels 9 (flipAt 1 b)).1.word i = (headedPauliLabels 9 b).1.word i
      simp only [headedPauliLabels_letter]
      have hx : (regularTagCoordinate i).x ≠ 1 := by
        intro h
        have he := congrArg Fin.val h
        simp only [regularTagCoordinate] at he
        change _ = 1 at he
        omega
      have hg : (regularTagCoordinate i).g ≠ 1 := by
        intro h
        have he := congrArg Fin.val h
        simp only [regularTagCoordinate] at he
        change _ = 1 at he
        omega
      have hz : (regularTagCoordinate i).z ≠ 1 := by
        intro h
        have he := congrArg Fin.val h
        simp only [regularTagCoordinate] at he
        change _ = 1 at he
        omega
      simp only [flipAt_apply_ne hx, flipAt_apply_ne hg, flipAt_apply_ne hz]
  · rw [headedPauliLabels_second, headedPauliLabels_second]
    apply congrArg (normalTag 9)
    funext p
    apply flipAt_apply_ne
    intro h
    have he := congrArg Fin.val h
    simp only [secondTagWire] at he
    change _ = 1 at he
    omega

private theorem left_zTag (j : Fin 9) (b : Qubits regularTagCount) :
    headedPauliLabels 9 (zTagCarry j (flipAt (regularTagCoordinate j).z b)) =
      (zWord (coordinateMask j) * (headedPauliLabels 9 b).1, (headedPauliLabels 9 b).2) := by
  have hPhase : (headedPauliLabels 9 (flipAt (regularTagCoordinate j).z b)).1.phase =
      (headedPauliLabels 9 b).1.phase := by
    have h₀ : (0 : Fin regularTagCount) ≠ (regularTagCoordinate j).z := (phase_before_XZ j 0).2
    have h₁ : (1 : Fin regularTagCount) ≠ (regularTagCoordinate j).z := (phase_before_XZ j 1).2
    simp only [headedPauliLabels_phase, flipAt_apply_ne h₀, flipAt_apply_ne h₁]
  have hWord : (headedPauliLabels 9 (flipAt (regularTagCoordinate j).z b)).1.word =
      (zWord (coordinateMask j) * (headedPauliLabels 9 b).1).word := by
    funext i
    simp only [mul_word, headedPauliLabels_letter, zWord, ExtendedPauliLetter.product,
      Bool.false_xor, Bool.false_and, Bool.xor_false]
    rw [flipAt_apply_ne (regularTag_cross_XZ i j), flipAt_apply_ne (regularTag_cross_GZ i j)]
    by_cases h : i = j
    · subst i
      simp [coordinateMask]
    · simp [coordinateMask, h, flipAt_apply_ne (regularTag_Z_ne i j h)]
  have hSecond : (headedPauliLabels 9 (flipAt (regularTagCoordinate j).z b)).2 = (headedPauliLabels 9 b).2 := by
    rw [headedPauliLabels_second, headedPauliLabels_second]
    apply congrArg (normalTag 9)
    funext p
    exact flipAt_apply_ne (second_after_XZ j p).2 b
  unfold zTagCarry
  rw [flipAt_apply_ne (regularTag_cross_XZ j j), flipAt_apply_ne (regularTag_cross_GZ j j)]
  have hp := zWord_left_phase j (headedPauliLabels 9 b).1
  simp only [headedPauliLabels_letter] at hp
  cases h : xor (b (regularTagCoordinate j).x) (b (regularTagCoordinate j).g)
  · simp only [h, Bool.false_eq_true, if_false, zero_add] at hp ⊢
    exact Prod.ext (ExtendedPauli.ext (hPhase.trans hp.symm) hWord) hSecond
  · simp only [h, if_true] at hp ⊢
    rw [tags_flip_central]
    exact Prod.ext ((central_left_coords _ _).trans
      (ExtendedPauli.ext (by rw [hPhase, hp]) hWord)) hSecond

private theorem coordinate_x_inv (j : Fin 9) : (xWord (coordinateMask j))⁻¹ = xWord (coordinateMask j) := by
  apply inv_eq_of_mul_eq_one_left
  rw [xWord_mul]
  apply ExtendedPauli.ext
  · rfl
  · funext i
    change (⟨xor (coordinateMask j i) (coordinateMask j i), false, false⟩ : ExtendedPauliLetter) = _
    simp
    rfl

private theorem coordinate_z_inv (j : Fin 9) : (zWord (coordinateMask j))⁻¹ = zWord (coordinateMask j) := by
  apply inv_eq_of_mul_eq_one_left
  rw [zWord_mul]
  apply ExtendedPauli.ext
  · rfl
  · funext i
    change (⟨false, false, xor (coordinateMask j i) (coordinateMask j i)⟩ : ExtendedPauliLetter) = _
    simp
    rfl

private theorem centralTwo_inv : (central 9 2)⁻¹ = central 9 2 :=
  inv_eq_of_mul_eq_one_left (central_two_squared 9)

abbrev RegularPauliBasis (n : ℕ) := (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n

private theorem regularTagTranslate {n : ℕ} (g : ExtendedPauli 9) (v : RegularPauliBasis n → ℂ)
    (r : ExtendedPauli 9 × ExtendedPauli 9) (a : Qubits n) :
    (groupDilationAction g *ᵥ v) (r, a) = v ((g⁻¹ * r.1, r.2), a) := by
  classical
  simp [Matrix.mulVec, dotProduct, groupDilationAction_entry]

/-- The coherent tag slices with the original phase and body wires retained. -/
noncomputable def regularTagAmplitudes {n : ℕ} (v : RegularPauliBasis n → ℂ) (b : Qubits regularTagCount) :
    QState (n + 1) :=
  phaseAnchorInput (fun a => v (headedPauliLabels 9 b, a))

theorem headedRegularState_eq_regularTagAmplitudes {n : ℕ} (v : RegularPauliBasis n → ℂ) :
    headedRegularState v = NativeFiniteChoice.state regularTagCount (regularTagAmplitudes v) := rfl

theorem regularTagAmplitudes_X {n : ℕ} (v : RegularPauliBasis n → ℂ) (j : Fin 9) (b : Qubits regularTagCount) :
    regularTagAmplitudes (groupDilationAction (xWord (coordinateMask j)) *ᵥ v) b =
      regularTagAmplitudes v (flipAt (regularTagCoordinate j).x b) := by
  unfold regularTagAmplitudes
  apply congrArg phaseAnchorInput
  funext a
  rw [regularTagTranslate, coordinate_x_inv, left_xTag]

private theorem regularTagAmplitudes_minus {n : ℕ} (v : RegularPauliBasis n → ℂ)
    (hV : groupDilationAction (central 9 2) *ᵥ v = -v) (b : Qubits regularTagCount) (y : Qubits (n + 1)) :
    regularTagAmplitudes v (flipAt 1 b) y = -regularTagAmplitudes v b y := by
  have ha (a : Qubits n) : v (headedPauliLabels 9 (flipAt 1 b), a) = -v (headedPauliLabels 9 b, a) := by
    have h := congrFun hV (headedPauliLabels 9 b, a)
    rw [regularTagTranslate, centralTwo_inv] at h
    rw [tags_flip_central]
    exact h
  simp only [regularTagAmplitudes, phaseAnchorInput, NativePacket.withPacket, ha]
  split <;> simp

theorem regularTagAmplitudes_Z {n : ℕ} (v : RegularPauliBasis n → ℂ)
    (hV : groupDilationAction (central 9 2) *ᵥ v = -v)
    (j : Fin 9) (b : Qubits regularTagCount) (y : Qubits (n + 1)) :
    regularTagAmplitudes (groupDilationAction (zWord (coordinateMask j)) *ᵥ v) b y =
      (regularTagCoordinate j).signedZ (fun u => regularTagAmplitudes v u y) b := by
  have hLift : regularTagAmplitudes (groupDilationAction (zWord (coordinateMask j)) *ᵥ v) b =
      regularTagAmplitudes v (zTagCarry j (flipAt (regularTagCoordinate j).z b)) := by
    unfold regularTagAmplitudes
    apply congrArg phaseAnchorInput
    funext a
    rw [regularTagTranslate, coordinate_z_inv, left_zTag]
  rw [hLift]
  simp only [zTagCarry, TagCoordinate.signedZ,
    flipAt_apply_ne (regularTag_cross_XZ j j), flipAt_apply_ne (regularTag_cross_GZ j j)]
  cases h : xor (b (regularTagCoordinate j).x) (b (regularTagCoordinate j).g)
  · simp [answerSign]
  · simp [answerSign, regularTagAmplitudes_minus v hV]

end QSampVerif.HNTest
