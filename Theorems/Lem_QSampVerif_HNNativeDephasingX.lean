import Theorems.Lem_QSampVerif_HNNativeCentralFlag
import Theorems.Lem_QSampVerif_NativeRetainedSelector

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

private def flipTagHead (r : Qubits (headTagTail 9)) : Qubits (headTagTail 9) :=
  controlCons (!(r 0)) (Fin.tail r)

private theorem flipTagHead_tail (r : Qubits (headTagTail 9)) (j : Fin (headTagTail 9))
    (hj : 0 < j.val) : flipTagHead r j = r j := by
  refine Fin.cases (fun h => ?_) (fun _ _ => rfl) (n := 55) j hj
  exact (Nat.lt_irrefl 0 h).elim

private theorem coordinateX_inverse :
    (xWord (coordinateMask (0 : Fin 9)))⁻¹ = xWord (coordinateMask (0 : Fin 9)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [xWord_mul]
  apply ExtendedPauli.ext
  · rfl
  · funext i
    change (⟨xor (coordinateMask 0 i) (coordinateMask 0 i), false, false⟩ : ExtendedPauliLetter) = _
    simp
    rfl

private theorem headedTag_flip_X (b : Qubits 2) (r : Qubits (headTagTail 9)) :
    let a := headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) r))
    let a' := headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) (flipTagHead r)))
    a' = (xWord (coordinateMask (0 : Fin 9)) * a.1, a.2) := by
  dsimp only
  apply Prod.ext
  · apply ExtendedPauli.ext
    · simp [headedPauliLabels, xWord, ExtendedPauliLetter.phaseTwist]
      rfl
    · funext i
      rw [ExtendedPauli.mul_word]
      change (⟨flipTagHead r ⟨i.val, by change _ < 56; omega⟩,
          flipTagHead r ⟨9 + i.val, by change _ < 56; omega⟩,
          flipTagHead r ⟨9 + (9 + i.val), by change _ < 56; omega⟩⟩ : ExtendedPauliLetter) =
        ExtendedPauliLetter.product ⟨coordinateMask (0 : Fin 9) i, false, false⟩
          ⟨r ⟨i.val, by change _ < 56; omega⟩, r ⟨9 + i.val, by change _ < 56; omega⟩,
            r ⟨9 + (9 + i.val), by change _ < 56; omega⟩⟩
      simp only [ExtendedPauliLetter.product, Bool.false_xor, Bool.false_and, Bool.xor_false]
      rw [flipTagHead_tail r ⟨9 + i.val, by change _ < 56; omega⟩ (by change 0 < 9 + i.val; omega),
        flipTagHead_tail r ⟨9 + (9 + i.val), by change _ < 56; omega⟩
          (by change 0 < 9 + (9 + i.val); omega)]
      by_cases h : i = 0
      · subst i
        change (⟨!(r 0), _, _⟩ : ExtendedPauliLetter) = ⟨xor true (r 0), _, _⟩
        cases r 0 <;> rfl
      · have hi : 0 < i.val := Fin.pos_iff_ne_zero.mpr h
        rw [flipTagHead_tail r ⟨i.val, by change _ < 56; omega⟩ hi]
        simp [coordinateMask, h]

  · change normalTag 9 (fun i => flipTagHead r ⟨27+i.val, by change _ < 56; omega⟩) =
      normalTag 9 (fun i => r ⟨27+i.val, by change _ < 56; omega⟩)
    apply congrArg (normalTag 9)
    funext i
    exact flipTagHead_tail _ ⟨27+i.val, by change _ < 56; omega⟩ (by change 0 < 27+i.val; omega)

/-- The regular-representation X on coordinate zero is one native X on
the first X track, with either central flag value retained. -/
def firstRegularX (n : ℕ) : Layered (width (n + 1) (headTagTail 9 + 2)) :=
  underSelector (underSelector (flipSelector (width (n + 1) 55)))

@[simp] theorem firstRegularX_numInstr (n : ℕ) : numInstr (firstRegularX n) = 1 :=
  (underSelector_numInstr _).trans ((underSelector_numInstr _).trans (flipSelector_numInstr _))

private noncomputable def xSlices {n : ℕ} (v : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ)
    (b : Qubits 2) : QState (width (n + 1) 55 + 2) :=
  state (headTagTail 9) (fun r => phaseAnchorInput (fun a =>
    v (headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) r)), a)))

private theorem regularState_xSlices {n : ℕ} (v : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) :
    headedRegularState v = state 2 (xSlices v) := state_headPhase _ _

theorem run_firstRegularX {n : ℕ} (v : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) :
    runLayered (firstRegularX n) (headedRegularState v) =
      headedRegularState (groupDilationAction (xWord (coordinateMask (0 : Fin 9))) *ᵥ v) := by
  rw [regularState_xSlices, regularState_xSlices]
  change runLayered (underSelector (underSelector (flipSelector (width (n + 1) 55)))) (state 2 (xSlices v)) =
    state 2 (xSlices (groupDilationAction (xWord (coordinateMask (0 : Fin 9))) *ᵥ v))
  rw [run_underSelector_pair]
  apply congrArg (state 2 (n := width (n + 1) 55 + 2))
  funext b
  let pack (w : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) (d : Bool) :=
    state 55 (fun r => phaseAnchorInput (fun a =>
      w (headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) (controlCons d r))), a)))
  let g := xWord (coordinateMask (0 : Fin 9))
  change runLayered (flipSelector (width (n + 1) 55)) (retainedSelector (pack v)) =
    retainedSelector (pack (groupDilationAction g *ᵥ v))
  rw [run_flipSelector]
  apply congrArg (retainedSelector (n := width (n + 1) 55))
  funext d
  apply congrArg (state 55 (n := n + 1))
  funext r
  apply congrArg phaseAnchorInput
  funext a
  let tag := headedPauliLabels 9 (controlCons (b 0) (controlCons (b 1) (controlCons d r)))
  have hTag := headedTag_flip_X b (controlCons d r)
  change v (_, a) = (groupDilationAction g *ᵥ v) (tag, a)
  have hEntry : (groupDilationAction g *ᵥ v) (tag, a) = v ((g⁻¹ * tag.1, tag.2), a) := by
    classical
    simp [Matrix.mulVec, dotProduct, groupDilationAction_entry]
  rw [hEntry, show g⁻¹ = g from coordinateX_inverse]
  exact congrArg (fun y => v (y, a)) hTag

end QSampVerif.HNTest
