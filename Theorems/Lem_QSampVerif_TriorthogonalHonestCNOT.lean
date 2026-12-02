import Theorems.Lem_QSampVerif_CCZDecoderHistory
import Theorems.Lem_QSampVerif_CCZUseActiveKeys
import Theorems.Lem_QSampVerif_TriorthogonalDecoderState

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Matrix

private theorem cnotRow_selfInverse (g : Fin 14 × Fin 14) (h : g.1 ≠ g.2) (a : Physical) :
    cnotRow g (cnotRow g a) = a := by
  unfold cnotRow
  simp only [Function.update_self, Function.update_of_ne h, Function.update_idem]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]

private theorem reverseCnotRows (xs : List (Fin 14 × Fin 14)) (hd : ∀ g ∈ xs, g.1 ≠ g.2)
    (a : Physical) :
    xs.reverse.foldl (fun p g => cnotRow g p) (xs.foldl (fun p g => cnotRow g p) a) = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (fun p hp => hd p (by simp [hp])), cnotRow_selfInverse g (hd g (by simp))]

/-- Reverse exactly the public synthesized decoder's 59 CNOTs to realize
the source's completed-generator encoder. -/
theorem encoderCnots_action (a : Physical) :
    decoderCnots.reverse.foldl (fun p g => cnotRow g p) a = a ᵥ* encoderMatrix := by
  have h := reverseCnotRows decoderCnots decoderCnots_distinct (a ᵥ* encoderMatrix)
  rw [decoderCnots_action, Matrix.vecMul_vecMul, encoder_mul_decoder, Matrix.vecMul_one] at h
  exact h

abbrev OuterCnot := {g : Fin 14 × Fin 14 // g.1 ≠ g.2}

/-- The executable decoder word, with distinct control/target witnesses. -/
def outerDecoderGates : List OuterCnot :=
  decoderCnots.attach.map (fun g => ⟨g.1,decoderCnots_distinct g.1 g.2⟩)

theorem outerDecoderGates_erase :
    outerDecoderGates.map Subtype.val = decoderCnots := by
  simp only [outerDecoderGates, List.map_map, Function.comp_def]
  exact List.attach_map_subtype_val decoderCnots

/-- The actual preparation runs the same distinct gates in reverse. -/
def outerEncoderGates : List OuterCnot := outerDecoderGates.reverse

/-- Literal chronological CNOT execution, addressed into any live register. -/
def runAddressedCnotCipher {Ref G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (ψ : RegisterBasis v n → Ref → ℂ) : RegisterBasis v n → Ref → ℂ :=
  gs.foldl (fun f g => physicalCNOTAt (address g) f) ψ

/-- Apply the exact verifier mask updates through the same CNOT sequence. -/
noncomputable def runAddressedCnotKeys {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (k : RegisterKeys v n) : RegisterKeys v n :=
  gs.foldl (fun f g => registerCNOTKeys (address g) f) k

noncomputable def runAddressedCnotLogical {Ref G : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (ψ : Qubits n → Ref → ℂ) : Qubits n → Ref → ℂ :=
  gs.foldl (fun f g => logicalCNOTAt (address g) f) ψ

private theorem cnotCipher_cons {Ref G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (g : G) (gs : List G) (ψ : RegisterBasis v n → Ref → ℂ) :
    runAddressedCnotCipher address (g :: gs) ψ =
      runAddressedCnotCipher address gs (physicalCNOTAt (address g) ψ) := rfl

private theorem cnotKeys_cons {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (g : G) (gs : List G) (k : RegisterKeys v n) :
    runAddressedCnotKeys address (g :: gs) k =
      runAddressedCnotKeys address gs (registerCNOTKeys (address g) k) := rfl

private theorem cnotPlain_cons {Ref G : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (g : G) (gs : List G) (ψ : Qubits n → Ref → ℂ) :
    runAddressedCnotLogical address (g :: gs) ψ =
      runAddressedCnotLogical address gs (logicalCNOTAt (address g) ψ) := rfl

/-- Exact authenticated action of an addressed CNOT sequence, retaining
an arbitrary coherent reference and the ordered physical pad updates. -/
theorem runAddressedCnotCipher_factor {Ref G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) :
    runAddressedCnotCipher address gs (encodeRegister v n π k ψ) =
      encodeRegister v n π (runAddressedCnotKeys address gs k) (runAddressedCnotLogical address gs ψ) := by
  induction gs generalizing k ψ with
  | nil => rfl
  | cons g gs ih =>
    have e : physicalCNOTAt (address g) (encodeRegister v n π k ψ) =
        encodeRegister v n π (registerCNOTKeys (address g) k) (logicalCNOTAt (address g) ψ) :=
      funext fun a => funext fun r => physicalCNOTAt_factor (address g) π k ψ a r
    rw [cnotCipher_cons, cnotKeys_cons, cnotPlain_cons, e]
    exact ih (registerCNOTKeys (address g) k) (logicalCNOTAt (address g) ψ)

private def outerCnotAddress (g : OuterCnot) : Fin 2 ↪ Fin 14 :=
  useAddressPair g.1.1 g.1.2 g.2

abbrev runOuterCnotCipher {Ref : Type*} {v : ℕ} :=
  runAddressedCnotCipher (Ref := Ref) (v := v) outerCnotAddress

noncomputable abbrev runOuterCnotKeys {v : ℕ} :=
  runAddressedCnotKeys (v := v) outerCnotAddress

noncomputable abbrev runOuterCnotLogical {Ref : Type*} :=
  runAddressedCnotLogical (Ref := Ref) outerCnotAddress

private theorem logicalCnot_binary {Ref : Type*} (g : OuterCnot) (ψ : Qubits 14 → Ref → ℂ)
    (a : Physical) (r : Ref) :
    logicalCNOTAt (useAddressPair g.1.1 g.1.2 g.2) ψ (bitsEquiv 14 a) r =
      ψ (bitsEquiv 14 (cnotRow g.1 a)) r := by
  apply congrArg (fun x => ψ x r)
  funext i
  change Function.update (bitsEquiv 14 a) g.1.2
      (xor (bitsEquiv 14 a g.1.1) (bitsEquiv 14 a g.1.2)) i =
      bitsEquiv 14 (Function.update a g.1.2 (a g.1.2 + a g.1.1)) i
  by_cases h : i = g.1.2
  · subst i
    rw [Function.update_self]
    change xor (decide (a g.1.1 = 1)) (decide (a g.1.2 = 1)) =
        decide (Function.update a g.1.2 (a g.1.2 + a g.1.1) g.1.2 = 1)
    rw [Function.update_self]
    exact (by decide : ∀ x y : ZMod 2,
      xor (decide (x = 1)) (decide (y = 1)) = decide (y+x = 1)) _ _
  rw [Function.update_of_ne h]
  change decide (a i = 1) = decide (Function.update a g.1.2 (a g.1.2 + a g.1.1) i = 1)
  rw [Function.update_of_ne h]

private theorem logicalCnotWord_binary {Ref : Type*} (gs : List OuterCnot) (ψ : Qubits 14 → Ref → ℂ)
    (a : Physical) (r : Ref) :
    runOuterCnotLogical gs ψ (bitsEquiv 14 a) r =
      ψ (bitsEquiv 14 ((gs.reverse.map Subtype.val).foldl (fun p g => cnotRow g p) a)) r := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change runOuterCnotLogical gs (logicalCNOTAt (useAddressPair g.1.1 g.1.2 g.2) ψ) (bitsEquiv 14 a) r = _
    rw [ih, logicalCnot_binary, List.reverse_cons, List.map_append, List.foldl_append]
    rfl

/-- The viewed amplitude of the actual gate word is the decoder's matrix
pullback, with orientation reversed from its forward computational label map. -/
theorem runOuterCnotLogical_decoder {Ref : Type*} (ψ : Qubits 14 → Ref → ℂ) (a : Physical) (r : Ref) :
    runOuterCnotLogical outerDecoderGates ψ (bitsEquiv 14 a) r =
      ψ (bitsEquiv 14 (a ᵥ* encoderMatrix)) r := by
  rw [logicalCnotWord_binary, List.map_reverse, outerDecoderGates_erase, encoderCnots_action]

/-- The actual preparation CNOT sequence has the expected inverse pullback. -/
theorem runOuterCnotLogical_encoder {Ref : Type*} (ψ : Qubits 14 → Ref → ℂ) (a : Physical) (r : Ref) :
    runOuterCnotLogical outerEncoderGates ψ (bitsEquiv 14 a) r =
      ψ (bitsEquiv 14 (a ᵥ* decoderMatrix)) r := by
  rw [logicalCnotWord_binary, outerEncoderGates, List.reverse_reverse, outerDecoderGates_erase,
    decoderCnots_action]


private theorem sqrtEight_eq : (Real.sqrt 8 : ℝ) = (Real.sqrt 2) ^ 3 := by
  rw [show (8 : ℝ) = 2*2*2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2*2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The source's five independent plus states and nine zero states, before
the 59-CNOT encoder, with the untouched reference still a separate factor. -/
noncomputable def outerInitialization {Ref : Type*} (η : Ref → ℂ) (a : Qubits 14) (r : Ref) : ℂ :=
  if decoderZeros ((bitsEquiv 14).symm a) = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^5 * η r else 0

/-- The literal authenticated synthesis creates an honest outer encoding
from the prepared register, with the exact chronological CNOT keys. -/
theorem initializeOuterCipher {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 14) (η : Ref → ℂ) :
    runOuterCnotCipher outerEncoderGates (encodeRegister v 14 π k (outerInitialization η)) =
      encodeRegister v 14 π (runOuterCnotKeys outerEncoderGates k)
        (fun a r => encodeOuterBlock
          (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^2 * η t) ((bitsEquiv 14).symm a) r) := by
  unfold runOuterCnotCipher runOuterCnotKeys
  rw [runAddressedCnotCipher_factor]
  congr 1
  funext a r
  obtain ⟨p,rfl⟩ := (bitsEquiv 14).surjective a
  rw [show runAddressedCnotLogical outerCnotAddress outerEncoderGates (outerInitialization η)
      (bitsEquiv 14 p) r = _ from runOuterCnotLogical_encoder (outerInitialization η) p r,
    Equiv.symm_apply_apply]
  have hp := decoderPullback_encodeOuterBlock
    (fun (_ : Logical) t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^2 * η t) (p ᵥ* decoderMatrix) r
  unfold decoderPullback at hp
  rw [Matrix.vecMul_vecMul, decoder_mul_encoder, Matrix.vecMul_one] at hp
  rw [hp]
  unfold outerInitialization
  have hCoeff : (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^3 := by
    rw [sqrtEight_eq, ← inv_pow, Complex.ofReal_pow]
  rw [Equiv.symm_apply_apply, hCoeff]
  split <;> ring

end QSampVerif.TriorthogonalCCZ
