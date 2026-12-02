import Theorems.Lem_QSampVerif_TriorthogonalSyndrome

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary
open scoped Matrix

/-- The exact completed generator used by the source's reversible outer encoder. -/
def encoderMatrix : Matrix (Fin 14) (Fin 14) (ZMod 2) :=
  Fin.addCases (motive := fun _ : Fin (5 + 9) => Physical) generator
    (fun r j => if zPivot r = j then 1 else 0)

/-- The inverse over the binary field, certified by the two matrix products below. -/
def decoderMatrix : Matrix (Fin 14) (Fin 14) (ZMod 2) :=
  !![1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0;
     1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1;
     1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

set_option maxRecDepth 16000 in
theorem encoder_mul_decoder : encoderMatrix * decoderMatrix = 1 := by
  have h : ∀ i j : Fin 14, ((encoderMatrix * decoderMatrix) i j) =
      if i = j then 1 else 0 := by decide
  ext i j
  simpa only [Matrix.one_apply] using h i j

set_option maxRecDepth 16000 in
theorem decoder_mul_encoder : decoderMatrix * encoderMatrix = 1 := by
  have h : ∀ i j : Fin 14, ((decoderMatrix * encoderMatrix) i j) =
      if i = j then 1 else 0 := by decide
  ext i j
  simpa only [Matrix.one_apply] using h i j

/-- Column elimination of the displayed encoder, expanded into CNOTs in execution order. -/
def decoderCnots : List (Fin 14 × Fin 14) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (7, 1), (1, 7),
   (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (2, 3), (3, 2), (2, 3),
   (2, 0), (2, 1), (2, 5), (2, 7), (2, 8), (2, 10), (2, 12), (3, 5), (3, 6),
   (3, 7), (3, 8), (3, 9), (3, 12), (3, 13), (4, 0), (4, 1), (4, 2), (4, 6),
   (4, 7), (4, 8), (4, 11), (4, 13), (5, 6), (6, 5), (5, 6), (5, 0), (5, 1),
   (5, 2), (5, 4), (5, 7), (5, 8), (5, 11), (5, 13), (7, 0), (7, 1), (7, 2),
   (7, 4), (7, 5), (7, 8), (7, 11), (7, 13)]

set_option maxRecDepth 16000 in
theorem decoderCnots_distinct : ∀ g ∈ decoderCnots, g.1 ≠ g.2 := by decide

/-- A CNOT acts on a binary row by adding its control bit into its target. -/
def cnotRow (g : Fin 14 × Fin 14) (a : Physical) : Physical :=
  Function.update a g.2 (a g.2 + a g.1)

private theorem cnotRow_vecMul (g : Fin 14 × Fin 14) (a : Physical)
    (M : Matrix (Fin 14) (Fin 14) (ZMod 2)) :
    cnotRow g (a ᵥ* M) = a ᵥ* (fun i => cnotRow g (M i)) := by
  funext j
  change Function.update (a ᵥ* M) g.2 ((a ᵥ* M) g.2 + (a ᵥ* M) g.1) j =
    ∑ i, a i * Function.update (M i) g.2 (M i g.2 + M i g.1) j
  by_cases h : j = g.2
  · subst j
    simp [Matrix.vecMul, dotProduct, Function.update_self, mul_add, Finset.sum_add_distrib]
  · simp [Function.update_of_ne h, Matrix.vecMul, dotProduct]

private theorem foldRows (word : List (Fin 14 × Fin 14)) (a : Physical)
    (M : Matrix (Fin 14) (Fin 14) (ZMod 2)) :
    word.foldl (fun a g => cnotRow g a) (a ᵥ* M) =
      a ᵥ* word.foldl (fun M g i => cnotRow g (M i)) M := by
  induction word generalizing M with
  | nil => rfl
  | cons g gs ih =>
    let N : Matrix (Fin 14) (Fin 14) (ZMod 2) := fun i => cnotRow g (M i)
    change gs.foldl (fun a g => cnotRow g a) (cnotRow g (a ᵥ* M)) =
      a ᵥ* gs.foldl (fun M g i => cnotRow g (M i)) N
    rw [cnotRow_vecMul]
    exact ih N

private def foldedDecoder : Matrix (Fin 14) (Fin 14) (ZMod 2) :=
  decoderCnots.foldl (fun M g i => cnotRow g (M i)) 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem decoderRowMatrix : foldedDecoder = decoderMatrix := by
  have h :
      (List.finRange 14).all (fun i => (List.finRange 14).all
        (fun j => decide (foldedDecoder i j = decoderMatrix i j))) = true := by decide
  ext i j
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))) j
    (List.mem_finRange j))

/-- The written-out native CNOT decoder acts by exactly the certified inverse. -/
theorem decoderCnots_action (a : Physical) :
    decoderCnots.foldl (fun a g => cnotRow g a) a = a ᵥ* decoderMatrix := by
  have h := foldRows decoderCnots a 1
  rw [Matrix.vecMul_one] at h
  change decoderCnots.foldl (fun a g => cnotRow g a) a = a ᵥ* foldedDecoder at h
  simpa only [decoderRowMatrix] using h

/-- Ket-label row transform across the inverse encoder. -/
def decoderPullback {Ref : Type*} (ψ : Physical → Ref → ℂ) (a : Physical) (r : Ref) : ℂ :=
  ψ (a ᵥ* encoderMatrix) r

/-- Phase labels propagate by the transpose, and bit-flip labels by the inverse. -/
theorem decoderPauliPropagation {Ref : Type*} (x z : Physical) (ψ : Physical → Ref → ℂ)
    (a : Physical) (r : Ref) :
    decoderPullback (GardenHose.frame (z, x) ψ) a r =
      GardenHose.frame (encoderMatrix *ᵥ z, x ᵥ* decoderMatrix) (decoderPullback ψ) a r := by
  unfold decoderPullback GardenHose.frame
  have hX : (a + x ᵥ* decoderMatrix) ᵥ* encoderMatrix = a ᵥ* encoderMatrix + x := by
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, decoder_mul_encoder, Matrix.vecMul_one]
  have hPhase : z ⬝ᵥ (a ᵥ* encoderMatrix + x) =
      (encoderMatrix *ᵥ z) ⬝ᵥ (a + x ᵥ* decoderMatrix) := by
    rw [← hX, dotProduct_comm z, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  simp only [hX, hPhase]

/-- The first retained logical coordinate before the final Hadamard. -/
theorem decoderFirstMask (i : Fin 14) (a b : ZMod 2) :
    ((Pi.single i a : Physical) ᵥ* decoderMatrix) 0 = a * decoderMatrix i 0 ∧
      (encoderMatrix *ᵥ (Pi.single i b : Physical)) 0 = encoderMatrix 0 i * b := by
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, ite_mul, mul_ite]

/-- The physical coordinates whose reconstructed mask reaches the first retained wire. -/
theorem decoder_retained_support : ∀ i : Fin 14,
    decoderMatrix i 0 = (if i.val < 3 then 1 else 0) ∧
      encoderMatrix 0 i = (if i.val < 7 then 1 else 0) := by
  decide

/-- First-output masks including the final Hadamard on the third track. The masks are
fixed by the public coordinate and selected syndrome-register labels. -/
def retainedCoordinatePauli {ι : Type*} (i : Fin 14)
    (a b : Fin 3 → TrapCode.BinaryWord ι) :
    (Fin 3 → TrapCode.BinaryWord ι) × (Fin 3 → TrapCode.BinaryWord ι) :=
  let x := fun r j => a r j * decoderMatrix i 0
  let z := fun r j => encoderMatrix 0 i * b r j
  (fun r => if r = 2 then z r else x r, fun r => if r = 2 then x r else z r)

theorem retainedCoordinatePauli_bits {ι : Type*} (i : Fin 14)
    (a b : Fin 3 → TrapCode.BinaryWord ι) (r : Fin 3) (j : ι) :
    let x := ((Pi.single i (a r j) : Physical) ᵥ* decoderMatrix) 0
    let z := (encoderMatrix *ᵥ (Pi.single i (b r j) : Physical)) 0
    ((retainedCoordinatePauli i a b).1 r j, (retainedCoordinatePauli i a b).2 r j) =
      if r = 2 then (z, x) else (x, z) := by
  simp only [retainedCoordinatePauli, (decoderFirstMask i (a r j) (b r j)).1,
    (decoderFirstMask i (a r j) (b r j)).2]
  split <;> rfl

end QSampVerif.TriorthogonalCCZ
