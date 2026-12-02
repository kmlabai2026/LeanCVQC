import Theorems.Lem_QSampVerif_TriorthogonalDecoder
import Theorems.Lem_QSampVerif_TriorthogonalSyndromeExtraction

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open scoped Matrix Classical

abbrev ZeroAncilla := Fin 9 → ZMod 2

/-- Split the inverse encoder's output into the two data, three plus, and nine zero positions. -/
def decoderLogicals (p : Physical) : Logical := fun i => p (Fin.castAdd 9 (Fin.castAdd 3 i))

def decoderPluses (p : Physical) : Check := fun i => p (Fin.castAdd 9 (Fin.natAdd 2 i))

def decoderZeros (p : Physical) : ZeroAncilla := fun i => p (Fin.natAdd 5 i)

private def decoderSeed (l : Logical) (g : Check) (z : ZeroAncilla) : Physical :=
  @Fin.addCases 5 9 (fun _ => ZMod 2) (@Fin.addCases 2 3 (fun _ => ZMod 2) l g) z

private theorem seed_logicals (l : Logical) (g : Check) (z : ZeroAncilla) :
    decoderLogicals (decoderSeed l g z) = l := by
  funext i
  simp [decoderLogicals, decoderSeed]

private theorem seed_pluses (l : Logical) (g : Check) (z : ZeroAncilla) :
    decoderPluses (decoderSeed l g z) = g := by
  funext i
  simp [decoderPluses, decoderSeed]

private theorem seed_zeros (l : Logical) (g : Check) (z : ZeroAncilla) :
    decoderZeros (decoderSeed l g z) = z := by
  funext i
  simp [decoderZeros, decoderSeed]

private theorem seed_split (p : Physical) :
    decoderSeed (decoderLogicals p) (decoderPluses p) (decoderZeros p) = p := by
  funext i
  refine Fin.addCases (motive := fun j : Fin (5 + 9) =>
    decoderSeed (decoderLogicals p) (decoderPluses p) (decoderZeros p) j = p j) ?_ ?_ i
  · intro j
    refine Fin.addCases (motive := fun k : Fin (2 + 3) =>
      decoderSeed (decoderLogicals p) (decoderPluses p) (decoderZeros p) (Fin.castAdd 9 k) =
        p (Fin.castAdd 9 k)) ?_ ?_ j <;> intro k <;>
      simp [decoderSeed, decoderLogicals, decoderPluses]
  · intro j
    simp [decoderSeed, decoderZeros]

private theorem codeword_seed (l : Logical) (g : Check) :
    decoderSeed l g 0 ᵥ* encoderMatrix = codeword l g := by
  funext i
  unfold Matrix.vecMul dotProduct
  change (∑ j : Fin (5 + 9), decoderSeed l g 0 j * encoderMatrix j i) = _
  rw [Fin.sum_univ_add]
  have he (j : Fin 5) : encoderMatrix (Fin.castAdd 9 j) i = generator j i := by
    exact congrFun (@Fin.addCases_left 5 9 (fun _ => Physical) generator
      (fun r j => if zPivot r = j then 1 else 0) j) i
  simp [decoderSeed, codeword, encodeRows, he]

private theorem decoder_matches_codeword (p : Physical) (l : Logical) (g : Check) :
    p ᵥ* encoderMatrix = codeword l g ↔ decoderLogicals p = l ∧ decoderPluses p = g ∧ decoderZeros p = 0 := by
  constructor
  · intro h
    have h' := congrArg (· ᵥ* decoderMatrix) (h.trans (codeword_seed l g).symm)
    simp only [Matrix.vecMul_vecMul, encoder_mul_decoder, Matrix.vecMul_one] at h'
    rw [h', seed_logicals, seed_pluses, seed_zeros]
    simp
  · rintro ⟨h₁,h₂,h₃⟩
    rw [← seed_split p, h₁, h₂, h₃, codeword_seed]

/-- Actual ket pullback of the verified CNOT decoder. It retains the data and returns the
same independent |+> and |0> ancilla states used to prepare the code. -/
theorem decoderPullback_encodeOuterBlock {Ref : Type*} (ψ : Logical → Ref → ℂ)
    (p : Physical) (r : Ref) :
    decoderPullback (encodeOuterBlock ψ) p r =
      if decoderZeros p = 0 then (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) * ψ (decoderLogicals p) r else 0 := by
  unfold decoderPullback encodeOuterBlock
  simp only [decoder_matches_codeword]
  by_cases hz : decoderZeros p = 0
  · simp only [hz, and_true, if_true]
    have h (l : Logical) (g : Check) :
        (if decoderLogicals p = l ∧ decoderPluses p = g then
            (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) * ψ l r else 0) =
          if decoderLogicals p = l then
            if decoderPluses p = g then (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) * ψ l r else 0
          else 0 := by
      by_cases hl : decoderLogicals p = l <;> by_cases hg : decoderPluses p = g <;> simp [hl,hg]
    simp only [h, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp [hz]

private def blockwise {A B : Type*} (f : A → B) (p : Blocks A) : Blocks B :=
  (f p.1, f p.2.1, f p.2.2)

/-- The verified CNOT decoder acts on all three encoded blocks, including arbitrary
logical entanglement. Its three sets of syndrome-free ancillas are independent. -/
theorem decoderPullback_encodeThree {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : Blocks Physical) (r : Ref) :
    encodeThree ψ (blockwise (· ᵥ* encoderMatrix) p) r =
      if blockwise decoderZeros p = 0 then
        ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) * ψ (blockwise decoderLogicals p) r else 0 := by
  have h (l : Blocks Logical) (g : Blocks Check) :
      blockwise (· ᵥ* encoderMatrix) p =
          (codeword l.1 g.1, codeword l.2.1 g.2.1, codeword l.2.2 g.2.2) ↔
        blockwise decoderLogicals p = l ∧ blockwise decoderPluses p = g ∧ blockwise decoderZeros p = 0 := by
    rcases p with ⟨a,b,c⟩
    rcases l with ⟨x,y,z⟩
    rcases g with ⟨d,e,f⟩
    have h0 : (0 : Blocks ZeroAncilla) = (0,0,0) := rfl
    simp only [h0, blockwise, Prod.mk.injEq, decoder_matches_codeword]
    tauto
  unfold encodeThree
  simp only [h]
  by_cases hz : blockwise decoderZeros p = 0
  · simp only [hz, and_true, if_true]
    have h' (l : Blocks Logical) (g : Blocks Check) :
        (if blockwise decoderLogicals p = l ∧ blockwise decoderPluses p = g then
            ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) * ψ l r else 0) =
          if blockwise decoderLogicals p = l then
            if blockwise decoderPluses p = g then ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) * ψ l r else 0
          else 0 := by
      by_cases hl : blockwise decoderLogicals p = l <;> by_cases hg : blockwise decoderPluses p = g <;> simp [hl,hg]
    simp only [h', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp [hz]


/-- The literal transversal CCZ and CNOT decoder yield the two logical CCZ actions,
with the original independent preparation ancillas and arbitrary untouched reference. -/
theorem decodeAfterTransversalCCZ {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : Blocks Physical) (r : Ref) :
    let x := blockwise (· ᵥ* encoderMatrix) p
    PauliBinary.sign (parity x.1 x.2.1 x.2.2) * encodeThree ψ x r =
      if blockwise decoderZeros p = 0 then
        ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) *
          (PauliBinary.sign (parity (decoderLogicals p.1) (decoderLogicals p.2.1) (decoderLogicals p.2.2)) *
            ψ (blockwise decoderLogicals p) r)
      else 0 := by
  dsimp only
  rw [transversal_ccz_encodeThree]
  exact decoderPullback_encodeThree _ _ _

end QSampVerif.TriorthogonalCCZ
