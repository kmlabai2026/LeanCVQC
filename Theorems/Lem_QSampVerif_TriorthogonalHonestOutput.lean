import Theorems.Lem_QSampVerif_TriorthogonalDecoderState
import Theorems.Lem_QSampVerif_AuthenticatedRegisterReadout

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode
open scoped Matrix Classical

/-- One candidate is formed by the same logical coordinate across the three
decoded outer blocks. -/
def logicalColumn (p : Blocks Logical) (j : Fin 2) : Qubits 3 :=
  ![decide (p.1 j = 1), decide (p.2.1 j = 1), decide (p.2.2 j = 1)]

/-- The exact phase-state column before its last Hadamard. -/
noncomputable def phaseResourceColumn (b : Qubits 3) : ℝ :=
  (RealInstr.ccz 0 1 2).apply (fun _ => (Real.sqrt 2)⁻¹ ^ 3) b

private theorem sign_bitTriple (a b c : ZMod 2) :
    PauliBinary.sign (a*b*c) =
      (CCZInjection.sign (decide (a = 1) && decide (b = 1) && decide (c = 1)) : ℂ) := by
  let u := decide (a = 1) && decide (b = 1) && decide (c = 1)
  have h : a*b*c = 0 ↔ u = false := by dsimp [u]; decide +revert
  change PauliBinary.sign (a*b*c) = (CCZInjection.sign u : ℂ)
  cases hu : u
  · simp [PauliBinary.sign, CCZInjection.sign, h.mpr hu]
  · have hn : a*b*c ≠ 0 := fun hz => (by decide : true ≠ false) (hu.symm.trans (h.mp hz))
    simp [PauliBinary.sign, CCZInjection.sign, hn]

/-- The first and second decoded logical triples are separate CCZ phase
states. Any untouched reference amplitude remains a common factor. -/
theorem honestLogicalColumns {Ref : Type*} (η : Ref → ℂ) (l : Blocks Logical) (r : Ref) :
    PauliBinary.sign (parity l.1 l.2.1 l.2.2) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η r) =
      (phaseResourceColumn (logicalColumn l 0) : ℂ) *
        (phaseResourceColumn (logicalColumn l 1) : ℂ) * η r := by
  have h (j : Fin 2) :
      (phaseResourceColumn (logicalColumn l j) : ℂ) =
        PauliBinary.sign (l.1 j * l.2.1 j * l.2.2 j) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 := by
    rw [sign_bitTriple]
    change ((if _ then -((Real.sqrt 2)⁻¹ ^ 3) else (Real.sqrt 2)⁻¹ ^ 3 : ℝ) : ℂ) = _
    cases hd : decide (l.1 j = 1) && decide (l.2.1 j = 1) && decide (l.2.2 j = 1) <;>
      simp [CCZInjection.sign, hd, logicalColumn]
  rw [h 0, h 1, parity, Fin.sum_univ_two, PauliBinary.sign_add]
  ring

private def allBlocks {A B : Type*} (f : A → B) (p : Blocks A) : Blocks B :=
  (f p.1, f p.2.1, f p.2.2)

/-- Honest transversal application followed by the checked literal CNOT
decoder leaves its independent ancillas and the two expected candidates. -/
theorem honestDecodedPhaseColumns {Ref : Type*} (η : Ref → ℂ) (p : Blocks Physical) (r : Ref) :
    let x := allBlocks (· ᵥ* encoderMatrix) p
    let l := allBlocks decoderLogicals p
    PauliBinary.sign (parity x.1 x.2.1 x.2.2) *
        encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) x r =
      if allBlocks decoderZeros p = 0 then
        ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) *
          ((phaseResourceColumn (logicalColumn l 0) : ℂ) *
           (phaseResourceColumn (logicalColumn l 1) : ℂ) * η r)
      else 0 := by
  have h := decodeAfterTransversalCCZ
    (fun (_ : Blocks Logical) t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r
  dsimp only
  calc
    _ = if allBlocks decoderZeros p = 0 then
          ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) *
            (PauliBinary.sign (parity (allBlocks decoderLogicals p).1
              (allBlocks decoderLogicals p).2.1 (allBlocks decoderLogicals p).2.2) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η r))
        else 0 := h
    _ = _ := by rw [honestLogicalColumns]

/-- The literal final Hadamard on the target of a decoded candidate produces
the magic state consumed by the verified injection circuit. -/
theorem phaseResourceColumn_finalH (b : Qubits 3) :
    logicalHadamardAt 2 (fun x (_ : Unit) => (phaseResourceColumn x : ℂ)) b () =
      (CCZInjection.magicState (b 0,b 1,b 2) : ℂ) := by
  have h := logicalInstruction_real (.h (2 : Fin 3)) (fun x (_ : Unit) => phaseResourceColumn x) b ()
  change logicalHadamardAt 2 (fun x (_ : Unit) => (phaseResourceColumn x : ℂ)) b () =
    (((RealInstr.h (2 : Fin 3)).apply phaseResourceColumn b : ℝ) : ℂ) at h
  rw [h]
  exact congrArg (fun s : ℝ => (s : ℂ))
    (congrFun CCZInjection.magicState_eq_realCircuit b).symm

/-- Applying the two final Hadamards to the decoded columns factors as the
tensor product of two correct injection states, with arbitrary reference. -/
theorem honestCandidateMagicPair {Ref : Type*} (η : Ref → ℂ) (b₀ b₁ : Qubits 3) (r : Ref) :
    (∑ c₀ : Bool, ∑ c₁ : Bool,
      hadamard (b₀ 2) c₀ * hadamard (b₁ 2) c₁ *
      ((phaseResourceColumn (Function.update b₀ 2 c₀) : ℂ) *
       (phaseResourceColumn (Function.update b₁ 2 c₁) : ℂ) * η r)) =
     (CCZInjection.magicState (b₀ 0,b₀ 1,b₀ 2) : ℂ) *
       (CCZInjection.magicState (b₁ 0,b₁ 1,b₁ 2) : ℂ) * η r := by
  rw [← phaseResourceColumn_finalH b₀, ← phaseResourceColumn_finalH b₁]
  simp only [logicalHadamardAt, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c₀ _ => Finset.sum_congr rfl (fun c₁ _ => ?_))
  ring


/-- The exact injection resource has unit weight. -/
theorem magicColumn_weight :
    (∑ b : Qubits 3, ‖(CCZInjection.magicState (b 0,b 1,b 2) : ℂ)‖ ^ 2) = 1 := by
  change (∑ b : Qubits 3, ‖(CCZInjection.magicState (CCZInjection.wireBasis b) : ℂ)‖ ^ 2) = 1
  rw [← Equiv.sum_comp CCZInjection.wireBasis.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [CCZInjection.magicState]

end QSampVerif.TriorthogonalCCZ

namespace QSampVerif.TrapCode

open QAlgorithms

/-- Summing over all physical words preserves the total encoding norm, with
each strict rejection contributing zero. -/
theorem encodeRegister_total_weight {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) (r : Ref) :
    (∑ a, ‖encodeRegister v n π k ψ a r‖ ^ 2) = ∑ b, ‖ψ b r‖ ^ 2 := by
  classical
  let w (a : RegisterBasis v n) := ‖encodeRegister v n π k ψ a r‖ ^ 2
  calc
    _ = ∑ a : RegisterBasis v n, ∑ b : Qubits n,
        if decodeRegisterZ v n π k a = some b then w a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      cases hD : decodeRegisterZ v n π k a with
      | none => simp [hD, w, encodeRegister_decodeZ_factor]
      | some b => simp [w]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun b _ => encodeRegister_decodeZ_weight v n π k ψ b r)

end QSampVerif.TrapCode

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode

/-- A decoded ideal candidate, authenticated under its own surviving keys. -/
noncomputable def authenticatedMagicColumn {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 3) (a : RegisterBasis v 3) : ℂ :=
  encodeRegister v 3 π k (fun b (_ : Unit) => (CCZInjection.magicState (b 0,b 1,b 2) : ℂ)) a ()

theorem authenticatedMagicColumn_weight {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 3) : (∑ a, ‖authenticatedMagicColumn π k a‖ ^ 2) = 1 := by
  unfold authenticatedMagicColumn
  exact (encodeRegister_total_weight v 3 π k _ ()).trans magicColumn_weight

/-- Discard the second physical ciphertext candidate while preserving the
complete ket-bra coordinates of the first candidate and reference. -/
theorem discardSecondMagicCandidate {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k₀ k₁ : RegisterKeys v 3) (η : Ref → ℂ)
    (a a' : RegisterBasis v 3) (r s : Ref) :
    (∑ d : RegisterBasis v 3,
      (authenticatedMagicColumn π k₀ a * authenticatedMagicColumn π k₁ d * η r) *
        star (authenticatedMagicColumn π k₀ a' * authenticatedMagicColumn π k₁ d * η s)) =
      (authenticatedMagicColumn π k₀ a * η r) * star (authenticatedMagicColumn π k₀ a' * η s) := by
  let F := authenticatedMagicColumn π k₁
  let C := (authenticatedMagicColumn π k₀ a * η r) *
    star (authenticatedMagicColumn π k₀ a' * η s)
  have h (d : RegisterBasis v 3) : F d * star (F d) = ((‖F d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.mul_conj _
  have h1 : (∑ d, F d * star (F d)) = 1 := by
    simp only [h, ← Complex.ofReal_sum]
    exact congrArg (fun x : ℝ => (x : ℂ)) (authenticatedMagicColumn_weight π k₁)
  calc
    _ = ∑ d, C * (F d * star (F d)) := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [C, F, star_mul]
      ring
    _ = C := by rw [← Finset.mul_sum, h1, mul_one]

end QSampVerif.TriorthogonalCCZ
