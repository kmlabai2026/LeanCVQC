import Theorems.Lem_QSampVerif_CCZOneBadWorkingKraus

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ PauliBinary
open scoped Matrix Classical MatrixOrder ComplexOrder Kronecker

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- For each ciphertext history the hidden plaintext branch is an
accepted instrument. Combining them maintains a joint bound when the
ciphertext residual sees only the outer history. -/
theorem nativeUseConditionalJoint_budget {O A D S T : Type*} [Fintype O] [Fintype A] [DecidableEq A]
    [Fintype D] [Fintype S] [DecidableEq S] [Fintype T]
    {J : O → Type*} [∀ o, Fintype (J o)] (K : ∀ o, J o → Matrix D A ℂ)
    (C : O → Matrix T S ℂ) (hK : ∀ o, (∑ j, (K o j)ᴴ * K o j) ≤ 1)
    (hC : (∑ o, (C o)ᴴ * C o) ≤ 1) :
    (∑ p : Sigma J, ((K p.1 p.2)ᴴ * K p.1 p.2) ⊗ₖ ((C p.1)ᴴ * C p.1)) ≤ 1 := by
  rw [Fintype.sum_sigma]
  let E (o : O) := (C o)ᴴ * C o
  let P (o : O) := ∑ j, (K o j)ᴴ * K o j
  have hReduce (o : O) :
      (∑ j, ((K o j)ᴴ * K o j) ⊗ₖ E o) = P o ⊗ₖ E o := by
    ext ⟨a,s⟩ ⟨d,t⟩
    simp only [P,Matrix.kronecker_apply,Matrix.sum_apply,Finset.sum_mul]
  have hL (o : O) : P o ⊗ₖ E o ≤ (1 : Matrix A A ℂ) ⊗ₖ E o := by
    apply Matrix.le_iff.mpr
    have hp := (Matrix.le_iff.mp (hK o)).kronecker (Matrix.posSemidef_conjTranspose_mul_self (C o))
    convert hp using 1
    ext ⟨a,s⟩ ⟨d,t⟩
    simp only [Matrix.sub_apply,Matrix.kronecker_apply,sub_mul,E,P]
  change (∑ o, ∑ j, ((K o j)ᴴ * K o j) ⊗ₖ E o) ≤ 1
  simp only [hReduce]
  refine (Finset.sum_le_sum (fun o _ => hL o)).trans ?_
  have hRight : (∑ o, (1 : Matrix A A ℂ) ⊗ₖ E o) = (1 : Matrix A A ℂ) ⊗ₖ (∑ o, E o) := by
    ext ⟨a,s⟩ ⟨d,t⟩
    simp only [Matrix.kronecker_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [hRight,← Matrix.one_kronecker_one]
  apply Matrix.le_iff.mpr
  have hp := (Matrix.PosSemidef.one : (1 : Matrix A A ℂ).PosSemidef).kronecker (Matrix.le_iff.mp hC)
  convert hp using 1
  ext ⟨a,s⟩ ⟨d,t⟩
  simp only [Matrix.sub_apply,Matrix.kronecker_apply,mul_sub,E]

/-- The actual local flagged-invocation instrument may vary with the
physical shift table and permutation. For each outer history its inner
sum still admits the same exact decoder reference budget. -/
theorem nativeUseBadWorkingKraus_decoder_reference {O S B : Type*} [Fintype O]
    [Fintype S] [DecidableEq S] [Fintype B]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (bad : Fin 14)
    (magic : O → CoordinateTriple v → ℂ) (mask : O → ∀ k, W v k)
    (hMagic : ∀ o, nativePlainMass (magic o) ≤ 1)
    (C : O → Matrix B (BinaryWord (DecoderPositions (Positions v)) × S) ℂ)
    (hC : (∑ o, (C o)ᴴ * C o) ≤ 1)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (s : ℝ) (hs : 0 ≤ s) :
    let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
    ∀ mods : (O × J) → SyndromeRegisters (Pad (Positions v)),
    let K (o : O) (p : J) := nativeUseBadWorkingKraus v split tr π (magic o) (mask o) p.1 p.2.1 p.2.2
    let ρ := (s : ℂ) • ((1 : Matrix (BinaryWord (DecoderPositions (Positions v)))
      (BinaryWord (DecoderPositions (Positions v))) ℂ) ⊗ₖ Ω)
    (∑ p : O × J, ‖oneBadCoefficient v bad (K p.1 p.2) (unpermuteSyndromeFlips π (mods p))‖^2 *
      refMass ρ (C p.1 * (decoderTerminalPauli bad (mods p) ⊗ₖ (1 : Matrix S S ℂ)))) ≤ ρ.trace.re := by
  dsimp only
  intro mods
  let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
  let K (o : O) (p : J) := nativeUseBadWorkingKraus v split tr π (magic o) (mask o) p.1 p.2.1 p.2.2
  let D (p : O × J) := C p.1
  have hJoint := nativeUseConditionalJoint_budget K C
    (fun o => nativeUseBadWorkingKraus_budget v split tr π (magic o) (mask o) (hMagic o)) hC
  have h' : (∑ p : O × J, ((K p.1 p.2)ᴴ * K p.1 p.2) ⊗ₖ ((D p)ᴴ * D p)) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_sigma] at hJoint
    exact hJoint
  exact oneBadDecoder_joint_referenceBudget v bad π mods (fun p : O × J => K p.1 p.2) D Ω hΩ s hs h'

end QSampVerif.CCZInjection
