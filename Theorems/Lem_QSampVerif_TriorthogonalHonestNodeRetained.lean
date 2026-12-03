import Theorems.Lem_QSampVerif_TriorthogonalHonestNode

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode

/-- At a fixed accepted original report tuple, the physically retained
ciphertext amplitude factors from all 39 discarded ciphertexts. The
original report scalar is assigned to the retained triple. -/
theorem runHonestNode_retained_factor {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (S : HonestNodeResources v) (k final : RegisterKeys v 42)
    (η : Ref → ℂ) (raw : HonestNodeReports v) (c : ℂ)
    (hRaw : honestNodeTrace Ref π S k raw = some (final,c)) :
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∃ f : RegisterBasis v 42 → Ref → ℂ,
        runHonestNode π S k
          (encodeRegister v 42 π k (fun a r => initializeThreeOuterBlocks η (transversalBasis a) r)) raw =
            some (final,f) ∧
        ∀ (a : RegisterBasis v 3) (o : OutsideSelection firstCandidateAddress → Report v) (r : Ref),
          f ((selectedRegister firstCandidateAddress (Report v)).symm (a,o)) r =
            (c * (authenticatedMagicColumn π (final ∘ firstCandidateAddress) a * η r)) * outside o := by
  obtain ⟨outside,hWeight,hPoint⟩ := decodedCipher_selected_factor π final η
  let magic (b : Qubits 3) : ℂ := (CCZInjection.magicState (b 0,b 1,b 2) : ℂ)
  let f : RegisterBasis v 42 → Ref → ℂ :=
    c • encodeRegister v 42 π final (decodedColumns magic magic η)
  refine ⟨outside,hWeight,f,?_,?_⟩
  · rw [runHonestNode_factor π S k η raw, hRaw]
    rfl
  · intro a o r
    have h := hPoint a o r
    change encodeRegister v 42 π final (decodedColumns magic magic η)
      ((selectedRegister firstCandidateAddress (Report v)).symm (a,o)) r = _ at h
    simp only [f, Pi.smul_apply, smul_eq_mul, h, mul_assoc]

end QSampVerif.TriorthogonalCCZ
