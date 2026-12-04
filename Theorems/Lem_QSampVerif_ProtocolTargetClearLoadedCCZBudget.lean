import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedCCZCoreMass
import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedCCZRetire

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev W (v j : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v j)

/-- The arbitrary carried CCZ branch in its reduced gate coordinates,
with exactly the original unused partners now in the retired register. -/
noncomputable def targetClearLoadedCCZGateBranch {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (mask : ∀ j, W v j) (b : UseDecodedRecord) (y : NativeUseBareBranchWords v π b 0 10)
    (ψ : TargetGateLivePast v lam C R i → ℂ) : TargetGateLivePast v lam C R (i.val+1) → ℂ :=
  let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
  targetClearLoadedCCZReturn i a d e hGate (useDecodedBit b.2.2)
    (nativeUseBareBranchMatrix v split tracks π b mask 0 10 (by decide) y *ᵥ targetClearLoadedCCZBare i op ψ)

/-- All strict CCZ records share the same bare six-packet input, even
when their private order differs. Retiring the original normalized
alternative members leaves the single clear mass budget. -/
theorem targetClearLoadedCCZGateBranch_strictMass_le {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (mask : ∀ j, W v j) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    (∑ b : UseDecodedRecord, ∑ y : NativeUseBareBranchWords v π b 0 10,
      nativePlainMass (targetClearLoadedCCZGateBranch π split tracks i a d e hGate mask b y ψ)) ≤
      nativePlainMass ψ := by
  let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
  let core := targetClearLoadedCCZBare i op ψ
  have hRow (b : UseDecodedRecord) (y : NativeUseBareBranchWords v π b 0 10) :
      nativePlainMass (targetClearLoadedCCZGateBranch π split tracks i a d e hGate mask b y ψ) =
        nativePlainMass (nativeUseBareBranchMatrix v split tracks π b mask 0 10 (by decide) y *ᵥ core) :=
    targetClearLoadedCCZReturn_mass i a d e hGate (useDecodedBit b.2.2) _
  simp only [hRow]
  exact (nativeUseBareBranchMatrix_total_mass_le v split tracks π mask core).trans
    (targetClearLoadedCCZBare_mass i op ψ).le

end QSampVerif
