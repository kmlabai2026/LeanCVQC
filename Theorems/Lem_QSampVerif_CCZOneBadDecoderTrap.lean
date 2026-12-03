import Theorems.Lem_QSampVerif_CCZOneBadRelevantCuts
import Theorems.Lem_QSampVerif_TrapCodeLowWeightParallelBell

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical

private abbrev Tape (v : ℕ) :=
  ∀ k : Fin (14*10), (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- The actual simultaneous decoder Bell branch is zero when an effective
fault hits the checked trap at one of the 22 relevant decoder readouts.
The fault includes the reconstructed incoming Pauli from the earlier
accepted syndrome, and the input Bell amplitudes may be entangled. -/
theorem oneBadDecoder_accepted_trap_zero {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (π : Equiv.Perm (Positions v))
    (q : Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel) (j : Fin 11 × Fin 2)
    (hAccept : decodeBellPairs v 11 π p r raw = some b)
    (hTrap : ¬ (oneBadReadSupport v split bad q syndrome decoder (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked) :
    let e i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).1
    let f i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).2
    attackedBellPairs v 11 π p r e f ψ raw = 0 := by
  dsimp only
  let e i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).1
  let f i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).2
  change attackedBellPairs v 11 π p r e f ψ raw = 0
  apply attackedBellPairs_accepted_trap_zero v 11 π p r e f ψ raw b hAccept j.1
  by_cases hx : j.2 = 0
  · left
    simpa only [oneBadReadSupport,oneBadReadBasis,hx,if_true,e] using hTrap
  · right
    simpa only [oneBadReadSupport,oneBadReadBasis,hx,if_false,f] using hTrap

/-- The exact accepted effective decoder density is zero through any
subsequent physical operator at a checked-trap hit, even for arbitrary
Fourier weight and arbitrary fixed original Bell keys. -/
theorem oneBadDecoder_accepted_trap_density_zero {Ref Out : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (π : Equiv.Perm (Positions v))
    (q : Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel) (j : Fin 11 × Fin 2)
    (G : Matrix Out Ref ℂ)
    (hTrap : ¬ (oneBadReadSupport v split bad q syndrome decoder (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked) :
    let e i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).1
    let f i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).2
    (if decodeBellPairs v 11 π p r raw = some b then
      amplitudeDensity (G *ᵥ attackedBellPairs v 11 π p r e f ψ raw) else 0) = 0 := by
  dsimp only
  split
  next hAccept =>
    have hz := oneBadDecoder_accepted_trap_zero v split bad π q syndrome decoder p r ψ raw b j hAccept hTrap
    dsimp only at hz
    rw [hz,Matrix.mulVec_zero]
    ext a b
    simp [amplitudeDensity,Matrix.vecMulVec_apply]
  next => rfl

end QSampVerif.CCZInjection
