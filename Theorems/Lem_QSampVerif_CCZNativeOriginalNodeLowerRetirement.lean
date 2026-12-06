import Theorems.Lem_QSampVerif_CCZNativeOriginalLowerPadAverage
import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeHandoff
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodePhysicalTail

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- At the actual original syndrome cut, average only the original
retired lower keys. Both labels use the same physical lower-bank
chart. The decoder guard, actual response matrices, and all other
coherent data continue through the actual original native tail. -/
theorem originalNodePhysicalAfterUse_lowerAverage {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (records : Fin 14 → UseBankReports v)
    (cap : ℕ) (F : NativePacketPathFields n) (keys : RegisterKeys v 78)
    (bell : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (ψ : QState ambient) :
    let E := P.originalNodeSyndromeLowerBasis node member split tr
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π
    let Tail := originalNodePhysicalAfterUse π cap F keys bell d
    let χ (i j : SyndromeRetiredBank v) (x : Qubits ambient) :=
      if (E x).1 = i then ψ (E.symm (j,(E x).2)) else 0
    (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ l : Lower v, Tail (amplitudeDensity ((G' * L l) *ᵥ ψ)) =
      (Fintype.card (SyndromeRetiredBank v) : ℂ)⁻¹ • ∑ i : SyndromeRetiredBank v,
        ∑ j : SyndromeRetiredBank v, Tail (amplitudeDensity (G' *ᵥ χ i j)) := by
  intro E G' L Tail χ
  let Φ := Tail.comp (physicalConjugation G')
  have h := P.originalNodeSyndromeLowerPad_fibers node member split tr π ψ
  dsimp only at h
  change (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ l : Lower v, L l * amplitudeDensity ψ * (L l)ᴴ =
    (Fintype.card (SyndromeRetiredBank v) : ℂ)⁻¹ • ∑ i : SyndromeRetiredBank v, ∑ j : SyndromeRetiredBank v, amplitudeDensity (χ i j) at h
  have hMap := congrArg (fun ρ => Φ ρ) h
  simp only [map_smul,map_sum,Φ,LinearMap.comp_apply] at hMap
  have h₁ (l : Lower v) : Tail (amplitudeDensity ((G'*L l) *ᵥ ψ)) =
      Tail (physicalConjugation G' (L l * amplitudeDensity ψ * (L l)ᴴ)) := by
    have hDyad : L l * amplitudeDensity ψ * (L l)ᴴ = amplitudeDensity (L l *ᵥ ψ) :=
      physicalConjugation_dyad (L l) ψ ψ
    rw [← Matrix.mulVec_mulVec,hDyad]
    simp only [amplitudeDensity,physicalConjugation_dyad]
  have h₂ (i j : SyndromeRetiredBank v) : Tail (amplitudeDensity (G' *ᵥ χ i j)) =
      Tail (physicalConjugation G' (amplitudeDensity (χ i j))) := by
    simp only [amplitudeDensity,physicalConjugation_dyad]
  simpa only [h₁,h₂] using hMap

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
