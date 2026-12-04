import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPads
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromePadTape
import Theorems.Lem_QSampVerif_CCZNativeHonestDecoderOutput

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9200

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical

/-- Data packets consumed by the eleven original decoder H commands,
in the original chronological order. -/
def originalDecoderDataSlots : Fin 11 ↪ Fin 42 :=
  ⟨decoderHData,fun _ _ h => decoderHadamardWire.injective (finProdFinEquiv.injective h)⟩

abbrev OriginalDecoderOutsideData := {j : Fin 42 // j ∉ Set.range originalDecoderDataSlots}

abbrev OriginalDecoderOutsidePads (v : ℕ) :=
  (OriginalDecoderOutsideData → Pad (Positions v)) × (Fin 11 → Pad (Positions v))

private noncomputable def originalDecoderInverseCNOTKeys (v : ℕ) : RegisterKeys v 42 ≃ RegisterKeys v 42 :=
  addressedCnotKeysEquiv id (threeBlockCNOTWord outerDecoderGates)

private theorem originalDecoderInverseCNOTKeys_apply {v : ℕ} (k : RegisterKeys v 42) :
    originalDecoderInverseCNOTKeys v k = runThreeBlockCnotKeys outerDecoderGates k := by
  rw [runThreeBlockCnotKeys_eq_word]
  exact addressedCnotKeysEquiv_apply id (threeBlockCNOTWord outerDecoderGates) k

attribute [local irreducible] originalDecoderInverseCNOTKeys

private noncomputable def decoderUpdatedPadSplit (v : ℕ) : (RegisterKeys v 42 × DecoderPairKeys v) ≃
    (Fin 11 → Pad (Positions v) × Pad (Positions v)) × OriginalDecoderOutsidePads v :=
  let B := Equiv.arrowProdEquivProdArrow (Fin 11) (fun _ => Pad (Positions v)) (fun _ => Pad (Positions v))
  let splitData := selectedRegister originalDecoderDataSlots (Pad (Positions v))
  let combine : (((Fin 11 → Pad (Positions v)) × (OriginalDecoderOutsideData → Pad (Positions v))) ×
      ((Fin 11 → Pad (Positions v)) × (Fin 11 → Pad (Positions v)))) ≃
      (((Fin 11 → Pad (Positions v)) × (Fin 11 → Pad (Positions v))) × OriginalDecoderOutsidePads v) :=
    ⟨fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),fun y => ((y.1.1,y.2.1),(y.1.2,y.2.2)),fun _ => rfl,fun _ => rfl⟩
  (splitData.prodCongr B).trans (combine.trans (B.symm.prodCongr (Equiv.refl _)))

private theorem decoderUpdatedPadSplit_apply {v : ℕ} (d : RegisterKeys v 42) (p : DecoderPairKeys v) :
    decoderUpdatedPadSplit v (d,p) = (fun g => (d (decoderHData g),(p g).1),fun j => d j.val,fun g => (p g).2) := rfl

/-- The actual independent data and H-pair pads before the inverse
CNOT decoder are exactly its eleven Bell input pads and the remaining
data/fresh-recipient pads, by the original CNOT update. -/
noncomputable def originalDecoderSplitInputPads (v : ℕ) : (RegisterKeys v 42 × DecoderPairKeys v) ≃
    (Fin 11 → Pad (Positions v) × Pad (Positions v)) × OriginalDecoderOutsidePads v :=
  ((originalDecoderInverseCNOTKeys v).prodCongr (Equiv.refl _)).trans (decoderUpdatedPadSplit v)

theorem originalDecoderSplitInputPads_apply {v : ℕ} (k : RegisterKeys v 42) (p : DecoderPairKeys v) :
    let d := runThreeBlockCnotKeys outerDecoderGates k
    originalDecoderSplitInputPads v (k,p) = (fun g => (d (decoderHData g),(p g).1),fun j => d j.val,fun g => (p g).2) := by
  intro d
  change decoderUpdatedPadSplit v (originalDecoderInverseCNOTKeys v k,p) = _
  rw [originalDecoderInverseCNOTKeys_apply]
  exact decoderUpdatedPadSplit_apply d p

/-- The exact uniform input-key tape of the original decoder, after
regrouping each Bell pair into its physical word mask. -/
noncomputable def originalDecoderInputPadTape (v : ℕ) : (RegisterKeys v 42 × DecoderPairKeys v) ≃
    FutureUseMasks (fun _ => 1*(3*7^v+3*7^v)) 0 11 × OriginalDecoderOutsidePads v :=
  (originalDecoderSplitInputPads v).trans ((originalDecoderPadTape v).prodCongr (Equiv.refl _))

theorem originalDecoderInputPadTape_apply {v : ℕ} (k : RegisterKeys v 42) (p : DecoderPairKeys v) :
    let d := runThreeBlockCnotKeys outerDecoderGates k
    originalDecoderInputPadTape v (k,p) =
      (originalDecoderPadTape v (fun g => (d (decoderHData g),(p g).1)),fun j => d j.val,fun g => (p g).2) := by
  intro d
  unfold originalDecoderInputPadTape
  rw [Equiv.trans_apply,originalDecoderSplitInputPads_apply]
  rfl

end QSampVerif.TriorthogonalCCZ
