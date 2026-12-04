import Theorems.Lem_QSampVerif_CCZNativeDirectPlacement
import Theorems.Lem_QSampVerif_CCZNativeHadamardPlacement
import Theorems.Lem_QSampVerif_CCZNativeControlledPlacement
import Theorems.Lem_QSampVerif_CCZNativeOriginalGroupKeys

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each literal native read transports the original boundary pad to the
actual independently measured Pauli word and the next verifier boundary. -/
theorem nativeUsePlaced_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (s : Fin 10) :
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key := G.physicalWordPad v k
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  fin_cases s
  · exact nativeUsePlacedHadamard_pad_transport v split tr π p b T 0
  · exact nativeUsePlacedDirect_pad_transport v split tr π p b T 0
  · exact nativeUsePlacedHadamard_pad_transport v split tr π p b T 1
  · exact nativeUsePlacedControlled_pad_transport v split tr π p b T 0
  · exact nativeUsePlacedHadamard_pad_transport v split tr π p b T 2
  · exact nativeUsePlacedDirect_pad_transport v split tr π p b T 1
  · exact nativeUsePlacedControlled_pad_transport v split tr π p b T 1
  · exact nativeUsePlacedDirect_pad_transport v split tr π p b T 2
  · exact nativeUsePlacedControlled_pad_transport v split tr π p b T 2
  · exact nativeUsePlacedHadamard_pad_transport v split tr π p b T 3

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact chronological transport of the original independent private
keys through all 140 native cuts, with their retained reference. -/
theorem nativeUseLayer_originalPadTransport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) :
    let q := originalUseSuffixPadEquiv split tr π b p
    loadedPadTransportAlong (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
      (nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b)
      (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 := by
  apply nativeUseLayer_padTransport_of_groups v split tr π b p
  intro k
  dsimp only
  have hWord := nativeUseOriginalWordPadAt_eq_physical split tr π b p k
  dsimp only at hWord
  rw [hWord]
  exact nativeUsePlaced_pad_transport v split tr π (p (nativeUseLayerAddress k).1)
    (b (nativeUseLayerAddress k).1) (nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k)
    (nativeUseLayerAddress k).2

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Identification of the actual original encrypted state with the backwards
pad reconstruction through all 140 native cuts, for arbitrary entanglement
with the prover's private workspace. -/
theorem nativeUseLayer_initialPad_exact {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ) :
    let q := originalUseSuffixPadEquiv split tr π b p
    let P := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b
    ∃ phase : ZMod 2, P 0 *ᵥ ψ = PauliBinary.sign phase •
      (backwardLoadedPads (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
        (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
        (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 *ᵥ ψ) :=
  nativeUseLayer_initialPad_identify v split tr π b p _ ψ (nativeUseLayer_originalPadTransport v split tr π b p)

end QSampVerif.CCZInjection
