import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodePhysicalExpansion
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierBellSlice

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Expose the three public ciphertext Pauli histories in the original
node expansion before summing the compatible private clear refinements. -/
theorem originalNodePhysicalFrontierExpansion_eq_slices {n : ℕ} {Y : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (b : Labels)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    (done future : List (CCZTreeNode depth)) (ρ external : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) :
    let UF := originalNodeFieldSuffix F 1
    let BF := originalNodeFieldSuffix F 143
    let raw := nativeCCZOriginalLayerRaw v cap UF
    let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
    let A := P.originalNodeEncoderOuter node member split tr F G
    let Q (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :=
      P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d A
    let U := ∀ j : Fin (14*10), nativeUseLayerGroupWidth v j ≤ ((List.ofFn (UF.raw j)).take cap).length
    let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
    read (P.originalNodePhysicalFrontierExpansion node member gates reports hDigits hSlots split tr π cap F b G live
      ψ column done future ρ external) =
      if U ∧ S then
        ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
          ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ y : Outcomes v split tr π raw b.1,
            read (P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap BF raw b.1
              q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ column done future ρ external)
      else 0 := by
  intro UF BF raw records A Q U S
  by_cases h : U ∧ S
  · have he : P.originalNodePhysicalFrontierExpansion node member gates reports hDigits hSlots split tr π cap F b G live
        ψ column done future ρ external =
        ∑ q : Mask v, ∑ y : Outcomes v split tr π raw b.1, ∑ s : Syn v × Syn v,
          ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ d : OriginalDecoderPauliTape v,
            P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap BF raw b.1
              q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ column done future ρ external := by
      unfold originalNodePhysicalFrontierExpansion
      exact if_pos h
    rw [he,if_pos h]
    simp only [originalNodeFrontierBellSlice,map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    let f (y : Outcomes v split tr π raw b.1) (w : Syn v) (d : OriginalDecoderPauliTape v) :=
      read (P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap BF raw b.1
        q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ column done future ρ external)
    have hMove :
        (∑ y : Outcomes v split tr π raw b.1, ∑ w ∈ nativeOriginalSyndromeAccept v π,
          ∑ d : OriginalDecoderPauliTape v, f y w d) =
          ∑ d : OriginalDecoderPauliTape v, ∑ w ∈ nativeOriginalSyndromeAccept v π,
            ∑ y : Outcomes v split tr π raw b.1, f y w d := by
      calc
        _ = ∑ y : Outcomes v split tr π raw b.1, ∑ d : OriginalDecoderPauliTape v,
            ∑ w ∈ nativeOriginalSyndromeAccept v π, f y w d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d : OriginalDecoderPauliTape v, ∑ y : Outcomes v split tr π raw b.1,
            ∑ w ∈ nativeOriginalSyndromeAccept v π, f y w d := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simpa only [f,originalNodeFrontierBellSlice,map_sum] using hMove
  · rw [if_neg h]
    have hz : P.originalNodePhysicalFrontierExpansion node member gates reports hDigits hSlots split tr π cap F b G live
        ψ column done future ρ external = 0 := by
      unfold originalNodePhysicalFrontierExpansion
      exact if_neg h
    exact (congrArg read hz).trans (map_zero _)

/-- Expose the three public ciphertext Pauli histories in the original
node expansion before summing the compatible private clear refinements. -/
theorem originalNodePhysicalOutsideExpansion_eq_slices {n : ℕ} {Y : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (b : Labels)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) :
    let UF := originalNodeFieldSuffix F 1
    let BF := originalNodeFieldSuffix F 143
    let raw := nativeCCZOriginalLayerRaw v cap UF
    let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
    let A := P.originalNodeEncoderOuter node member split tr F G
    let Q (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :=
      P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d A
    let U := ∀ j : Fin (14*10), nativeUseLayerGroupWidth v j ≤ ((List.ofFn (UF.raw j)).take cap).length
    let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
    read (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live
      ψ out) =
      if U ∧ S then
        ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
          ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ y : Outcomes v split tr π raw b.1,
            read (P.originalNodeOutsideBellSlice node member split tr π cap BF raw b.1
              q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out)
      else 0 := by
  intro UF BF raw records A Q U S
  by_cases h : U ∧ S
  · have he : P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live
        ψ out =
        ∑ q : Mask v, ∑ y : Outcomes v split tr π raw b.1, ∑ s : Syn v × Syn v,
          ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ d : OriginalDecoderPauliTape v,
            P.originalNodeOutsideBellSlice node member split tr π cap BF raw b.1
              q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out := by
      unfold originalNodePhysicalOutsideExpansion
      exact if_pos h
    rw [he,if_pos h]
    simp only [originalNodeOutsideBellSlice,map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    let f (y : Outcomes v split tr π raw b.1) (w : Syn v) (d : OriginalDecoderPauliTape v) :=
      read (P.originalNodeOutsideBellSlice node member split tr π cap BF raw b.1
        q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out)
    have hMove :
        (∑ y : Outcomes v split tr π raw b.1, ∑ w ∈ nativeOriginalSyndromeAccept v π,
          ∑ d : OriginalDecoderPauliTape v, f y w d) =
          ∑ d : OriginalDecoderPauliTape v, ∑ w ∈ nativeOriginalSyndromeAccept v π,
            ∑ y : Outcomes v split tr π raw b.1, f y w d := by
      calc
        _ = ∑ y : Outcomes v split tr π raw b.1, ∑ d : OriginalDecoderPauliTape v,
            ∑ w ∈ nativeOriginalSyndromeAccept v π, f y w d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d : OriginalDecoderPauliTape v, ∑ y : Outcomes v split tr π raw b.1,
            ∑ w ∈ nativeOriginalSyndromeAccept v π, f y w d := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simpa only [f,originalNodeOutsideBellSlice,map_sum] using hMove
  · rw [if_neg h]
    have hz : P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live
        ψ out = 0 := by
      unfold originalNodePhysicalOutsideExpansion
      exact if_neg h
    exact (congrArg read hz).trans (map_zero _)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
