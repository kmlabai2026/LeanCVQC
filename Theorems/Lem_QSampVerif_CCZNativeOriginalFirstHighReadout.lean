import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierHighTrace
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZLinearReadout

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9600
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The actual original Bell slice is a positive physical density for
every fixed native raw and Pauli record, including short replies. -/
theorem originalNodeFrontierBellSlice_posSemidef {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (ρ external : QState ambient) :
    (P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap F raw b q y s
      decoded d records tail Q k ψ column done future ρ external).PosSemidef := by
  unfold originalNodeFrontierBellSlice originalNodeFrontierParentRow
  repeat' (apply Matrix.posSemidef_sum; intro _ _)
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Positive original Bell slices on the common physical ciphertext chart. -/
theorem originalNodeOutsideBellSlice_posSemidef {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (out : QState ambient) :
    (P.originalNodeOutsideBellSlice node member split tr π cap F raw b q y s
      decoded d records tail Q k ψ out).PosSemidef := by
  unfold originalNodeOutsideBellSlice originalNodeOutsideParentRow
  repeat' (apply Matrix.posSemidef_sum; intro _ _)
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Keeping the genuine native verifier continuation on a first-high
slice charges no more than the exact original stopped trace. -/
theorem originalNodeFrontierBellSlice_acceptedMass_le {O : Type*} [Fintype O] [DecidableEq O]
    (prover : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (clock remain : ℕ) (prior : Transcript)
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields prover.n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits prover.n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (ρ external : QState ambient) :
    let X := P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap F raw b q y s
      decoded d records tail Q k ψ column done future ρ external
    (∀ o, 0 ≤ (nativeAcceptedOutputLinear prover next output clock remain prior X o).re) ∧
    (∑ o, (nativeAcceptedOutputLinear prover next output clock remain prior X o).re) ≤ X.trace.re := by
  intro X
  have hX := P.originalNodeFrontierBellSlice_posSemidef node member gates reports hDigits hSlots split tr π cap F
    raw b q y s decoded d records tail Q k ψ column done future ρ external
  exact ⟨nativeAcceptedOutput_nonneg prover next output clock remain prior X hX,
    nativeAcceptedOutput_total_le prover next output clock remain prior X hX⟩

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
