import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestNodeSlices

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 11500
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

private theorem sum_selectedBellSlices {W B D Q S T A : Type*} [Fintype B] [Fintype D] [Fintype Q]
    [Fintype S] [Fintype T] [AddCommMonoid A] {Y : B → Type*} [∀ b, Fintype (Y b)]
    (accept : Finset W) (keep : B × D → Prop) (f : Q → S → T → (b : B) → Y b → W → D → A) :
    (∑ p : B × D, if keep p then ∑ q, ∑ s, ∑ t, ∑ w ∈ accept, ∑ y, f q s t p.1 y w p.2 else 0) =
      ∑ q, ∑ s, ∑ t, ∑ w ∈ accept, ∑ b, ∑ y, ∑ d, if keep (b,d) then f q s t b y w d else 0 := by
  classical
  let g (p : B × D) (q : Q) (s : S) (t : T) (w : W) (y : Y p.1) := if keep p then f q s t p.1 y w p.2 else 0
  have split (p : B × D) : (if keep p then ∑ q, ∑ s, ∑ t, ∑ w ∈ accept, ∑ y, f q s t p.1 y w p.2 else 0) =
      ∑ q, ∑ s, ∑ t, ∑ w ∈ accept, ∑ y, g p q s t w y := by
    by_cases hp : keep p <;> simp only [g,hp,if_true,if_false,Finset.sum_const_zero]
  simp only [split]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ d : D, ∑ y : Y b, g (b,d) q s t w y) = ∑ y : Y b, ∑ d : D, g (b,d) q s t w y
  rw [Finset.sum_comm]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- After the original clipped widths pass, the uniform pad expansion
sums the same strict clear branches at each fixed public Pauli cell. -/
theorem originalNodePhysicalOutsideExpansion_grouped {n : ℕ} {Y : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) (keep : Labels → Prop) :
    let UF := originalNodeFieldSuffix F 1
    let BF := originalNodeFieldSuffix F 143
    let raw := nativeCCZOriginalLayerRaw v cap UF
    let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
    let Q (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :=
      P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
        (P.originalNodeEncoderOuter node member split tr F G)
    let U := ∀ j : Fin (14*10), nativeUseLayerGroupWidth v j ≤ ((List.ofFn (UF.raw j)).take cap).length
    let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
    (∑ b : Labels, if keep b then
      read (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live ψ out) else 0) =
      if U ∧ S then ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
        ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord,
          ∑ y : Outcomes v split tr π raw b, ∑ decoded : Fin 11 → BellLabel,
            if keep (b,decoded) then read (P.originalNodeOutsideBellSlice node member split tr π cap BF raw b
              q y (w+s.1) decoded d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out) else 0
      else 0 := by
  intro UF BF raw records Q U S
  let f (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) (b : Fin 14 → UseDecodedRecord)
      (y : Outcomes v split tr π raw b) (w : Syn v) (decoded : Fin 11 → BellLabel) :=
    read (P.originalNodeOutsideBellSlice node member split tr π cap BF raw b
      q y (w+s.1) decoded d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out)
  have h (b : Labels) := P.originalNodePhysicalOutsideExpansion_eq_slices node member split tr π cap F b G live ψ out read
  change ∀ b : Labels, read (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live ψ out) =
    if U ∧ S then ∑ q, ∑ s, ∑ d, ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ y, f q s d b.1 y w b.2 else 0 at h
  simp only [h]
  by_cases hs : U ∧ S
  · simp only [if_pos hs]
    exact sum_selectedBellSlices (nativeOriginalSyndromeAccept v π) keep f
  · simp only [if_neg hs,ite_self,Finset.sum_const_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
