import Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighReadout
import Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralFirstHigh

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Use := 14*10
private abbrev Load := L.OriginalNodeLoadedReference node member
private abbrev Passive := L.OriginalNodePassiveSpectators node member
private abbrev Label (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient
private abbrev Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Use

/-- An actual-guarded linear continuation of one original first-high
slice costs no more than its corresponding common physical reference. -/
theorem originalNodeOutsideFirstHighReadout_le {n roles outside later : ℕ} {O : Type*} [Fintype O]
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (bad : Fin 14)
    (q : Label v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (all : Placed v roles ambient) (future : Placed v outside ambient) (advance : Placed v later ambient)
    (hApart : Disjoint (Set.range (L.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (L.fullBankPlace node member) ∪ Set.range future)
    (hNext : Set.range advance = Set.range (L.originalNodeDecoderActivePlace node member) ∪ Set.range future)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, L.place (z,u) ∉ Set.range advance)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v outside → ℂ) (hNorm : ∀ π, nativePlainMass (ψ π) = 1)
    (ξ : AmbientPacketReference all → ℂ) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (π : Equiv.Perm (Positions v)) (hMagic : nativePlainMass (magic π) ≤ 1)
    (j : Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j)
    (out : RegisterKeys v outside → QState ambient)
    (hOut : ∀ k, SupportedAwayFrom (Set.range (L.fullBankPlace node member)) (out k))
    (read : RegisterKeys v outside → RegisterKeys v 3 → Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] (O → ℂ))
    (hRead : ∀ k l (ρ : Matrix (Qubits n) (Qubits n) ℂ), ρ.PosSemidef → (∑ o, (read k l ρ o).re) ≤ ρ.trace.re)
    (keep : (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel) → Prop) :
    let p := L.fullBankPlace node member
    let D := originalCCZOutsideReferenceEquiv p future all hApart hAll
    let BF := originalNodeFieldSuffix F 143
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tail := originalPlacedTailReports v cap F
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Q := L.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
      (L.originalNodeEncoderOuter node member split tr F G)
    let child (a : Fin 14 → RegisterBasis v 3) := originalNodeOneBadChildColumn v bad (magic π) (fun _ : Unit => 1) a ()
    let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j
    (∀ k (r : AmbientPacketReference p),
      out k ((L.fullNodeBankBasis node member).symm (0,r)) =
        (packetBankPadMatrix π k *ᵥ ψ π) (D r).1 * ξ (D r).2) →
    ((Fintype.card (RegisterKeys v outside) : ℝ)⁻¹ * ∑ k : RegisterKeys v outside,
      ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
        ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
          (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ l : RegisterKeys v 3,
            ∑ o, (read k l (L.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (w+s.1)
              decoded d records tail Q l child (out k)) o).re else 0) ≤
      if t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked then
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          L.originalNodeLiteralPlacedCharge node member split tr cap F q s d all advance ξ G i l
      else 0 := by
  intro p D BF raw records tail syn Q child t hOutside
  let UF := originalNodeFieldSuffix F 1
  let C (i : ℕ) := NativeUseLayerRegister v split tr i (L.Load node member)
  let R := UF.readPath (fun i => nativeCCZOriginalLayerSelector v cap i) (fun _ => ∅)
  let used := R.fixedDirectPauliOperator (C := C) (nativeUseLayerPrepareAt (Ref := L.Load node member) v split tr)
    0 Use q (L.originalNodeEncoderOuter node member split tr F G)
  have hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ L.originalNodeDecoderFixedUseRecord node member split tr records)) = Q :=
    L.originalNodeCiphertextTail_fixedUseRecord node member split tr records used (Equiv.refl _) cap F
      (fun _ => (false,false)) s d
  let E := originalNodeKeyTapeEquiv (v := v) node member tr
  let η (k : RegisterKeys v outside) (u : OriginalNodeUnopenedKeys v) (r : L.Passive node member) :=
    L.originalNodePreparedInactiveColumn node member π (E.symm (opened π,u)).1 order r *
      ((packetBankPadMatrix π k *ᵥ ψ π) (D r.2).1 * ξ (D r.2).2)
  let mass (k : RegisterKeys v outside) := (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u,
    L.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
      (L.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) (η k u))) Q
  let cell (k : RegisterKeys v outside) (w : Syn v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b)
      (decoded : Fin 11 → BellLabel) (l : RegisterKeys v 3) :=
    L.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (w+s.1)
      decoded d records tail Q l child (out k)
  have traceMean (k : RegisterKeys v outside) :
      (∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
        ∑ decoded : Fin 11 → BellLabel, (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ l, (cell k w b y decoded l).trace.re) =
      mass k := by
    have hs : (nativeOriginalSyndromeMaskEquiv v syn).1 = s.1 :=
      congrArg Prod.fst ((nativeOriginalSyndromeMaskEquiv v).apply_symm_apply s)
    have H := L.originalNodeOutsideBellSlices_trace node member split tr π cap BF raw q syn d records tail Q hQ
      child (opened π) order (out k) (hOut k)
    dsimp only at H
    rw [hs] at H
    have hη (u : OriginalNodeUnopenedKeys v) :
        (fun a (r : L.Passive node member) => child a *
          (L.originalNodePreparedInactiveColumn node member π (E.symm (opened π,u)).1 order r *
            out k ((L.fullNodeBankBasis node member).symm (0,r.2)))) =
        originalNodeOneBadChildColumn v bad (magic π) (η k u) := by
      funext a r
      rw [hOutside k r.2]
      simp only [child,η,originalNodeOneBadChildColumn,mul_one]
    exact H.trans (congrArg ((_ : ℝ) * ·) (Finset.sum_congr rfl fun u _ =>
      congrArg (fun z => L.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
        (L.originalNodeClearWorkingInput node member z) Q) (hη u)))
  calc
    _ ≤ (Fintype.card (RegisterKeys v outside) : ℝ)⁻¹ * ∑ k, mass k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k _
      rw [← traceMean k]
      apply Finset.sum_le_sum
      intro w _
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro decoded _
      have hPSD (l : RegisterKeys v 3) : (cell k w b y decoded l).PosSemidef :=
        L.originalNodeOutsideBellSlice_posSemidef node member split tr π cap BF raw b q y (w+s.1)
          decoded d records tail Q l child (out k)
      by_cases hk : keep (b,decoded)
      · rw [if_pos hk]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun l _ => hRead k l _ (hPSD l)
      · rw [if_neg hk]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ =>
          (Complex.nonneg_iff.mp (hPSD l).trace_nonneg).1)
    _ ≤ _ := L.originalNodeLiteralFirstHighMass_pointwise node member split tr cap F bad q s d aux magic opened order
      all future advance hApart hAll hNext hRetired ψ hNorm ξ G hWidth π hMagic j hFirst

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
