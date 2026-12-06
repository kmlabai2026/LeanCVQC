import Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighCommonCharge
import Theorems.Lem_QSampVerif_CCZNativeOriginalUnopenedReference

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Outside := AmbientPacketReference (P.fullBankPlace node member)
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

private theorem sumMean_swap {I J : Type*} [Fintype I] [Fintype J] (a : ℝ) (f : I → J → ℝ) :
    a * (∑ i, ∑ j, f i j) = ∑ j, a * ∑ i, f i j := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The original unopened physical supplies contribute exactly their
mixed reference to a first-high exception, keeping the true exterior
coherent and all original reply coordinates fixed. -/
theorem originalNodeRetiredFirstHigh_unopenedCharge {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : Mask v) (s : SynWord v × SynWord v) (d : OriginalDecoderPauliTape v)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (χ : P.Outside node member → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hMagic : nativePlainMass magic ≤ 1)
    (j : Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j)
    (raw : Fin 14 → UseRawRecord v := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) :
    let E := originalNodeKeyTapeEquiv node member tr
    let η (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * χ r.2
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Q := P.originalNodeCiphertextTail node member cap F s d (P.originalNodeUseTerminalOuter node member split tr records G)
    let K (i : Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeFrontierBellOuter node member split tr records Q i l
    let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j
    let Ω := liveReference (RegisterBasis v 3) (liveReference (Alt v) (amplitudeDensity χ))
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
      P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
        (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic (η u))) Q ≤
      if t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked then
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass Ω (K i l)
      else 0 := by
  intro E η records BF syn Q K t Ω
  let test := t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked
  let ϕ (u : OriginalNodeUnopenedKeys v) := liveReference (RegisterBasis v 3) (amplitudeDensity (η u))
  let a := (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹
  let mass (u : OriginalNodeUnopenedKeys v) :=
    P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
      (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic (η u))) Q
  have hPoint (u : OriginalNodeUnopenedKeys v) :
      mass u ≤ if test then ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass (ϕ u) (K i l) else 0 := by
    have h := P.originalNodeRetiredFirstHigh_commonCharge node member split tr π cap F bad q s d aux magic
      (η u) G hWidth hMagic j hFirst raw
    dsimp only at h
    have hRef := P.originalNodeFirstHighBell_parentReference node member split tr records G (Equiv.refl _) cap F
      (fun _ => (false,false)) s d (η u)
    dsimp only at hRef
    rw [hRef] at h
    exact h
  change a * (∑ u, mass u) ≤ if test then _ else 0
  by_cases h : test
  · rw [if_pos h]
    calc
      _ ≤ a * ∑ u, ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass (ϕ u) (K i l) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.sum_le_sum (fun u _ => (hPoint u).trans_eq (if_pos h))
      _ = _ := by
        rw [sumMean_swap]
        apply Finset.sum_congr rfl
        intro i _
        rw [sumMean_swap]
        apply Finset.sum_congr rfl
        intro l _
        exact P.originalNodePreparedInactive_referenceMass_average node member tr π opened order χ (K i l)
  · rw [if_neg h]
    have hTotal : (∑ u, mass u) ≤ ∑ _ : OriginalNodeUnopenedKeys v, (0 : ℝ) :=
      Finset.sum_le_sum (fun u _ => (hPoint u).trans_eq (if_neg h))
    exact (mul_le_mul_of_nonneg_left hTotal (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by simp)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
