import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveFrontierTail

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev BellHistory (v : ℕ) {n : ℕ} (step : ℕ → RoundStep n) :=
  NativePacketPauliHistory (fun _ => BellWidth v) (fun j => step (143+j)) 11
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

/-- The original adaptive tail mass of first-high histories, including
the uniform exterior and unused prepared keys. -/
noncomputable def originalNodeAdaptiveFutureHighMass {n roles total : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (use : NativePacketPathFields n) (bad : Fin 14) (q : Mask v)
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (future : Fin roles × Fin (3*7^v) ↪ Fin ambient) (all : Fin total × Fin (3*7^v) ↪ Fin ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range future)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v roles → ℂ)
    (ξ : AmbientPacketReference all → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ) : ℝ :=
    let p := P.fullBankPlace node member
    let D := originalCCZOutsideReferenceEquiv p future all hApart hAll
    let E := originalNodeKeyTapeEquiv node member tr
    let χ (π : Equiv.Perm (Positions v)) (k : RegisterKeys v roles) (r : AmbientPacketReference p) :=
      (packetBankPadMatrix π k *ᵥ ψ π) (D r).1 * ξ (D r).2
    let η (π : Equiv.Perm (Positions v)) (k : RegisterKeys v roles) (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened π,u)).1 order r * χ π k r.2
    let bell (j : ℕ) := step (143+j)
    letI : Fintype (BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => BellWidth v) bell 11
    let raw := nativeCCZOriginalLayerRaw v cap use
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    ∑ a : Qubits (step 141).outW.length, ∑ s : SynWord v × SynWord v, ∑ r : Qubits (step 142).outW.length,
    ∑ h : BellHistory v step,
      let F := originalNodeAdaptiveTailFields v cap step next prior a r h
      let BF := originalNodeFieldSuffix F 143
      let d := originalDecoderAdaptivePauliTape v bell h
      let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
      if (∀ k : Fin N, nativeUseLayerGroupWidth v k ≤ ((List.ofFn (use.raw k)).take cap).length) ∧
         (36*(3*7^v) ≤ ((List.ofFn a).take cap).length) ∧
         (∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (BF.raw j)).take cap).length) ∧
         (∃ j : Read split bad, firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
           (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j) then
        let Q := P.originalNodeCiphertextTail node member cap F s d G'
        (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
          (Fintype.card (RegisterKeys v roles) : ℝ)⁻¹ * ∑ k : RegisterKeys v roles,
          (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
            P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
              (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) (η π k u))) Q
      else 0

/-- The first-high exception summed over the entire original adaptive
tail spends at most one authentication factor of its exact original
reference. The early-use and Bell cases share the same bound and
retain the same complete literal future record. -/
theorem originalNodeAdaptiveFutureHighMass_le {n roles total : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (use : NativePacketPathFields n) (bad : Fin 14) (q : Mask v)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (future : Fin roles × Fin (3*7^v) ↪ Fin ambient) (all : Fin total × Fin (3*7^v) ↪ Fin ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range future)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v roles → ℂ) (hNorm : ∀ π, nativePlainMass (ψ π) = 1)
    (ξ : AmbientPacketReference all → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (hMagic : ∀ π, nativePlainMass (magic π) ≤ 1) :
    let p := P.fullBankPlace node member
    let D := originalCCZOutsideReferenceEquiv p future all hApart hAll
    let raw := nativeCCZOriginalLayerRaw v cap use
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let L := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
    let Ω := (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix D D
    let ρ := liveReference (Alt v) Ω
    P.originalNodeAdaptiveFutureHighMass node member split tr cap step next prior use bad q magic opened
      order future all hApart hAll ψ ξ G ≤
      (2/3 : ℝ)^(3^v) * P.originalNodeAdaptiveTailBudget node member cap step next prior G'
        (liveReference (RegisterBasis v 3) ((δ ⊗ₖ ρ).submatrix L L)) := by
  intro p D raw records G' L δ Ω ρ
  let bell (j : ℕ) := step (143+j)
  letI : Fintype (BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => BellWidth v) bell 11
  unfold originalNodeAdaptiveFutureHighMass
  dsimp only
  have hTail := P.originalNodeAdaptiveTailBudget_frontier node member split tr cap step next prior records G ρ
  dsimp only at hTail
  rw [hTail,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  split
  next hw =>
    obtain ⟨_,_,hWidth,j,hFirst⟩ := hw
    exact P.originalNodeRetiredFirstHigh_futurePad_permAverage node member split tr cap
      (originalNodeAdaptiveTailFields v cap step next prior a r h) bad q s
      (originalDecoderAdaptivePauliTape v bell h) aux magic opened order future all hApart hAll ψ hNorm ξ G
      hWidth hMagic j hFirst raw
  next _ =>
    have hΩ : Ω.PosSemidef :=
      (liveReference_pos (L := RegisterBasis v roles) _ (Matrix.posSemidef_vecMulVec_self_star ξ)).submatrix D
    have hρ : (liveReference (RegisterBasis v 3) ρ).PosSemidef :=
      liveReference_pos (L := RegisterBasis v 3) _ (liveReference_pos (L := Alt v) _ hΩ)
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same _).trace_nonneg).1

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
