import Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighFutureCharge
import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveBellHigh

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 8700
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
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ref := P.OriginalDecoderRetainedBasis node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev BellHistory (v : ℕ) {n : ℕ} (step : ℕ → RoundStep n) :=
  NativePacketPauliHistory (fun _ => BellWidth v) (fun j => step (143+j)) 11

/-- The joint mixed reference of an original retired Bell history can
be restricted to its literal complete use report before accounting
for the retained physical parent. -/
theorem originalNodeFrontierBellOuter_reference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v) (Q : Matrix (Qubits n) (P.Ref node member) ℂ)
    (hQ : Q * ((1 : Matrix (Old v) (Old v) ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
        P.originalNodeDecoderFixedUseRecord node member split tr raw)) = Q)
    (Ω : Matrix (P.Passive node member) (P.Passive node member) ℂ)
    (i : Inactive v) (l : SyndromeRetiredBank v) :
    let A := originalDecoderActiveBasis v (P.Ext node member)
    let V := P.originalDecoderActiveLowerBasis node member
    let H := discardedResourceResidual (Q.submatrix id A.symm) i
    let G := discardedResourceResidual (H.submatrix id V.symm) l
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = raw ∧ b = raw then 1 else 0)
    refMass (liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix D D)) G =
      refMass (liveReference (RegisterBasis v 3) Ω)
        (P.originalNodeFrontierBellOuter node member split tr raw Q i l) := by
  intro A V H G D δ
  let M := liveReference (RegisterBasis v 3) Ω
  let E := P.originalNodeRetiredParentChart node member split tr
  have hLift : (M ⊗ₖ δ).submatrix E E =
      liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix D D) := by
    ext x y
    change (nativePacketUniformReference (RegisterBasis v 3) x.1 y.1 *
        Ω (D x.2).2 (D y.2).2) * δ (D x.2).1 (D y.2).1 =
      nativePacketUniformReference (RegisterBasis v 3) x.1 y.1 *
        (δ (D x.2).1 (D y.2).1 * Ω (D x.2).2 (D y.2).2)
    ring
  have hG := P.originalNodeRetiredOuter_fixedUseRecord node member split tr raw Q hQ i l
  have h := P.originalNodeRetiredParentOperator_reference node member split tr raw G hG M
  dsimp only at h
  change refMass ((M ⊗ₖ δ).submatrix E E) G = _ at h
  rw [hLift] at h
  exact h

/-- The native thirteen-round adaptive tail reference equals the sum
of the original complete public-history reference charges on the
reinstalled parent chart. -/
theorem originalNodeAdaptiveTailBudget_frontier {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (records : Fin 14 → UseBankReports v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (Ω : Matrix (P.Passive node member) (P.Passive node member) ℂ) :
    let bell (j : ℕ) := step (143+j)
    letI : Fintype (BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => BellWidth v) bell 11
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
    P.originalNodeAdaptiveTailBudget node member cap step next prior G'
      (liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix D D)) =
    ∑ a : Qubits (step 141).outW.length, ∑ s : SynWord v × SynWord v, ∑ r : Qubits (step 142).outW.length,
      ∑ h : BellHistory v step,
        let F := originalNodeAdaptiveTailFields v cap step next prior a r h
        let d := originalDecoderAdaptivePauliTape v bell h
        let Q := P.originalNodeCiphertextTail node member cap F s d G'
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          refMass (liveReference (RegisterBasis v 3) Ω)
            (P.originalNodeFrontierBellOuter node member split tr records Q i l) := by
  intro bell G' D δ
  letI : Fintype (BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => BellWidth v) bell 11
  unfold originalNodeAdaptiveTailBudget
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro h _
  let F := originalNodeAdaptiveTailFields v cap step next prior a r h
  let d := originalDecoderAdaptivePauliTape v bell h
  let BF := originalNodeFieldSuffix F 143
  let t := prior ++ [(next prior,List.ofFn a)]
  let u := t ++ [(next t,List.ofFn r)]
  let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
  let W := P.originalDecoderFullSyndromePrepare node member
  let K := answerOperator (step 142) (next t) r *
      nativePacketResponsePauli (step 141) (nativeOriginalSyndromeSelector v cap) (next prior) (G'*Sᴴ) a s * Wᴴ
  let Q := P.originalNodeCiphertextTail node member cap F s d G'
  have hQ : Q = originalDecoderDirectOuter cap BF (Equiv.refl _) (fun _ => (false,false)) d K := by
    have he := originalNodeAdaptiveTailFields_syndrome_inverse v cap step next prior a r h
    dsimp only at he
    unfold Q originalNodeCiphertextTail K
    dsimp only
    rw [he.1,he.2.1,he.2.2.1,he.2.2.2]
    rfl
  let E := originalDecoderFinalBasis v (P.Ref node member)
  let T := (nativePreparedPacketDirectHistoryOperator (fun _ => BellWidth v) bell
    (fun _ _ => originalDecoderBellSelector v cap) next u
    (fun j _ => originalDecoderPrepareAt v (P.Ref node member) (Equiv.refl _) j) K 11 h).submatrix id E.symm
  have hT : Q = T := by
    rw [hQ,show BF = originalDecoderAdaptiveFields v cap bell next u h from
      originalNodeAdaptiveTailFields_bell v cap step next prior a r h]
    exact originalDecoderDirectOuter_adaptive cap bell next u h (Equiv.refl _) (fun _ => (false,false)) K
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  let A := originalDecoderActiveBasis v (P.Ext node member)
  let V := P.originalDecoderActiveLowerBasis node member
  let calcCost (C : Matrix (Qubits n) (P.Ref node member) ℂ) :=
    let H := discardedResourceResidual (C.submatrix id A.symm) i
    refMass (liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix D D))
      (discardedResourceResidual (H.submatrix id V.symm) l)
  change calcCost T =
    refMass (liveReference (RegisterBasis v 3) Ω) (P.originalNodeFrontierBellOuter node member split tr records Q i l)
  have hProj := P.originalNodeCiphertextTail_fixedUseRecord node member split tr records G (Equiv.refl _) cap F
    (fun _ => (false,false)) s d
  dsimp only at hProj
  rw [← hT]
  exact P.originalNodeFrontierBellOuter_reference node member split tr records Q hProj Ω i l

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
