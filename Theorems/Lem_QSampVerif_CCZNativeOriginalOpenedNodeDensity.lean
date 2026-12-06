import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeCipherInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeInputTape
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeAcceptedAverage

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 8300
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev CheckKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Child (v : ℕ) := Fin 14 → RegisterBasis v 3
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Use (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N

attribute [local irreducible] originalNodeKeyTapeEquiv originalNodeRetainedTapeEquiv originalNodeArbitraryCipherColumn
  originalNodeClearWorkingInput nativeUseLayerFutureTensor nativeUseLayerOriginalPadMatrix
  originalNodeEncoderOuter originalNodePhysicalAfterUse nativeCCZOriginalLayerTapeEquiv originalDecoderSplitInputPads

/-- The physical original node density averaged over its consumed
original use, syndrome and decoder keys at fixed retained keys. -/
noncomputable def originalNodeOpenedConsumedDensity {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (decoded : Fin 11 → BellLabel)
    (unused : OriginalNodeUnopenedKeys v) (η : Child v → P.Passive node member → ℂ)
    (lower : Lower v) (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (inactive : Inactive v) (live : RegisterKeys v 3) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let E := originalNodeRetainedTapeEquiv π split tr b decoded
  let B := originalNodeKeyTapeEquiv node member tr (v := v)
  let ψ (key : OriginalNodeOpenedKeys v) :=
    let u := B.symm (key,unused)
    G *ᵥ P.originalNodeArbitraryCipherColumn node member split tr π u.1 u.2 b η
  let m := nativeOriginalSyndromeMaskEquiv v
  (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • ∑ d : OriginalDecoderPauliTape v,
    (Fintype.card (CheckKeys v) : ℂ)⁻¹ • ∑ s : CheckKeys v,
      (Fintype.card (Use v) : ℂ)⁻¹ • (∑ u : Use v,
        let key := E.symm (u,m s,d,lower,inactive,live)
        originalNodeRefinedPhysicalDensity π split tr cap F key (b,decoded) (ψ key))

theorem originalNodeOpenedConsumedDensity_zero_of_short {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (decoded : Fin 11 → BellLabel)
    (unused : OriginalNodeUnopenedKeys v) (η : Child v → P.Passive node member → ℂ)
    (lower : Lower v) (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (inactive : Inactive v) (live : RegisterKeys v 3)
    (short : ¬ ∀ k : Fin N, nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length) :
    P.originalNodeOpenedConsumedDensity node member split tr π b decoded unused η lower cap F G inactive live = 0 := by
  unfold originalNodeOpenedConsumedDensity
  simp only [fun p t x => originalNodeRefinedPhysicalDensity_zero_of_short π split tr cap F p t x short,
    Finset.sum_const_zero,smul_zero]

/-- For one fixed strict clear label of the original 154-round window,
average its three consumed original key families. The actual original
encoder, the complete native replies, and the retired and live key
banks remain in the formula. -/
theorem originalNodeOpenedPhysicalDensity_consumedAverage {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Spectator node member)] [DecidableEq (P.Spectator node member)]
    [Fintype (P.Passive node member)] [DecidableEq (P.Passive node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (decoded : Fin 11 → BellLabel)
    (unused : OriginalNodeUnopenedKeys v) (η : Child v → P.Passive node member → ℂ)
    (records : Fin 14 → UseBankReports v) (lower : Lower v)
    (cap : ℕ) (F : NativePacketPathFields n)
    (hWidth : ∀ k : Fin N,
      nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (inactive : Inactive v) (live : RegisterKeys v 3) :
    let o := (originalDecoderFinalActivePadTape π decoded).symm (inactive,live)
    let G' := P.originalNodeEncoderOuter node member split tr F G
    let ξ := P.originalNodeClearWorkingInput node member η
    P.originalNodeOpenedConsumedDensity node member split tr π b decoded unused η lower cap F G inactive live =
      P.originalNodeAfterEncoderClearDensity node member split tr π b records lower cap F decoded G' o ξ := by
  intro o G' ξ
  unfold originalNodeOpenedConsumedDensity
  let B := originalNodeKeyTapeEquiv node member tr (v := v)
  let ψ (key : OriginalNodeOpenedKeys v) :=
    let u := B.symm (key,unused)
    G *ᵥ P.originalNodeArbitraryCipherColumn node member split tr π u.1 u.2 b η
  let m := nativeOriginalSyndromeMaskEquiv v
  have H := P.originalNodeArbitraryAfterEncoder_density node member split tr π b records lower
    cap F decoded hWidth G' o ξ
  dsimp only at H
  refine Eq.trans ?_ H
  apply congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ =>
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • M)
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ =>
    (Fintype.card (CheckKeys v) : ℂ)⁻¹ • M)
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => (Fintype.card (Use v) : ℂ)⁻¹ • M)
  apply Finset.sum_congr rfl
  intro u _
  have hR := originalNodeRefinedPhysicalDensity_recovered π split tr cap F (b,decoded) u (m s) d lower inactive live ψ
  dsimp only at hR
  let e := nodeSyndromeInputKeyEquiv v
  let pair := (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm d,o)
  have hPair : (originalDecoderInputPadTape v).symm
      (d,(originalDecoderFinalActivePadTape π decoded).symm (inactive,live)) = pair := by
    unfold originalDecoderInputPadTape
    rfl
  rw [hPair] at hR
  let syn := (nativeOriginalSyndromePadTape v).symm (m s,pair.1)
  let prior := e.symm syn
  let old := (nativeCCZOriginalLayerTapeEquiv π split tr b).symm (u,prior.1,lower)
  let key : OriginalNodeOpenedKeys v := (old,prior.2,pair.2)
  let f := B.symm (key,unused)
  let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b
  let K := answerOperator (F.step 0) (F.msg 0) (F.raw 0)
  refine Eq.trans hR ?_
  change originalNodePhysicalAfterUse π cap F syn decoded d
    (nativePacketPhysicalSuffix (nativeUseLayerGroupWidth v) use.step use.msg use.raw use.select use.accept 0 N u
      (amplitudeDensity (K *ᵥ ψ key))) = _
  have hf := originalNodeKeyTapeEquiv_opened node member tr key unused
  change (originalNodeUsePads node member tr f.1 f.2,originalNodeCheckKeys f.1,originalNodeDecoderKeys f.1) =
    (old,prior.2,pair.2) at hf
  have hUse := congrArg Prod.fst hf
  have hCheck := congrArg (fun k : OriginalNodeOpenedKeys v => k.2.1) hf
  have hDecode := congrArg (fun k : OriginalNodeOpenedKeys v => k.2.2) hf
  dsimp only at hUse hCheck hDecode
  have hEnc := P.originalNodeArbitraryCipherColumn_encoder node member split tr π f.1 f.2 b η F G
  dsimp only at hEnc
  rw [hUse,hCheck,hDecode] at hEnc
  change K *ᵥ ψ key = _ at hEnc
  rw [hEnc]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
