import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeHandoff
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeClean

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeOriginalSyndromePadTape nativeOriginalSyndromePrepare
  nativeOriginalSyndromeRetainedInput nodeSyndromeInputKeyEquiv nativeUseClearLayerEncode nativeUseLayerIdealCCZ

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Aux (v : ℕ) := SyndromeRegisters (Report v → Unit → ℂ)
private abbrev AuxKey (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- The all-good clear terminal row of the actual fourteen original uses,
including the original syndrome ancillas that were kept unopened. -/
noncomputable def originalNodeGoodUseTerminal
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : Blocks Logical → P.Spectator node member → ℂ) (A : Aux v) :
    NativeUseLayerRegister v split tr (14*10) (P.Load node member) → ℂ :=
  let seed (j : Blocks Logical) (r : P.Load node member) :=
    P.originalLoadedAncillaryAmplitude node member A r * ψ j (P.originalNodeLoadedSpectators node member r)
  let ideal (d : NativeUseLayerData) (r : P.Load node member) :=
    encodeThree seed (transversalBasis (transversalQuestions.symm d)) r
  nativeUseClearLayerEncode v split tr b (14*10)
    (fun a => nativeUseLayerIdealCCZ ideal (nativeUseLayerFinalBits a))

theorem originalNodeGoodUseTerminal_syndrome
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : Blocks Logical → P.Spectator node member → ℂ) (A : Aux v) (records : Raw v) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let D := sourceClearSyndromeData v (P.originalNodeSyndromeLogicalInput node member split tr ψ)
    let ξ := ambientPacketState (P.syndromePlace node member) (syndromeReadProduct D A)
    P.originalNodeGoodUseTerminal node member split tr b ψ A = fun x => ξ (E.symm (x,records)) := by
  intro E D ξ
  funext x
  have h := congrFun (P.originalNodeCompressedGood_syndromeInput node member split tr b ψ A) (E.symm (x,records))
  change P.originalNodeGoodUseTerminal node member split tr b ψ A (E (E.symm (x,records))).1 = _ at h
  rwa [Equiv.apply_symm_apply] at h

/-- The actual all-good low use row followed by the accepted literal
syndrome response, with only the actual consumed syndrome mask averaged.
The ciphertext continuation carries every original raw and lower wire. -/
theorem originalNodeGoodUseSyndrome_conditioned {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (records : Raw v) (π : Equiv.Perm (Positions v)) (lower : Lower v) (retained : RegisterKeys v 42)
    (cap : ℕ) (step : RoundStep n) (msg : QAlgorithms.Complexity.Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (ψ : Blocks Logical → P.Spectator node member → ℂ) :
    let place := P.syndromePlace node member
    let S := nativeOriginalSyndromePadTape v
    let e := nodeSyndromeInputKeyEquiv v
    let m := nativeOriginalSyndromeMaskEquiv v
    let p (q : AuxKey v) := S.symm (m q,retained)
    let s (q : AuxKey v) := e.symm (p q)
    let T (q : AuxKey v) := nativeUseLayerTerminalPadMatrix (Ref := P.Load node member) v split tr π (s q).1 lower
    let X (q : AuxKey v) := P.originalNodeGoodUseTerminal node member split tr b ψ
      (originalSyndromePaddedAux π (s q).2 (clearSyndromeAncillas v))
    let select := nativeOriginalSyndromeSelector v cap
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π lower
    let K := (P.originalNodeUseTerminalOuter node member split tr records G * L) *
      (nativeOriginalSyndromePrepare place)ᴴ
    let φ := P.originalNodeSyndromeLogicalInput node member split tr ψ
    let F := nativeOriginalSyndromeRetainedInput place π retained
      (syndromeReadProduct (sourceClearSyndromeData v φ) (clearSyndromeAncillas v))
    (Fintype.card (AuxKey v) : ℂ)⁻¹ • (∑ q : AuxKey v,
      if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length ∧
        zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (p q))) (nativeOriginalSyndromeWord v (select raw)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ (T q *ᵥ X q)))
      else 0) =
    if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
      ∑ q : Word v × Word v, ∑ y ∈ nativeOriginalSyndromeAccept v π,
        amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) y q *ᵥ F)
    else 0 := by
  intro place S e m p s T X select L K φ F
  let E := P.originalNodeUseTerminalBasis node member split tr
  let D := sourceClearSyndromeData v φ
  have hX (q : AuxKey v) :
      X q = fun x => ambientPacketState place
        (syndromeReadProduct D (originalSyndromePaddedAux π (s q).2 (clearSyndromeAncillas v))) (E.symm (x,records)) :=
    P.originalNodeGoodUseTerminal_syndrome node member split tr b ψ _ records
  simp only [hX]
  have h := P.originalNodeCompressedSyndrome_conditioned node member split tr records π lower retained
    cap step msg raw G D (clearSyndromeAncillas v)
  dsimp only at h
  exact h

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
