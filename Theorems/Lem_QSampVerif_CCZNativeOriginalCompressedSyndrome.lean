import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeUseTerminal
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeAfterUse

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeOriginalSyndromePadTape nativeOriginalSyndromePrepare

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- Exact original accepted syndrome density following the native use
history with its measured coordinates removed. The corresponding
ambient ciphertext operator inserts the same fixed native raw
record and preserves the arbitrary carried lower/register state. -/
theorem originalCompressedSyndromeBorn_afterUse {n : ℕ} [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (records : Raw v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (step : RoundStep n) (msg : QAlgorithms.Complexity.Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (φ : RegisterBasis v 78 → P.Ref node member → ℂ) (d : RegisterKeys v 42) :
    let place := P.syndromePlace node member
    let E := P.originalNodeUseTerminalBasis node member split tr
    let e := nativeOriginalSyndromePadTape v
    let m := nativeOriginalSyndromeMaskEquiv v
    let p (q : Keys v) := e.symm (m q,d)
    let select := nativeOriginalSyndromeSelector v cap
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let K := G' * (nativeOriginalSyndromePrepare place)ᴴ
    let F := nativeOriginalSyndromeRetainedInput place π d φ
    let ξ (q : Keys v) (x : NativeUseLayerRegister v split tr (14*10) (P.Load node member)) :=
      ambientPacketState place (applyRegisterPads π (p q) φ) (E.symm (x,records))
    (Fintype.card (Keys v) : ℂ)⁻¹ • (∑ q : Keys v,
      if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length ∧
        zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (p q))) (nativeOriginalSyndromeWord v (select raw)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ ξ q))
      else 0) =
    if 36*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
      ∑ q : Word v × Word v, ∑ y ∈ nativeOriginalSyndromeAccept v π,
        amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) y q *ᵥ F)
    else 0 := by
  intro place E e m p select G' K F ξ
  have hG (q : Keys v) : G' *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ) = G *ᵥ ξ q :=
    P.originalNodeUseTerminalOuter_mulVec node member split tr records G (ambientPacketState place (applyRegisterPads π (p q) φ))
  simp only [← hG]
  exact nativeOriginalSyndromeBorn_conditioned place π cap step msg raw G' φ d

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
