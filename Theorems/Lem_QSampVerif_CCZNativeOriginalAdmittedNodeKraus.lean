import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeRecords
import Theorems.Lem_QSampVerif_ProtocolCCZForestNativeGuards

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Cuts := 14*10
private abbrev UseTape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts

/-- On a passing original node boundary, the guarded original
encoder, injection, syndrome and decoder instrument has the same
dyad as the outer Kraus factor in the complete raw node fold. -/
theorem acceptedNodePrefix_nativeKraus {v depth ambient : ℕ}
    (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (j : Fin R.nodes)
    (a : Path P (start+j.val*Rounds) Rounds) (history : Transcript)
    (hHistory : history.length = start+j.val*Rounds) (last : NativeCCZKeyState v)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : UseTape v)
    (keys : RegisterKeys v 78) (bell : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (ψ : QState P.n) :
    let begin := start+j.val*Rounds
    let tr := adaptiveResourceHistory P next begin Rounds a history
    let F := NativePacketPathFields.adaptive P next begin Rounds a history
    let m := nativeUseLayerGroupWidth v
    let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tracks b
    let decode := originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π bell
    let U := answerOperator (F.step 0) (F.msg 0) (F.raw 0)
    let K := adaptivePathKraus P next begin Rounds a history
    R.stateAt split tracks start cap tr = some last →
    originalNodePhysicalAfterUse π cap F keys bell d
      (nativePacketPhysicalSuffix m use.step use.msg use.raw use.select use.accept 0 Cuts p
        (amplitudeDensity (U *ᵥ ψ))) =
      if use.passes 0 Cuts p ∧ originalNodeSyndromePasses π cap F keys ∧ decode.passes 0 11 d then
        K * amplitudeDensity ψ * Kᴴ else 0 := by
  intro begin tr F m use decode U K hAccept
  obtain ⟨hAll,_⟩ := R.acceptedNodePrefix_schedule_complete split tracks P next start cap j a history hHistory last hAccept
  have hDensity := originalNodeNativeAdaptive_density P next begin Rounds 0 a history hAll
    (Nat.zero_add Rounds).le π split tracks b cap p keys bell d ψ
  let rows := adaptiveRecords P next begin Rounds a history
  have hRows : (rows.drop 0).take Rounds = rows := by
    rw [List.drop_zero,List.take_of_length_le]
    exact (adaptiveRecords_length P next begin Rounds a history).le
  have hKraus : K *ᵥ ψ = rows.foldl replayRecord ψ :=
    (adaptivePathKraus_apply P next begin Rounds a history ψ).trans
      (congrArg Prod.snd (adaptivePath_eq_replay P next begin Rounds a history ψ))
  have hPhysical : amplitudeDensity (rows.foldl replayRecord ψ) = K * amplitudeDensity ψ * Kᴴ := by
    rw [← hKraus]
    exact (physicalConjugation_dyad K ψ ψ).symm
  have hSame : originalNodeFieldSuffix F 0 = F := by
    let shift (f : ℕ → ℕ) : NativePacketPathFields P.n :=
      ⟨F.step ∘ f,F.msg ∘ f,fun k => F.raw (f k)⟩
    exact congrArg shift (show (fun k : ℕ => 0+k) = id from funext Nat.zero_add)
  dsimp only at hDensity
  change originalNodePhysicalAfterUse π cap (originalNodeFieldSuffix F 0) keys bell d _ =
    if _ then amplitudeDensity (((rows.drop 0).take Rounds).foldl replayRecord ψ) else 0 at hDensity
  rw [hSame,hRows,hPhysical] at hDensity
  exact hDensity

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
