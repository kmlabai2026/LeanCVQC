import Theorems.Lem_QSampVerif_CCZNativeHonestReplayTraceH
import Theorems.Lem_QSampVerif_CCZNativeHonestReplayTraceControl
import Theorems.Lem_QSampVerif_CCZNativeLayerCCZ

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2250000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped BigOperators

/-- The computational-basis sign of the ideal three-wire CCZ. -/
noncomputable def literalReplayCCZSign (z : Qubits 3) : ℂ :=
  if z 0 && z 1 && z 2 then -1 else 1

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
variable (raw : UseBankReports v) (b : UseDecodedRecord) (ψ : Qubits 6 → Unit → ℂ) (η : QState ambient)

/-- The complete scalar outside the original lower-track amplitudes, in
the exact chronological order of the physical injection commands. -/
noncomputable def literalReplayEndGain : ℂ :=
  literalReplayOpeningGain split tr π p raw b *
    literalReplayLaterHGain split tr π p raw b 0 * literalReplayControlPhase split tr π p b 0 *
    literalReplayLaterHGain split tr π p raw b 1 * literalReplayDirectZGain split tr π p raw b 0 *
    literalReplayControlPhase split tr π p b 1 * literalReplayDirectZGain split tr π p raw b 1 *
    literalReplayControlPhase split tr π p b 2 * literalReplayLaterHGain split tr π p raw b 2

/-- On every strict accepted original report, the ten native groups
produce the ideal grouped logical trajectory with the literal verifier's
final keys, the complete raw projectors and exact lower-track amplitudes. -/
theorem literalUseReplayAt_full
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hMember : ∀ g, member node i g = useDecodedBit b.2.2 g)
    (hη : ∀ s : Fin 10, P.PreservesUseMultiplier node member split tr i s η) :
    P.LiteralUseReplayAt node member split tr i π p raw b ψ η 10 (literalReplayEndGain split tr π p raw b) := by
  let c₂ := literalReplayOpeningGain split tr π p raw b
  let c₃ := c₂ * literalReplayLaterHGain split tr π p raw b 0
  let c₄ := c₃ * literalReplayControlPhase split tr π p b 0
  let c₅ := c₄ * literalReplayLaterHGain split tr π p raw b 1
  let c₆ := c₅ * literalReplayDirectZGain split tr π p raw b 0
  let c₇ := c₆ * literalReplayControlPhase split tr π p b 1
  let c₈ := c₇ * literalReplayDirectZGain split tr π p raw b 1
  let c₉ := c₈ * literalReplayControlPhase split tr π p b 2
  have h₂ := P.literalUseReplayAt_opening node member split tr i π p raw b ψ η hDecode (fun s _ => hη s)
  have h₃ := P.literalUseReplayAt_laterH node member split tr i π p raw b ψ η 0 c₂ hDecode (hη 2) h₂
  have h₄ := P.literalUseReplayAt_controlled node member split tr i π p raw b ψ η 0 c₃ hDecode (hMember 0) (hη 3) h₃
  have h₅ := P.literalUseReplayAt_laterH node member split tr i π p raw b ψ η 1 c₄ hDecode (hη 4) h₄
  have h₆ := P.literalUseReplayAt_directZ node member split tr i π p raw b ψ η 0 c₅ hDecode (hη 5) h₅
  have h₇ := P.literalUseReplayAt_controlled node member split tr i π p raw b ψ η 1 c₆ hDecode (hMember 1) (hη 6) h₆
  have h₈ := P.literalUseReplayAt_directZ node member split tr i π p raw b ψ η 1 c₇ hDecode (hη 7) h₇
  have h₉ := P.literalUseReplayAt_controlled node member split tr i π p raw b ψ η 2 c₈ hDecode (hMember 2) (hη 8) h₈
  exact P.literalUseReplayAt_laterH node member split tr i π p raw b ψ η 2 c₉ hDecode (hη 9) h₉

/-- The full literal branch for any authenticated three-wire column with
its loaded magic state ends in the actual authenticated ideal CCZ output. -/
theorem literalUseReplay_ccz (d : Qubits 3)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hMember : ∀ g, member node i g = useDecodedBit b.2.2 g)
    (hη : ∀ s : Fin 10, P.PreservesUseMultiplier node member split tr i s η) :
    let φ := nativeUseMagicDataColumn d
    let k : RegisterKeys v 3 := nativeUseBoundaryWorkingKeys split tr π p b 10
    let aux := literalUseReplayAux split tr π p b
    let gain := literalControlledUseGain node member split tr i π aux raw b.2.1
    let D : QState ambient := fun x => encodeRegister v 3 π k
      (fun z (_ : Unit) => ((branchScale : ℂ) * literalReplayCCZSign z) * (if z = d then 1 else 0))
      (ambientPacketBasis (P.useWorkingPlace node member i 10) x).1 () *
        (P.literalUseLowerGain node member i gain 10 x * η x)
    P.useProjectedPrefix node member split tr i raw (P.literalUseReplayState node member split tr i π p raw b φ η 0) 10 =
      P.useHistoryPrefix node member split tr i raw 10 (literalReplayEndGain split tr π p raw b • D) := by
  intro φ k aux gain D
  have h := P.literalUseReplayAt_full node member split tr i π p raw b φ η hDecode hMember hη
  unfold LiteralUseReplayAt at h
  rw [h]
  apply congrArg (P.useHistoryPrefix node member split tr i raw 10)
  apply congrArg (fun f : QState ambient => literalReplayEndGain split tr π p raw b • f)
  funext x
  have hIdeal (z : Qubits 3) (r : Unit) : nativeUseGroupedLogicalTrajectory b φ 10 z r =
      ((branchScale : ℂ) * literalReplayCCZSign z) * (if z = d then 1 else 0) := by
    cases r
    exact nativeUseMagicDataColumn_final split tr π (originalNativeUseAux p) b d z
  refine (P.honestLiteralUseBoundary_done node member split tr i π aux k
    (nativeUseGroupedLogicalTrajectory b φ 10) (fun _ => ()) gain η x).trans ?_
  have hEq : nativeUseGroupedLogicalTrajectory b φ 10 = fun z (_ : Unit) =>
      ((branchScale : ℂ) * literalReplayCCZSign z) * (if z = d then 1 else 0) := funext fun z => funext (hIdeal z)
  change _ = D x
  simp only [D,hEq]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
