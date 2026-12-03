import Theorems.Lem_QSampVerif_CCZNativeHonestReplayOpen
import Theorems.Lem_QSampVerif_CCZNativeHonestReplayRead

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2050000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Matrix

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
variable (raw : UseBankReports v) (b : UseDecodedRecord) (ψ : Qubits 6 → Unit → ℂ) (η : QState ambient)

/-- Physical state of an honest accepted trace at the indicated boundary,
with the original verifier keys, ideal logical prefix and preserved factors. -/
noncomputable def literalUseReplayState (s : Fin 11) : QState ambient :=
  let aux := literalUseReplayAux split tr π p b
  P.honestLiteralUseBoundary node member split tr i π aux s (nativeUseBoundaryWorkingKeys split tr π p b s)
    (nativeUseGroupedLogicalTrajectory b ψ s) (fun _ => ())
    (literalControlledUseGain node member split tr i π aux raw b.2.1) η

/-- The accepted physical amplitude at a boundary factors into the
original raw report projectors and its accumulated scalar. -/
def LiteralUseReplayAt (s : Fin 11) (c : ℂ) : Prop :=
  P.useProjectedPrefix node member split tr i raw (P.literalUseReplayState node member split tr i π p raw b ψ η 0) s =
    P.useHistoryPrefix node member split tr i raw s (c • P.literalUseReplayState node member split tr i π p raw b ψ η s)

theorem literalUseReplayAt_opening
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hη : ∀ s : Fin 10, s.val < 2 → P.PreservesUseMultiplier node member split tr i s η) :
    P.LiteralUseReplayAt node member split tr i π p raw b ψ η 2
      (literalReplayOpeningGain split tr π p raw b) :=
  P.honestLiteralUseReplay_opening node member split tr i π p raw b ψ η hDecode hη

noncomputable def literalReplayLaterHGain (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (raw : UseBankReports v) (b : UseDecodedRecord) (g : Fin 3) : ℂ :=
  let aux := literalUseReplayAux split tr π p b
  let k := nativeUseBoundaryWorkingKeys split tr π p b (nativeUseLaterHCut g).castSucc
  authenticatedHadamardCoeff v π (k (nativeUseLaterHSite g)) (aux.hadamard g.succ 0)
    (aux.hadamard g.succ 1) (nativeUseLaterHRaw g raw) (b.1 g.succ)

noncomputable def literalReplayDirectZGain (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (raw : UseBankReports v) (b : UseDecodedRecord) (z : Fin 2) : ℂ :=
  let s := nativeUseZCut z
  let k := nativeUseBoundaryWorkingKeys split tr π p b s.castSucc ∘ finCongr (nativeUseZ_count z)
  zBranchScale v (k (Fin.last _)) (nativeUseDirectZRaw z raw)

/-- A direct raw Z read in the actual chronology uses the exact verifier
pad and turns the protected state into the next ideal prefix. -/
theorem literalUseReplayAt_directZ (z : Fin 2) (previous : ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hη : P.PreservesUseMultiplier node member split tr i (nativeUseZCut z) η)
    (h : P.LiteralUseReplayAt node member split tr i π p raw b ψ η (nativeUseZCut z).castSucc previous) :
    P.LiteralUseReplayAt node member split tr i π p raw b ψ η (nativeUseZCut z).succ
      (previous * literalReplayDirectZGain split tr π p raw b z) := by
  let s := nativeUseZCut z
  let aux := literalUseReplayAux split tr π p b
  let keys := nativeUseBoundaryWorkingKeys split tr π p b s.castSucc ∘ finCongr (nativeUseZ_count z)
  let φ := fun a => nativeUseGroupedLogicalTrajectory b ψ s.castSucc (a ∘ (finCongr (nativeUseZ_count z)).symm)
  let input := P.literalUseReplayState node member split tr i π p raw b ψ η 0
  let gain := literalControlledUseGain node member split tr i π aux raw b.2.1
  have advance := P.honestLiteralUseBoundary_directZ node member split tr i π aux z raw input η previous gain keys φ
    (useDecodedBit b.2.2 z.succ) (literalUseReplayAux_acceptZ split tr π p raw b hDecode z) hη
  fin_cases z
  · exact advance h
  · exact advance h


end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
