import Theorems.Lem_QSampVerif_CCZNativeOriginalNodePhysical
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeMass

set_option autoImplicit false
set_option maxRecDepth 9700
set_option maxHeartbeats 2700000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection

/-- Original public clock for the final eleven native decoder H reads. -/
def originalDecoderReadRound (g : Fin 11) : Fin cczDistillationNodeRounds :=
  ⟨143+g.val,by have := g.isLt; change 143+g.val < 154; omega⟩

theorem originalNodePaddedReply_use {v reports : ℕ} (raw : OriginalNodeRecords v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) (i : Fin 14) (s : Fin 10) :
    originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell (useNodeRound i s) =
      paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (raw.1 i s)) := by
  unfold originalNodePaddedReply
  rw [show cczDistillationRoundAt (useNodeRound i s) = .use i s from cczDistillationRoundAt_use i s]

theorem originalNodePaddedReply_syndrome {v reports : ℕ} (raw : OriginalNodeRecords v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell ⟨141,by decide⟩ =
      paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm raw.2.1) := rfl

theorem originalNodePaddedReply_decoderH {v reports : ℕ} (raw : OriginalNodeRecords v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) (g : Fin 11) :
    originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell (originalDecoderReadRound g) =
      paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (raw.2.2 g)) := by
  unfold originalNodePaddedReply
  rw [show cczDistillationRoundAt (originalDecoderReadRound g) = .decoderH g from cczDistillationRoundAt_hadamard g]

/-- Every complete original raw node record is recoverable from its
154 canonically padded public replies. -/
theorem originalNodePaddedReply_injective {v reports : ℕ}
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    Function.Injective (fun raw : OriginalNodeRecords v => originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell) := by
  intro a b h
  refine Prod.ext (funext fun i => funext fun s => ?_) (Prod.ext ?_ (funext fun g => ?_))
  · have he := congrFun h (useNodeRound i s)
    dsimp only at he
    rw [originalNodePaddedReply_use a hUse hSyndrome hBell i s,originalNodePaddedReply_use b hUse hSyndrome hBell i s] at he
    exact (nativeRawPacketEquiv v _).symm.injective ((paddedOutcome (hUse s)).injective he)
  · have he := congrFun h ⟨141,by decide⟩
    dsimp only at he
    rw [originalNodePaddedReply_syndrome a hUse hSyndrome hBell,originalNodePaddedReply_syndrome b hUse hSyndrome hBell] at he
    exact (nativeSyndromeRawEquiv v).symm.injective ((paddedOutcome hSyndrome).injective he)
  · have he := congrFun h (originalDecoderReadRound g)
    dsimp only at he
    rw [originalNodePaddedReply_decoderH a hUse hSyndrome hBell g,originalNodePaddedReply_decoderH b hUse hSyndrome hBell g] at he
    exact (nativeSingleBellRawEquiv v).symm.injective ((paddedOutcome hBell).injective he)

/-- The chronological verifier sees these exact serialized public words. -/
def originalNodePaddedReplyList {v reports : ℕ}
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) (raw : OriginalNodeRecords v) : List Str :=
  List.ofFn (fun k => List.ofFn (originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k))

theorem originalNodePaddedReplyList_injective {v reports : ℕ}
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    Function.Injective (originalNodePaddedReplyList hUse hSyndrome hBell) := by
  intro a b h
  apply originalNodePaddedReply_injective hUse hSyndrome hBell
  funext k j
  have hr := congrArg (fun l : List Str => l[k.val]?) h
  change (List.ofFn fun k => List.ofFn (originalNodePaddedReply a.1 a.2.1 a.2.2 hUse hSyndrome hBell k))[k.val]? =
    (List.ofFn fun k => List.ofFn (originalNodePaddedReply b.1 b.2.1 b.2.2 hUse hSyndrome hBell k))[k.val]? at hr
  simp only [List.getElem?_ofFn,dif_pos k.isLt,Option.some.injEq] at hr
  have hp := congrArg (fun l : Str => l[j.val]?) hr
  simpa only [List.getElem?_ofFn,dif_pos j.isLt,Option.some.injEq] using hp

/-- The leading bits of a padded report are exactly the original
physical report consumed by its strict decoder. -/
theorem originalPaddedReply_prefix {reports count : ℕ} (hCount : count ≤ reports) (raw : Qubits count) :
    (fun j : Fin count => (List.ofFn (paddedOutcome hCount raw)).getD j.val false) = raw := by
  funext j
  have h : j.val < (List.ofFn (paddedOutcome hCount raw)).length := by
    simpa only [List.length_ofFn] using j.isLt.trans_le hCount
  rw [List.getD_eq_getElem _ _ h,List.getElem_ofFn]
  change (if h : j.val < count then raw ⟨j.val,h⟩ else false) = raw j
  exact dif_pos j.isLt

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
