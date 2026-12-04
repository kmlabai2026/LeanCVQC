import Theorems.Lem_QSampVerif_ProtocolCCZLiteralReplyTable
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeMass
import Theorems.Lem_QSampVerif_NativeChronologicalMass

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open NativeFixedTranscript
open scoped Classical

/-- Concatenate the padded raw reports of all original bottom-up nodes
in the chronological ledger. Every node's raw reply is counted once. -/
def literalRenderNodeReports {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word)) :
    (Fin R.nodes → OriginalNodeRecords v) ↪ (Fin R.horizon → Word) :=
  (Function.Embedding.piCongrRight (fun _ => pad)).trans (R.literalNodeReplyTable Word).symm.toEmbedding

@[simp] theorem literalRenderNodeReports_at {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word))
    (raw : Fin R.nodes → OriginalNodeRecords v) (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
    R.literalRenderNodeReports pad raw (finProdFinEquiv (i,k)) = pad (raw i) k := by
  have h := congrFun (congrFun ((R.literalNodeReplyTable Word).apply_symm_apply (fun i => pad (raw i))) i) k
  change (R.literalNodeReplyTable Word).symm (fun i => pad (raw i)) (finProdFinEquiv (i,k)) = _
  simpa only [literalNodeReplyTable_apply] using h

/-- Summing the physical Born mass of each strict node once gives the
full mass of the original padded chronological report family. Rejection
can discard a raw reply at any node and that branch contributes zero. -/
theorem literalChronologicalReportMass {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    {Word σ : Type} [Fintype Word] [Fintype (OriginalNodeRecords v)]
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word)) (weight : σ → ℝ)
    (advance : Fin R.nodes → OriginalNodeRecords v → σ → Option σ)
    (invariant : Fin (R.nodes+1) → σ → Prop) (initial : σ) (hInitial : invariant 0 initial)
    (hNode : ∀ i s, invariant i.castSucc s →
      (∑ raw, (advance i raw s).elim 0 weight) = weight s ∧
        ∀ raw t, advance i raw s = some t → invariant i.succ t) :
    let render := R.literalRenderNodeReports pad
    let finish (raw : Fin R.nodes → OriginalNodeRecords v) :=
      (List.ofFn fun i => advance i (raw i)).foldl (fun s f => s.bind f) (some initial)
    (∑ q : Fin R.horizon → Word, if h : ∃ raw, render raw = q ∧ ∃ s, finish raw = some s then
      weight h.choose_spec.2.choose else 0) = weight initial := by
  classical
  intro render finish
  let _ : Fintype (Fin R.nodes → OriginalNodeRecords v) := Pi.instFintype
  let valid (raw : Fin R.nodes → OriginalNodeRecords v) (s : σ) := finish raw = some s
  have hPadded := nativePaddedUse_sum valid render (fun _ s => weight s)
  refine Eq.trans ?_ (Eq.trans hPadded ?_)
  · apply Finset.sum_congr rfl
    intro q _
    by_cases h : ∃ raw, render raw = q ∧ ∃ s, finish raw = some s
    · rw [dif_pos h,dif_pos (show ∃ raw, render raw = q ∧ ∃ s, valid raw s from h)]
    · rw [dif_neg h,dif_neg (show ¬ ∃ raw, render raw = q ∧ ∃ s, valid raw s from h)]
  let w (s : Option σ) := s.elim 0 weight
  let I (i : Fin (R.nodes+1)) (s : Option σ) := ∀ q, s = some q → invariant i q
  have hStep (i : Fin R.nodes) (s : Option σ) (hInvariant : I i.castSucc s) :
      (∑ raw, w (s.bind (advance i raw))) = w s ∧ ∀ raw, I i.succ (s.bind (advance i raw)) := by
    cases s with
    | none => exact ⟨by simp [w],fun r t h => by contradiction⟩
    | some q => exact hNode i q (hInvariant q rfl)
  have hFold := chronologicalFold_mass w R.nodes (fun _ => OriginalNodeRecords v)
    (fun i r s => s.bind (advance i r)) I (some initial) (fun q h => (Option.some.inj h) ▸ hInitial) hStep
  have hFold' : (∑ raw, w (finish raw)) = weight initial := by
    convert hFold using 1
    apply Finset.sum_congr (by ext raw; simp)
    intro raw _
    apply congrArg w
    have hMap : (List.ofFn fun i (s : Option σ) => s.bind (advance i (raw i))) =
        (List.ofFn fun i => advance i (raw i)).map (fun f (s : Option σ) => s.bind f) := by
      rw [List.map_ofFn]
      rfl
    rw [hMap,List.foldl_map]
    rfl
  refine (Finset.sum_congr rfl fun raw _ => ?_).trans hFold'
  cases hFinish : finish raw with
  | none => simp [w,valid,hFinish]
  | some s =>
    let hExists : ∃ t, valid raw t := ⟨s,hFinish⟩
    rw [dif_pos hExists]
    have hs : hExists.choose = s := Option.some.inj (hExists.choose_spec.symm.trans hFinish)
    rw [hs]
    rfl

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
