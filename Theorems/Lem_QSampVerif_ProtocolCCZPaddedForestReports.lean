import Theorems.Lem_QSampVerif_ProtocolCCZLiteralForestTable
import Theorems.Lem_QSampVerif_ProtocolCCZChronologicalReportMass

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval
open scoped Classical

noncomputable section

/-- Render the strict physical report of each node at its actual root,
node and round positions in the original verifier. -/
def literalRenderForestReports {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word)) :
    (Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) ↪
      (Fin R.horizon → Word) :=
  (R.literalForestReportTable (OriginalNodeRecords v)).symm.toEmbedding.trans (R.literalRenderNodeReports pad)

theorem literalRenderForestReports_at {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word))
    (raw : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) (k : Fin cczDistillationNodeRounds) :
    R.literalRenderForestReports pad raw (finProdFinEquiv (R.literalForestNodeEquiv (j,node),k)) = pad (raw j node) k := by
  unfold literalRenderForestReports
  rw [Function.Embedding.trans_apply,literalRenderNodeReports_at]
  apply congrArg (fun q => pad q k)
  change (R.literalForestReportTable (OriginalNodeRecords v)).symm raw (R.literalForestNodeEquiv (j,node)) = raw j node
  have h := congrFun (congrFun ((R.literalForestReportTable _).apply_symm_apply raw) j) node
  simpa only [literalForestReportTable_apply] using h

/-- Strict raw forest weights transport to the literal padded arrays
with the same total, using each accepted array once. -/
theorem literalRenderForestReports_mass {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    {Word : Type} [Fintype Word] [Fintype (OriginalNodeRecords v)]
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word))
    (valid : (Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) → Prop)
    (weight : (Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) → ℝ) :
    let render := R.literalRenderForestReports pad
    (∑ q : Fin R.horizon → Word, if h : ∃ a, render a = q ∧ valid a then weight h.choose else 0) =
      ∑ a, if valid a then weight a else 0 := by
  classical
  intro render
  let ok a (_ : Unit) : Prop := valid a
  have hw := nativePaddedUse_sum ok render (fun a _ => weight a)
  refine Eq.trans ?_ (Eq.trans hw ?_)
  · apply Finset.sum_congr rfl
    intro q _
    by_cases h : ∃ a, render a = q ∧ valid a
    · let h' : ∃ a, render a = q ∧ ∃ s, ok a s := ⟨h.choose,h.choose_spec.1,(),h.choose_spec.2⟩
      rw [dif_pos h,dif_pos h']
      exact congrArg weight (render.injective (h.choose_spec.1.trans h'.choose_spec.1.symm))
    · have h' : ¬ ∃ a, render a = q ∧ ∃ s, ok a s := fun he => h ⟨he.choose,he.choose_spec.1,he.choose_spec.2.choose_spec⟩
      rw [dif_neg h,dif_neg h']
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : valid a
    · rw [if_pos h,dif_pos (show ∃ s, ok a s from ⟨(),h⟩)]
    · have hn : ¬ ∃ s, ok a s := fun he => h he.choose_spec
      rw [if_neg h,dif_neg hn]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
