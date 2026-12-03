import Theorems.Lem_QSampVerif_ProtocolCCZLiteralRootSlot

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval

/-- Group the literal replies by consecutive nodes of the original
controller clock. -/
def literalNodeReplyTable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (Word : Type*) :
    (Fin R.horizon → Word) ≃ (Fin R.nodes → Fin cczDistillationNodeRounds → Word) :=
  let e : Fin R.nodes × Fin cczDistillationNodeRounds ≃ Fin R.horizon := finProdFinEquiv
  (Equiv.arrowCongr e.symm (Equiv.refl Word)).trans (Equiv.curry _ _ Word)

@[simp] theorem literalNodeReplyTable_apply {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (raw : Fin R.horizon → Word) (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
    R.literalNodeReplyTable Word raw i k = raw (finProdFinEquiv (i,k)) := rfl

/-- Reindex the original chronological replies by their root, bottom-up
node ordinal and local operation. It preserves each literal report. -/
def literalReplyTable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (Word : Type*) :
    (Fin R.horizon → Word) ≃
      (Fin (cczRootJobIndices R.jobs).length → Fin (cczDistillationNodes depth) → Fin cczDistillationNodeRounds → Word) :=
  let Roots := Fin (cczRootJobIndices R.jobs).length
  let Nodes := Fin (cczDistillationNodes depth)
  let Local := Fin cczDistillationNodeRounds
  let e : Roots × (Nodes × Local) ≃ Fin R.horizon :=
    (Equiv.prodAssoc Roots Nodes Local).symm.trans ((finProdFinEquiv.prodCongr (Equiv.refl Local)).trans finProdFinEquiv)
  (Equiv.arrowCongr e.symm (Equiv.refl Word)).trans ((Equiv.curry Roots (Nodes × Local) Word).trans
    (Equiv.piCongrRight fun _ => Equiv.curry Nodes Local Word))

theorem literalReplyTable_apply {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (raw : Fin R.horizon → Word) (j : Fin (cczRootJobIndices R.jobs).length) (i : Fin (cczDistillationNodes depth))
    (k : Fin cczDistillationNodeRounds) :
    ∃ fit : (j.val*cczDistillationNodes depth+i.val)*cczDistillationNodeRounds+k.val < R.horizon,
      R.literalReplyTable Word raw j i k = raw ⟨(j.val*cczDistillationNodes depth+i.val)*cczDistillationNodeRounds+k.val,fit⟩ := by
  let r : Fin R.horizon := finProdFinEquiv (finProdFinEquiv (j,i),k)
  have hVal : r.val = (j.val*cczDistillationNodes depth+i.val)*cczDistillationNodeRounds+k.val := by
    change k.val+cczDistillationNodeRounds*(i.val+cczDistillationNodes depth*j.val) = _
    ac_rfl
  refine ⟨hVal ▸ r.isLt,?_⟩
  change raw r = _
  exact congrArg raw (Fin.ext hVal)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
