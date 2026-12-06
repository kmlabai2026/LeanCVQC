import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRead
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalPads
import Theorems.Lem_QSampVerif_DistillationLiveReference

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 13800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation HNTest.RSPMBQCSharedReplay
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows
private abbrev WordGeometry {A B : Type*} (e : A ≃ B) := Equiv.arrowCongr e (Equiv.refl Bool)

private theorem adaptivePathKraus_lengthPolicy (P : Prover)
    (send send' : ℕ → Str) (hSend : ∀ j, send j = send' j) {a a' count count' : ℕ}
    (ha : a = a') (hc : count = count') (path : Path P a count)
    (left right : Transcript) (hLen : left.length = right.length) :
    adaptivePathKraus P (fun tr => send tr.length) a count path left =
      adaptivePathKraus P (fun tr => send' tr.length) a' count'
        (cast (congrArg₂ (Path P) ha hc) path) right := by
  subst a' count'
  simp only [cast_eq]
  induction count generalizing a left right with
  | zero => rfl
  | succ count ih =>
    obtain ⟨out,after⟩ := path
    have hMsg : send left.length = send' right.length := (congrArg send hLen).trans (hSend _)
    rw [adaptivePathKraus,adaptivePathKraus,hMsg]
    apply congrArg (· * responseKraus P.steps[a]? (send' right.length) out)
    exact ih after _ _ (by simp only [List.length_append,List.length_singleton,hLen])

/-- The original final conversion has the same operator on the prover
workspace for the same raw outcome and public correction in either
plan list. The original graph clocks agree, and no earlier graph
transcript content enters a terminal command. -/
theorem mbqcOriginalRosterTerminalOperator_geometry {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cap start : ℕ) (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (raw : ∀ j, Qubits (nativePacketProverStep P (start+j)).outW.length)
    (tail : Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum) :
    let s j := nativePacketProverStep P (start+j)
    let eP := mbqcPlanEdgeRounds p
    let eQ := mbqcPlanEdgeRounds q
    let hStart : start+eP = start+eQ := congrArg (start+·) (congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1)
    let hCount : (mbqcOriginalTerminalSizes p).sum = (mbqcOriginalTerminalSizes q).sum :=
      congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).2
    let tail' := cast (congrArg₂ (Path P) hStart hCount) tail
    ∀ (f : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts p S cap mp s j).Angle) 0 eP)
      (g : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts q S cap mq s j).Angle) 0 eQ)
      (τ : Rows p → ZMod 4),
    mbqcOriginalRosterTerminalOperator P p S cap start mp raw tail f τ =
      mbqcOriginalRosterTerminalOperator P q S cap start mq raw tail' g (τ ∘ (mbqcOriginalRosterGeometryRows h).symm) := by
  intro s eP eQ hStart hCount tail' f g τ
  let row := mbqcOriginalRosterGeometryRows h
  let past (plans : List MBQCCopyPlan) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
      (angle : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts plans S cap mode s j).Angle) 0 (mbqcPlanEdgeRounds plans)) :=
    let D := mbqcOriginalRosterCuts plans S cap mode s
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode s
    let a := mbqcOriginalRosterAngles D default 0 (mbqcPlanEdgeRounds plans) angle
    List.ofFn (fun j : Fin (mbqcPlanEdgeRounds plans) => ((D j.val).message (a j.val),List.ofFn (raw j.val)))
  let left := past p mp f
  let right := past q mq g
  have hTimes : eP = eQ := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  have hLeft : left.length = eP := List.length_ofFn
  have hRight : right.length = eQ := List.length_ofFn
  have hLen : left.length = right.length := hLeft.trans (hTimes.trans hRight.symm)
  change adaptivePathKraus P (fun tr => mbqcOriginalTerminalSend p τ (tr.length-left.length)) (start+eP)
      (mbqcOriginalTerminalSizes p).sum tail left =
    adaptivePathKraus P (fun tr => mbqcOriginalTerminalSend q (τ ∘ row.symm) (tr.length-right.length)) (start+eQ)
      (mbqcOriginalTerminalSizes q).sum tail' right
  refine adaptivePathKraus_lengthPolicy P (fun j => mbqcOriginalTerminalSend p τ (j-left.length))
    (fun j => mbqcOriginalTerminalSend q (τ ∘ row.symm) (j-right.length)) ?_ hStart hCount tail left right hLen
  intro k
  rw [hLen]
  exact mbqcOriginalTerminalSend_geometry h τ (k-right.length)

/-- The published terminal inverse changes only its row coordinates
when the original public terminal bank is reindexed. -/
theorem mbqcOriginalTerminalBankUndo_geometry {I J S : Type*} [Fintype I] [Fintype J] [DecidableEq S]
    (e : I ≃ J) (τ : I → ZMod 4) :
    let E := (WordGeometry e).prodCongr (Equiv.refl S)
    mbqcOriginalTerminalBankUndo (S := S) τ = (mbqcOriginalTerminalBankUndo (S := S) (τ ∘ e.symm)).submatrix E E := by
  intro E
  ext ⟨f,a⟩ ⟨g,b⟩
  simp only [E,mbqcOriginalTerminalBankUndo,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Equiv.prodCongr_apply,
    rowTensor,Matrix.of_apply]
  apply congrArg (fun z : ℂ => z * (1 : Matrix S S ℂ) a b)
  let term (i : J) := (gateT ^ (-(((τ ∘ e.symm) i).val : ZMod 8)).val)
    ((WordGeometry e) f i) ((WordGeometry e) g i)
  have hw : ∀ i : I, term (e i) = (gateT ^ (-((τ i).val : ZMod 8)).val) (f i) (g i) := by
    intro i
    simp only [term,Function.comp_apply,Equiv.symm_apply_apply,Equiv.arrowCongr_apply,Equiv.refl_apply]
  change (∏ i, (gateT ^ (-((τ i).val : ZMod 8)).val) (f i) (g i)) = ∏ j, term j
  simpa only [hw] using e.prod_comp term

private theorem terminalLiveReference_geometry {A B S : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (Ω : Matrix S S ℂ) :
    let E := e.prodCongr (Equiv.refl S)
    liveReference A Ω = (liveReference B Ω).submatrix E E := by
  intro E
  have hCard : (Fintype.card A : ℂ) = Fintype.card B := by rw [Fintype.card_congr e]
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [E,liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul,hCard,Equiv.prodCongr_apply]
  change ((Fintype.card B : ℂ)⁻¹ * (if a = b then 1 else 0)) * Ω x y =
    ((Fintype.card B : ℂ)⁻¹ * (if e a = e b then 1 else 0)) * Ω x y
  by_cases h : a = b
  · rw [if_pos h,if_pos (congrArg e h)]
  · rw [if_neg h,if_neg (fun hEq => h (e.injective hEq))]

/-- With a common exact graph ciphertext, the true original terminal
response and public correction produce the same carried operator and
normalized reference charge through both ranked/color rosters. -/
theorem mbqcOriginalRosterTerminalCipher_geometry {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cap start k : ℕ) (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (hp : mbqcPlanEdgeRounds p ≤ k) (hq : mbqcPlanEdgeRounds q ≤ k)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (raw : ∀ j, Qubits (nativePacketProverStep P (start+j)).outW.length)
    (tail : Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum)
    (G : Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S k) ℂ)
    (H : Matrix (Qubits P.n) (MBQCOriginalRosterBasis q S k) ℂ)
    (hG : G = H.submatrix id (mbqcOriginalRosterGeometryBasis h S k)) (Ω : Matrix S S ℂ) :
    let s j := nativePacketProverStep P (start+j)
    let hStart : start+mbqcPlanEdgeRounds p = start+mbqcPlanEdgeRounds q :=
      congrArg (start+·) (congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1)
    let hCount : (mbqcOriginalTerminalSizes p).sum = (mbqcOriginalTerminalSizes q).sum :=
      congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).2
    let tail' := cast (congrArg₂ (Path P) hStart hCount) tail
    ∀ (f : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts p S cap mp s j).Angle) 0 (mbqcPlanEdgeRounds p))
      (g : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts q S cap mq s j).Angle) 0 (mbqcPlanEdgeRounds q))
      (τ : Rows p → ZMod 4),
    let rows := mbqcOriginalRosterGeometryRows h
    let τ' := τ ∘ rows.symm
    let e := (WordGeometry rows).prodCongr (Equiv.refl S)
    let A := mbqcOriginalRosterTerminalOperator P p S cap start mp raw tail f τ
    let B := mbqcOriginalRosterTerminalOperator P q S cap start mq raw tail' g τ'
    let L := (A * G.submatrix id (mbqcOriginalRosterTerminalFlatEquiv p S hp cp).symm) * mbqcOriginalTerminalBankUndo (S := S) τ
    let R := (B * H.submatrix id (mbqcOriginalRosterTerminalFlatEquiv q S hq cq).symm) * mbqcOriginalTerminalBankUndo (S := S) τ'
    L = R.submatrix id e ∧ refMass (liveReference (Rows p → Bool) Ω) L = refMass (liveReference (Rows q → Bool) Ω) R := by
  intro s hStart hCount tail' f g τ rows τ' e A B L R
  let F := mbqcOriginalRosterTerminalFlatEquiv p S hp cp
  let F' := mbqcOriginalRosterTerminalFlatEquiv q S hq cq
  have hOp : A = B := mbqcOriginalRosterTerminalOperator_geometry P h cap start mp mq raw tail f g τ
  have hFlat : G.submatrix id F.symm = (H.submatrix id F'.symm).submatrix id e := by
    rw [hG]
    ext o x
    have hCoord : F' (mbqcOriginalRosterGeometryBasis h S k (F.symm x)) = e x := by
      rw [show F' (mbqcOriginalRosterGeometryBasis h S k (F.symm x)) = e (F (F.symm x)) from
        mbqcOriginalRosterTerminalFlat_geometry h hp hq cp cq (F.symm x),F.apply_symm_apply]
    exact congrArg (fun z => H o z) (F'.injective (hCoord.trans (F'.apply_symm_apply _).symm))
  have hUndo : mbqcOriginalTerminalBankUndo (S := S) τ = (mbqcOriginalTerminalBankUndo (S := S) τ').submatrix e e :=
    mbqcOriginalTerminalBankUndo_geometry rows τ
  have hCipher : L = R.submatrix id e := by
    change (A * G.submatrix id F.symm) * mbqcOriginalTerminalBankUndo τ =
      ((B * H.submatrix id F'.symm) * mbqcOriginalTerminalBankUndo τ').submatrix id e
    have hLeft : B * (H.submatrix id F'.symm).submatrix id e = (B * H.submatrix id F'.symm).submatrix id e := by
      ext i j
      simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq]
    rw [hOp,hFlat,hUndo,hLeft]
    exact Matrix.submatrix_mul_equiv (B * H.submatrix id F'.symm) (mbqcOriginalTerminalBankUndo τ') id e e
  refine ⟨hCipher,?_⟩
  rw [hCipher,refMass_reindex_columns]
  have hRef : liveReference (Rows p → Bool) Ω = (liveReference (Rows q → Bool) Ω).submatrix e e :=
    terminalLiveReference_geometry (WordGeometry rows) Ω
  rw [hRef]
  congr 1

end

end QSampVerif
