import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPads
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyChronology

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev localTurn (plans : List MBQCCopyPlan) (k : ℕ) :=
  (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

/-- The exact original key coordinate focus before a global graph step. -/
noncomputable def mbqcOriginalRosterEdgeKeysBefore (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) :=
  mbqcOriginalRosterFocusKeys plans (k := k) (ref := k) (offset := localTurn plans k)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl)

/-- The exact coordinate focus after the graph step, using the same
unchanged idle roster as before the step. -/
noncomputable def mbqcOriginalRosterEdgeKeysAfter (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) :=
  mbqcOriginalRosterFocusKeys plans (k := k+1) (ref := k) (offset := localTurn plans k+1)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).2
    (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property)

theorem mbqcOriginalRosterEdgeBefore_pad {plans : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let i := mbqcOriginalEdgeCopy plans hk
    let E := mbqcOriginalRosterEdgeBefore plans S hk
    let p := mbqcOriginalRosterEdgeKeysBefore plans hk key
    mbqcOriginalRosterPadBank key aux = (mbqcOriginalPadBank p.1 (mbqcOriginalRosterRestPad i p.2 aux)).submatrix E E := by
  exact mbqcOriginalRosterPadBank_focus_progress (plans := plans) (k := k) (ref := k) (offset := localTurn plans k)
    (mbqcOriginalEdgeCopy plans hk)
    (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl) key aux

theorem mbqcOriginalRosterEdgeAfter_pad {plans : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) (key : MBQCOriginalRosterKeys plans (k+1)) (aux : Matrix S S ℂ) :
    let i := mbqcOriginalEdgeCopy plans hk
    let E := mbqcOriginalRosterEdgeAfter plans S hk
    let p := mbqcOriginalRosterEdgeKeysAfter plans hk key
    mbqcOriginalRosterPadBank key aux = (mbqcOriginalPadBank p.1 (mbqcOriginalRosterRestPad i p.2 aux)).submatrix E E := by
  exact mbqcOriginalRosterPadBank_focus_progress (plans := plans) (k := k+1) (ref := k) (offset := localTurn plans k+1)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).2
    (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property) key aux

private theorem pad_focus_mulVec {A B O : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (D : Matrix B B ℂ) (G : Matrix O A ℂ) (u : A → ℂ) :
    G *ᵥ ((D.submatrix e e) *ᵥ u) = (G.submatrix id e.symm) *ᵥ (D *ᵥ (u ∘ e.symm)) := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← mbqcPad_mul_reindex e G D,Matrix.submatrix_mulVec_equiv]
  have hu : (u ∘ e.symm) ∘ e = u := funext fun i => congrArg u (e.symm_apply_apply i)
  rw [Equiv.symm_symm,hu,Function.comp_id]

private theorem pad_unfocus_mulVec {A B O : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (D : Matrix B B ℂ) (G : Matrix O B ℂ) (u : B → ℂ) :
    (G.submatrix id e) *ᵥ ((D.submatrix e e) *ᵥ (u ∘ e)) = G *ᵥ (D *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, Matrix.submatrix_mul_equiv, Matrix.submatrix_mulVec_equiv]
  have hu : (u ∘ e) ∘ e.symm = u := funext fun i => congrArg u (e.apply_symm_apply i)
  rw [hu,Function.comp_id,Matrix.mulVec_mulVec]

/-- At an arbitrary original global graph step, the complete native raw
response has the exact Pauli/clear expansion on the joint live roster.
The incoming and outgoing charts contain all other copy keys unchanged. -/
theorem nativeMBQCOriginalRosterStep_average {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : ℕ → ℕ → MBQCHorizontalMode)
    (angles : ∀ j, mbqcOriginalCopyPublicAngle plans[mbqcOriginalEdgeCopy plans hk].shape.rows
      plans[mbqcOriginalEdgeCopy plans hk].shape.columns j)
    (s : RoundStep n) (raw : Qubits s.outW.length) (next : MBQCOriginalRosterKeys plans (k+1)) (aux : Matrix S S ℂ)
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ) (ψ : MBQCOriginalRosterBasis plans S k → ℂ) :
    let i := mbqcOriginalEdgeCopy plans hk
    let r := localTurn plans k
    let rows := plans[i].shape.rows
    let cols := plans[i].shape.columns
    let R := MBQCOriginalRosterRest plans S k i
    let _ : Fintype R := Fintype.ofFinite _
    let E := mbqcOriginalRosterEdgeBefore plans S hk
    let F := mbqcOriginalRosterEdgeAfter plans S hk
    let word := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols r)
    let msg := mbqcOriginalCopyPublicMessage rows cols angles r
    let select := mbqcOriginalCopyProjectedRaw rows cols cap r s
    let accept := mbqcOriginalCopyAccept rows cols mode r
    let sur := mbqcOriginalRosterEdgeKeysAfter plans hk next
    let old (p : word × word) := (mbqcOriginalRosterEdgeKeysBefore plans hk).symm
      ((mbqcOriginalCopyInverseKeyStep rows cols mode r (angles r) p (select raw+p.1) sur.1).1,sur.2)
    let cipher (q : word × word) :=
      (mbqcOriginalCopyCipherAdvance rows cols R cap angles r s raw (G.submatrix id E.symm) q).submatrix id F
    let plain (q : word × word) (d : word) := mbqcOriginalCopyPlainAdvance rows cols R mode r (ψ ∘ E.symm) q d ∘ F
    (Fintype.card (word × word) : ℂ)⁻¹ • (∑ p : word × word, if select raw+p.1 ∈ accept then
      amplitudeDensity (answerOperator s msg raw *ᵥ (G *ᵥ (mbqcOriginalRosterPadBank (old p) aux *ᵥ ψ))) else 0) =
    ∑ q : word × word, ∑ d ∈ accept,
      amplitudeDensity (cipher q *ᵥ (mbqcOriginalRosterPadBank next aux *ᵥ plain q d)) := by
  intro i r rows cols R _ E F word msg select accept sur old cipher plain
  let idle := mbqcOriginalRosterRestPad i sur.2 aux
  let oldCopy (p : word × word) := (mbqcOriginalCopyInverseKeyStep rows cols mode r (angles r) p (select raw+p.1) sur.1).1
  have hOld (p : word × word) : mbqcOriginalRosterPadBank (old p) aux =
      (mbqcOriginalPadBank (oldCopy p) idle).submatrix E E := by
    have he := mbqcOriginalRosterEdgeBefore_pad hk (old p) aux
    change mbqcOriginalRosterPadBank (old p) aux = _ at he
    simpa only [old,oldCopy,idle,Equiv.apply_symm_apply] using he
  have hNext : mbqcOriginalRosterPadBank next aux =
      (mbqcOriginalPadBank sur.1 idle).submatrix F F := mbqcOriginalRosterEdgeAfter_pad hk next aux
  let G' := G.submatrix id E.symm
  let ψ' := ψ ∘ E.symm
  let Gnext := mbqcOriginalCopyCipherAdvance rows cols R cap angles r s raw G'
  let clear := mbqcOriginalCopyPlainAdvance rows cols R mode r ψ'
  have hInput (p : word × word) : G *ᵥ (mbqcOriginalRosterPadBank (old p) aux *ᵥ ψ) =
      G' *ᵥ (mbqcOriginalPadBank (oldCopy p) idle *ᵥ ψ') := by
    rw [hOld p]
    exact pad_focus_mulVec E _ G ψ
  have hOutput (q : word × word) (d : word) : cipher q *ᵥ (mbqcOriginalRosterPadBank next aux *ᵥ plain q d) =
      Gnext q *ᵥ (mbqcOriginalPadBank sur.1 idle *ᵥ clear q d) := by
    rw [hNext]
    exact pad_unfocus_mulVec F _ (Gnext q) (clear q d)
  simp only [hInput,hOutput]
  exact nativeMBQCOriginalCopyStep_average cap (mbqcOriginalEdgeCopy_at plans hk) mode angles s raw sur.1 idle
    G' ψ'

end QSampVerif
