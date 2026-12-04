import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyRawHistory

set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

/-- The native data carried at one original preparation graph cut. The
key coordinates and the two matrix sides share the actual roster. -/
structure MBQCOriginalRosterCut {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) (s : RoundStep n) where
  width : ℕ
  Angle : Type
  Mask : Type
  angleFinite : Fintype Angle
  maskFinite : Fintype Mask
  keys : (a : Qubits s.outW.length) →
    (MBQCOriginalRosterKeys plans k × Mask) ≃
      MBQCOriginalRosterKeys plans (k+1) × Angle × (NativeMeasuredWord width × NativeMeasuredWord width)
  message : Angle → Str
  select : Qubits s.outW.length → NativeMeasuredWord width
  accept : Finset (NativeMeasuredWord width)
  cipher : Qubits s.outW.length → Angle → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ →
    NativeMeasuredWord width × NativeMeasuredWord width → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S (k+1)) ℂ
  clear : (MBQCOriginalRosterBasis plans S k → ℂ) → NativeMeasuredWord width × NativeMeasuredWord width →
    NativeMeasuredWord width → MBQCOriginalRosterBasis plans S (k+1) → ℂ

/-- The local accepted density equality for this original roster cut. -/
def MBQCOriginalRosterCut.HasAverage {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S]
    {s : RoundStep n} (D : MBQCOriginalRosterCut plans S k s) : Prop :=
  let word := NativeMeasuredWord D.width
  ∀ (raw : Qubits s.outW.length) (aux : Matrix S S ℂ) (next : MBQCOriginalRosterKeys plans (k+1))
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ) (ψ : MBQCOriginalRosterBasis plans S k → ℂ)
    (angle : D.Angle),
  (Fintype.card (word × word) : ℂ)⁻¹ • (∑ p : word × word, if D.select raw + p.1 ∈ D.accept then
    amplitudeDensity (answerOperator s (D.message angle) raw *ᵥ
      (G *ᵥ (mbqcOriginalRosterPadBank (((D.keys raw).symm (next,angle,p)).1) aux *ᵥ ψ))) else 0) =
  ∑ q : word × word, ∑ d ∈ D.accept,
    amplitudeDensity (D.cipher raw angle G q *ᵥ (mbqcOriginalRosterPadBank next aux *ᵥ D.clear ψ q d))

private def carryKeyCut {A B X Y I M H W : Type} (e : A ≃ X × I) (f : B ≃ Y × I)
    (cut : X × M ≃ Y × H × W) : (A × M) ≃ B × H × W :=
  { toFun := fun (x,m) => let old := e x; let y := cut (old.1,m); (f.symm (y.1,old.2),y.2.1,y.2.2)
    invFun := fun (y,a,w) => let new := f y; let x := cut.symm (new.1,a,w); (e.symm (x.1,new.2),x.2)
    left_inv := by
      rintro ⟨x,m⟩
      dsimp only
      rw [f.apply_symm_apply,cut.symm_apply_apply,e.symm_apply_apply]
    right_inv := by
      rintro ⟨y,a,w⟩
      dsimp only
      rw [e.apply_symm_apply,cut.apply_symm_apply,f.symm_apply_apply] }

private abbrev offset (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

/-- The actual original graph cut widens the response by the full
unchanged surrounding roster. All fresh mask and angle coordinates
are the ones for the addressed copy at its original local clock. -/
noncomputable def mbqcOriginalRosterCutAt {n k : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) :
    MBQCOriginalRosterCut plans S k s :=
  let i := mbqcOriginalEdgeCopy plans hk
  let r := offset plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let H := mbqcOriginalCopyPublicAngle rows cols r
  let angles (a : H) := mbqcOriginalCopyAngles rows cols r 1 (a,())
  let e := mbqcOriginalRosterEdgeKeysBefore plans hk
  let f := mbqcOriginalRosterEdgeKeysAfter plans hk
  { width := mbqcOriginalCopyMeasuredWidth rows cols r
    Angle := H
    Mask := mbqcOriginalCopyFreshMask rows cols r
    angleFinite := mbqcOriginalCopyPublicAngle_fintype rows cols r
    maskFinite := mbqcOriginalCopyFreshMask_fintype rows cols r
    keys := fun raw => carryKeyCut e f
      (mbqcOriginalCopyFixedRawKeyStep (rows := rows) (cols := cols) (k := r) (mbqcOriginalEdgeCopy_at plans hk) cap (mode i) s raw)
    message := fun a => mbqcOriginalCopyPublicMessage rows cols (angles a) r
    select := mbqcOriginalCopyProjectedRaw rows cols cap r s
    accept := mbqcOriginalCopyAccept rows cols (mode i) r
    cipher := fun raw a G q => (mbqcOriginalCopyCipherAdvance rows cols R cap (angles a) r s raw (G.submatrix id E.symm) q).submatrix id F
    clear := fun ψ q d => mbqcOriginalCopyPlainAdvance rows cols R (mode i) r (ψ ∘ E.symm) q d ∘ F }

end QSampVerif
