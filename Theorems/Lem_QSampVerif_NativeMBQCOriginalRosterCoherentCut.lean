import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyCoherentStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCharacterStep

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation
open scoped Matrix Classical

noncomputable section

private abbrev offset (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
private abbrev Word {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- One signed source contribution on the original joint roster. The
reference operator and the physical plaintext have their entire live
register, with each original source phase tracked at its own vertex. -/
structure MBQCOriginalRosterCoherentSide (n : ℕ) (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) where
  cipher : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ
  clear : MBQCOriginalRosterBasis plans S k → ℂ
  charge : MBQCOriginalRosterCharacters plans k

/-- Evaluate the coherent side using all original hidden long keys. -/
def MBQCOriginalRosterCoherentSide.ket {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S]
    (u : MBQCOriginalRosterCoherentSide n plans S k) (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    Qubits n → ℂ :=
  mbqcOriginalRosterCharactersValue u.charge key • (u.cipher *ᵥ (mbqcOriginalRosterPadBank key aux *ᵥ u.clear))

/-- Focus the addressed original copy and leave all other physical
copies, auxiliary data and arbitrary entanglement in the same chart. -/
def MBQCOriginalRosterCoherentSide.focus {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    (u : MBQCOriginalRosterCoherentSide n plans S k) (hk : k < mbqcPlanEdgeRounds plans) :
    let i := mbqcOriginalEdgeCopy plans hk
    MBQCOriginalCopyCoherentSide n plans[i].shape.rows plans[i].shape.columns (MBQCOriginalRosterRest plans S k i) (offset plans k) :=
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  ⟨u.cipher.submatrix id E.symm,u.clear ∘ E.symm,(mbqcOriginalRosterEdgeCharactersBefore plans hk u.charge).1⟩

/-- Advance the original addressed copy and restore the exact global
roster. Idle character coordinates pass through without alteration. -/
def mbqcOriginalRosterCutAt_coherentAdvance {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k)
    (q : Word (mbqcOriginalRosterCutAt plans S hk cap mode s) × Word (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (d : Word (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool) :
    MBQCOriginalRosterCoherentSide n plans S (k+1) :=
  let i := mbqcOriginalEdgeCopy plans hk
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let A := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns (offset plans k) 1 (a,())
  let active := mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) A q d b
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  ⟨active.cipher.submatrix id F,active.clear ∘ F,
    (mbqcOriginalRosterEdgeCharactersAfter plans hk).symm
      (active.charge,(mbqcOriginalRosterEdgeCharactersBefore plans hk u.charge).2)⟩

private theorem reindexDyad {A : Type*} (a b : ℂ) (u v : A → ℂ) :
    Matrix.vecMulVec (a • u) (star (b • v)) = (a*star b) • Matrix.vecMulVec u (star v) := by
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  ring

/-- At every native original roster graph cut, averaging the genuine
complete raw response on the original incoming private pads has the
joint charged Pauli expansion for both coherent sides. Every idle copy
uses its same previous physical chart, keys, and source characters. -/
theorem nativeMBQCOriginalRosterCutAt_coherentAverage {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle) (next : MBQCOriginalRosterKeys plans (k+1))
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide n plans S k) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    let A := answerOperator s (D.message a) raw
    let old (p : Word D × Word D) := ((D.keys raw).symm (next,a,p)).1
    let advance := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a
    (Fintype.card (Word D × Word D) : ℂ)⁻¹ • (∑ p : Word D × Word D, if D.select raw+p.1 ∈ D.accept then
      Matrix.vecMulVec (A *ᵥ u.ket (old p) aux) (star (A *ᵥ v.ket (old p) aux)) else 0) =
    ∑ q : Word D × Word D, ∑ d ∈ D.accept, ∑ b : Bool, ∑ b' : Bool,
      Matrix.vecMulVec ((advance u q d b).ket next aux) (star ((advance v q d b').ket next aux)) := by
  intro D A old advance
  let i := mbqcOriginalEdgeCopy plans hk
  let r := offset plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let a₀ : mbqcOriginalCopyPublicAngle rows cols r := a
  let angles := mbqcOriginalCopyAngles rows cols r 1 (a₀,())
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let fK := mbqcOriginalRosterEdgeKeysBefore plans hk
  let gK := mbqcOriginalRosterEdgeKeysAfter plans hk
  let fC := mbqcOriginalRosterEdgeCharactersBefore plans hk
  let gC := mbqcOriginalRosterEdgeCharactersAfter plans hk
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let surviving := gK next
  let rest : Matrix R R ℂ := mbqcOriginalRosterRestPad i surviving.2 aux
  let oldActive (p : Word D × Word D) :=
    (mbqcOriginalCopyInverseKeyStep rows cols (mode i) r (angles r) p (D.select raw+p.1) surviving.1).1
  let localMove (w : MBQCOriginalRosterCoherentSide n plans S k) (q : Word D × Word D) (d : Word D) (b : Bool) :=
    mbqcOriginalCopyCoherentAdvance (w.focus hk) cap s raw (mode i) angles q d b
  let idle (w : MBQCOriginalRosterCoherentSide n plans S k) :=
    ∏ j, mbqcOriginalLiveCharacters ((fC w.charge).2 j) (surviving.2 j)
  have hAngle : angles r = a₀ := by simp only [angles,mbqcOriginalCopyAngles,dif_pos (show r = r from rfl)]
  have hKey (p : Word D × Word D) : fK (old p) = (oldActive p,surviving.2) := by
    let inv := (mbqcOriginalCopyFixedRawKeyStep (rows := rows) (cols := cols) (k := r)
      (mbqcOriginalEdgeCopy_at plans hk) cap (mode i) s raw).symm
    change fK (fK.symm ((inv (surviving.1,a₀,p)).1,surviving.2)) = _
    rw [Equiv.apply_symm_apply]
    have h := mbqcOriginalCopyFixedRawKeyStep_inverse (rows := rows) (cols := cols) (k := r)
      (mbqcOriginalEdgeCopy_at plans hk) cap (mode i) angles s raw surviving.1 p
    rw [hAngle] at h
    change (inv (surviving.1,a₀,p)).1 =
      (mbqcOriginalCopyInverseKeyStep rows cols (mode i) r a₀ p (D.select raw+p.1) surviving.1).1 at h
    unfold oldActive
    rw [h,hAngle]
  have hOld (p : Word D × Word D) : mbqcOriginalRosterPadBank (old p) aux =
      (mbqcOriginalPadBank (oldActive p) rest).submatrix E E := by
    have h := mbqcOriginalRosterEdgeBefore_pad hk (old p) aux
    change mbqcOriginalRosterPadBank (old p) aux =
      (mbqcOriginalPadBank (fK (old p)).1 (mbqcOriginalRosterRestPad i (fK (old p)).2 aux)).submatrix E E at h
    rw [hKey] at h
    exact h
  have hNew : mbqcOriginalRosterPadBank next aux = (mbqcOriginalPadBank surviving.1 rest).submatrix F F :=
    mbqcOriginalRosterEdgeAfter_pad hk next aux
  have hInput (w : MBQCOriginalRosterCoherentSide n plans S k) (p : Word D × Word D) :
      w.ket (old p) aux = idle w • ((w.focus hk).ket (oldActive p) rest) := by
    have hChar := mbqcOriginalRosterEdgeCharactersBefore_value hk w.charge (old p)
    change mbqcOriginalRosterCharactersValue w.charge (old p) = mbqcOriginalLiveCharacters (fC w.charge).1 (fK (old p)).1 *
      ∏ j, mbqcOriginalLiveCharacters ((fC w.charge).2 j) ((fK (old p)).2 j) at hChar
    rw [hKey] at hChar
    have hVec := mbqcPad_mulVec_pullback E w.cipher (mbqcOriginalRosterPadBank (old p) aux) w.clear
    rw [hOld p] at hVec
    have hChart : ((mbqcOriginalPadBank (oldActive p) rest).submatrix E E).submatrix E.symm E.symm =
        mbqcOriginalPadBank (oldActive p) rest := by ext x y; simp
    rw [hChart] at hVec
    simp only [MBQCOriginalRosterCoherentSide.ket,MBQCOriginalRosterCoherentSide.focus,MBQCOriginalCopyCoherentSide.ket,
      hChar,Matrix.mulVec_mulVec,smul_smul]
    rw [mul_comm (idle w),hOld p]
    exact congrArg ((mbqcOriginalLiveCharacters (fC w.charge).1 (oldActive p) * idle w) • ·) hVec.symm
  have hOutput (w : MBQCOriginalRosterCoherentSide n plans S k) (q : Word D × Word D) (d : Word D) (b : Bool) :
      (advance w q d b).ket next aux = idle w • ((localMove w q d b).ket surviving.1 rest) := by
    have hFocus : gC (advance w q d b).charge = ((localMove w q d b).charge,(fC w.charge).2) :=
      Equiv.apply_symm_apply gC _
    have hChar := mbqcOriginalRosterEdgeCharactersAfter_value hk (advance w q d b).charge next
    change mbqcOriginalRosterCharactersValue (advance w q d b).charge next =
      mbqcOriginalLiveCharacters (gC (advance w q d b).charge).1 surviving.1 *
      ∏ j, mbqcOriginalLiveCharacters ((gC (advance w q d b).charge).2 j) (surviving.2 j) at hChar
    rw [hFocus] at hChar
    have hVec := mbqcPad_mulVec_pullback F.symm (localMove w q d b).cipher (mbqcOriginalPadBank surviving.1 rest)
      (localMove w q d b).clear
    simp only [Equiv.symm_symm] at hVec
    change mbqcOriginalRosterCharactersValue (advance w q d b).charge next •
        (((localMove w q d b).cipher.submatrix id F) *ᵥ
          (mbqcOriginalRosterPadBank next aux *ᵥ ((localMove w q d b).clear ∘ F))) = _
    simp only [MBQCOriginalCopyCoherentSide.ket,hChar,hNew,Matrix.mulVec_mulVec,hVec,smul_smul]
    rw [mul_comm (idle w)]
  have hLocal := nativeMBQCOriginalCopyCoherentStep_average (rows := rows) (cols := cols) (k := r) (S := R)
    cap (mbqcOriginalEdgeCopy_at plans hk) (mode i) angles s raw surviving.1 rest (u.focus hk) (v.focus hk)
  let scale := idle u * star (idle v)
  have hIf (b : Prop) [Decidable b] (X : Matrix (Qubits n) (Qubits n) ℂ) :
      (if b then scale • X else 0) = scale • (if b then X else 0) := by by_cases h : b <;> simp [h]
  simp only [hInput,hOutput,Matrix.mulVec_smul,reindexDyad]
  change ((Fintype.card (Word D × Word D) : ℂ)⁻¹ • ∑ p, if D.select raw+p.1 ∈ D.accept then
    scale • Matrix.vecMulVec (A *ᵥ (u.focus hk).ket (oldActive p) rest)
      (star (A *ᵥ (v.focus hk).ket (oldActive p) rest)) else 0) = _
  simp_rw [hIf,← Finset.smul_sum]
  rw [smul_comm (Fintype.card (Word D × Word D) : ℂ)⁻¹]
  exact congrArg (scale • ·) hLocal

end

end QSampVerif
