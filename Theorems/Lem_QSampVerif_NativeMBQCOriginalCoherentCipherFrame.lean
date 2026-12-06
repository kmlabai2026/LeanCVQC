import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentCut

set_option autoImplicit false
set_option maxHeartbeats 7300000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

/-- The actual ciphertext coefficient and transported source charges
use the public raw response, Pauli and Fourier choice. They carry no
dependence on the hidden decoded measurement or the clear factor. -/
theorem mbqcOriginalCopyCoherentAdvance_cipherFrame
    {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < (brickworkEdges rows cols).length)
    (u v : MBQCOriginalCopyCoherentSide n rows cols S k)
    (hCipher : u.cipher = v.cipher) (hCharge : u.charge = v.charge)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : W rows cols k × W rows cols k) (d d' : W rows cols k) (b : Bool) :
    let step (w : MBQCOriginalCopyCoherentSide n rows cols S k) (r : W rows cols k) :=
      mbqcOriginalCopyCoherentAdvance w cap s raw mode angles q r b
    (step u d).cipher = (step v d').cipher ∧ (step u d).charge = (step v d').charge := by
  intro step
  have hEdge := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case horizontal row col =>
    have h := hEdge.trans (congrArg some he)
    simp only [step,mbqcOriginalCopyCoherentAdvance_horizontal h,MBQCOriginalCopyCoherentSide.horizontal,hCipher,hCharge,and_self]
  case vertical row col =>
    have h := hEdge.trans (congrArg some he)
    simp only [step,mbqcOriginalCopyCoherentAdvance_vertical h,MBQCOriginalCopyCoherentSide.vertical,hCipher,hCharge,and_self]

private abbrev CutWord {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The ciphertext and charges on an exact original whole-roster cut
are unchanged when only its copied decoded word or clear factor changes. -/
theorem mbqcOriginalRosterCutAt_coherentCipherFrame
    {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (angle : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (u v : MBQCOriginalRosterCoherentSide n plans S k) (hCipher : u.cipher = v.cipher) (hCharge : u.charge = v.charge)
    (q : CutWord (mbqcOriginalRosterCutAt plans S hk cap mode s) × CutWord (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (d d' : CutWord (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool) :
    let step := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw angle
    (step u q d b).cipher = (step v q d' b).cipher ∧ (step u q d b).charge = (step v q d' b).charge := by
  intro step
  let i := mbqcOriginalEdgeCopy plans hk
  let j := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let A := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns j 1 (angle,())
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let outCharge := (mbqcOriginalRosterEdgeCharactersAfter plans hk).symm
  let idle := mbqcOriginalRosterEdgeCharactersBefore plans hk
  have hE : (u.focus hk).cipher = (v.focus hk).cipher := congrArg (fun K => K.submatrix id (mbqcOriginalRosterEdgeBefore plans S hk).symm) hCipher
  have hC : (u.focus hk).charge = (v.focus hk).charge := congrArg (fun K => (idle K).1) hCharge
  let left := mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) A q d b
  let right := mbqcOriginalCopyCoherentAdvance (v.focus hk) cap s raw (mode i) A q d' b
  have hLocal : left.cipher = right.cipher ∧ left.charge = right.charge :=
    mbqcOriginalCopyCoherentAdvance_cipherFrame (mbqcOriginalEdgeCopy_at plans hk) (u.focus hk) (v.focus hk)
      hE hC cap s raw (mode i) A q d d' b
  change left.cipher.submatrix id F = right.cipher.submatrix id F ∧
    outCharge (left.charge,(idle u.charge).2) = outCharge (right.charge,(idle v.charge).2)
  rw [hLocal.1,hLocal.2,hCharge]
  exact ⟨rfl,rfl⟩

end

end QSampVerif
