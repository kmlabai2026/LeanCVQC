import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentEdgeCharacters
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentCut

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 14500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev C (plans : List MBQCCopyPlan) {k : ℕ} (h : k < mbqcPlanEdgeRounds plans) := mbqcOriginalEdgeCopy plans h
private abbrev CutAngle {n k : ℕ} {p : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut p S k s) := D.Angle
private abbrev Word {n k : ℕ} {p : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut p S k s) := NativeMeasuredWord D.width

/-- Transport the public angle sent at an original addressed graph edge
between the two actual ranks and color choices of its physical roster. -/
def mbqcOriginalRosterEdgeAngle_geometry {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (cap : ℕ)
    (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) :
    CutAngle (mbqcOriginalRosterCutAt p S hp cap mp s) ≃ CutAngle (mbqcOriginalRosterCutAt q S hq cap mq s) :=
  let dims := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
  mbqcOriginalCopyAngleGeometry (congrArg Prod.fst dims) (congrArg Prod.snd dims) (mbqcOriginalRosterEdgeClock_geometry h)

/-- Transport the Pauli letter at the same original cut and exact
public width. -/
def mbqcOriginalRosterEdgeWord_geometry {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (cap : ℕ)
    (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) :
    Word (mbqcOriginalRosterCutAt p S hp cap mp s) ≃ Word (mbqcOriginalRosterCutAt q S hq cap mq s) :=
  let dims := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
  mbqcOriginalCopyMeasuredGeometry (congrArg Prod.fst dims) (congrArg Prod.snd dims) (mbqcOriginalRosterEdgeClock_geometry h)

/-- The full ciphertext and propagated Fourier characters of an actual
original graph edge have the same physical coefficients across rosters
with the same public geometry, after transporting the public record. -/
theorem mbqcOriginalRosterCutAt_coherentGeometry {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (cap : ℕ)
    (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (u : MBQCOriginalRosterCoherentSide n p S k) (v : MBQCOriginalRosterCoherentSide n q S k)
    (hCipher : u.cipher = v.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S k))
    (hCharge : mbqcOriginalRosterGeometryCharacters h k u.charge = v.charge) :
    let P := mbqcOriginalRosterCutAt p S hp cap mp s
    let Q := mbqcOriginalRosterCutAt q S hq cap mq s
    let angle := mbqcOriginalRosterEdgeAngle_geometry (S := S) h hp hq cap mp mq s
    let word := mbqcOriginalRosterEdgeWord_geometry (S := S) h hp hq cap mp mq s
    ∀ (a : P.Angle) (pauli : Word P × Word P) (d : Word P) (d' : Word Q) (b : Bool),
    let U := mbqcOriginalRosterCutAt_coherentAdvance p hp cap mp s raw a u pauli d b
    let V := mbqcOriginalRosterCutAt_coherentAdvance q hq cap mq s raw (angle a) v (word pauli.1,word pauli.2) d' b
    U.cipher = V.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S (k+1)) ∧
      mbqcOriginalRosterGeometryCharacters h (k+1) U.charge = V.charge := by
  intro P Q angle word a pauli d d' b U V
  let i := C p hp
  let j := C q hq
  let Rp := MBQCOriginalRosterRest p S k i
  let Rq := MBQCOriginalRosterRest q S k j
  let _ : Fintype Rp := Fintype.ofFinite _
  let _ : Fintype Rq := Fintype.ofFinite _
  let E := mbqcOriginalRosterEdgeRest_geometry h S hp hq
  let beforeP := mbqcOriginalRosterEdgeBefore p S hp
  let beforeQ := mbqcOriginalRosterEdgeBefore q S hq
  let afterP := mbqcOriginalRosterEdgeAfter p S hp
  let afterQ := mbqcOriginalRosterEdgeAfter q S hq
  let dims := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
  let hr := congrArg Prod.fst dims
  let hc := congrArg Prod.snd dims
  let ht := mbqcOriginalRosterEdgeClock_geometry h (k := k)
  let act := mbqcOriginalCopyLiveGeometry hr hc ht
  let chart := (Equiv.arrowCongr act (Equiv.refl Bool)).prodCongr E
  have hFocusedCipher : (u.focus hp).cipher = (v.focus hq).cipher.submatrix id chart := by
    change u.cipher.submatrix id beforeP.symm = (v.cipher.submatrix id beforeQ.symm).submatrix id chart
    rw [hCipher]
    ext o x
    have hBefore : beforeQ (mbqcOriginalRosterGeometryBasis h S k (beforeP.symm x)) = chart x := by
      rw [show beforeQ (mbqcOriginalRosterGeometryBasis h S k (beforeP.symm x)) = chart (beforeP (beforeP.symm x)) from
        mbqcOriginalRosterEdgeBefore_publicGeometry h hp hq (beforeP.symm x),beforeP.apply_symm_apply]
    have hX : mbqcOriginalRosterGeometryBasis h S k (beforeP.symm x) = beforeQ.symm (chart x) :=
      beforeQ.injective (hBefore.trans (beforeQ.apply_symm_apply _).symm)
    exact congrArg (fun z => v.cipher o z) hX
  have hFocusedCharge : (u.focus hp).charge = (v.focus hq).charge ∘ act := by
    have h' := mbqcOriginalRosterEdgeCharactersBefore_publicGeometry h hp hq u.charge
    rw [hCharge] at h'
    exact h'
  have hLocal := mbqcOriginalCopyCoherentAdvance_geometry hr hc ht (mbqcOriginalEdgeCopy_at p hp) E
    (u.focus hp) (v.focus hq) cap s raw (mp i) (mq j) a pauli d d' b hFocusedCipher hFocusedCharge
  let A := mbqcOriginalCopyAngles p[i].shape.rows p[i].shape.columns ((mbqcCopyAtRound (mbqcOriginalEdgeSizes p) k).2) 1 (a,())
  let B := mbqcOriginalCopyAngles q[j].shape.rows q[j].shape.columns ((mbqcCopyAtRound (mbqcOriginalEdgeSizes q) k).2) 1 (angle a,())
  let L := mbqcOriginalCopyCoherentAdvance (u.focus hp) cap s raw (mp i) A pauli d b
  let R := mbqcOriginalCopyCoherentAdvance (v.focus hq) cap s raw (mq j) B (word pauli.1,word pauli.2) d' b
  let act' := mbqcOriginalCopyLiveGeometry hr hc (congrArg Nat.succ ht)
  let next := (Equiv.arrowCongr act' (Equiv.refl Bool)).prodCongr E
  have hNext : L.cipher = R.cipher.submatrix id next ∧ L.charge = R.charge ∘ act' := hLocal
  refine ⟨?_,?_⟩
  · change L.cipher.submatrix id afterP = (R.cipher.submatrix id afterQ).submatrix id (mbqcOriginalRosterGeometryBasis h S (k+1))
    rw [hNext.1]
    ext o x
    exact congrArg (fun z => R.cipher o z) (mbqcOriginalRosterEdgeAfter_publicGeometry h hp hq x).symm
  · change mbqcOriginalRosterGeometryCharacters h (k+1) ((mbqcOriginalRosterEdgeCharactersAfter p hp).symm
      (L.charge,(mbqcOriginalRosterEdgeCharactersBefore p hp u.charge).2)) =
      (mbqcOriginalRosterEdgeCharactersAfter q hq).symm (R.charge,(mbqcOriginalRosterEdgeCharactersBefore q hq v.charge).2)
    rw [← hCharge]
    exact mbqcOriginalRosterEdgeCharactersAfter_publicGeometry h hp hq u.charge L.charge R.charge hNext.2

end

end QSampVerif
