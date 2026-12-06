import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyGeometryCipher
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyRawHistory

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 10900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix

noncomputable section

universe u

private abbrev V (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- Equality of the physical local graph dimensions gives the exact
same original live-vertex coordinates at the common edge clock. -/
def mbqcOriginalCopyLiveGeometry {rows cols k rows' cols' k' : ℕ}
    (hr : rows = rows') (hc : cols = cols') (hk : k = k') : V rows cols k ≃ V rows' cols' k' :=
  Equiv.cast (by rw [hr,hc,hk])

/-- An original public angle uses only the physical local edge chart. -/
def mbqcOriginalCopyAngleGeometry {rows cols k rows' cols' k' : ℕ}
    (hr : rows = rows') (hc : cols = cols') (hk : k = k') :
    mbqcOriginalCopyPublicAngle rows cols k ≃ mbqcOriginalCopyPublicAngle rows' cols' k' :=
  Equiv.cast (by rw [hr,hc,hk])

/-- Preserve both letters of the public measured Pauli word at the same
original local graph edge. -/
def mbqcOriginalCopyMeasuredGeometry {rows cols k rows' cols' k' : ℕ}
    (hr : rows = rows') (hc : cols = cols') (hk : k = k') :
    NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) ≃
      NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows' cols' k') :=
  Equiv.cast (by rw [hr,hc,hk])

/-- One original graph edge has the same ciphertext and propagated
source characters after transporting the public angle, Pauli letters,
and full arbitrary spectator. The two decoded letters and clear inputs
can come from different private rank and color choices. -/
theorem mbqcOriginalCopyCoherentAdvance_geometry {n rows cols k rows' cols' k' : ℕ} {S T : Type u}
    [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (hr : rows = rows') (hc : cols = cols') (hk : k = k') (hEdge : k < (brickworkEdges rows cols).length)
    (E : S ≃ T) (left : MBQCOriginalCopyCoherentSide n rows cols S k)
    (right : MBQCOriginalCopyCoherentSide n rows' cols' T k')
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length) (mode mode' : ℕ → ℕ → MBQCHorizontalMode)
    (a : mbqcOriginalCopyPublicAngle rows cols k)
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) ×
      NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d' : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows' cols' k')) (b : Bool) :
    let before := (Equiv.arrowCongr (mbqcOriginalCopyLiveGeometry hr hc hk) (Equiv.refl Bool)).prodCongr E
    let after := (Equiv.arrowCongr (mbqcOriginalCopyLiveGeometry hr hc (congrArg Nat.succ hk)) (Equiv.refl Bool)).prodCongr E
    let letter := mbqcOriginalCopyMeasuredGeometry hr hc hk
    left.cipher = right.cipher.submatrix id before → left.charge = right.charge ∘ mbqcOriginalCopyLiveGeometry hr hc hk →
    let A := mbqcOriginalCopyAngles rows cols k 1 (a,())
    let B := mbqcOriginalCopyAngles rows' cols' k' 1 (mbqcOriginalCopyAngleGeometry hr hc hk a,())
    let L := mbqcOriginalCopyCoherentAdvance left cap s raw mode A q d b
    let R := mbqcOriginalCopyCoherentAdvance right cap s raw mode' B (letter q.1,letter q.2) d' b
    L.cipher = R.cipher.submatrix id after ∧ L.charge = R.charge ∘ mbqcOriginalCopyLiveGeometry hr hc (congrArg Nat.succ hk) := by
  subst rows' cols' k'
  intro before after letter hCipher hCharge A B L R
  have hCharge' : left.charge = right.charge := hCharge
  exact mbqcOriginalCopyCoherentAdvance_reindex E hEdge left right hCipher hCharge' cap s raw mode mode' A q d d' b

end

end QSampVerif
