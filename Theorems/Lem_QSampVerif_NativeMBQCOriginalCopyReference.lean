import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalPads

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The original measured layout's inverse carries its additional
reference in the identity component. -/
theorem mbqcOriginalCopyMeasuredEquiv_reference {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*)
    (b : NativeMeasuredWord 1) (w : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1)) → Bool) (s : S) :
    (mbqcOriginalCopyMeasuredEquiv S h).symm (b,w,s) =
      (((mbqcOriginalCopyMeasuredEquiv Unit h).symm (b,w,())).1,s) := by
  let u := (mbqcOriginalCopyMeasuredEquiv Unit h).symm (b,w,())
  have hu := (mbqcOriginalCopyMeasuredEquiv Unit h).apply_symm_apply (b,w,())
  change mbqcOriginalCopyMeasuredEquiv Unit h u = (b,w,()) at hu
  rw [mbqcOriginalCopyMeasuredEquiv_value] at hu
  have hb : nativeMBQCMeasuredBit.symm (u.1 (mbqcOriginalHorizontalLeft h)) = b := congrArg Prod.fst hu
  have hw : (fun i => u.1 ((mbqcOriginalHorizontalSurvivors h i).val)) = w := congrArg (fun p => p.2.1) hu
  apply (mbqcOriginalCopyMeasuredEquiv S h).injective
  rw [Equiv.apply_symm_apply,mbqcOriginalCopyMeasuredEquiv_value]
  apply Eq.symm
  exact Prod.ext hb (Prod.ext hw rfl)

/-- Both parts of the original full measured chart act on the same
copy coordinates for every spectator register. -/
theorem mbqcOriginalHorizontalInputChart_reference {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*)
    (b : NativeMeasuredWord 1) (a : Bool)
    (w : {v : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1)) // v ≠ mbqcOriginalHorizontalRight h} → Bool)
    (s : S) :
    (mbqcOriginalHorizontalInputChart h S).symm (b,a,w,s) =
      (((mbqcOriginalHorizontalInputChart h Unit).symm (b,a,w,())).1,s) := by
  let u := ((mbqcOriginalHorizontalOutputChart h Unit).symm (a,w,())).1
  change (mbqcOriginalCopyMeasuredEquiv S h).symm (b,u,s) =
    (((mbqcOriginalCopyMeasuredEquiv Unit h).symm (b,u,())).1,s)
  exact mbqcOriginalCopyMeasuredEquiv_reference h S b u s

end QSampVerif
