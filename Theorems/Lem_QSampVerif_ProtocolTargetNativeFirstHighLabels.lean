import Theorems.Lem_QSampVerif_ProtocolTargetClearFirstHigh
import Theorems.Lem_QSampVerif_NativePacketPauliPathHistory

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Label (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j) × NativeMeasuredWord (m j)

theorem nativePacketHistoryLabelAt_eq_cut {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (h : ℕ) (H : NativePacketPauliHistory m step h) (i : Fin h) :
    nativePacketHistoryLabelAt m step h H i = (nativePacketHistoryCut m step H i.val).2 := by
  induction h with
  | zero => exact i.elim0
  | succ h ih =>
    obtain ⟨prev,raw,q⟩ := H
    rw [nativePacketHistoryCut_snoc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last,nativePacketHistoryLabelAt,Fin.lastCases_last]
    · rw [Fin.snoc_castSucc,nativePacketHistoryLabelAt,Fin.lastCases_castSucc]
      exact ih prev j

/-- The first-high test of the actual adaptive reference history is
the first-high test of its exact complete chronological Fourier tape. -/
theorem targetNativeHistoryFirstHigh_adaptive_eq {v lam : ℕ} {C : TargetCircuit} (P : Prover) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let m := targetReadPadWidth v lam C
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let h := (targetReadRounds lam C).length
    let H := nativePacketProverPauliPathEquiv P m start h (a,q)
    let qAt := nativePacketAbsoluteWords (D := Label m) ((futureUseMasksEquiv m 0 h).symm q)
    targetNativeHistoryFirstHigh v lam C step H =
      (targetEarliestHighPacket v lam C (fun j => qAt j)).map Prod.snd := by
  intro m step h H qAt
  unfold targetNativeHistoryFirstHigh
  have hLabels : nativePacketHistoryLabelAt m step h H = fun (j : Fin h) => qAt j.val := by
    funext j
    rw [nativePacketHistoryLabelAt_eq_cut]
    have hs := nativePacketProverPauliPathEquiv_label P m start h a q j
    exact hs.trans (show qAt j.val = _ from dif_pos j.isLt).symm
  rw [hLabels]

end QSampVerif
