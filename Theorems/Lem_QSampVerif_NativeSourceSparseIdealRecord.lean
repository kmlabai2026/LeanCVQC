import Theorems.Lem_QSampVerif_NativeSourceSparseIdealReply

set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 2000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

/-- An ideal retained record keeps the original encrypted reference
packet and both measured words beside its reconstructed label. -/
theorem NativeSourceHistoryInputs.publicRecordAt_ideal {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (p : ScheduledHistoryReport P i)
    (W : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hPolicy : rspIndexedMarkedPolicy C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) x.tape i = .ideal)
    (hKeep : x.retain S C₀ κ L d modes i.val = true)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .ideal) :
    let first := markedOriginalStep P (2*i.val)
    let seed := rspAttemptCoinsAt S κ L bits i x.original
    let record : SourceRecord S κ L first := (seed.keygen,seed.encrypt,p.1)
    let packet := nativeSourceOriginalPacket S κ L first reference record
    x.publicRecordAt S reference C₀ d κ L modes code clip i p =
      (packet.1,tup [packet.2,List.ofFn p.2.2],p.2.1.2) := by
  intro first seed record packet
  have hMsg : x.message S reference C₀ d κ L modes i false = packet.1 :=
    (x.ideal_messages reference C₀ d κ L modes i first p.1 W hRequest hSub).1
  have hLabel : x.protectedLabelAt S reference C₀ d κ L modes code clip i p = p.2.1.2 := by
    simp only [NativeSourceHistoryInputs.protectedLabelAt,hRequest,hPolicy,hKeep,Bool.true_eq_false,if_false,
      markedReconstructsLabel,if_true]
  unfold NativeSourceHistoryInputs.publicRecordAt
  rw [hMsg,hLabel]
  rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
