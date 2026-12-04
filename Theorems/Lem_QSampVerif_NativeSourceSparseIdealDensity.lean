import Theorems.Lem_QSampVerif_NativeSourceSparseIdealRecord
import Theorems.Lem_QSampVerif_NativeSourceRecordedDyadCast
import Theorems.Lem_QSampVerif_NativeSourceScheduledReplySum
import Theorems.Lem_QSampVerif_NativeSourceIdealRawWindow

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 3500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeSourceOriginalPacket nativeMarkedRoundBranch nativeMarkedSecondLinear nativeIdealTwirlWord

private theorem nativeSourceIdealAuxiliary_sum {L B T : Type*} [Fintype L] [Fintype B] [AddCommMonoid T]
    (F : L → B → T) :
    (∑ a : Bool × L, ∑ b, if a.1 = false then F a.2 b else 0) = ∑ l : L, ∑ b : B, F l b := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.true_eq_false,if_false,if_true,Finset.sum_const_zero,zero_add]

private theorem sourceIdealUnusedGuard_zero {n : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (axes : SourceAxisRequest) (twirl : Qubits 19) (phase : Bool)
    (label : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeMarkedRoundBranch next anchor decoded false true ⟨.ideal,axes,twirl,phase⟩ [] label raw ψ = 0 := by
  have h := nativeMarkedRoundBranch_ideal_raw next anchor decoded axes twirl phase true label raw ψ
  exact h.trans (if_neg Bool.noConfusion)

/-- The fixed ideal cipher and twirl preserve the original encrypted
packet, both untrimmed replies, and the reconstructed label in each
full public-history block of the sparse native stage. -/
theorem NativeSourceHistoryInputs.sparseIdealDensity_fixedCipherTwirl {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (axes : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare axes)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .ideal)
    (hKeep : x.retain S C₀ κ L d modes i.val = true)
    (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount (x.retain S C₀ κ L d modes) i.val))) :
    let keep := x.retain S C₀ κ L d modes
    let k := nativeSparseChartCount keep i.val
    let hRank : k+1 = nativeSparseChartCount keep (i.val+1) := by simp [k,keep,nativeSparseChartCount,hKeep]
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let seed := rspAttemptCoinsAt S κ L bits i.val x.original
    let diagnosed (u : Qubits first.outW.length) :=
      independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape (x.diagnostic i)
        reference code ((List.ofFn u).take clip)
    let choose : NativeSourceChoice := ⟨true,anchor i,axes,reference,sourceFirstDecoder code⟩
    let selected : MarkedContinuationSetting := ⟨.ideal,axes,x.twirl i,x.phase i⟩
    (∑ p : ScheduledHistoryReport P i, nativeSourceRecordDyad (n := P.n)
        (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
        (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)) =
      cast (congrArg (NativeSourcePublicState P.n) hRank) (∑ u : Qubits first.outW.length, ∑ label : Qubits 9,
        ∑ v : Qubits next.outW.length,
          let r : SourceRecord S κ L first := (seed.keygen,seed.encrypt,u)
          let log := nativeSourceIdealFixedRawRecord S κ L first choose label r (List.ofFn v)
          let packet := nativeSourceOriginalPacket S κ L first reference r
          let φ := nativeMarkedRoundBranch next (anchor i) (diagnosed u) false false selected [] label v
            (response (some first) packet.1 ψ (show Outcome (some first) from u))
          nativeSourceRecordDyad (n := P.n) (history ++ [log]) φ) := by
  intro keep k hRank first next seed diagnosed choose selected
  let core := nativeSourceLiveCore P.n k
  let first₀ := markedOriginalStep P (2*i.val)
  let next₀ := markedOriginalStep P (2*i.val+1)
  let place := (finCongr (congrArg (nativeSourceWidth P.n) hRank)).toEmbedding
  let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
  have hChoice : rspIndexedChoice C₀ modes.length d coins i.val = true := (Bool.and_eq_true_iff.mp hKeep).1
  have hPolicy : rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val = .ideal := by
    unfold rspIndexedMarkedPolicy
    rw [if_pos hChoice]
    exact hSub
  let R := Qubits first.outW.length × Qubits 9 × Qubits next.outW.length
  let packet (u : Qubits first.outW.length) := nativeSourceOriginalPacket S κ L first reference (seed.keygen,seed.encrypt,u)
  let log (z : R) := history ++ [nativeSourceIdealFixedRawRecord S κ L first choose z.2.1
    (seed.keygen,seed.encrypt,z.1) (List.ofFn z.2.2)]
  let branch (z : R) (good : Bool) :=
    nativeMarkedRoundBranch next (anchor i) (diagnosed z.1) false good selected [] z.2.1 z.2.2
      (response (some first) (packet z.1).1 ψ (show Outcome (some first) from z.1))
  let ket (z : R) := branch z false
  let result (z : R) := nativeSourceRecordDyad (n := P.n) (log z) (Steane.onRegister place (ket z))
  let U (p : ScheduledHistoryReport P i) := p.1 ∘ Fin.cast (placeSourceRound_report_length core first₀)
  let V (p : ScheduledHistoryReport P i) := p.2.2 ∘ Fin.cast (placeSourceRound_report_length core next₀)
  let F (u : Qubits first.outW.length) (a : Bool × Qubits 9) (v : Qubits next.outW.length) :=
    if a.1 = false then result (u,a.2,v) else 0
  have hPoint (p : ScheduledHistoryReport P i) : nativeSourceRecordDyad (n := P.n)
      (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) = F (U p) p.2.1 (V p) := by
    let aux := p.2.1.2
    let record := x.publicRecordAt S reference C₀ d κ L modes code clip i p
    let r₀ : SourceRecord S κ L first₀ := (seed.keygen,seed.encrypt,p.1)
    let old := nativeSourceOriginalPacket S κ L first₀ reference r₀
    let z : R := (U p,aux,V p)
    have hPacket : packet (U p) = old := nativeSourceOriginalPacket_place S κ L core first₀ reference r₀
    have hSecond : List.ofFn (V p) = List.ofFn p.2.2 := nativeSourceRawWord_place core next₀ p.2.2
    have hRecord : history ++ [record] = log z := by
      apply congrArg (fun t => history++[t])
      have h := x.publicRecordAt_ideal S reference C₀ d κ L modes code clip i p axes hRequest hPolicy hKeep hSub
      change record = (old.1,tup [old.2,List.ofFn p.2.2],aux) at h
      refine h.trans ?_
      change (old.1,tup [old.2,List.ofFn p.2.2],aux) =
        ((packet (U p)).1,tup [(packet (U p)).2,List.ofFn (V p)],aux)
      rw [hPacket,hSecond]
    let decoded := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape (x.diagnostic i)
      reference code ((List.ofFn p.1).take clip)
    have hRawWord : List.ofFn (U p) = List.ofFn p.1 := nativeSourceRawWord_place core first₀ p.1
    have hDiagnosed : decoded = diagnosed (U p) :=
      congrArg (fun s => independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape (x.diagnostic i)
        reference code (s.take clip)) hRawWord.symm
    let read (j : DefectSetting) := Steane.onRegister place (nativeMarkedRoundBranch next (anchor i) j false p.2.1.1
      selected [] aux (V p) (response (some first) (packet (U p)).1 ψ (show Outcome (some first) from U p)))
    have hStep : x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ = read decoded :=
      x.sparseStep_ideal S reference right P C₀ d κ L modes code clip anchor i p axes hRequest hSub hKeep ψ
    have hStep' : x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ =
        Steane.onRegister place (branch z p.2.1.1) :=
      hStep.trans (congrArg read hDiagnosed)
    change nativeSourceRecordDyad (n := P.n) (history ++ [record]) _ = _
    rw [hRecord,hStep']
    by_cases hGood : p.2.1.1 = false
    · have hKet := congrArg (branch z) hGood
      change nativeSourceRecordDyad (n := P.n) (log z) _ = if p.2.1.1 = false then result z else 0
      rw [if_pos hGood,hKet]
    · have hTrue : p.2.1.1 = true := Bool.eq_true_of_not_eq_false hGood
      have hIdle : branch z true = 0 :=
        sourceIdealUnusedGuard_zero next (anchor i) (diagnosed z.1) axes (x.twirl i) (x.phase i) z.2.1 z.2.2
          (response (some first) (packet z.1).1 ψ (show Outcome (some first) from z.1))
      have hZero : Steane.onRegister place (0 : QState (nativeSourceWidth P.n (k+1))) = 0 := by
        funext y
        simp [Steane.onRegister]
      change nativeSourceRecordDyad (n := P.n) (log z) _ = if p.2.1.1 = false then result z else 0
      rw [if_neg hGood,congrArg (branch z) hTrue,hIdle,hZero,nativeSourceRecordDyad_zero]
  calc
    _ = ∑ p : ScheduledHistoryReport P i, F (U p) p.2.1 (V p) := Finset.sum_congr rfl (fun p _ => hPoint p)
    _ = ∑ u, ∑ a, ∑ v, F u a v := nativeSourceScheduledReplySum i.val core F
    _ = ∑ u, ∑ label, ∑ v, result (u,label,v) :=
      Finset.sum_congr rfl (fun u _ => nativeSourceIdealAuxiliary_sum (fun label v => result (u,label,v)))
    _ = _ := by
      have h := nativeSourceRecordedDyads_cast_sum hRank log (fun _ => 1) ket
      change (∑ z : R, (1 : ℝ) • result z) =
        cast (congrArg (NativeSourcePublicState P.n) hRank)
          (∑ z : R, (1 : ℝ) • nativeSourceRecordDyad (n := P.n) (log z) (ket z)) at h
      simpa only [one_smul,Fintype.sum_prod_type,R] using h

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
