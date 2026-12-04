import Theorems.Lem_QSampVerif_NativeSourceSparseMarkedDensity
import Theorems.Lem_QSampVerif_NativeSourceMarkedSlotAdvice
import Theorems.Lem_QSampVerif_NativeSourceSparseAdviceSchedule

set_option autoImplicit false
set_option maxRecDepth 13200
set_option maxHeartbeats 5000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativePacket
open scoped Classical BigOperators Matrix

/-- Average the selected original marked slot over its independent
cipher, diagnosis axes and original continuation bits. -/
theorem nativeSourceSparseMarkedSlot_average {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L) (i : Fin rounds) (W : SourceAxisRequest) (f : SourceDefectFamily)
    (history : List NativeSourcePublicRecord) :
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let A := NativeSourceMarkedAdvice S κ L
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    let keep := fixed.retain S C₀ κ L d modes
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let req := rspIndexedRequest C₀ d modes coins i.val
    let policy := rspIndexedMarkedPolicy C₀ d modes coins tape i.val
    let k := nativeSparseChartCount keep i.val
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let c : NativeSourceChoice := ⟨false,anchor i,W,reference,sourceFirstDecoder code⟩
    ∀ (hKeep : keep i.val = true) (_hRequest : req = .prepare W) (_hPolicy : policy = .paired f)
      (_hFit : ∀ a : A, let msg := (draw a).message S reference C₀ d κ L modes i false
        (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
      (ψ : QState (nativeSourceWidth P.n k)),
    let hrank : k+1 = nativeSparseChartCount keep (i.val+1) := by simp [k,nativeSparseChartCount,hKeep]
    let report := nativeSourceMarkedReportDensity k S κ L first next c f right false history ψ
    let branch (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) :=
      if markedReconstructsLabel (.paired f) then ∑ label : Qubits 9, report a r w label label
      else report a r w (fun _ => false) (preparationBits (oldSourceLabel S κ L first a c.decode r))
    cast (congrArg (NativeSourcePublicState P.n) hrank)
      (∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • ∑ u : Qubits first.outW.length,
        branch (f.1.1.elim W (fun j => independentForcedAxes j a.2.1)) (a.1.1,a.1.2,u) (a.2.2 ∘ coreWire 19 1)) =
      ∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • ∑ p : ScheduledHistoryReport P i,
        (if nativeSourceSelectedReport right policy p then 1 else 0 : ℝ) •
        nativeSourceRecordDyad (n := P.n) (history ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
          ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) := by
  intro fixed A draw keep coins req policy k first next c hKeep hReq hPolicy hFit ψ hrank report branch
  let transport := cast (congrArg (NativeSourcePublicState P.n) hrank)
  let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
  let density (cipher : RSPAttemptCipherCoins S κ L) (fresh : Fin 8 → Axis) (w : Qubits 19) (phase : Bool) :
      NativeSourcePublicState P.n (k+1) :=
    let a := f.1.1.elim W (fun j => independentForcedAxes j fresh)
    let F (u : Qubits first.outW.length) := nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ
      a (cipher.1,cipher.2,u) w
    ∑ u : Qubits first.outW.length, if markedReconstructsLabel (.paired f) then ∑ label : Qubits 9, F u label label
      else F u (fun _ => false) (preparationBits (oldSourceLabel S κ L first a c.decode (cipher.1,cipher.2,u)))
  let D (a : A) := density a.1 a.2.1 (a.2.2 ∘ coreWire 19 1) false
  let raw (a : A) := ∑ p : ScheduledHistoryReport P i,
    (if nativeSourceSelectedReport right policy p then 1 else 0 : ℝ) •
      nativeSourceRecordDyad (n := P.n) (history ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
        ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)
  have hD (cipher : RSPAttemptCipherCoins S κ L) (fresh : Fin 8 → Axis) (w : Qubits 19) (phase : Bool) :
      density cipher fresh w phase = density cipher fresh w false := by
    unfold density
    apply Finset.sum_congr rfl
    intro u _
    let a := f.1.1.elim W (fun j => independentForcedAxes j fresh)
    let r : SourceRecord S κ L first := (cipher.1,cipher.2,u)
    have hPhase (v l : Qubits 9) : nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ a r w v l =
        nativeSourceMarkedReportDensity k S κ L first next c f right false history ψ a r w v l :=
      nativeSourceMarkedReportDensity_phase k S κ L first next c f right phase false history ψ a r w v l
    change (if markedReconstructsLabel (.paired f) then ∑ v : Qubits 9,
        nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ a r w v v
      else nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ a r w (fun _ => false)
        (preparationBits (oldSourceLabel S κ L first a c.decode r))) = _
    simp only [hPhase,a,r]
  have hRaw (a : A) : raw a = transport (D a) := by
    let x := draw a
    let cx := fun j => rspAttemptCoinsAt S κ L bits j x.original
    have hControl := nativeSourceAdviceControls_eq S C₀ d κ L modes setup tape baseline (fun _ => a)
    have hChart : keep = x.retain S C₀ κ L d modes := hControl.2.2.2
    have hRequest : rspIndexedRequest C₀ d modes cx i.val = .prepare W := (congrFun hControl.2.1 i.val).symm.trans hReq
    have hMarked : rspIndexedMarkedPolicy C₀ d modes cx x.tape i.val = .paired f := (congrFun hControl.2.2.1 i.val).symm.trans hPolicy
    have hk : x.retain S C₀ κ L d modes i.val = true := (congrFun hChart i.val).symm.trans hKeep
    have hChoice : rspIndexedChoice C₀ modes.length d cx i.val = true := (Bool.and_eq_true_iff.mp hk).1
    have hSub : x.tape.substitution d (rspIndexedMarkedKept C₀ modes.length d cx i.val) = .paired f := by
      rw [rspIndexedMarkedPolicy,if_pos hChoice] at hMarked
      exact hMarked
    let sumRaw := ∑ p : ScheduledHistoryReport P i, if p.2.1.1 = good then
      nativeSourceRecordDyad (n := P.n) (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
        (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) else 0
    have hSelect : raw a = sumRaw := by
      apply Finset.sum_congr rfl
      intro p _
      change (if nativeSourceSelectedReport right policy p then 1 else 0 : ℝ) • _ = _
      rw [hPolicy]
      by_cases hp : p.2.1.1 = good
      · have hSel : nativeSourceSelectedReport right (.paired f) p = true := beq_iff_eq.mpr hp
        simp only [hSel,if_true,one_smul,if_pos hp]
        rfl
      · have hSel : ¬ nativeSourceSelectedReport right (.paired f) p = true := fun he => hp (beq_iff_eq.mp he)
        simp only [if_neg hSel,zero_smul,if_neg hp]
    let cipher : RSPAttemptCipherCoins S κ L := ((cx i.val).keygen,(cx i.val).encrypt)
    let fresh := sampleRSPTagAxes bits (x.diagnostic i)
    have hLocal : sumRaw = transport (density cipher fresh (x.twirl i) (x.phase i)) :=
      x.sparseMarkedDensity_onChart S reference right P C₀ d κ L modes code clip anchor i W f hRequest hSub (hFit a) keep hChart hKeep history ψ
    have hCoin : cipher = a.1 :=
      congrArg (fun c : RSPAttemptCoins S κ L bits => (c.keygen,c.encrypt)) (sourceAdviceCoins_fin S κ L setup tape (fun _ => a) i)
    have hFresh : fresh = a.2.1 := sourceDiagnosticRepresentative_sample bits a.2.1
    have hTwirl : x.twirl i = a.2.2 ∘ coreWire 19 1 := rfl
    have hMove : density cipher fresh (x.twirl i) (x.phase i) = D a := by
      rw [hD _ _ _ (x.phase i),hCoin,hFresh,hTwirl]
    exact hSelect.trans (hLocal.trans (congrArg transport hMove))
  change transport (∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • D a) = ∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • raw a
  unfold transport
  rw [← nativeSourcePublicState_cast_weightedSum hrank (nativeSourceMarkedAdviceWeight S κ L) D]
  exact Finset.sum_congr rfl (fun a _ => congrArg (fun u => nativeSourceMarkedAdviceWeight S κ L a • u) (hRaw a).symm)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
