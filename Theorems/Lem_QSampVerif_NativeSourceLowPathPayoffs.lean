import Theorems.Lem_QSampVerif_NativeSourceLowPathOrientation
import Theorems.Lem_QSampVerif_NativeSourceLowWindowChoices
import Theorems.Lem_QSampVerif_NativeSourceMarkedPairMass

set_option autoImplicit false
set_option maxRecDepth 11900
set_option maxHeartbeats 4600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MarkedSourcePrepass
open scoped Classical Matrix

private theorem pathSignedPayoff_apply {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family) (input : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let V (k : ℕ) := Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ
    let Y := dependentChronologicalApply V input windows.before.length
      (fun i => nativeSourceLowSignedBranchLinear (p.retained i false) (p.retained i true) (family i))
    nativeSourceHistoryObservable P.n windows.before.length effect (Finsupp.single p.trailing.1 (p.trailing.2 * Y * p.trailing.2ᴴ)) =
      (effect p.trailing.1 * p.signedCore input).trace.re := by
  intro V Y
  rw [nativeSourceHistoryObservable,Finsupp.lsum_single]
  rfl

/-- The actual original paired low-source payoff expands over the
complete original raw paths, each observed through its own grouped
history. The two signed endpoints share the raw ciphertext report. -/
theorem nativeSourceLowPath_signedPayoff (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest)
    (anchor : ℕ → Fin 9) (reference : Question 9) (family : Fin windows.before.length → Option SourceDefectFamily)
    (left right : QState P.n) (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let R (i : Fin N) := NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i)
    let T (i : ℕ) := NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P N i false) (nativeOriginalSourceStep P N i true)
    let path (raw : ∀ i, R i) (tail : NativeSourceRawWindow T windows.after) : NativeSourceLowFixedPath P S κ L windows family :=
      ⟨request,decode,anchor,reference,raw,tail⟩
    let mode (i : Fin N) := (family i).elim (.inl true) Sum.inr
    let axes := nativeSourceWindowKeptAxes windows request
    let choose := nativeWindowChoice reference decode anchor axes
    nativeSourceHistoryObservable P.n N effect
      (nativeSourcePairedDensity P.n N (nativeSourceMarkedPairWindows P S κ L windows anchor decode
        (fun j _ => request j) choose left right mode)) =
      ∑ raw : ∀ i, R i, ∑ tail : NativeSourceRawWindow T windows.after,
        let p := path raw tail
        (effect p.trailing.1 * p.signedCore (Matrix.vecMulVec left (star right))).trace.re := by
  intro N first next R T path mode axes choose
  have h := nativeSourceLowWindows_crossDensity P S κ L windows decode (fun j _ => request j) anchor reference axes family left right
  change nativeSourcePairedDensity P.n N (nativeSourceMarkedPairWindows P S κ L windows anchor decode
    (fun j _ => request j) choose left right mode) = _ at h
  let F := nativeSourceHistoryObservable P.n N effect
  have hRead := congrArg F h
  rw [map_sum] at hRead
  refine hRead.trans ?_
  apply Finset.sum_congr rfl
  intro raw _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro tail _
  exact pathSignedPayoff_apply (path raw tail) (Matrix.vecMulVec left (star right)) effect

/-- The two positive physical endpoints admit the same raw expansion
at the same verifier history. The source-only pass test can read these
densities before the original Bell reply is applied. -/
theorem nativeSourceLowPath_positivePayoff (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest)
    (anchor : ℕ → Fin 9) (reference : Question 9) (family : Fin windows.before.length → Option SourceDefectFamily)
    (ψ : QState P.n) (right : Bool) (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let R (i : Fin N) := NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i)
    let T (i : ℕ) := NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P N i false) (nativeOriginalSourceStep P N i true)
    let path (raw : ∀ i, R i) (tail : NativeSourceRawWindow T windows.after) : NativeSourceLowFixedPath P S κ L windows family :=
      ⟨request,decode,anchor,reference,raw,tail⟩
    let mode (i : Fin N) := (family i).elim (.inl true) Sum.inr
    let axes := nativeSourceWindowKeptAxes windows request
    let choose := nativeWindowChoice reference decode anchor axes
    nativeSourcePairedSideMass effect (nativeSourceMarkedPairWindows P S κ L windows anchor decode
      (fun j _ => request j) choose ψ ψ mode) right =
      ∑ raw : ∀ i, R i, ∑ tail : NativeSourceRawWindow T windows.after,
        let p := path raw tail
        (effect p.trailing.1 * p.positiveCore (Matrix.vecMulVec ψ (star ψ)) right).trace.re := by
  intro N first next R T path mode axes choose
  rw [nativeSourcePairedSideMass_eq_observable,nativeSourceMarkedPairWindows_ensemble]
  have hψ : (if right then ψ else ψ) = ψ := by split <;> rfl
  rw [hψ]
  have h := nativeSourceLowWindows_density P S κ L windows decode (fun j _ => request j) anchor reference axes family right ψ
  change nativeSourceKetDensity P.n N (nativeSourceMarkedSideWindows P S κ L windows anchor decode
    (fun j _ => request j) choose ψ mode right) = _ at h
  rw [h,map_sum]
  apply Finset.sum_congr rfl
  intro raw _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro tail _
  let p := path raw tail
  let W (i : Fin N) (u : R i) (hist : List NativeSourcePublicRecord) := p.windowBranch i right u hist
  let hist := nativeSourceRecordedHistory (fun i u h => (W i u h).record) raw []
  have hJoin : (fun i (u : R i) h => (W i u h).record) = fun i u h => (p.windowBranch i false u h).record := by
    funext i u hist
    exact p.windowBranch_record_side i right u hist
  have hHist : hist = p.history := congrArg (fun join => nativeSourceRecordedHistory join raw []) hJoin
  let V (k : ℕ) := Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ
  let Y (read : ℕ → List NativeSourcePublicRecord) := dependentChronologicalApply V
    (Matrix.vecMulVec ψ (star ψ)) N (fun i => (W i (raw i) (read i.val)).densityLinear (family i))
  let Q (read : ℕ → List NativeSourcePublicRecord) := nativeSourceRawWindowPath
    (nativeSourceOriginalRawWindowStep P S κ L N decode (fun j _ => request j)) windows.after (read N) tail
  change nativeSourceHistoryObservable P.n N effect (Finsupp.single (Q hist).1 ((Q hist).2 * Y hist * (Q hist).2ᴴ)) = _
  rw [hHist,nativeSourceHistoryObservable,Finsupp.lsum_single]
  rfl

end QSampVerif.HNTest.NativeLabel
