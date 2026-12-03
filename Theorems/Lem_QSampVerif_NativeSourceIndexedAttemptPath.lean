import Theorems.Lem_QSampVerif_NativeSourceAttemptArrayEquiv
import Theorems.Lem_QSampVerif_NativeSourceLiteralPathArray
import Theorems.Lem_QSampVerif_NativeSourceWindowLog
import Theorems.Lem_QSampVerif_RSPSourceSetupSeparation

set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 1050000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The native two-reply branch carries the exact verifier record and
state of the indexed request. The keep flag only selects its record
layout and has no effect on the original requested operations. -/
theorem nativeSourceLiteralAttempt_indexed {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) (i : Fin N)
    (out : NativeSourceAttemptRaw P i.val)
    (hRaw : raw i.val = (reply P.steps[2*i.val]? out.1, reply P.steps[2*i.val+1]? out.2))
    (p : List NativeSourcePublicRecord × QState P.n) :
    let choose := rspIndexedChoice C₀ modes.length d coins
    let kept := decide (i.val ∈ rspKeptIndices choose modes.length N)
    let req := rspIndexedRequest C₀ d modes coins i.val
    nativeSourceLiteralAttempt P i.val kept req decode (coins i.val) out p =
      (p.1 ++ [nativeSourceIndexedRecord decode C₀ d modes coins raw i.val],
        response P.steps[2*i.val+1]? req.secondMessage (sourceCipherAmplitude S κ L (2*i.val) •
          response P.steps[2*i.val]? (rspAttemptFirstPacket req (coins i.val)) p.2 out.1) out.2) := by
  intro choose kept req
  have hMembership := rspKeptIndices_mem_at choose modes.length i.isLt
  have hBranch : (if kept then RSPAttemptRequest.prepare (sourceRequestAxes req) else req) = req := by
    by_cases h : i.val ∈ rspKeptIndices choose modes.length N
    · obtain ⟨axes,hAxes⟩ := rspIndexedRequest_of_retained C₀ d N modes coins i.val h
      change req = .prepare axes at hAxes
      simp only [kept,decide_eq_true h,if_true,hAxes,sourceRequestAxes]
    · simp [kept,h]
  unfold nativeSourceLiteralAttempt
  dsimp only
  rw [hBranch]
  unfold nativeSourceIndexedRecord
  dsimp only
  rw [hRaw]
  change (p.1 ++ [(_,_,_)],_) = _
  have hPrepare (axes : SourceAxisRequest) (h : req = .prepare axes) : choose i.val = true := by
    by_contra! hNo
    have hFalse : rspChoosePreparation C₀ modes.length d (coins i.val).keep = false :=
      Bool.eq_false_of_not_eq_true hNo
    simp only [req,rspIndexedRequest,rspAttemptRequestAtCount,hFalse,Bool.false_eq_true,if_false] at h
    contradiction
  cases h : req with
  | test trial => rw [show rspIndexedRequest C₀ d modes coins i.val = .test trial from h]
  | prepare axes =>
    have hChoose := hPrepare axes h
    have hKept : (kept = true) ↔ (rspKeptIndices choose modes.length i.val).length < modes.length := by
      unfold kept
      rw [decide_eq_true_eq,hMembership,hChoose]
      simp
    rw [show rspIndexedRequest C₀ d modes coins i.val = .prepare axes from h]
    simp only [hKept,choose]

/-- Recover the original raw response pair at each completed attempt. -/
def nativeSourceRawArray (P : Prover) {N : ℕ} (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val)
    (i : ℕ) : Str × Str :=
  if h : i < N then (reply P.steps[2*i]? (out ⟨i,h⟩).1,reply P.steps[2*i+1]? (out ⟨i,h⟩).2) else ([],[])

private theorem foldl_paired_history {I A B : Type*} (step : I → B → B) (record : I → A)
    (l : List I) (p : List A × B) :
    l.foldl (fun st i => (st.1 ++ [record i],step i st.2)) p =
      (p.1 ++ l.map record,l.foldl (fun b i => step i b) p.2) := by
  induction l generalizing p with
  | nil => simp
  | cons i l ih => simp [ih,List.append_assoc]

/-- The original chronological path obtained from any source setup and
literal ciphertext/reply array has the exact recorded source history
and the actual live prover state through both replies per attempt. -/
theorem nativeSourceLiteralFold_eq_path {S : QFHEScheme} {κ L bits N : ℕ} (P : Prover)
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val) (ψ : QState P.n) :
    let coins := rspSourceSectionCoins setup cipher
    let req := rspIndexedRequest C₀ d modes coins
    let choose := rspIndexedChoice C₀ modes.length d coins
    let ret (i : ℕ) := decide (i ∈ rspKeptIndices choose modes.length N)
    let msg := rspSourceSectionMessages C₀ d modes setup cipher
    let path := sourceInitialAttemptArrayEquiv P N (fun i => out i)
    (List.finRange N).foldl (fun st i => nativeSourceLiteralAttempt P i.val (ret i.val) (req i.val) decode
      (rspAttemptCoinsFromSections (setup i) (cipher i)) (out i) st) ([],ψ) =
      ((List.finRange N).map (fun i => nativeSourceIndexedRecord decode C₀ d modes coins (nativeSourceRawArray P out) i.val),
       weightedAttemptPathState P msg (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path ψ) := by
  intro coins req choose ret msg path
  let record (i : Fin N) := nativeSourceIndexedRecord decode C₀ d modes coins (nativeSourceRawArray P out) i.val
  let step (i : Fin N) (φ : QState P.n) := response P.steps[2*i.val+1]? (req i.val).secondMessage
    (sourceCipherAmplitude S κ L (2*i.val) •
      response P.steps[2*i.val]? (rspAttemptFirstPacket (req i.val) (coins i.val)) φ (out i).1) (out i).2
  have hStep (st : List NativeSourcePublicRecord × QState P.n) (i : Fin N) :
      nativeSourceLiteralAttempt P i.val (ret i.val) (req i.val) decode
        (rspAttemptCoinsFromSections (setup i) (cipher i)) (out i) st = (st.1 ++ [record i],step i st.2) := by
    rw [← rspSourceSectionCoins_fin setup cipher i]
    exact nativeSourceLiteralAttempt_indexed P decode C₀ d N modes coins (nativeSourceRawArray P out)
      i (out i) (by simp [nativeSourceRawArray,i.isLt]) st
  simp_rw [hStep]
  rw [foldl_paired_history]
  congr 1
  rw [weightedAttemptPathState_eq_initialArray]
  apply congrArg (fun step => (List.finRange N).foldl step ψ)
  funext φ i
  have hEven : msg (2*i.val) = rspAttemptFirstPacket (req i.val) (coins i.val) := by
    simp [msg,rspSourceSectionMessages,req,coins]
  have hOdd : msg (2*i.val+1) = (req i.val).secondMessage := by
    have hDiv : (2*i.val+1)/2 = i.val := by omega
    simp [msg,rspSourceSectionMessages,req,coins,hDiv]
  change step i φ = response P.steps[2*i.val+1]? (msg (2*i.val+1))
    (sourceCipherAmplitude S κ L (2*i.val) • response P.steps[2*i.val]? (msg (2*i.val)) φ (out i).1) (out i).2
  rw [hEven,hOdd]

/-- All-real retained windows, with no postselection rescaling, are the
same sum over original cipher tapes and chronological native prover paths. -/
theorem nativeSourceCoreWindowPaths_attemptPath {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (base : Fin N → RSPAttemptCipherCoins S κ L) (ψ : QState P.n) :
    let coins := rspSourceSectionCoins setup base
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length N
    let req := rspIndexedRequest C₀ d modes coins
    let axes k := sourceRequestAxes (req (windows.before[k]?.getD ([],0)).2)
    nativeSourceCoreWindowPaths P S κ L windows decode (fun i _ => req i) (fun k _ => axes k) ψ =
      ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L,
        ∑ path : AttemptPath P 0 N,
          let out := (sourceInitialAttemptArrayEquiv P N).symm path
          let record (i : Fin N) := nativeSourceIndexedRecord decode C₀ d modes (rspSourceSectionCoins setup cipher)
            (nativeSourceRawArray P out) i.val
          Finsupp.single ((List.finRange N).map record,
            weightedAttemptPathState P (rspSourceSectionMessages C₀ d modes setup cipher)
              (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path ψ) 1 := by
  intro coins choose windows req axes
  rw [nativeSourceCoreWindowPaths_literalArray P C₀ d N modes coins setup decode ψ]
  apply Finset.sum_congr rfl
  intro cipher _
  let equiv := sourceInitialAttemptArrayEquiv P N
  let f (path : AttemptPath P 0 N) : NativeSourceKetHistory P.n 0 :=
    Finsupp.single ((List.finRange N).map (fun i => nativeSourceIndexedRecord decode C₀ d modes
      (rspSourceSectionCoins setup cipher) (nativeSourceRawArray P (equiv.symm path)) i.val),
      weightedAttemptPathState P (rspSourceSectionMessages C₀ d modes setup cipher)
        (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path ψ) 1
  change _ = ∑ path, f path
  rw [← equiv.sum_comp f]
  apply Finset.sum_congr rfl
  intro out _
  have hReq := rspIndexedRequest_sections C₀ d modes setup base cipher
  have hKeep := rspIndexedChoice_sections C₀ modes.length d setup base cipher
  dsimp only [f]
  rw [equiv.symm_apply_apply]
  change Finsupp.single ((List.finRange N).foldl (fun st i => nativeSourceLiteralAttempt P i.val
    (decide (i.val ∈ rspKeptIndices (rspIndexedChoice C₀ modes.length d (rspSourceSectionCoins setup base)) modes.length N))
    (rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup base) i.val) decode
    (rspAttemptCoinsFromSections (setup i) (cipher i)) (out i) st) ([],ψ)) (1 : ℝ) = _
  rw [hReq,hKeep,nativeSourceLiteralFold_eq_path P decode C₀ d modes setup cipher out ψ]

end QSampVerif.HNTest.NativeLabel
