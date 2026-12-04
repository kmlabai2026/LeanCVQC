import Theorems.Lem_QSampVerif_NativeSourceAttemptPathLogs
import Theorems.Lem_QSampVerif_RSPProtectedLabelRows
import Theorems.Lem_QSampVerif_RSPLoggedTagStart
import Theorems.Lem_QSampVerif_NativeTapeProgramFiber

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeTapeTemplate UnaryTupleArithmetic
open Turing BoundedStackExecution E261Clock
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The original request pattern determines which attempts can retain a
label. It is fixed before the encryption keys or measured replies. -/
def sourceRequestPrepares (request : ℕ → RSPAttemptRequest) (i : ℕ) : Bool :=
  match request i with
  | .test _ => false
  | .prepare _ => true

private def protectedTestIndices (request : ℕ → RSPAttemptRequest) (N : ℕ) : List ℕ :=
  (List.range N).filter (fun i => !(sourceRequestPrepares request i))

/-- Read only the protected outcomes of tests and retained preparations.
The original outgoing packets and incoming raw replies are still present
in their own registers. -/
def nativeSourceProtectedLog (K N : ℕ) (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Qubits 9) : RSPAttemptLog :=
  let tests := protectedTestIndices request N
  { attempts := N
    tests := tests.length
    wins := (tests.map (fun i => label i 0)).count true
    retained := ((rspKeptIndices (sourceRequestPrepares request) K N).map
      (fun i => ⟨i,sourceRequestAxes (request i),label i⟩)).reverse }

private theorem nativeSourceWindowPrefixLog_eq_protected (K N : ℕ) (request : ℕ → RSPAttemptRequest)
    (record : ℕ → NativeSourcePublicRecord) :
    nativeSourceWindowPrefixLog K request record N = nativeSourceProtectedLog K N request (fun i => (record i).2.2) := by
  induction N with
  | zero => simp [nativeSourceWindowPrefixLog, nativeSourceProtectedLog, protectedTestIndices, rspKeptIndices, RSPAttemptLog.empty]
  | succ N ih =>
    rw [nativeSourceWindowPrefixLog, ih]
    have hLen : (nativeSourceProtectedLog K N request (fun i => (record i).2.2)).retained.length =
        (rspKeptIndices (sourceRequestPrepares request) K N).length := by
      simp only [nativeSourceProtectedLog, List.length_reverse, List.length_map]
    cases hReq : request N with
    | test trial =>
      have hPrep : sourceRequestPrepares request N = false := by simp only [sourceRequestPrepares, hReq]
      have hTests : protectedTestIndices request (N+1) = protectedTestIndices request N ++ [N] := by
        simp only [protectedTestIndices, List.range_succ, List.filter_append, List.filter_cons, hPrep, Bool.not_false,
          if_true, List.filter_nil]
      simp only [nativeSourceWindowLogStep, nativeSourceProtectedLog, hTests, List.length_append,
        List.length_singleton, List.map_append, List.map_cons, List.map_nil, List.count_append,
        rspKeptIndices_succ, hPrep, Bool.false_and, Bool.false_eq_true, if_false]
      cases (record N).2.2 0 <;> rfl
    | prepare axes =>
      have hPrep : sourceRequestPrepares request N = true := by simp only [sourceRequestPrepares, hReq]
      have hAxis : sourceRequestAxes (request N) = axes := by simp only [sourceRequestAxes, hReq]
      have hTests : protectedTestIndices request (N+1) = protectedTestIndices request N := by
        simp only [protectedTestIndices, List.range_succ, List.filter_append, List.filter_cons, hPrep,
          Bool.not_true, Bool.false_eq_true, if_false, List.filter_nil, List.append_nil]
      simp only [nativeSourceWindowLogStep, rspRecordAttempt, hLen]
      by_cases hFull : (rspKeptIndices (sourceRequestPrepares request) K N).length < K
      · simp only [hFull, if_true, nativeSourceProtectedLog, hTests, rspKeptIndices_succ, hPrep,
          Bool.true_and, decide_true, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, hAxis]
        congr 3
        funext j
        have hj : j.val < (List.ofFn (record N).2.2).length := by simpa only [List.length_ofFn] using j.isLt
        rw [List.getD_eq_getElem _ _ hj, List.getElem_ofFn]
      · simp only [hFull, if_false, nativeSourceProtectedLog, hTests, rspKeptIndices_succ, hPrep,
          Bool.true_and, decide_false, Bool.false_eq_true]

/-- Grouping the public records gives the same log even when some of
their labels were reconstructed in a polarized source substitution. -/
theorem nativeSourceGroupedLog_eq_protected (K : ℕ) (request : ℕ → RSPAttemptRequest)
    (records : List NativeSourcePublicRecord) :
    nativeSourceGroupedLog K request records = nativeSourceProtectedLog K records.length request
      (fun i => (records.getD i ([],[],fun _ => false)).2.2) :=
  nativeSourceWindowPrefixLog_eq_protected K _ request _

/-- Reconstructing preparation labels changes only the retained bits of
the original verifier log. The attempts, tag axes and actual test
verdicts keep their original positions. -/
theorem nativeSourceProtectedLog_eq_indexed_replace {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9) :
    let request := rspIndexedRequest C₀ d modes coins
    let original := rspIndexedLog decode C₀ d modes coins raw N
    (∀ i < N, sourceRequestPrepares request i = false → label i 0 = rspIndexedWin decode C₀ d modes coins raw i) →
    nativeSourceProtectedLog modes.length N request label =
      {original with retained := original.retained.map (fun r => {r with label := label r.attempt})} := by
  intro request original hWin
  let read := nativeSourceIndexedRecord decode C₀ d modes coins raw
  let old (i : ℕ) := (read i).2.2
  have hOld : nativeSourceProtectedLog modes.length N request old = original :=
    (nativeSourceWindowPrefixLog_eq_protected modes.length N request read).symm.trans
      (nativeSourceWindowPrefixLog_indexed decode C₀ d modes coins raw N)
  have hVerdicts : (protectedTestIndices request N).map (fun i => label i 0) =
      (protectedTestIndices request N).map (fun i => old i 0) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨hIndex,hNotPrepare⟩ := List.mem_filter.mp hi
    have hTest : sourceRequestPrepares request i = false := by
      cases h : sourceRequestPrepares request i <;> simp_all
    rw [hWin i (List.mem_range.mp hIndex) hTest]
    cases h : request i with
    | test trial =>
      simp only [read,old,nativeSourceIndexedRecord,rspIndexedWin,← show request = rspIndexedRequest C₀ d modes coins from rfl,
        h,Fin.val_zero,decide_true,Bool.true_and]
    | prepare axes => simp [sourceRequestPrepares,h] at hTest
  rw [← hOld]
  simp only [nativeSourceProtectedLog,hVerdicts,List.map_reverse,List.map_map,Function.comp_def]

private theorem nativeSourceProtectedLog_congr (K N : ℕ) (request : ℕ → RSPAttemptRequest)
    (left right : ℕ → Qubits 9) (h : ∀ i < N, left i = right i) :
    nativeSourceProtectedLog K N request left = nativeSourceProtectedLog K N request right := by
  have hTests : (protectedTestIndices request N).map (fun i => left i 0) =
      (protectedTestIndices request N).map (fun i => right i 0) := by
    apply List.map_congr_left
    intro i hi
    exact congrFun (h i (List.mem_range.mp (List.mem_filter.mp hi).1)) 0
  have hKeeps : (rspKeptIndices (sourceRequestPrepares request) K N).map
      (fun i => RSPRetainedPreparation.mk i (sourceRequestAxes (request i)) (left i)) =
      (rspKeptIndices (sourceRequestPrepares request) K N).map
        (fun i => RSPRetainedPreparation.mk i (sourceRequestAxes (request i)) (right i)) := by
    apply List.map_congr_left
    intro i hi
    rw [h i (List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hi)).1)]
  simp only [nativeSourceProtectedLog,hTests,hKeeps]

private noncomputable def protectedAxisTemplate {tape : ℕ} (a : Axis) (j : Fin tape) : Template tape :=
  literal ((rspProtectedAxisWord a false).take 3) ++ [Sum.inr j]

private theorem instantiate_protectedAxisTemplate {tape : ℕ} (x : Qubits tape) (a : Axis) (j : Fin tape) :
    instantiate x (protectedAxisTemplate a j) = rspProtectedAxisWord a (x j) := by
  change instantiate x (literal ((rspProtectedAxisWord a false).take 3) ++ [Sum.inr j]) = _
  have hTake : (rspProtectedAxisWord a false).take 3 =
      List.ofFn ((bitsEquivFin 3).symm ⟨a.val,by have h := a.isLt; omega⟩) := by
    unfold rspProtectedAxisWord
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  rw [show instantiate x (literal ((rspProtectedAxisWord a false).take 3) ++ [Sum.inr j]) =
    (rspProtectedAxisWord a false).take 3 ++ [x j] by simp [instantiate, literal, List.map_map, Function.comp_def], hTake]
  rfl

private noncomputable def protectedPreparationTemplate {tape : ℕ} (axes : SourceAxisRequest)
    (label : Fin 9 → Fin tape) : Template tape :=
  tuple (List.ofFn fun j => protectedAxisTemplate (axes j) (label j))

private theorem instantiate_protectedPreparationTemplate {tape : ℕ} (x : Qubits tape) (i : ℕ)
    (axes : SourceAxisRequest) (label : Fin 9 → Fin tape) :
    instantiate x (protectedPreparationTemplate axes label) =
      rspProtectedPreparationWord ⟨i,axes,fun j => x (label j)⟩ := by
  simp only [protectedPreparationTemplate, instantiate_tuple, List.map_ofFn, Function.comp_def,
    instantiate_protectedAxisTemplate, rspProtectedPreparationWord]

/-- Read the retains in their actual chronological order for the native
post-Bell continuation. The copied states remain at their original
physical addresses, which are independent of the challenged ciphertext. -/
noncomputable def nativeSourceRetainedHeader {tape : ℕ} (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) : Template tape :=
  tuple ((rspKeptIndices (sourceRequestPrepares request) K N).map fun i =>
    protectedPreparationTemplate (sourceRequestAxes (request i)) (label i))

theorem nativeSourceRetainedHeader_instantiate {tape : ℕ} (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) (x : Qubits tape) :
    let log := nativeSourceProtectedLog K N request (fun i j => x (label i j))
    instantiate x (nativeSourceRetainedHeader K N request label) = tup (log.retained.reverse.map rspProtectedPreparationWord) := by
  have h (i : ℕ) := instantiate_protectedPreparationTemplate x i (sourceRequestAxes (request i)) (label i)
  simp only [nativeSourceRetainedHeader, instantiate_tuple, nativeSourceProtectedLog, List.reverse_reverse, List.map_map,
    Function.comp_def, h]

private noncomputable def protectedRowsInput (log : RSPAttemptLog) : Str :=
  tup (log.retained.reverse.map (fun row => tup [unary row.attempt,rspProtectedPreparationWord row]))

/-- The physical template reads each protected outcome only at its
original attempt. The axes and retained attempt addresses are fixed by
the independent setup. -/
noncomputable def nativeSourceLoggedTagTemplate {tape : ℕ} (C₀ d K r N : ℕ)
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) : Template tape :=
  let tests := protectedTestIndices request N
  let keeps := rspKeptIndices (sourceRequestPrepares request) K N
  let row (i : ℕ) := tuple [literal (unary i),protectedPreparationTemplate (sourceRequestAxes (request i)) (label i)]
  tuple [literal (unary C₀),literal (unary K),literal (unary d),literal (unary r),literal (unary keeps.length),
    (tests.map (fun i => Sum.inr (label i 0))),tuple (keeps.map row)]

private theorem instantiate_loggedTagTemplate {tape : ℕ} (C₀ d K r N : ℕ)
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) (x : Qubits tape) :
    let tests := protectedTestIndices request N
    let log := nativeSourceProtectedLog K N request (fun i j => x (label i j))
    instantiate x (nativeSourceLoggedTagTemplate C₀ d K r N request label) =
      tup [unary C₀,unary K,unary d,unary r,unary log.retained.length,
        tests.map (fun i => x (label i 0)),protectedRowsInput log] := by
  have hRow (i : ℕ) : instantiate x
      (tuple [literal (unary i),protectedPreparationTemplate (sourceRequestAxes (request i)) (label i)]) =
      tup [unary i,rspProtectedPreparationWord ⟨i,sourceRequestAxes (request i),fun j => x (label i j)⟩] := by
    simp only [instantiate_tuple, instantiate_literal, List.map_cons, List.map_nil,
      instantiate_protectedPreparationTemplate x i]
  simp only [nativeSourceLoggedTagTemplate, protectedRowsInput, nativeSourceProtectedLog, List.length_reverse,
    List.length_map, List.reverse_reverse, instantiate_tuple, instantiate_literal, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, hRow]
  simp only [instantiate, List.map_map, Function.comp_def, Sum.elim_inr]

private def loggedRow (row : RSPRetainedPreparation) : Str :=
  tup [unary row.attempt,tagBankRecord row,(rspComputationLabel row).encode]

private theorem loggedRetainedWord_eq_rows (log : RSPAttemptLog) :
    rspLoggedRetainedWord log = tup [tup (log.retained.reverse.map loggedRow),unary log.retained.length] := by
  let field (i : ℕ) := tup (List.ofFn fun j => (rspLoggedRetainedFields log j).getD i [])
  have hRows : (List.range log.retained.length).map field = log.retained.reverse.map loggedRow := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_reverse]
    · intro i hi hj
      have hi' : i < log.retained.reverse.length := by simpa only [List.length_map] using hj
      rw [List.getElem_map, List.getElem_range, List.getElem_map]
      change field i = loggedRow log.retained.reverse[i]
      unfold field loggedRow
      apply congrArg tup
      change List.ofFn _ = List.ofFn ![unary log.retained.reverse[i].attempt,
        tagBankRecord log.retained.reverse[i],(rspComputationLabel log.retained.reverse[i]).encode]
      apply congrArg List.ofFn
      funext j
      have hField (get : RSPRetainedPreparation → Str) :
          (log.retained.reverse.map get).getD i [] = get log.retained.reverse[i] := by
        have hFit : i < (log.retained.reverse.map get).length := by rwa [List.length_map]
        rw [List.getD_eq_getElem _ _ hFit, List.getElem_map]
      fin_cases j
      · exact hField (fun row => unary row.attempt)
      · exact hField tagBankRecord
      · exact hField (fun row => (rspComputationLabel row).encode)
  exact congrArg (fun rows => tup [tup rows,unary log.retained.length]) hRows

private theorem protectedRows_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ log, f (protectedRowsInput log) = tup (log.retained.reverse.map loggedRow) := by
  obtain ⟨tag,hTag,ht⟩ := rspProtectedTagWord_polytime
  obtain ⟨compute,hCompute,hc⟩ := rspProtectedComputationWord_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let row (w : Str) := tup [field 0 w,tag (field 1 w),compute (field 1 w)]
  have hRow : PolyTimeComputable row := by
    apply tuple_polytime [field 0,tag ∘ field 1,compute ∘ field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 0
    · exact hTag.comp (hField 1)
    · exact hCompute.comp (hField 1)
  have hRowEq (r : RSPRetainedPreparation) : row (tup [unary r.attempt,rspProtectedPreparationWord r]) = loggedRow r := by
    let w := tup [unary r.attempt,rspProtectedPreparationWord r]
    have hAt (j : Fin 2) : field j w = (![unary r.attempt,rspProtectedPreparationWord r] : Fin 2 → Str) j :=
      hF j ![unary r.attempt,rspProtectedPreparationWord r]
    change row w = loggedRow r
    unfold row loggedRow
    rw [show field 0 w = unary r.attempt from hAt 0,show field 1 w = rspProtectedPreparationWord r from hAt 1,ht,hc]
  obtain ⟨f,hf,hRun⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hRow)
  refine ⟨f,hf,?_⟩
  intro log
  rw [protectedRowsInput,hRun]
  simp only [List.flatMap_map, Function.comp_def, hRowEq]
  exact (List.flatMap_map ..).symm

private theorem unary_wins_polytime : PolyTimeComputable (fun w : Str => unary (w.count true)) := by
  let f := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hf : PolyTimeComputable f := StringTransducers.rewriteBits_polytime ..
  convert hf using 1
  funext w
  simp only [f, StringTransducers.rewriteBits, List.nil_append, List.append_nil]
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.flatMap_cons, ← ih, List.count_cons]; cases b <;> simp [unary,List.replicate_succ]

/-- On the already recorded chronological outcomes, one polynomial
machine forms the original score-controlled Bell request and the
protected label table used by Bell verification and MBQC. -/
theorem nativeSourceLoggedTagTemplate_machine :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {tape : ℕ} (C₀ d K r N : ℕ) (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape)
        (x : Qubits tape),
        let log := nativeSourceProtectedLog K N request (fun i j => x (label i j))
        f (instantiate x (nativeSourceLoggedTagTemplate C₀ d K r N request label)) =
          tup [if rspAttemptChecks C₀ d K log then rspVerifierTagMessage r log else [],rspLoggedRetainedWord log] := by
  obtain ⟨rows,hRows,hr⟩ := protectedRows_polytime
  obtain ⟨send,hSend,hs⟩ := rspLoggedTagStart_polytime
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let counts (w : Str) := tup [field 0 w,field 1 w,field 2 w,field 4 w,unary (field 5 w).length,unary ((field 5 w).count true)]
  have hCounts : PolyTimeComputable counts := by
    apply tuple_polytime [field 0,field 1,field 2,field 4,(fun s : Str => unary s.length) ∘ field 5,
        (fun s : Str => unary (s.count true)) ∘ field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hField 4
    · exact unaryLength_polytime.comp (hField 5)
    · exact unary_wins_polytime.comp (hField 5)
  let retained (w : Str) := tup [rows (field 6 w),field 4 w]
  have hRetained : PolyTimeComputable retained := (hRows.comp (hField 6)).tup2 (hField 4)
  let input (w : Str) := tup [counts w,tup [field 3 w,retained w]]
  have hInput : PolyTimeComputable input := hCounts.tup2 ((hField 3).tup2 hRetained)
  let f (w : Str) := tup [send (input w),retained w]
  have hTime : PolyTimeComputable f := (hSend.comp hInput).tup2 hRetained
  obtain ⟨M⟩ := hTime
  refine ⟨f,M,?_⟩
  intro tape C₀ d K r N request label x log
  rw [instantiate_loggedTagTemplate]
  let trials := (protectedTestIndices request N).map (fun i => x (label i 0))
  let a : Fin 7 → Str := ![unary C₀,unary K,unary d,unary r,unary log.retained.length,trials,protectedRowsInput log]
  let w := tup (List.ofFn a)
  have hAt (j : Fin 7) : field j w = a j := hF j a
  have hRet : retained w = rspLoggedRetainedWord log := by
    unfold retained
    rw [hAt 6,hAt 4,loggedRetainedWord_eq_rows]
    exact congrArg (fun s => tup [s,unary log.retained.length]) (hr log)
  have hInputEq : input w = rspLoggedTagStartInput C₀ d K r log := by
    unfold input counts rspLoggedTagStartInput
    rw [hAt 0,hAt 1,hAt 2,hAt 3,hAt 4,hAt 5,hRet]
    change tup [tup [unary C₀,unary K,unary d,unary log.retained.length,unary trials.length,unary (trials.count true)],
      tup [unary r,rspLoggedRetainedWord log]] = _
    simp only [trials, List.length_map]
    rfl
  change f w = _
  unfold f
  rw [hInputEq,hRet,hs]

/-- On each protected source history, the logged Bell calculator writes
the exact next packet and retained table and carries through all live
quantum amplitudes of that history. -/
theorem nativeSourceLoggedTagTemplate_amplitudes {m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (C₀ d K r : ℕ) (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape)
    (records : List NativeSourcePublicRecord) (a : Qubits tape) (ψ : QState m)
    (hRecord : ∀ i < records.length, (records.getD i ([],[],fun _ => false)).2.2 = fun j => a (label i j)) :
    let N := records.length
    let W := nativeSourceLoggedTagTemplate C₀ d K r N request label
    let log := nativeSourceProtectedLog K N request (fun i j => a (label i j))
    M.time.eval W.length ≤ t → W.length+t*pushMax M.tm.m ≤ cap →
    (∀ x, ψ x ≠ 0 → (∀ j, x (L.work j) = false) ∧ x ∘ L.source = a) →
    (f (instantiate a W) = tup [if rspAttemptChecks C₀ d K log then rspVerifierTagMessage r log else [],
      rspLoggedRetainedWord log]) →
    ∃ s, let grouped := nativeSourceGroupedLog K request records
      s ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap
        (tup [if rspAttemptChecks C₀ d K grouped then rspVerifierTagMessage r grouped else [],rspLoggedRetainedWord grouped]) ∧
      ∀ y, runLayered (programCircuit M cap t L W) ψ y =
        if y ∘ L.work = s then ψ (Steane.replaceBits L.work y (fun _ => false)) else 0 := by
  classical
  intro N W log hTime hCap hReady hRead
  have hLog : nativeSourceGroupedLog K request records = log := by
    rw [nativeSourceGroupedLog_eq_protected]
    exact nativeSourceProtectedLog_congr K N request _ _ hRecord
  obtain ⟨s, hOut, hFiber⟩ := programCircuit_amplitudes M L W (instantiate a W)
    (List.length_map _) hTime hCap ψ (fun x hx => by
      obtain ⟨hBlank,hSame⟩ := hReady x hx
      exact ⟨hBlank,congrArg (fun v => instantiate v W) hSame⟩)
  exact ⟨s,by rw [hOut,hRead,hLog],hFiber⟩

end QSampVerif.HNTest.NativeLabel
