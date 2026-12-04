import Theorems.Lem_QSampVerif_NativeSourceProtectedLog
import Theorems.Lem_QSampVerif_RSPLoggedTagChecks
import Theorems.Lem_QSampVerif_RSPNativeOpaqueScoreFlag

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeTapeTemplate UnaryTupleArithmetic Turing NativeMeasurement
open NativePacket BoundedStackExecution E261Clock NativeFixedTranscript
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private def nativeSourceBellPortTemplate {tape : ℕ} (r K N : ℕ) (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Fin 9 → Fin tape) (p : RSPTagVertex r × Fin 8) : Template tape :=
  let kept := rspKeptIndices (sourceRequestPrepares request) K N
  let rank := p.1.1.val*r+p.1.2.val
  match kept[rank]? with
  | none => literal (rspTagLabelCode (Z,false))
  | some i => tuple [literal (unary (sourceRequestAxes (request i) p.2.succ).val),[Sum.inr (label i p.2.succ)]]

private theorem nativeSourceBellPortTemplate_value {tape : ℕ} (r K N : ℕ) (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Fin 9 → Fin tape) (p : RSPTagVertex r × Fin 8) (a : Qubits tape) :
    instantiate a (nativeSourceBellPortTemplate r K N request label p) =
      rspTagLabelCode (rspTagPrivateLabel r (nativeSourceProtectedLog K N request (fun i j => a (label i j))) p) := by
  simp only [nativeSourceBellPortTemplate,rspTagPrivateLabel,nativeSourceProtectedLog,List.reverse_reverse,List.getElem?_map]
  split
  · next h => simp only [h,Option.map_none,instantiate_literal]
  · next i h =>
    simp only [h,Option.map_some,instantiate_tuple,instantiate_literal,List.map_cons,List.map_nil,rspTagLabelCode]
    rfl

private def nativeSourceBellTableTemplate {tape : ℕ} (r K N : ℕ) [NeZero r] (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Fin 9 → Fin tape) : Template tape :=
  tuple (List.ofFn fun i => tuple (literal [] :: List.ofFn fun j =>
    nativeSourceBellPortTemplate r K N request label ((rspTagVertexOrder r).symm i,j)))

private theorem nativeSourceBellTableTemplate_value {tape : ℕ} (r K N : ℕ) [NeZero r]
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) (a : Qubits tape) :
    instantiate a (nativeSourceBellTableTemplate r K N request label) =
      rspTagPrivateTable r (rspTagPrivateLabel r (nativeSourceProtectedLog K N request (fun i j => a (label i j)))) := by
  simp only [nativeSourceBellTableTemplate,instantiate_tuple,List.map_ofFn,Function.comp_def,List.map_cons,
    instantiate_literal,nativeSourceBellPortTemplate_value]
  rfl

/-- The shared comparison's physical guard reads the original source
test verdicts, retained label port table, and clipped Bell report. -/
def nativeSourceLoggedBellGuardTemplate {tape : ℕ} (C₀ d K r N : ℕ) [NeZero r]
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) (raw : Template tape) : Template tape :=
  let kept := rspKeptIndices (sourceRequestPrepares request) K N
  let tests := protectedTestIndices request N
  tuple [tuple [literal (unary C₀),literal (unary K),literal (unary d),literal (unary kept.length),
        literal (unary tests.length),tests.map (fun i => Sum.inr (label i 0))],
    tuple [literal (unary r),nativeSourceBellTableTemplate r K N request label,raw]]

private theorem nativeSourceBellTuple_length_le {tape : ℕ} (fields : List (Template tape)) (budget : ℕ)
    (h : ∀ field ∈ fields, List.length field ≤ budget) :
    (tuple fields).length ≤ fields.length*(2*budget+1) := by
  have hPad (w : Template tape) : (pad w).length = 2*w.length := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      simp only [pad,List.flatMap_cons,List.cons_append,List.length_cons]
      change (pad xs).length+1+1 = 2*(xs.length+1)
      rw [ih]
      omega
  induction fields with
  | nil => simp [tuple]
  | cons field rest ih =>
    have hField := h field (List.mem_cons_self ..)
    have hRest := ih (fun item hi => h item (List.mem_cons_of_mem _ hi))
    have hStep : (tuple (field::rest)).length = 2*field.length+1+(tuple rest).length := by
      simp [tuple,hPad]
      omega
    rw [hStep,List.length_cons,Nat.add_mul,one_mul]
    omega

private theorem nativeSourceBellPortTemplate_length {tape : ℕ} (r K N : ℕ) (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Fin 9 → Fin tape) (p : RSPTagVertex r × Fin 8) :
    (nativeSourceBellPortTemplate r K N request label p).length ≤ 18 := by
  unfold nativeSourceBellPortTemplate
  dsimp only
  split
  · simp only [literal,List.length_map]
    decide
  · rename_i i hCase
    apply nativeSourceBellTuple_length_le _ 4
    intro field h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · simp only [literal,unary,List.length_map,List.length_replicate]
      have hAxis := (sourceRequestAxes (request i) p.2.succ).isLt
      omega
    · simp

private theorem nativeSourceBellTableTemplate_length {tape : ℕ} (r K N : ℕ) [NeZero r]
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) :
    (nativeSourceBellTableTemplate r K N request label).length ≤ 667*(r*r) := by
  let row (i : Fin (r*r)) : List (Template tape) := literal [] :: List.ofFn fun j =>
    nativeSourceBellPortTemplate r K N request label ((rspTagVertexOrder r).symm i,j)
  have hFields (i : Fin (r*r)) (field : Template tape) (hf : field ∈ row i) : field.length ≤ 18 := by
    rcases List.mem_cons.mp hf with he | he
    · rw [he]
      simp [literal]
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
      exact nativeSourceBellPortTemplate_length r K N request label _
  have hRows (x : Template tape) (hx : x ∈ List.ofFn (fun i => tuple (row i))) : x.length ≤ 333 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    have h := nativeSourceBellTuple_length_le (row i) 18 (hFields i)
    have hLength : (row i).length = 9 := by simp [row]
    rw [hLength] at h
    exact h
  have h := nativeSourceBellTuple_length_le (List.ofFn fun i => tuple (row i)) 333 hRows
  have hSize : (List.ofFn (fun i => tuple (row i))).length*(2*333+1) = 667*(r*r) := by
    simp [Nat.mul_comm]
  exact h.trans_eq hSize

/-- The original tape formatter has polynomial input length in the
attempt count, tag table and literal raw report width. -/
theorem nativeSourceLoggedBellGuardTemplate_length_le {tape : ℕ} (C₀ d K r N : ℕ) [NeZero r]
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) (raw : Template tape) :
    (nativeSourceLoggedBellGuardTemplate C₀ d K r N request label raw).length ≤
      100*(C₀+d+K+N+r+667*(r*r)+raw.length+1) := by
  let kept := rspKeptIndices (sourceRequestPrepares request) K N
  let tests := protectedTestIndices request N
  let summary : List (Template tape) := [literal (unary C₀),literal (unary K),literal (unary d),
    literal (unary kept.length),literal (unary tests.length),tests.map (fun i => Sum.inr (label i 0))]
  let finish : List (Template tape) := [literal (unary r),nativeSourceBellTableTemplate r K N request label,raw]
  have hKept : kept.length ≤ N := by
    unfold kept rspKeptIndices
    rw [List.length_take]
    exact (Nat.min_le_right _ _).trans ((List.length_filter_le _ _).trans_eq List.length_range)
  have hTests : tests.length ≤ N := by
    unfold tests protectedTestIndices
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have hSummary := nativeSourceBellTuple_length_le summary (C₀+d+K+N) (by
    intro field h
    simp only [summary,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [literal,List.length_map,unary,List.length_replicate] <;> omega)
  have hFinish := nativeSourceBellTuple_length_le finish (r+667*(r*r)+raw.length) (by
    intro field h
    simp only [finish,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · simp only [literal,List.length_map,unary,List.length_replicate]
      omega
    · have hTable := nativeSourceBellTableTemplate_length r K N request label
      omega
    · omega)
  have h := nativeSourceBellTuple_length_le [tuple summary,tuple finish]
    (6*(2*(C₀+d+K+N)+1)+3*(2*(r+667*(r*r)+raw.length)+1)) (by
      intro field he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      have hs : summary.length = 6 := rfl
      have hf : finish.length = 3 := rfl
      rw [hs] at hSummary
      rw [hf] at hFinish
      rcases he with rfl | rfl <;> omega)
  have hValue : nativeSourceLoggedBellGuardTemplate C₀ d K r N request label raw = tuple [tuple summary,tuple finish] := rfl
  rw [hValue]
  simp only [List.length_cons,List.length_nil] at h
  omega

/-- One bounded native program computes the exact conjunction of the
two original score and Bell predicates on all physical histories. -/
theorem nativeSourceLoggedBellGuardTemplate_machine :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {tape : ℕ} (C₀ d K r N : ℕ) [NeZero r] (request : ℕ → RSPAttemptRequest)
        (label : ℕ → Fin 9 → Fin tape) (raw : Template tape) (a : Qubits tape),
        let log := nativeSourceProtectedLog K N request (fun i j => a (label i j))
        let w := nativeSourceLoggedBellGuardTemplate C₀ d K r N request label raw
        f (instantiate a w) = unary (rspAttemptChecks C₀ d K log && rspTagReplyAccepted r log (instantiate a raw)).toNat := by
  obtain ⟨check,hCheck,hCheckOut⟩ := rspLoggedTagChecks_polytime
  choose take hTake hField using (fun j : Fin 6 => tupField_polytime j)
  choose field hFieldPoly hFieldOut using (fun j : Fin 2 => tupField_polytime j)
  let unaryWins (w : Str) := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else []) w
  have hWins : PolyTimeComputable unaryWins := StringTransducers.rewriteBits_polytime ..
  have hWinsEval (w : Str) : unaryWins w = unary (w.count true) := by
    simp only [unaryWins,StringTransducers.rewriteBits,List.nil_append,List.append_nil]
    induction w with
    | nil => rfl
    | cons b tail ih => rw [List.flatMap_cons,ih,List.count_cons]; cases b <;> simp [unary,List.replicate_succ]
  let counts (w : Str) := tup [take 0 w,take 1 w,take 2 w,take 3 w,take 4 w,unaryWins (take 5 w)]
  have hCounts : PolyTimeComputable counts := by
    apply tuple_polytime [take 0,take 1,take 2,take 3,take 4,unaryWins ∘ take 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hTake 0
    · exact hTake 1
    · exact hTake 2
    · exact hTake 3
    · exact hTake 4
    · exact hWins.comp (hTake 5)
  let args (w : Str) := tup [counts (field 0 w),field 1 w]
  have hArgs : PolyTimeComputable args := (hCounts.comp (hFieldPoly 0)).tup2 (hFieldPoly 1)
  obtain ⟨M⟩ := hCheck.comp hArgs
  refine ⟨check ∘ args,M,?_⟩
  intro tape C₀ d K r N _ request label raw a log w
  let trials := (protectedTestIndices request N).map (fun i => a (label i 0))
  let input : Fin 6 → Str := ![unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,trials]
  let bell := tup [unary r,rspTagPrivateTable r (rspTagPrivateLabel r log),instantiate a raw]
  have hTrials : instantiate a ((protectedTestIndices request N).map fun i => Sum.inr (label i 0)) = trials := by
    simp only [instantiate,List.map_map,Function.comp_def,Sum.elim_inr,trials]
  have hInput : instantiate a w = tup [tup (List.ofFn input),bell] := by
    simp only [w,nativeSourceLoggedBellGuardTemplate,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal,
      nativeSourceBellTableTemplate_value,hTrials,bell]
    simp only [input,log,nativeSourceProtectedLog,List.length_reverse,List.length_map,trials]
    rfl
  rw [hInput]
  change check (args (tup [tup (List.ofFn input),bell])) = _
  have hCounter (j : Fin 6) : take j (tup (List.ofFn input)) = input j := hField j input
  have hCountsEval : counts (tup (List.ofFn input)) =
      tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins] := by
    unfold counts
    simp only [hCounter,hWinsEval,input]
    rfl
  unfold args
  rw [show field 0 (tup [tup (List.ofFn input),bell]) = tup (List.ofFn input) from hFieldOut 0 ![tup (List.ofFn input),bell],
    show field 1 (tup [tup (List.ofFn input),bell]) = bell from hFieldOut 1 ![tup (List.ofFn input),bell],hCountsEval]
  exact hCheckOut C₀ d K r log (instantiate a raw)

/-- Install the actual guarded Bell decision on its allocated output
port. Earlier raw records, both source guard bits at every marked call,
and the arbitrary live prover state are preserved. -/
theorem nativeSourceLoggedBellGuard_run {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (C₀ d K r N : ℕ) [NeZero r] (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Fin 9 → Fin width) (raw : Template width) (a : Qubits tape)
    (hPositive : 0 < cap) (hInit : ∀ j, a (L.work j) = false) :
    let w := nativeSourceLoggedBellGuardTemplate C₀ d K r N request label raw
    let log := nativeSourceProtectedLog K N request (fun i j => a (L.source (label i j)))
    let accepted := rspAttemptChecks C₀ d K log && rspTagReplyAccepted r log (instantiate (a ∘ L.source) raw)
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap →
    f (instantiate (a ∘ L.source) w) = unary accepted.toNat →
    ∃ b, b (AdaptiveTapeSchedule.terminalAnswer M cap t L hPositive) = accepted ∧
      (∀ j, j ∉ Set.range L.work → b j = a j) ∧
      ∀ ψ : QState n, runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w))
        (withPacket ψ a) = withPacket ψ b := by
  intro w log accepted hTime hCap hRead
  obtain ⟨b,hBasis,hFlag,hKeep⟩ := rspOpaqueScoreFlag_basis M cap t L w a accepted hPositive hTime hCap hInit hRead
  exact ⟨b,hFlag,hKeep,fun ψ => withPacket_compute _ a b hBasis ψ⟩

end QSampVerif.HNTest.NativeLabel
