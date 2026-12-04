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
