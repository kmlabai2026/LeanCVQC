import Theorems.Lem_QSampVerif_ProtocolCCZRun
import Theorems.Lem_QSampVerif_CCZNativeContextCommands
import Theorems.Lem_QSampVerif_NativeSharedAdaptiveRecords

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode UnaryTupleArithmetic NativeEvalProgram

def cczRunSendContext (context : Str) (round ambient gates reports : ℕ) : Str :=
  tup [context,unary round,unary ambient,unary gates,unary reports]

private theorem nativeCCZClockSendOnState_polytime {send : Str → Str} (hSend : PolyTimeComputable send) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ depth v ambient gates reports round (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str)
        (s : NativeCCZVerifierState),
        let ctx := cczClockReplayContext depth v jobs roster perm order
        f (tup [cczRunSendContext ctx round ambient gates reports,s.code]) =
          send (tup [unary ambient,unary gates,unary reports,cczGlobalClockRequest depth (3*7^v) round jobs s roster]) := by
  obtain ⟨setup,hSetup,hAt⟩ := nativeCCZClockSetup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let param (j : Fin 5) := field j ∘ pair 0
  have hMeta (j : Fin 5) : PolyTimeComputable (param j) := (hField j).comp (hPair 0)
  let req (w : Str) := setup (tup [param 0 w,param 1 w,pair 1 w])
  have hReq : PolyTimeComputable req := by
    apply hSetup.comp
    apply tuple_polytime [param 0,param 1,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hMeta 0
    · exact hMeta 1
    · exact hPair 1
  refine ⟨fun w => send (tup [param 2 w,param 3 w,param 4 w,req w]),hSend.comp (tuple_polytime [param 2,param 3,param 4,req] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hMeta 2
    · exact hMeta 3
    · exact hMeta 4
    · exact hReq
  intro depth v ambient gates reports round jobs roster perm order s ctx
  let a : Fin 5 → Str := ![ctx,unary round,unary ambient,unary gates,unary reports]
  let b := tup (List.ofFn a)
  let w := tup [b,s.code]
  have h0 : pair 0 w = b := hP 0 ![b,s.code]
  have h1 : pair 1 w = s.code := hP 1 ![b,s.code]
  have hA (j : Fin 5) : param j w = a j := (congrArg (field j) h0).trans (hF j a)
  have hReq' : req w = cczGlobalClockRequest depth (3*7^v) round jobs s roster := by
    change setup (tup [param 0 w,param 1 w,pair 1 w]) = _
    rw [show param 0 w = ctx from hA 0,show param 1 w = unary round from hA 1,h1]
    exact hAt depth v jobs roster perm order round s
  change send (tup [param 2 w,param 3 w,param 4 w,req w]) = _
  rw [hA,hA,hA,hReq']
  rfl

namespace NativeCCZRun

variable {v depth ambient : ℕ}

/-- The next original command at the same current live native state. -/
noncomputable def command (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (r gates reports : ℕ) (h : r < R.horizon) (s : NativeCCZKeyState v) : Str :=
  let a := cczDistillationRoundAddress depth r
  let root := R.rootAt ⟨a.1,(R.address_bounds r h).1⟩
  let node := R.nodeAt r h
  let k := R.localRound r h
  let member : CCZPublicMembers depth := cczStateMembers (a.1*cczDistillationNodes depth) s.verifierState
  NativeProgramEncoding.evalProgram ambient gates reports (root.layout.roundEval split tracks node member k)
    (root.layout.roundEval_wires split tracks node member k).le

/-- The exact requested circuit is within the public compiler capacity
and leaves only the original report padding to the shared interpreter. -/
theorem command_hasNativeCircuit (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (r gates reports : ℕ) (h : r < R.horizon) (s : NativeCCZKeyState v)
    (hGates : 195*(3*7^v) ≤ gates) (hReports : 36*(3*7^v) ≤ reports) :
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
      R.command split tracks r gates reports h s = NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  let a := cczDistillationRoundAddress depth r
  let root := R.rootAt ⟨a.1,(R.address_bounds r h).1⟩
  let node := R.nodeAt r h
  let k := R.localRound r h
  let member : CCZPublicMembers depth := cczStateMembers (a.1*cczDistillationNodes depth) s.verifierState
  let E := root.layout.roundEval split tracks node member k
  have hCap := root.layout.roundEval_capacity split tracks node member k
  exact ⟨⟨E,(root.layout.roundEval_wires split tracks node member k).le,hCap.1.trans hGates⟩,hCap.2.trans hReports,rfl⟩

end NativeCCZRun

/-- Send a literal verifier command on the original clock after a
successful replay. Rejection emits the ordinary empty message. -/
theorem nativeCCZRunSend_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (r gates reports : ℕ) (h : r < R.horizon)
        (s : Option (NativeCCZKeyState v)), (∀ q ∈ s,q.Valid ambient R.nodes) →
        195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
        f (tup [cczRunSendContext R.context r ambient gates reports,
          encOpt (s.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
          (s.map (R.command split tracks r gates reports h)).getD [] := by
  obtain ⟨command,hCommand,hc⟩ := cczGlobalClockCommand_polytime split tracks
  obtain ⟨send,hSend,hs⟩ := nativeCCZClockSendOnState_polytime hCommand
  obtain ⟨f,hf,hf'⟩ := nativeVerifierStateOutput_polytime hSend
  refine ⟨f,hf,?_⟩
  intro v depth ambient R r gates reports h s hValid hGates hReports
  let ctx := cczRunSendContext R.context r ambient gates reports
  change f (tup [ctx,encOpt (s.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) = _
  rw [hf']
  cases s with
  | none => rfl
  | some q =>
    let a := cczDistillationRoundAddress depth r
    let j : Fin (cczRootJobIndices R.jobs).length := ⟨a.1,(R.address_bounds r h).1⟩
    let p := R.rootAt j
    let node := R.nodeAt r h
    let k := R.localRound r h
    have hj : a.1 < (cczRootJobIndices (cczGlobalJobs depth p.before p.after)).length := by rw [← p.jobsEq]; exact j.isLt
    have hq : q.Valid ambient R.nodes := hValid q rfl
    have hDo := hc p.layout node q.verifierState r gates reports hj k (R.rootJob_matches p hj)
      (R.nodeAt_ordinal r h).symm rfl (R.rootCapacity r h q hq) hq.2.2 hGates hReports
    have hSend' := hs depth v ambient gates reports r R.jobs R.roster (wireList (List.ofFn (flatTrapPermutation R.π)))
      (tup (R.orders.map fun b => [b])) q.verifierState
    change send (tup [ctx,q.verifierState.code]) = R.command split tracks r gates reports h q
    rw [show send (tup [ctx,q.verifierState.code]) = _ from hSend',p.jobsEq,← p.rosterEq,hDo]
    rfl

end QSampVerif.TriorthogonalCCZ
