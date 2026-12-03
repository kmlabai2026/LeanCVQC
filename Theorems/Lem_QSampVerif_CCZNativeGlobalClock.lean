import Theorems.Lem_QSampVerif_CCZNativeContextCommands
import Theorems.Lem_QSampVerif_ProtocolCCZRootSchedule

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The common request at an absolute round within the native CCZ
stage. The base address is read from the original preparation jobs. -/
def cczGlobalClockRequest (depth width round : ℕ) (jobs : List PreparationTreeKind) (state : NativeCCZVerifierState)
    (roster : List Str) : Str :=
  tup [unary (4^depth),unary (14^depth),unary width,preparationJobsCode jobs,unary round,state.code,tup roster]

/-- Translate the actual chronology into the nine fields shared by
the native send and reply dispatchers, including the absolute control
bank offset for this original target gate. -/
theorem cczRoundStateRequestFromClock_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (depth width round : ℕ) (jobs : List PreparationTreeKind) (state : NativeCCZVerifierState) (roster : List Str),
      let a := cczDistillationRoundAddress depth round
      ∀ h : a.1 < (cczRootJobIndices jobs).length,
        f (cczGlobalClockRequest depth width round jobs state roster) =
          tup [unary a.2.2,unary (4^depth),unary (cczDistillationNodes depth),unary a.2.1,
            unary ((cczRootJobIndices jobs)[a.1]'h),unary width,
            unary (a.1*cczDistillationNodes depth),state.code,tup roster] := by
  obtain ⟨clock,hClock,hC⟩ := cczDistillationRoundAddress_polytime
  obtain ⟨address,hAddress,hA⟩ := cczRootRoundAddress_polytime
  obtain ⟨count,hCount,hN⟩ := cczDistillationNodeCount_polytime
  obtain ⟨mul,hMul,hm⟩ := UnaryTupleArithmetic.mul (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  choose part hPart hP using (fun j : Fin 3 => tupField_polytime j)
  let chrono (w : Str) := clock (tup [field 1 w,field 4 w])
  have hChrono : PolyTimeComputable chrono := hClock.comp ((hField 1).tup2 (hField 4))
  let addr (w : Str) := address (tup [field 3 w,field 1 w,field 4 w])
  have hAddr : PolyTimeComputable addr := hAddress.comp <| by
    apply tuple_polytime [field 3,field 1,field 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let job := part 0 ∘ addr
  let node := part 1 ∘ addr
  let localRound := part 2 ∘ addr
  let total := count ∘ field 1
  let first (w : Str) := mul (tup [part 0 (chrono w),total w])
  have hTotal : PolyTimeComputable total := hCount.comp (hField 1)
  have hFirst : PolyTimeComputable first := hMul.comp (((hPart 0).comp hChrono).tup2 hTotal)
  let words := [localRound,field 0,total,node,job,field 2,first,field 5,field 6]
  refine ⟨fun w => tup (words.map fun f => f w),tuple_polytime words ?_,?_⟩
  · intro f hf
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hTotal | exact hFirst | exact (hPart _).comp hAddr
  intro depth width round jobs state roster a hRoot
  let b : Fin 7 → Str := ![unary (4^depth),unary (14^depth),unary width,preparationJobsCode jobs,unary round,state.code,tup roster]
  let w := tup (List.ofFn b)
  let q := (cczRootJobIndices jobs)[a.1]'hRoot
  have hB (j : Fin 7) : field j w = b j := hF j b
  have hChronoAt : chrono w = tup [unary a.1,unary a.2.1,unary a.2.2] := by
    change clock (tup [field 1 w,field 4 w]) = _
    rw [hB,hB]
    exact hC depth round
  have hAddrAt : addr w = tup [unary q,unary a.2.1,unary a.2.2] := by
    change address (tup [field 3 w,field 1 w,field 4 w]) = _
    rw [hB,hB,hB]
    exact hA jobs depth round hRoot
  have hPartAt (j : Fin 3) : part j (addr w) = (![unary q,unary a.2.1,unary a.2.2] : Fin 3 → Str) j :=
    (congrArg (part j) hAddrAt).trans (hP j ![unary q,unary a.2.1,unary a.2.2])
  have hTotalAt : total w = unary (cczDistillationNodes depth) := (congrArg count (hB 1)).trans (hN depth)
  have hRootAt : part 0 (chrono w) = unary a.1 :=
    (congrArg (part 0) hChronoAt).trans (hP 0 ![unary a.1,unary a.2.1,unary a.2.2])
  have hFirstAt : first w = unary (a.1*cczDistillationNodes depth) := by
    change mul (tup [part 0 (chrono w),total w]) = _
    rw [hRootAt,hTotalAt]
    exact hm ![a.1,cczDistillationNodes depth]
  change tup [part 2 (addr w),field 0 w,total w,part 1 (addr w),part 0 (addr w),field 2 w,first w,field 5 w,field 6 w] = _
  rw [hPartAt,hB,hTotalAt,hPartAt,hPartAt,hB,hFirstAt,hB,hB]
  rfl

/-- Compile a send word directly from the absolute CCZ-stage clock and
the same accepted job roster read by the verifier. -/
theorem cczGlobalClockCommand_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (s : NativeCCZVerifierState) (round gates reports : ℕ),
      let jobs := cczGlobalJobs depth before after
      let a := cczDistillationRoundAddress depth round
      ∀ (hRoot : a.1 < (cczRootJobIndices jobs).length) (k : Fin cczDistillationNodeRounds),
      (cczRootJobIndices jobs)[a.1]'hRoot = before.length →
      a.2.1 = (cczTreeNodeOrdinal node).val → a.2.2 = k.val →
      42*(a.1+1)*cczDistillationNodes depth ≤ s.controls.length →
      (∀ entry ∈ s.controls, entry.length ≤ 2) →
      195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
      let member := cczStateMembers (a.1*cczDistillationNodes depth) s
      f (tup [unary ambient,unary gates,unary reports,cczGlobalClockRequest depth (3*7^v) round jobs s P.roster]) =
        NativeProgramEncoding.evalProgram ambient gates reports (P.roundEval split tracks node member k)
          (P.roundEval_wires split tracks node member k).le := by
  obtain ⟨request,hRequest,hR⟩ := cczRoundStateRequestFromClock_polytime
  obtain ⟨command,hCommand,hC⟩ := cczRoundCommandFromState_polytime split tracks
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let setup := request ∘ field 3
  let fields := [field 0,field 1,field 2,setup]
  refine ⟨fun w => command (tup (fields.map fun f => f w)),hCommand.comp (tuple_polytime fields ?_),?_⟩
  · intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hRequest.comp (hField 3)
  intro v depth ambient before after P node s round gates reports jobs a hRoot k hJob hNode hRound hFit hWidth hg hr member
  let q := cczGlobalClockRequest depth (3*7^v) round jobs s P.roster
  let b : Fin 4 → Str := ![unary ambient,unary gates,unary reports,q]
  let w := tup (List.ofFn b)
  have hB (j : Fin 4) : field j w = b j := hF j b
  have hQ : setup w = tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),
      unary (cczTreeNodeOrdinal node).val,unary before.length,unary (3*7^v),
      unary (a.1*cczDistillationNodes depth),s.code,tup P.roster] := by
    change request (field 3 w) = _
    rw [show field 3 w = q from hB 3,show request q = _ from hR depth _ round jobs s P.roster hRoot,hJob,hNode,hRound]
  change command (tup [field 0 w,field 1 w,field 2 w,setup w]) = _
  rw [hB,hB,hB,hQ]
  exact hC P node k _ s gates reports (by simpa only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] using hFit) hWidth hg hr

end QSampVerif.TriorthogonalCCZ
