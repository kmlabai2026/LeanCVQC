import Theorems.Lem_QSampVerif_NativeAuthenticatedGateProgram
import Theorems.Lem_QSampVerif_CCZNativeRosterLookup
import Theorems.Lem_QSampVerif_RealCompilerNativeEncoding

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeProgramEncoding UnaryTupleArithmetic
open TriorthogonalCCZ RealCompilerLayout CCZInjection

/-- The first resource job allocated to this compiled instruction in the
original chronological roster. Its interval follows every preceding
instruction's complete resource interval. -/
def targetInstructionRosterBase (lam : ℕ) (C : TargetCircuit) (i : ℕ) : ℕ :=
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ambientWidth C.n (targetTicketBits lam C)+
    (((compiledTargetWord lam C).take i).flatMap
      (gatePreparationJobs (cczDistillationNodes depth) ∘ PhysicalEmitter.gateTag)).length

theorem targetHadamardRosterJob (lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (h : (compiledTargetWord lam C)[i] = .h wire) :
    (protocolPreparationJobs lam C)[targetInstructionRosterBase lam C i.val]? = some .hadamard := by
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let n := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let job : RealInstr n → List PreparationTreeKind :=
    gatePreparationJobs (cczDistillationNodes depth) ∘ PhysicalEmitter.gateTag
  have hJobs : protocolPreparationJobs lam C = List.replicate n .zero ++ word.flatMap job := by
    simp only [protocolPreparationJobs,preparationJobs,List.flatMap_map,Function.comp_def,n,word,job,μ,depth]
  have hWord : word = word.take i.val ++ word[i] :: word.drop (i.val+1) := by
    calc
      word = word.take i.val ++ word.drop i.val := (List.take_append_drop i.val word).symm
      _ = _ := congrArg (fun tail => word.take i.val ++ tail)
        (List.drop_eq_getElem_cons (show i.val < word.length from i.isLt))
  have hEarly (r : List PreparationTreeKind) :
      ((List.replicate n .zero ++ (word.take i.val).flatMap job) ++ r)[n+((word.take i.val).flatMap job).length]? = r[0]? := by
    rw [List.getElem?_append_right (by simp),List.length_append,List.length_replicate,Nat.sub_self]
  have hHead : job word[i] = [.hadamard] := congrArg job h
  have hFlatten : word.flatMap job =
      (word.take i.val).flatMap job ++ .hadamard :: (word.drop (i.val+1)).flatMap job := by
    calc
      _ = (word.take i.val ++ word[i] :: word.drop (i.val+1)).flatMap job := congrArg (List.flatMap job) hWord
      _ = _ := by simp only [List.flatMap_append,List.flatMap_cons,hHead,List.singleton_append]
  rw [hJobs]
  change (List.replicate n .zero ++ word.flatMap job)[n+((word.take i.val).flatMap job).length]? = _
  rw [hFlatten,← List.append_assoc,hEarly]
  rfl

/-- The designated final Z measurements use the original target output order
on the real compiler's data wires. -/
def targetTerminalWires (lam : ℕ) (C : TargetCircuit) : List (Fin (ambientWidth C.n (targetTicketBits lam C))) :=
  C.outW.map (ambientData C.n (targetTicketBits lam C))

theorem targetTerminalWires_readout (lam : ℕ) (C : TargetCircuit)
    (x : Qubits (ambientWidth C.n (targetTicketBits lam C))) :
    some ((targetTerminalWires lam C).map x) = ambientReadout (targetTicketBits lam C) C x := by
  unfold targetTerminalWires ambientReadout
  simp only [List.map_map,Function.comp_def]
  let read := fun i => x (ambientData C.n (targetTicketBits lam C) i)
  change some (C.outW.map read) = some (List.ofFn (read ∘ C.outW.get))
  rw [← List.map_ofFn,show List.ofFn C.outW.get = C.outW from List.ofFn_getElem]

/-- Compile one Hadamard Bell read using the current authenticated data wire
list and the original first endpoint of its accepted H resource. The second
field is the surviving endpoint's unchanged physical wire list. -/
theorem targetHadamardReadProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 2 × Fin n ↪ Fin ambient) (gates reports : ℕ)
      (roster wires : List Str) (keys : Str) (tail : List Str)
      (job : ℕ) (hJob : job < roster.length),
      roster[job] = tup (tup [tup wires,keys] :: tail) → 2*n ≤ wires.length →
      tup (wires.take n) = wireList (List.ofFn fun i : Fin n => place (1,i)) →
      2*n ≤ gates → 2*n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,unary n,unary job,tup roster,
        wireList (List.ofFn fun i : Fin n => place (0,i))]) =
        tup [evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl,
          tup ((wires.drop n).take n)] := by
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadProgram_polytime 1
  obtain ⟨lookup,hLookup,hl⟩ := cczRosterPacketLookup_polytime
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let constant (w : Str) := StringTransducers.rewriteBits w [] (fun _ => [])
  have hConst (r : Str) : PolyTimeComputable (constant r) := StringTransducers.rewriteBits_polytime ..
  have hVal (r w : Str) : constant r w = r := by simp [constant,StringTransducers.rewriteBits]
  let args (row : ℕ) (w : Str) := tup [constant (unary 0) w,field 4 w,constant (unary row) w,field 3 w,field 5 w]
  have hArgs (row : ℕ) : PolyTimeComputable (args row) := by
    apply tuple_polytime [constant (unary 0),field 4,constant (unary row),field 3,field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hConst _
  let endpoint (row : ℕ) := lookup ∘ args row
  have hEndpoint (row : ℕ) : PolyTimeComputable (endpoint row) := hLookup.comp (hArgs row)
  let rows (w : Str) := tup [field 6 w,endpoint 0 w]
  have hRows : PolyTimeComputable rows := (hField 6).tup2 (hEndpoint 0)
  let req (w : Str) := tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w]
  have hReq : PolyTimeComputable req := by
    apply tuple_polytime [field 0,field 1,field 2,rows,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hRows
  refine ⟨fun w => tup [bell (req w),endpoint 1 w],(hBell.comp hReq).tup2 (hEndpoint 1),?_⟩
  intro n ambient place gates reports roster wires keys tail job hJob hAt hFit hSecond hGates hReports
  let live := wireList (List.ofFn fun i : Fin n => place (0,i))
  let resource := wireList (List.ofFn fun i : Fin n => place (1,i))
  let a : Fin 7 → Str := ![unary ambient,unary gates,unary reports,unary n,unary job,tup roster,live]
  let w := tup (List.ofFn a)
  have hA (i : Fin 7) : field i w = a i := hF i a
  have hRoot (r : ℕ) (hr : r*n+n ≤ wires.length) :
      endpoint r w = tup ((wires.drop (r*n)).take n) := by
    change lookup (tup [constant (unary 0) w,field 4 w,constant (unary r) w,field 3 w,field 5 w]) = _
    rw [hVal,hVal,hA 4,hA 3,hA 5]
    exact hl roster wires keys tail 0 job r n (by simpa using hJob) (by simpa using hAt) hr
  have hInput : rows w = packetRows place := by
    change tup [field 6 w,endpoint 0 w] = _
    rw [hA 6,hRoot 0 (by omega),Nat.zero_mul,List.drop_zero,hSecond]
    rfl
  have hReq' : req w = tup [unary ambient,unary gates,unary reports,packetRows place,unary n] := by
    change tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w] = _
    rw [hA 0,hA 1,hA 2,hA 3,hInput]
    rfl
  change tup [bell (req w),endpoint 1 w] = _
  rw [hReq',hb place gates reports (by simpa using hGates) (by simpa using hReports),
    hRoot 1 (by omega),Nat.one_mul]

/-- Compile one terminal Z read on the verifier's current physical packet
in its existing coordinate order. No quantum gates are added. -/
theorem targetTerminalReadProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 1 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,unary n,
        wireList (List.ofFn fun i : Fin n => place (0,i))]) =
        evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl := by
  obtain ⟨read,hRead,hr⟩ := packetCliffordProgramFromRows_polytime ([] : List (PacketGate 1)) [0]
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let row := selfDelim ∘ field 4
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hField 4)
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w,row w,field 3 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2,row,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hRow
  refine ⟨read ∘ args,hRead.comp hArgs,?_⟩
  intro n ambient place gates reports hReports
  let live := wireList (List.ofFn fun i : Fin n => place (0,i))
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary n,live]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hRow' : row w = packetRows place := by
    change selfDelim (field 4 w) = _
    rw [hA 4]
    simp only [packetRows,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  change read (tup [field 0 w,field 1 w,field 2 w,row w,field 3 w]) = _
  rw [hA 0,hA 1,hA 2,hRow',hA 3]
  exact hr place gates reports (by simp) (by simpa using hReports)

end QSampVerif
