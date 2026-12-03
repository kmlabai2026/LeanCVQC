import Theorems.Lem_QSampVerif_ProtocolTargetNativeSchedule
import Theorems.Lem_QSampVerif_ProtocolSelectedLeafPlacement

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open TriorthogonalCCZ NativeProgramEncoding RealCompilerLayout

noncomputable section

/-- The aligned physical rows of a selected leaf retain both their block
order and their within-block order from the accepted preparation. -/
def preparationLeafPacket {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (leaf : Fin L.selected.length) (row : Fin k.logicalWires) : Fin (3*7^v) ↪ Fin ambient :=
  (⟨fun i => finProdFinEquiv (row,i),fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩ :
    Fin (3*7^v) ↪ Fin (k.resourceRows v)).trans (L.wire leaf)

theorem preparationLeafPacket_disjoint {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (leaf : Fin L.selected.length) (r s : Fin k.logicalWires) (h : r ≠ s) (i j : Fin (3*7^v)) :
    preparationLeafPacket L leaf r i ≠ preparationLeafPacket L leaf s j := by
  intro he
  exact h (congrArg Prod.fst (finProdFinEquiv.injective ((L.wire leaf).injective he)))

/-- The actual serialized rows of the leaf record select the same physical
packet as the typed preparation placement. -/
theorem preparationLeafPacket_code {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (leaf : Fin L.selected.length) (row : Fin k.logicalWires) :
    let n := 3*7^v
    let wires := List.ofFn (fun i : Fin (k.resourceRows v) => unary (L.wire leaf i).val)
    tup ((wires.drop (row.val*n)).take n) = wireList (List.ofFn (preparationLeafPacket L leaf row)) := by
  intro n wires
  change tup ((wires.drop (row.val*n)).take n) =
    tup ((List.ofFn (preparationLeafPacket L leaf row)).map fun i => unary i.val)
  apply congrArg tup
  have hFit : row.val*n+n ≤ k.resourceRows v := by
    change row.val*n+n ≤ k.logicalWires*n
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n row.isLt
  have hLength : (wires.drop (row.val*n)).length ≥ n := by
    simp only [wires,List.length_drop,List.length_ofFn]
    omega
  apply List.ext_getElem
  · rw [List.length_take,Nat.min_eq_left hLength,List.length_map,List.length_ofFn]
  · intro i hi hj
    rw [List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_ofFn]
    simp only [List.getElem_ofFn,preparationLeafPacket,Function.Embedding.trans_apply]
    congr 2
    apply Fin.ext
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rfl

/-- A Bell read uses the live data as control and the first H-resource
endpoint as target, each in its original within-block order. -/
def targetHadamardBellPlacement {n ambient : ℕ} (live resource : Fin n ↪ Fin ambient)
    (h : ∀ i j, live i ≠ resource j) : Fin 2 × Fin n ↪ Fin ambient where
  toFun q := if q.1 = 0 then live q.2 else resource q.2
  inj' := by
    intro a b hab
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    fin_cases i <;> fin_cases j
    · exact Prod.ext rfl (live.injective hab)
    · exact (h u v hab).elim
    · exact (h v u hab.symm).elim
    · exact Prod.ext rfl (resource.injective hab)

@[simp] theorem targetHadamardBellPlacement_live {n ambient : ℕ} (live resource : Fin n ↪ Fin ambient)
    (h : ∀ i j, live i ≠ resource j) (i : Fin n) : targetHadamardBellPlacement live resource h (0,i) = live i := rfl

@[simp] theorem targetHadamardBellPlacement_resource {n ambient : ℕ} (live resource : Fin n ↪ Fin ambient)
    (h : ∀ i j, live i ≠ resource j) (i : Fin n) : targetHadamardBellPlacement live resource h (1,i) = resource i := rfl

/-- Compile the public Bell command for the literal compiled H instruction.
The verifier receives the second endpoint address and keeps it at the same
logical wire ordinal in its live packet table. -/
theorem targetHadamardCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} lam C (i : Fin (compiledTargetWord lam C).length)
      (wire : Fin (ambientWidth C.n (targetTicketBits lam C))) (place : Fin 2 × Fin n ↪ Fin ambient)
      (gates reports : ℕ) (roster liveRows wires : List Str) (keys : Str) (tail : List Str)
      (hLive : wire.val < liveRows.length) (hJob : targetInstructionRosterBase lam C i.val < roster.length),
      (compiledTargetWord lam C)[i] = .h wire →
      liveRows[wire.val] = wireList (List.ofFn fun j : Fin n => place (0,j)) →
      roster[targetInstructionRosterBase lam C i.val] = tup (tup [tup wires,keys] :: tail) →
      2*n ≤ wires.length → tup (wires.take n) = wireList (List.ofFn fun j : Fin n => place (1,j)) →
      2*n ≤ gates → 2*n ≤ reports →
      f (tup [commonInput lam C,unary i.val,unary ambient,unary gates,unary reports,unary n,tup roster,tup liveRows]) =
        tup [evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl,
          tup ((wires.drop n).take n)] := by
  obtain ⟨schedule,hSchedule,hs⟩ := targetHadamardSchedule_polytime
  obtain ⟨command,hCommand,hc⟩ := targetHadamardReadProgram_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let select (w : Str) := schedule (tup [field 0 w,field 1 w])
  have hSelect : PolyTimeComputable select := hSchedule.comp ((hField 0).tup2 (hField 1))
  let wire := pair 0 ∘ select
  let job := pair 1 ∘ select
  have hWire : PolyTimeComputable wire := (hPair 0).comp hSelect
  have hJob : PolyTimeComputable job := (hPair 1).comp hSelect
  let live (w : Str) := lookup (tup [wire w,field 7 w])
  have hLive : PolyTimeComputable live := hLookup.comp (hWire.tup2 (hField 7))
  let fs := [field 2,field 3,field 4,field 5,job,field 6,live]
  refine ⟨fun w => command (tup (fs.map fun fn => fn w)),hCommand.comp (tuple_polytime fs ?_),?_⟩
  · intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hJob | exact hLive
  intro n ambient lam C i q place gates reports roster liveRows wires keys tail hLiveAt hJobAt hInstruction
    hData hRoster hFit hResource hGates hReports
  let a : Fin 8 → Str := ![commonInput lam C,unary i.val,unary ambient,unary gates,unary reports,unary n,
    tup roster,tup liveRows]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  let ordinal := targetInstructionRosterBase lam C i.val
  have hSelect' : select w = tup [unary q.val,unary ordinal] := by
    change schedule (tup [field 0 w,field 1 w]) = _
    rw [hA 0,hA 1]
    exact hs lam C i q hInstruction
  have hWire' : wire w = unary q.val := (congrArg (pair 0) hSelect').trans (hP 0 ![unary q.val,unary ordinal])
  have hJob' : job w = unary ordinal := (congrArg (pair 1) hSelect').trans (hP 1 ![unary q.val,unary ordinal])
  have hLive' : live w = wireList (List.ofFn fun j : Fin n => place (0,j)) := by
    change lookup (tup [wire w,field 7 w]) = _
    rw [hWire',show field 7 w = tup liveRows from hA 7,hl _ _ hLiveAt,hData]
  change command (tup [field 2 w,field 3 w,field 4 w,field 5 w,job w,field 6 w,live w]) = _
  rw [hA 2,hA 3,hA 4,hA 5,hJob',hA 6,hLive']
  exact hc place gates reports roster wires keys tail ordinal hJobAt hRoster hFit hResource hGates hReports

/-- Compile one final logical Z measurement in the exact original output
order, using the surviving packet in the verifier's live wire table. -/
theorem targetTerminalCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} lam C (i : Fin (targetTerminalWires lam C).length)
      (place : Fin 1 × Fin n ↪ Fin ambient) (gates reports : ℕ) (liveRows : List Str)
      (hLive : ((targetTerminalWires lam C)[i]).val < liveRows.length),
      liveRows[((targetTerminalWires lam C)[i]).val] = wireList (List.ofFn fun j : Fin n => place (0,j)) →
      n ≤ reports →
      f (tup [commonInput lam C,unary i.val,unary ambient,unary gates,unary reports,unary n,tup liveRows]) =
        evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl := by
  obtain ⟨outputs,hOutputs,ho⟩ := targetTerminalWires_polytime
  obtain ⟨compile,hCompile,hc⟩ := targetTerminalReadProgram_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let wire (w : Str) := lookup (tup [field 1 w,outputs (field 0 w)])
  have hWire : PolyTimeComputable wire := hLookup.comp ((hField 1).tup2 (hOutputs.comp (hField 0)))
  let live (w : Str) := lookup (tup [wire w,field 6 w])
  have hLive : PolyTimeComputable live := hLookup.comp (hWire.tup2 (hField 6))
  let fs := [field 2,field 3,field 4,field 5,live]
  refine ⟨fun w => compile (tup (fs.map fun fn => fn w)),hCompile.comp (tuple_polytime fs ?_),?_⟩
  · intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hLive
  intro n ambient lam C i place gates reports liveRows hLiveAt hData hReports
  let a : Fin 7 → Str := ![commonInput lam C,unary i.val,unary ambient,unary gates,unary reports,unary n,tup liveRows]
  let w := tup (List.ofFn a)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have hWire' : wire w = unary ((targetTerminalWires lam C)[i]).val := by
    change lookup (tup [field 1 w,outputs (field 0 w)]) = _
    rw [show field 1 w = unary i.val from hA 1,show field 0 w = commonInput lam C from hA 0,ho]
    change lookup (tup [unary i.val,tup ((targetTerminalWires lam C).map fun j => unary j.val)]) = _
    rw [hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
    rfl
  have hLive' : live w = wireList (List.ofFn fun j : Fin n => place (0,j)) := by
    change lookup (tup [wire w,field 6 w]) = _
    rw [hWire',show field 6 w = tup liveRows from hA 6,hl _ _ hLiveAt,hData]
  change compile (tup [field 2 w,field 3 w,field 4 w,field 5 w,live w]) = _
  rw [hA 2,hA 3,hA 4,hA 5,hLive']
  exact hc place gates reports hReports

end

end QSampVerif
