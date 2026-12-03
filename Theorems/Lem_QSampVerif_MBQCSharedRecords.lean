import Theorems.Lem_QSampVerif_MBQCCopyBanks

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open scoped Classical

noncomputable section

namespace MBQCSharedRecords

abbrev logWidth (copies : List MBQCDimensions) (i : Fin copies.length) : ℕ := copies[i].coreWidth

def localEdge (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (i : Fin copies.length) : List (RoundRecord (logWidth copies i)) :=
  MBQCRecordedCopy.edgeRecords (MBQCQuantumGrid.affine copies[i].1 copies[i].2) (B i)

def localTerminal (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (i : Fin copies.length) : List (RoundRecord (logWidth copies i)) :=
  if h : 0 < copies[i].2 then
    MBQCRecordedCopy.terminalRecords (MBQCQuantumGrid.affine copies[i].1 copies[i].2) (B i) ⟨copies[i].2-1,by omega⟩
  else []

def jobs (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay) : List (CopyRecords (logWidth copies)) :=
  List.ofFn (fun i => ⟨i,localEdge copies B i⟩) ++
    List.ofFn (fun i => ⟨i,localTerminal copies B i⟩)

private theorem remapRecord_steps {m n : ℕ} (bank : Fin m ↪ Fin n) (rs : List (RoundRecord m)) :
    (rs.map (remapRecord bank)).map Prod.fst = (rs.map Prod.fst).map (Option.map (remapStep bank)) := by
  simp only [List.map_map]
  rfl

private theorem localTerminal_steps (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (i : Fin copies.length) :
    (localTerminal copies B i).map Prod.fst =
      (MBQCQuantumGrid.affine copies[i].1 copies[i].2).downgradeSchedule.map some := by
  by_cases h : 0 < copies[i].2
  · simp only [localTerminal,dif_pos h]
    exact MBQCRecordedCopy.terminalRecords_steps _ _ h
  · rw [localTerminal,MBQCQuantumGrid.downgradeSchedule,dif_neg h,dif_neg h]
    rfl

private theorem map_job_steps {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (rs : ∀ i, List (RoundRecord (logWidth copies i))) :
    (placedRecords bank (List.ofFn (fun i => ⟨i,rs i⟩))).map Prod.fst =
      (List.ofFn (fun i => ((rs i).map (remapRecord (bank i))).map Prod.fst)).flatten := by
  simp only [placedRecords,List.flatMap,List.map_flatten,List.map_ofFn,Function.comp_def]

/-- Reading just the quantum step field of every shared raw copy record
gives exactly the actual native placed prover schedule. -/
theorem steps_match {n : ℕ} (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (B : Fin copies.length → MBQCCopyReplay) :
    let placed := placedMBQCSteps data work copies hData hWork
    (placedRecords (MBQCCopyBanks.bank data work copies hData hWork) (jobs copies B)).map Prod.fst =
      (placed.1 ++ placed.2).map some := by
  let bank := MBQCCopyBanks.bank data work copies hData hWork
  have hE (i : Fin copies.length) :
      ((localEdge copies B i).map (remapRecord (bank i))).map Prod.fst =
        (MBQCCopyBanks.edgeSteps data work copies hData hWork i).map some := by
    let grid : MBQCQuantumGrid copies[i].1 copies[i].2 (logWidth copies i) := MBQCQuantumGrid.affine _ _
    rw [remapRecord_steps]
    change ((MBQCRecordedCopy.edgeRecords grid (B i)).map Prod.fst).map (Option.map (remapStep (bank i))) =
      (grid.schedule.map (remapStep (bank i))).map some
    rw [MBQCRecordedCopy.edgeRecords_steps,List.map_map,List.map_map]
    rfl
  have hT (i : Fin copies.length) :
      ((localTerminal copies B i).map (remapRecord (bank i))).map Prod.fst =
        (MBQCCopyBanks.terminalSteps data work copies hData hWork i).map some := by
    let grid : MBQCQuantumGrid copies[i].1 copies[i].2 (logWidth copies i) := MBQCQuantumGrid.affine _ _
    have h : (localTerminal copies B i).map Prod.fst = grid.downgradeSchedule.map some :=
      localTerminal_steps copies B i
    rw [remapRecord_steps,h]
    change (grid.downgradeSchedule.map some).map (Option.map (remapStep (bank i))) =
      (grid.downgradeSchedule.map (remapStep (bank i))).map some
    rw [List.map_map,List.map_map]
    rfl
  dsimp only
  rw [MBQCCopyBanks.schedule_eq]
  have hAppend (a b : List (CopyRecords (logWidth copies))) : placedRecords bank (a ++ b) =
      placedRecords bank a ++ placedRecords bank b := List.flatMap_append
  change (placedRecords bank (jobs copies B)).map Prod.fst =
    ((List.ofFn (MBQCCopyBanks.edgeSteps data work copies hData hWork)).flatten ++
      (List.ofFn (MBQCCopyBanks.terminalSteps data work copies hData hWork)).flatten).map some
  rw [jobs,hAppend,List.map_append,List.map_append,map_job_steps,map_job_steps]
  simp only [hE,hT,List.map_flatten,List.map_ofFn,Function.comp_def]

private theorem each_once {I : Type*} [Fintype I] {w : I → ℕ} (P : ∀ j, List (RoundRecord (w j)))
    (v : ∀ j, QState (w j)) (rs : List I) (hn : rs.Nodup) (i : I) :
    localRecords v (rs.map (fun j => ⟨j,P j⟩)) i = if i ∈ rs then (P i).foldl replayRecord (v i) else v i := by
  induction rs generalizing v with
  | nil => simp [localRecords]
  | cons j rs ih =>
    simp only [List.map_cons, localRecords, List.foldl_cons]
    change localRecords (Function.update v j ((P j).foldl replayRecord (v j))) (rs.map (fun j => ⟨j,P j⟩)) i = _
    rw [ih _ (List.nodup_cons.mp hn).2]
    by_cases h : i = j
    · subst j
      simp only [(List.nodup_cons.mp hn).1,if_false,Function.update_self,List.mem_cons_self,if_true]
    · simp only [Function.update_of_ne h,List.mem_cons,h,false_or]

/-- The local record of each copy is its full brickwork sweep followed
by the exact terminal Pauli downgrade, even though the physical tail
visits all edge sweeps before visiting any terminal banks. -/
theorem localRecord_eq (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (v : ∀ i, QState (logWidth copies i)) (i : Fin copies.length) :
    localRecords v (jobs copies B) i =
      (localTerminal copies B i).foldl replayRecord ((localEdge copies B i).foldl replayRecord (v i)) := by
  have hEdge (v : ∀ i, QState (logWidth copies i)) :
      localRecords v (List.ofFn (fun i => ⟨i,localEdge copies B i⟩)) i = (localEdge copies B i).foldl replayRecord (v i) := by
    rw [List.ofFn_eq_map,each_once (localEdge copies B) _ _ (List.nodup_finRange _) i]
    simp
  have hTerminal (v : ∀ i, QState (logWidth copies i)) :
      localRecords v (List.ofFn (fun i => ⟨i,localTerminal copies B i⟩)) i = (localTerminal copies B i).foldl replayRecord (v i) := by
    rw [List.ofFn_eq_map,each_once (localTerminal copies B) _ _ (List.nodup_finRange _) i]
    simp
  unfold jobs localRecords
  rw [List.foldl_append]
  change localRecords (localRecords v (List.ofFn (fun i => ⟨i,localEdge copies B i⟩)))
    (List.ofFn (fun i => ⟨i,localTerminal copies B i⟩)) i = _
  rw [hTerminal,hEdge]

/-- One rejected local trap forces the entire adaptive shared branch to
vanish, including any real-copy or terminal stages after that trap. -/
theorem adaptive_rejected_zero (P : Prover) (next : Transcript → Str) (j k : ℕ) (a : Path P j k) (tr : Transcript)
    (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ P.n)
    (B : Fin copies.length → MBQCCopyReplay) (v : ∀ i, QState (logWidth copies i)) (spectator : QState P.n)
    (hPassive : ∀ i (x y : Qubits P.n),
      (∀ q, q ∉ Set.range (MBQCCopyBanks.bank data work copies hData hWork i) → x q = y q) → spectator x = spectator y)
    (hRecords : adaptiveRecords P next j k a tr =
      placedRecords (MBQCCopyBanks.bank data work copies hData hWork) (jobs copies B))
    (i : Fin copies.length) (hZero : (localEdge copies B i).foldl replayRecord (v i) = 0) :
    (adaptivePath P next j k a tr
      (copyProduct (MBQCCopyBanks.bank data work copies hData hWork) v spectator)).2 = 0 := by
  rw [adaptivePath_copyProducts P next j k a tr _ (MBQCCopyBanks.bank_disjoint data work copies hData hWork)
    v spectator hPassive (jobs copies B) hRecords]
  apply copyProduct_zero i
  rw [localRecord_eq,hZero]
  simpa only [zero_smul] using replayRecords_smul (n := logWidth copies i) 0 0 (localTerminal copies B i)

end MBQCSharedRecords

end

end QSampVerif
