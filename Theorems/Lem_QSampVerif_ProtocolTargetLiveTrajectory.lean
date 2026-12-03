import Theorems.Lem_QSampVerif_ProtocolTargetCCZLiveGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetCCZLivePackets
import Theorems.Lem_QSampVerif_ProtocolTargetPreparedTable
import Theorems.Lem_QSampVerif_ProtocolTargetLiveReplay

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ RealCompilerLayout TrapCode

/-- The live table follows the chronological placement and private pad
of every logical target wire. A successful write replaces both fields. -/
def targetLiveRecords {v logical ambient : ℕ} (place : Fin logical × Fin (3*7^v) → Fin ambient)
    (keys : Fin logical → Pad (Positions v)) : List Str :=
  List.ofFn fun q => targetLivePacket (fun j => place (q,j)) (keys q)

@[simp] theorem targetLiveRecords_length {v logical ambient : ℕ}
    (place : Fin logical × Fin (3*7^v) → Fin ambient) (keys : Fin logical → Pad (Positions v)) :
    (targetLiveRecords place keys).length = logical :=
  List.length_ofFn

theorem targetLiveRecords_at {v logical ambient : ℕ}
    (place : Fin logical × Fin (3*7^v) → Fin ambient) (keys : Fin logical → Pad (Positions v)) (q : Fin logical) :
    (targetLiveRecords place keys)[q.val]'(by simp) =
      targetLivePacket (fun j => place (q,j)) (keys q) := by
  simp only [targetLiveRecords,List.getElem_ofFn,Fin.eta]

theorem targetLiveRecords_capacity {v logical ambient : ℕ}
    (place : Fin logical × Fin (3*7^v) → Fin ambient) (keys : Fin logical → Pad (Positions v)) :
    (encOpt (some (tup (targetLiveRecords place keys)))).length ≤ targetLiveTableCapacity logical (3*7^v) ambient := by
  apply targetLiveTable_length_le (rows := some (targetLiveRecords place keys))
  intro ls h
  obtain rfl : targetLiveRecords place keys = ls := Option.some.inj h
  refine ⟨by simp,?_⟩
  intro row hr
  obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hr
  exact targetLivePacket_length_le _ _

namespace LivePreparedRoster

variable {v depth logical before after ambient : ℕ} {jobs : List PreparationTreeKind}

/-- Reading a state address includes the unchanged original within-copy
ordering, independent of the number of executed instructions. -/
def rows (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (keys : Fin logical → Pad (Positions v)) : List Str :=
  targetLiveRecords (global ∘ L.place) keys

/-- All successful typed live states fit the one fixed target replay
clock's storage, with the actual original core width. -/
theorem rows_capacity (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (keys : Fin logical → Pad (Positions v)) :
    (encOpt (some (tup (L.rows global keys)))).length ≤ targetLiveTableCapacity logical (3*7^v) ambient :=
  targetLiveRecords_capacity _ _

/-- Reindex earlier states into a later chronological cut. This is used
when a stage advances the roster clock without changing a logical wire. -/
def widen (L : LivePreparedRoster v depth logical before jobs) (h : before ≤ after) :
    LivePreparedRoster v depth logical after jobs :=
  ⟨L.place,fun i j => (L.earlier i j).trans_le h⟩

/-- Replace the keys in the same logical slots as the physical updates. -/
noncomputable def replaceKeys {writes : ℕ} (operands : Fin writes ↪ Fin logical)
    (old : Fin logical → Pad (Positions v)) (keys : Fin writes → Pad (Positions v)) :
    Fin logical → Pad (Positions v) := by
  classical
  exact fun q => if h : ∃ r, operands r = q then keys h.choose else old q

@[simp] theorem replaceKeys_written {writes : ℕ} (operands : Fin writes ↪ Fin logical)
    (old : Fin logical → Pad (Positions v)) (keys : Fin writes → Pad (Positions v)) (r : Fin writes) :
    replaceKeys operands old keys (operands r) = keys r := by
  classical
  have h : ∃ q, operands q = operands r := ⟨r,rfl⟩
  rw [replaceKeys,dif_pos h,operands.injective h.choose_spec]

theorem replaceKeys_kept {writes : ℕ} (operands : Fin writes ↪ Fin logical)
    (old : Fin logical → Pad (Positions v)) (keys : Fin writes → Pad (Positions v))
    (q : Fin logical) (h : ∀ r, operands r ≠ q) :
    replaceKeys operands old keys q = old q := by
  classical
  exact dif_neg (fun ⟨r,hr⟩ => h r hr)

/-- The native byte-table writes preserve the typed chart in the
original logical operand slots. -/
theorem rows_replace {writes : ℕ} (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hTime : before ≤ after) (hFresh : ∀ q : Fin writes × Fin (3*7^v), before ≤ (fresh q).1.val ∧ (fresh q).1.val < after)
    (old : Fin logical → Pad (Positions v)) (keys : Fin writes → Pad (Positions v)) :
    nativePadStoreWrite (fun r => (operands r).val) (fun r => targetLivePacket (fun j => global (fresh (r,j))) (keys r)) (L.rows global old) =
      (L.replace operands fresh hTime hFresh).rows global (replaceKeys operands old keys) := by
  classical
  let input := L.rows global old
  let output (r : Fin writes) := targetLivePacket (fun j => global (fresh (r,j))) (keys r)
  let next := L.replace operands fresh hTime hFresh
  have hLength : (nativePadStoreWrite (fun r => (operands r).val) output input).length = logical := by
    unfold nativePadStoreWrite nativePadSlotsWrite
    have hFold (rs : List (Fin writes)) (ls : List Str) :
        (rs.foldl (fun tab r => tab.set (operands r).val (output r)) ls).length = ls.length := by
      induction rs generalizing ls with
      | nil => rfl
      | cons r rs ih => rw [List.foldl_cons,ih,List.length_set]
    exact (hFold _ input).trans (targetLiveRecords_length _ _)
  apply List.ext_getElem
  · rw [hLength]
    exact (targetLiveRecords_length _ _).symm
  · intro i hi hj
    let q : Fin logical := ⟨i,by rwa [hLength] at hi⟩
    by_cases h : ∃ r, operands r = q
    · obtain ⟨r,hr⟩ := h
      have hOld : (operands r).val < input.length := by
        simpa only [input,rows,targetLiveRecords_length] using (operands r).isLt
      have hRead := nativePadStoreWrite_read (fun r => (operands r).val)
        (fun a b h => operands.injective (Fin.ext h)) output input r hOld
      have hReadAt : (operands r).val < (nativePadStoreWrite (fun r => (operands r).val) output input).length := by
        rw [hLength]
        exact (operands r).isLt
      have hLeft : (nativePadStoreWrite (fun r => (operands r).val) output input)[i] = output r := by
        apply (List.getElem_eq_iff hi).mpr
        rw [show i = (operands r).val from congrArg Fin.val hr.symm,List.getElem?_eq_getElem hReadAt]
        exact congrArg some hRead
      change (nativePadStoreWrite (fun r => (operands r).val) output input)[i] = (next.rows global (replaceKeys operands old keys))[i]
      rw [hLeft,show (next.rows global (replaceKeys operands old keys))[i] = targetLivePacket
        (fun j => global (next.place (q,j))) (replaceKeys operands old keys q) from targetLiveRecords_at _ _ q]
      rw [← hr,replaceKeys_written]
      exact congrArg (fun f => targetLivePacket f (keys r)) (funext fun j =>
        congrArg global (L.replace_written operands fresh hTime hFresh r j).symm)
    · have hNe (r : Fin writes) : operands r ≠ q := fun hr => h ⟨r,hr⟩
      have hOld : i < input.length := by simpa only [input,rows,targetLiveRecords_length] using q.isLt
      have hKeep := nativePadStoreWrite_retains (fun r => (operands r).val) output input i hOld (fun r e => hNe r (Fin.ext e))
      change (nativePadStoreWrite (fun r => (operands r).val) output input)[i] = (next.rows global (replaceKeys operands old keys))[i]
      rw [hKeep,show input[i] = targetLivePacket (fun j => global (L.place (q,j))) (old q) from targetLiveRecords_at _ _ q,
        show (next.rows global (replaceKeys operands old keys))[i] = targetLivePacket
          (fun j => global (next.place (q,j))) (replaceKeys operands old keys q) from targetLiveRecords_at _ _ q,
        replaceKeys_kept operands old keys q hNe]
      exact congrArg (fun f => targetLivePacket f (old q)) (funext fun j =>
        congrArg global (L.replace_kept operands fresh hTime hFresh q j hNe).symm)


/-- The three CCZ survivors occupy exactly the three rewritten logical slots. -/
theorem rows_replace_ccz (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (operands : Fin 3 ↪ Fin logical)
    (fresh : Fin 3 × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hTime : before ≤ after) (hFresh : ∀ q : Fin 3 × Fin (3*7^v), before ≤ (fresh q).1.val ∧ (fresh q).1.val < after)
    (old : Fin logical → Pad (Positions v)) (keys : Fin 3 → Pad (Positions v)) :
    targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => global (fresh (r,j))) (keys r)) (L.rows global old) =
      (L.replace operands fresh hTime hFresh).rows global (replaceKeys operands old keys) :=
  L.rows_replace global operands fresh hTime hFresh old keys

/-- The H teleportation records just the prepared second endpoint in
the original logical operand slot. All other wires keep their records. -/
theorem rows_replace_hadamard (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (operand : Fin 1 ↪ Fin logical)
    (fresh : Fin 1 × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hTime : before ≤ after) (hFresh : ∀ q : Fin 1 × Fin (3*7^v), before ≤ (fresh q).1.val ∧ (fresh q).1.val < after)
    (old : Fin logical → Pad (Positions v)) (key : Pad (Positions v)) :
    (L.rows global old).set (operand 0).val (targetLivePacket (fun j => global (fresh (0,j))) key) =
      (L.replace operand fresh hTime hFresh).rows global (replaceKeys operand old (fun _ => key)) :=
  L.rows_replace global operand fresh hTime hFresh old (fun _ => key)

end LivePreparedRoster

/-- Any prefix of the literal logical replay fits once its seed and all
successful gate writes satisfy the same physical live-table invariant. -/
theorem targetLiveReplay_capacity_of_steps
    {advance : Bool → Str → Str → Option Str} {instructions : List (Bool × Str)} {seed : Str}
    (valid : Str → Prop) (capacity : ℕ) (hSeed : valid seed) (hCapacity : 1 ≤ capacity)
    (hSize : ∀ s, valid s → (encOpt (some s)).length ≤ capacity)
    (hNext : ∀ r ∈ instructions, ∀ s, valid s → ∀ t ∈ advance r.1 r.2 s, valid t) :
    ∀ pre : List (Bool × Str), pre <+: instructions →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some seed))).length ≤ capacity := by
  have hFold (records : List (Bool × Str)) (hs : ∀ r ∈ records, r ∈ instructions)
      (s : Option Str) (h : ∀ t ∈ s, valid t) :
      ∀ t ∈ records.foldl (targetLiveAdvance advance) s, valid t := by
    induction records generalizing s with
    | nil => exact h
    | cons r rs ih =>
      simp only [List.foldl_cons]
      apply ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      intro t ht
      change t ∈ s.bind (advance r.1 r.2) at ht
      obtain ⟨x,hx,hn⟩ := Option.mem_bind_iff.mp ht
      exact hNext r (hs r List.mem_cons_self) x (h x hx) t hn
  intro pre hPre
  let current := pre.foldl (targetLiveAdvance advance) (some seed)
  have hv : ∀ t ∈ current, valid t := hFold pre (fun r hr => hPre.subset hr) _ (by
    intro t ht
    exact Option.mem_some_iff.mp ht ▸ hSeed)
  change (encOpt current).length ≤ capacity
  cases h : current with
  | none => exact hCapacity
  | some t => exact hSize t (hv t (by rw [h]; simp))


/-- The three operands of a literal compiler-produced CCZ are distinct
and therefore define an embedding into the logical packet table. -/
def targetCCZOperandEmbedding (lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)) :
    Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)) := by
  have h : (compiledTargetWord lam C)[i].DistinctWires :=
    compiledTargetWord_distinct lam C _ (List.getElem_mem i.isLt)
  rw [hGate] at h
  change operand 0 ≠ operand 1 ∧ operand 0 ≠ operand 2 ∧ operand 1 ≠ operand 2 at h
  refine ⟨operand,fun a b he => ?_⟩
  fin_cases a <;> fin_cases b
  all_goals first | rfl | exact (h.1 he).elim | exact (h.1 he.symm).elim |
      exact (h.2.1 he).elim | exact (h.2.1 he.symm).elim | exact (h.2.2 he).elim | exact (h.2.2 he.symm).elim

/-- The next instruction starts just after the originals assigned to
this whole H or CCZ block. This clock depends only on the compiled word. -/
theorem targetInstructionRosterBase_succ (lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length) :
    let depth := Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
    let tag := PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]
    targetInstructionRosterBase lam C (i.val+1) = targetInstructionRosterBase lam C i.val+
      (gatePreparationJobs (cczDistillationNodes depth) tag).length := by
  intro depth tag
  let n := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let jobs := gatePreparationJobs (cczDistillationNodes depth) ∘ (PhysicalEmitter.gateTag : RealInstr n → Bool)
  change n+((word.take (i.val+1)).flatMap jobs).length =
    n+((word.take i.val).flatMap jobs).length+(gatePreparationJobs (cczDistillationNodes depth) tag).length
  rw [List.take_succ_eq_append_getElem i.isLt,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.add_assoc]
  rfl

end QSampVerif
