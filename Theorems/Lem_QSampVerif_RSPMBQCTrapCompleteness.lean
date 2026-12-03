import Theorems.Lem_QSampVerif_RSPMBQCCopyInput

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement MBQCSharedRecords MBQCPadWord
open scoped Matrix Classical

noncomputable section

abbrev planAt (plans : List MBQCCopyPlan) (i : Fin (dimensions plans).length) : MBQCCopyPlan :=
  plans[i.val]'(by simpa only [List.length_map] using i.isLt)

theorem replay_choice (plans : List MBQCCopyPlan) (start : ℕ) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (full : Transcript) (i : Fin (dimensions plans).length) :
    (replay plans start keys mask V x full i).choice = (planAt plans i).choice := by
  change (copy plans start i).choice = _
  rw [copy_info]
  rfl

/-- Any compact native path rejected by an actual trap copy has zero
vector even after the other copies and terminal corrections finish. -/
theorem compact_reject_zero (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript)
    (i : Fin (dimensions plans).length) (color : Bool)
    (hTrap : (planAt plans i).shape.trapColor = some color)
    (k : ℕ) (a : Path (compactMBQCProver (dimensions plans)) 0 k) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let actual := adaptiveRecords P next 0 k a sourceTrace
    let B := replay plans sourceTrace.length keys mask V x (sourceTrace ++ actual.map Prod.snd)
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    actual = placedRecords bank (jobs copies B) →
    (B i).accepts copies[i].2 = false →
    (adaptivePath P next 0 k a sourceTrace initial).2 = 0 := by
  intro copies m P bank actual B initial hRecords hReject
  let globalKet := inputKet (n := P.n) plans keys
  let localKet (j : Fin copies.length) := globalKet ∘ bank j
  let spectator := unusedProduct bank globalKet
  let full := sourceTrace ++ actual.map Prod.snd
  let v (j : Fin copies.length) := TrapCopy.wireProduct (localKet j)
  have hSplit : initial = copyProduct bank v spectator :=
    preparation_split bank (MBQCCopyBanks.bank_disjoint 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl) globalKet
  have hPassive (j : Fin copies.length) (u w : Qubits P.n)
      (h : ∀ q, q ∉ Set.range (bank j) → u q = w q) : spectator u = spectator w :=
    unusedProduct_independent bank globalKet j u w h
  let L : MBQCQuantumGrid copies[i].1 copies[i].2 (logWidth copies i) := MBQCQuantumGrid.affine copies[i].1 copies[i].2
  obtain ⟨hData,hWork⟩ := local_inputKet plans sourceTrace.length m le_rfl (show m+m*7 ≤ P.n from le_rfl) keys mask V x full i
  have hChoice : (B i).choice = .trap color := by
    change (copy plans sourceTrace.length i).choice = _
    rw [copy_info]
    change (planAt plans i).choice = _
    rw [MBQCCopyPlan.choice,hTrap]
  have hRows : (B i).rows = copies[i].1 := copy_rows plans sourceTrace.length i
  have hInit (row : Fin copies[i].1) (c : Fin copies[i].2) :
      localKet i (L.data (row,c)) = TrapCopy.Column.initialKet (B i) color row c := by
    have h := hData row c
    change localKet i (L.data (row,c)) = padXT ((B i).initial row.val c.val).1 ((B i).initial row.val c.val).2 *ᵥ
      (RSPCopyShape.inputMode (planAt plans i).shape.trapColor row.val c.val).plain at h
    rw [hTrap,RSPCopyShape.inputMode_plain color row c] at h
    exact h
  have hZero : (localEdge copies B i).foldl replayRecord (v i) = 0 := by
    exact (MBQCRecordedCopy.edgeRecords_run L (B i) (v i)).trans
      (TrapCopy.brickwork_reject_zero L (B i) hRows color hChoice (localKet i) hInit hWork hReject)
  rw [hSplit]
  exact adaptive_rejected_zero P next 0 k a sourceTrace 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    B v spectator hPassive hRecords i hZero

/-- On every nonzero honest compact report branch, all of the front
verifier's real-copy and trap-copy flags are true. -/
theorem compact_all_checks (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript)
    (k : ℕ) (a : Path (compactMBQCProver (dimensions plans)) 0 k) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let actual := adaptiveRecords P next 0 k a sourceTrace
    let B := replay plans sourceTrace.length keys mask V x (sourceTrace ++ actual.map Prod.snd)
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    let leaf := adaptivePath P next 0 k a sourceTrace initial
    actual = placedRecords bank (jobs copies B) → leaf.2 ≠ 0 →
    ((mbqcVerifierCopies 0 0 sourceTrace.length plans).map fun q =>
      (q.layout.replay q.choice keys mask V x leaf.1).accepts q.layout.columns).all id = true := by
  intro copies m P bank actual B initial leaf hRecords hNonzero
  have hTrace : leaf.1 = sourceTrace ++ actual.map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay P next 0 k a sourceTrace initial)
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨q,hMem,rfl⟩ := List.mem_map.mp hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hMem
  let i : Fin copies.length := ⟨j,by simpa only [copies,dimensions,mbqcVerifierCopies_length,List.length_map] using hj⟩
  let q := copy plans sourceTrace.length i
  let full := sourceTrace ++ actual.map Prod.snd
  change (q.layout.replay q.choice keys mask V x leaf.1).accepts q.layout.columns = true
  rw [hTrace]
  change (B i).accepts q.layout.columns = true
  have hC := copy_cols plans sourceTrace.length i
  rw [hC]
  cases hColor : (planAt plans i).shape.trapColor with
  | none =>
    have hm := replay_choice plans sourceTrace.length keys mask V x full i
    change (B i).choice = _ at hm
    simp only [MBQCCopyPlan.choice,hColor] at hm
    simp [MBQCCopyReplay.accepts,hm,MBQCCopyChoice.mode,mbqcHorizontalResult]
  | some color =>
    cases hAccept : (B i).accepts copies[i].2
    · exact (hNonzero (compact_reject_zero plans keys mask V x next sourceTrace i color hColor k a hRecords hAccept)).elim
    · rfl

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
