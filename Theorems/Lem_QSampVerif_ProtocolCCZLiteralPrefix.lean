import Theorems.Lem_QSampVerif_ProtocolCCZViewCallbacks
import Theorems.Lem_QSampVerif_NativeFixedTranscript

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript

variable {v depth ambient : ℕ}

private theorem stateAt_take_eq_fold (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (first cap k : ℕ) (tr : Transcript)
    (hTime : first+k ≤ tr.length) (hHorizon : k ≤ R.horizon) :
    R.stateAt split tracks first cap (tr.take (first+k)) =
      (List.range k).foldl (fun s r => s.bind (R.advance split tracks r ((((tr[first+r]?).map Prod.snd).getD []).take cap)))
        (some (NativeCCZKeyState.initial ambient R.nodes)) := by
  unfold NativeCCZRun.stateAt
  rw [List.length_take,Nat.min_eq_left hTime,Nat.add_sub_cancel_left,Nat.min_eq_left hHorizon]
  let raw (q : Transcript) (r : ℕ) := ((((q[first+r]?).map Prod.snd).getD []).take cap)
  let step (q : Transcript) (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (R.advance split tracks r (raw q r))
  have hFold (rows : List ℕ) (hRows : ∀ r ∈ rows, r < k) (s : Option (NativeCCZKeyState v)) :
      rows.foldl (step (tr.take (first+k))) s = rows.foldl (step tr) s := by
    induction rows generalizing s with
    | nil => rfl
    | cons r tail ih =>
      have hRaw : raw (tr.take (first+k)) r = raw tr r := by
        have hr := hRows r (by simp)
        unfold raw
        rw [List.getElem?_take_of_lt (Nat.add_lt_add_left hr first)]
      simp only [List.foldl_cons,step,hRaw]
      exact ih (fun i hi => hRows i (List.mem_cons_of_mem _ hi)) _
  exact hFold _ (fun r hr => List.mem_range.mp hr) _

/-- Appending one original reply to a completed CCZ prefix updates the
retained verifier state with precisely that chronological raw word. -/
theorem stateAt_literal_next (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (first cap k : ℕ) (tr : Transcript)
    (hTime : first+k+1 ≤ tr.length) (hHorizon : k < R.horizon) :
    R.stateAt split tracks first cap (tr.take (first+k+1)) =
      (R.stateAt split tracks first cap (tr.take (first+k))).bind
        (R.advance split tracks k ((((tr[first+k]?).map Prod.snd).getD []).take cap)) := by
  rw [Nat.add_assoc,R.stateAt_take_eq_fold split tracks first cap (k+1) tr (by omega) hHorizon,
    R.stateAt_take_eq_fold split tracks first cap k tr (by omega) hHorizon.le,
    List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- A complete typed path of strict padded replies determines the
original retained controller at every prefix of the same transcript. -/
theorem stateAt_literal_path (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (first cap reports count : ℕ) (tr : Transcript)
    (raw : Fin count → Qubits reports) (trace : ℕ → NativeCCZKeyState v)
    (hTime : first+count ≤ tr.length) (hHorizon : count ≤ R.horizon) (hCap : reports ≤ cap)
    (hInit : trace 0 = NativeCCZKeyState.initial ambient R.nodes)
    (hWords : ∀ j : Fin count, (tr[first+j.val]?).map Prod.snd = some (List.ofFn (raw j)))
    (hNext : ∀ j : Fin count, R.advance split tracks j.val (List.ofFn (raw j)) (trace j.val) = some (trace (j.val+1))) :
    ∀ k ≤ count, R.stateAt split tracks first cap (tr.take (first+k)) = some (trace k) := by
  intro k hk
  induction k with
  | zero =>
    rw [R.stateAt_take_eq_fold split tracks first cap 0 tr (by omega) (Nat.zero_le _),List.range_zero,List.foldl_nil,hInit]
  | succ k ih =>
    let j : Fin count := ⟨k,hk⟩
    rw [← Nat.add_assoc]
    rw [R.stateAt_literal_next split tracks first cap k tr (by omega) (j.isLt.trans_le hHorizon),ih (Nat.le_of_succ_le hk),
      Option.bind_some,show (tr[first+k]?).map Prod.snd = some (List.ofFn (raw j)) from hWords j,Option.getD_some,
      List.take_of_length_le (by rw [List.length_ofFn]; exact hCap)]
    exact hNext j

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
