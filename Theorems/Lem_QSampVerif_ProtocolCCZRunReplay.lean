import Theorems.Lem_QSampVerif_ProtocolCCZRun
import Theorems.Lem_QSampVerif_ProtocolCCZChronologicalReplay

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode

/-- The whole original CCZ suffix replays the actual clipped replies in
chronological order, starting at the unchanged preparation handoff. -/
theorem nativeCCZRunReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (start lengthCap : ℕ) (tr : List (Str × Str)),
        let capacity := nativeCCZReplayCapacity ambient R.nodes (3*7^v)
        let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take lengthCap)
        let completed := List.range (min (tr.length-start) R.horizon)
        let state := completed.foldl (fun s r => s.bind (R.advance split tracks r (raw r)))
          (some (NativeCCZKeyState.initial ambient R.nodes))
        f (tup (verifierReplayTranscript start R.horizon (cczReplaySeed capacity ambient R.nodes)
          (cczReplayContext capacity false R.context) lengthCap tr)) =
          encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨one,hOne,hOneAt⟩ := nativeCCZRunReplyOnRecord_polytime split tracks
  obtain ⟨checked,hChecked,hCheckedAt⟩ := nativeCCZGuardedRecordReply_polytime hOne
  obtain ⟨f,hf,h⟩ := nativeCCZSeededMappedChronologicalReplay_polytime hChecked
  refine ⟨f,hf,?_⟩
  intro v depth ambient R start lengthCap tr capacity raw completed state
  let initial : NativeCCZKeyState v := NativeCCZKeyState.initial ambient R.nodes
  have hInitial : initial.Valid ambient R.nodes := NativeCCZKeyState.initial_valid _ _
  have hStep (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) (_ : s.verifierState.Fits ambient R.nodes (3*7^v))
      (hs : s.Valid ambient R.nodes) :
      checked (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) =
        encOpt ((R.advance split tracks r raw s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
    have hRead := hCheckedAt depth v R.jobs R.roster (wireList (List.ofFn (flatTrapPermutation R.π)))
      (tup (R.orders.map fun b => [b])) r raw s.verifierState.code
    change checked (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) =
      (if r < R.horizon then one (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) else [false]) at hRead
    rw [hRead]
    by_cases ht : r < R.horizon
    · rw [if_pos ht]
      exact hOneAt R r raw s ht hs
    · rw [if_neg ht,NativeCCZRun.advance,dif_neg ht]
      rfl
  have hKeep (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) (_ : s.verifierState.Fits ambient R.nodes (3*7^v))
      (hs : s.Valid ambient R.nodes) (q : NativeCCZKeyState v) (hq : q ∈ R.advance split tracks r raw s) :
      q.verifierState.Fits ambient R.nodes (3*7^v) ∧ q.Valid ambient R.nodes := by
    have hNext := R.advance_valid split tracks r raw hs hq
    exact ⟨NativeCCZKeyState.valid_fits hNext,hNext⟩
  have hReplay := h (context := R.context) (advance := R.advance split tracks)
    NativeCCZKeyState.verifierState (fun s => s.Valid ambient R.nodes) initial
    (NativeCCZKeyState.valid_fits hInitial) hInitial hKeep hStep start R.horizon lengthCap tr
  have hSeed : initial.verifierState = NativeCCZVerifierState.initial ambient R.nodes := NativeCCZKeyState.initial_verifierState _ _
  simpa only [hSeed,cczReplaySeed] using hReplay

end QSampVerif.TriorthogonalCCZ
