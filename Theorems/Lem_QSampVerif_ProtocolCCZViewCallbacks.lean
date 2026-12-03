import Theorems.Lem_QSampVerif_ProtocolCCZRunSend
import Theorems.Lem_QSampVerif_ProtocolCCZViewReplay

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

namespace NativeCCZRun

variable {v depth ambient : ℕ}

noncomputable def stateAt (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (first lengthCap : ℕ) (tr : List (Str × Str)) : Option (NativeCCZKeyState v) :=
  let raw (r : ℕ) := ((((tr[first+r]?).map Prod.snd).getD []).take lengthCap)
  let completed := List.range (min (tr.length-first) R.horizon)
  completed.foldl (fun s r => s.bind (R.advance split tracks r (raw r))) (some (NativeCCZKeyState.initial ambient R.nodes))

theorem stateAt_valid (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (first lengthCap : ℕ) (tr : List (Str × Str)) (q : NativeCCZKeyState v) (h : q ∈ R.stateAt split tracks first lengthCap tr) :
    q.Valid ambient R.nodes := by
  let raw (r : ℕ) := ((((tr[first+r]?).map Prod.snd).getD []).take lengthCap)
  let run (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (R.advance split tracks r (raw r))
  have hFold (rounds : List ℕ) (s : Option (NativeCCZKeyState v)) (hS : ∀ p ∈ s,p.Valid ambient R.nodes) :
      ∀ p ∈ rounds.foldl run s,p.Valid ambient R.nodes := by
    induction rounds generalizing s with
    | nil => exact hS
    | cons r tail ih =>
      apply ih
      intro p hp
      cases s with
      | none => cases hp
      | some t => exact R.advance_valid split tracks r (raw r) (hS t rfl) hp
  exact hFold _ _ (fun p hp => by cases hp; exact NativeCCZKeyState.initial_valid _ _) q h

end NativeCCZRun

/-- The verifier's next and finish functions use only the native state
replayed from the same clipped view. They share the original stage clock
and expose the state encoder for the subsequent target circuit. -/
theorem nativeCCZViewCallbacks_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    {start horizon : Str → ℕ} {viewContext bounds : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x)))
    (hHorizon : PolyTimeComputable (fun x => unary (horizon x)))
    (hContext : PolyTimeComputable viewContext) (hBounds : PolyTimeComputable bounds) :
    ∃ (state next : Str → Str) (finish : Str → Option Str),
      PolyTimeComputable state ∧ PolyTimeComputable next ∧ PolyTimeComputable (fun w => encOpt (finish w)) ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (V : ClassicalVerifier) (x tape : Str)
        (tr : List (Str × Str)) (gates reports : ℕ),
        let view := V.view x tape tr
        horizon x = R.horizon → bounds x = tup [unary ambient,unary gates,unary reports] → viewContext view = R.context →
        let current := R.stateAt split tracks (start x) (V.msgBound x) tr
        state view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        finish view = current.map (fun _ => []) ∧
        ∀ (h : tr.length-start x < R.horizon), 195*(3*7^v) ≤ gates → 36*(3*7^v) ≤ reports →
          next view = (current.map (R.command split tracks (tr.length-start x) gates reports h)).getD [] := by
  choose size hSize hs using (fun j : Fin 3 => tupField_polytime j)
  let ambientSize := size 0 ∘ bounds
  have hAmbientSize : PolyTimeComputable ambientSize := (hSize 0).comp hBounds
  obtain ⟨state,hState,hStateAt⟩ := nativeCCZViewReplay_polytime split tracks hStart hHorizon hContext hAmbientSize
  obtain ⟨send,hSend,hSendAt⟩ := nativeCCZRunSend_polytime split tracks
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨common,hCommon,hm⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨subtract,hSubtract,hd⟩ := sub (argument (0 : Fin 2)) (argument 1)
  let first (w : Str) := unary (start (common w))
  have hFirst : PolyTimeComputable first := hStart.comp hCommon
  let lap (w : Str) := subtract (tup [count w,first w])
  have hLap : PolyTimeComputable lap := hSubtract.comp (hCount.tup2 hFirst)
  let limit (j : Fin 3) := size j ∘ bounds ∘ common
  have hLimit (j : Fin 3) : PolyTimeComputable (limit j) := (hSize j).comp (hBounds.comp hCommon)
  let fs := [viewContext,lap,limit 0,limit 1,limit 2]
  let play (w : Str) := tup (fs.map fun f => f w)
  have hPlay : PolyTimeComputable play := by
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hContext
    · exact hLap
    · exact hLimit 0
    · exact hLimit 1
    · exact hLimit 2
  let next (w : Str) := send (tup [play w,state w])
  have hNext : PolyTimeComputable next := hSend.comp (hPlay.tup2 hState)
  let finish := nativeVerifierStateVerdict ∘ state
  have hFinish : PolyTimeComputable (fun w => encOpt (finish w)) := nativeVerifierStateVerdict_polytime.comp hState
  refine ⟨state,next,finish,hState,hNext,hFinish,?_⟩
  intro v depth ambient R V x tape tr gates reports view hHorizon' hBounds' hContext' current
  let clipped := tup (tr.flatMap fun a => [a.1.take (V.msgBound x),a.2.take (V.msgBound x)])
  let b : Fin 3 → Str := ![unary ambient,unary gates,unary reports]
  have hx : common view = x := hm ![x,tape,clipped]
  have hSize' : ambientSize x = unary ambient := (congrArg (size 0) hBounds').trans (hs 0 b)
  have hR : state view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) :=
    hStateAt R V x tape tr hHorizon' hSize' hContext'
  refine ⟨hR,?_,?_⟩
  · change nativeVerifierStateVerdict (state view) = _
    rw [hR,nativeVerifierStateVerdict_at,Option.map_map]
    rfl
  · intro hRound hGate hReport
    have hFirst' : first view = unary (start x) := congrArg (fun x => unary (start x)) hx
    have hLap' : lap view = unary (tr.length-start x) := by
      change subtract (tup [count view,first view]) = _
      rw [show count view = unary tr.length from hc V x tape tr,hFirst']
      exact hd ![tr.length,start x]
    have hB (j : Fin 3) : limit j view = b j :=
      (congrArg (size j ∘ bounds) hx).trans ((congrArg (size j) hBounds').trans (hs j b))
    have hPlay' : play view = cczRunSendContext R.context (tr.length-start x) ambient gates reports := by
      change tup [viewContext view,lap view,limit 0 view,limit 1 view,limit 2 view] = _
      rw [hContext',hLap',hB,hB,hB]
      rfl
    change send (tup [play view,state view]) = _
    rw [hPlay',hR]
    exact hSendAt R (tr.length-start x) gates reports hRound current
      (R.stateAt_valid split tracks (start x) (V.msgBound x) tr) hGate hReport

end QSampVerif.TriorthogonalCCZ
