import Theorems.Lem_QSampVerif_ProtocolCCZReplayCapacity
import Theorems.Lem_QSampVerif_VerifierStateReplay

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The seed and later context use the same record format as the clipped
verifier transcript. The capacity is present in every actual record. -/
def cczReplayContext (capacity : ℕ) (seed : Bool) (context : Str) : Str :=
  tup [unary seed.toNat,context,unary capacity]

/-- Install an existing checked physical key state before replay. -/
def cczReplaySeedState (capacity : ℕ) (initial : NativeCCZVerifierState) : Str :=
  verifierReplayRecord (cczReplayContext capacity true initial.code) 0 []

def cczReplaySeed (capacity wires nodes : ℕ) : Str :=
  cczReplaySeedState capacity (NativeCCZVerifierState.initial wires nodes)

private theorem cczReplayRecord_room (capacity : ℕ) (seed : Bool) (context raw : Str) (round : ℕ) :
    capacity ≤ (verifierReplayRecord (cczReplayContext capacity seed context) round raw).length := by
  simp only [verifierReplayRecord,cczReplayContext,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_append,selfDelim_length,unary,List.length_replicate]
  omega

private theorem cczReplayStep_polytime {advance : Str → Str} (hAdvance : PolyTimeComputable advance) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      (∀ capacity state old, f (tup [cczReplaySeedState capacity state,old]) =
        encOpt (some state.code)) ∧
      ∀ capacity (context : Str) round raw (state : Option Str),
        f (tup [verifierReplayRecord (cczReplayContext capacity false context) round raw,encOpt state]) =
          match state with
          | none => [false]
          | some s => advance (tup [verifierReplayRecord context round raw,s]) := by
  obtain ⟨execute,hExecute,he⟩ := nativeVerifierStateBind_polytime hAdvance
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose part hPart hP using (fun j : Fin 3 => tupField_polytime j)
  let record (j : Fin 3) := part j ∘ pair 0
  have hRecord (j : Fin 3) : PolyTimeComputable (record j) := (hPart j).comp (hPair 0)
  let field (j : Fin 3) := part j ∘ record 0
  have hField (j : Fin 3) : PolyTimeComputable (field j) := (hPart j).comp (hRecord 0)
  let actual (w : Str) := tup [field 1 w,record 1 w,record 2 w]
  have hActual : PolyTimeComputable actual := by
    apply tuple_polytime [field 1,record 1,record 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hRecord 1
    · exact hRecord 2
  let init (w : Str) := true :: field 1 w
  have hInit : PolyTimeComputable init := (StringTransducers.prepend_polytime [true]).comp (hField 1)
  let run (w : Str) := execute (tup [actual w,pair 1 w])
  have hRun : PolyTimeComputable run := hExecute.comp (hActual.tup2 (hPair 1))
  refine ⟨fun w => lookup (tup [field 0 w,tup [run w,init w]]),hLookup.comp ((hField 0).tup2 (hRun.tup2 hInit)),?_,?_⟩
  · intro cap state old
    let initial := state.code
    let con := cczReplayContext cap true initial
    let r := verifierReplayRecord con 0 []
    let w := tup [r,old]
    have hC : record 0 w = con := (congrArg (part 0) (hp 0 ![r,old])).trans (hP 0 ![con,unary 0,[]])
    have hF (j : Fin 3) : field j w = (![unary 1,initial,unary cap] : Fin 3 → Str) j :=
      (congrArg (part j) hC).trans (hP j ![unary 1,initial,unary cap])
    change lookup (tup [field 0 w,tup [run w,init w]]) = _
    rw [show field 0 w = unary 1 from hF 0,hl _ _ (by simp)]
    change true :: field 1 w = _
    rw [show field 1 w = initial from hF 1]
    rfl
  · intro cap context round raw state
    let con := cczReplayContext cap false context
    let r := verifierReplayRecord con round raw
    let w := tup [r,encOpt state]
    have h0 : pair 0 w = r := hp 0 ![r,encOpt state]
    have h1 : pair 1 w = encOpt state := hp 1 ![r,encOpt state]
    have hR (j : Fin 3) : record j w = (![con,unary round,raw] : Fin 3 → Str) j :=
      (congrArg (part j) h0).trans (hP j ![con,unary round,raw])
    have hF (j : Fin 3) : field j w = (![unary 0,context,unary cap] : Fin 3 → Str) j :=
      (congrArg (part j) (hR 0)).trans (hP j ![unary 0,context,unary cap])
    have hActual' : actual w = verifierReplayRecord context round raw := by
      change tup [field 1 w,record 1 w,record 2 w] = _
      rw [hF,hR,hR]
      rfl
    change lookup (tup [field 0 w,tup [run w,init w]]) = _
    rw [show field 0 w = unary 0 from hF 0,hl _ _ (by simp)]
    change execute (tup [actual w,pair 1 w]) = _
    rw [hActual',h1,he]
    rfl

/-- Replay preserves a typed state whose packed physical pad store is
used by the actual machine. Only the encoded state must fit the replay
capacity. -/
theorem nativeCCZSeededMappedChronologicalReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {S : Type} {context : Str} {wires nodes width : ℕ}
        {advance : ℕ → Str → S → Option S},
        ∀ (encodeState : S → NativeCCZVerifierState) (valid : S → Prop) (initial : S),
        (encodeState initial).Fits wires nodes width → valid initial →
        (∀ r raw s, (encodeState s).Fits wires nodes width → valid s →
          ∀ s' ∈ advance r raw s, (encodeState s').Fits wires nodes width ∧ valid s') →
        (∀ r raw s, (encodeState s).Fits wires nodes width → valid s →
          machine (tup [verifierReplayRecord context r raw,(encodeState s).code]) = encOpt ((advance r raw s).map (NativeCCZVerifierState.code ∘ encodeState))) →
        ∀ start horizon lengthCap (tr : List (Str × Str)),
          let capacity := nativeCCZReplayCapacity wires nodes width
          let completed := List.range (min (tr.length-start) horizon)
          let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take lengthCap)
          let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some initial)
          f (tup (verifierReplayTranscript start horizon (cczReplaySeedState capacity (encodeState initial))
            (cczReplayContext capacity false context) lengthCap tr)) = encOpt (state.map (NativeCCZVerifierState.code ∘ encodeState)) := by
  obtain ⟨step,hStep,hSeed,hStepAt⟩ := cczReplayStep_polytime hMachine
  obtain ⟨replay,hReplay,hr⟩ := boundedVerifierReplay_polytime hStep
  refine ⟨replay,hReplay,?_⟩
  intro S context wires nodes width advance encodeState valid initial hInitial hValid hFit hMachineAt start horizon lengthCap tr capacity completed raw state
  let code (s : Option S) := encOpt (s.map (NativeCCZVerifierState.code ∘ encodeState))
  let seed := cczReplaySeedState capacity (encodeState initial)
  let record (r : ℕ) := verifierReplayRecord (cczReplayContext capacity false context) r (raw r)
  let stepRecord (s r : Str) := boundedVerifierStep step r s
  have hCode (s : Option S) (hS : ∀ q ∈ s, (encodeState q).Fits wires nodes width) : (code s).length ≤ capacity := by
    cases s with
    | none =>
      change 1 ≤ nativeCCZReplayCapacity wires nodes width
      simp [nativeCCZReplayCapacity]
    | some q => exact NativeCCZVerifierState.code_fits (hS q rfl)
  have hInit : boundedVerifierStep step seed [] = code (some initial) := by
    change (step (tup [seed,[]])).take seed.length = _
    rw [hSeed]
    apply List.take_of_length_le
    exact (NativeCCZVerifierState.code_fits hInitial).trans (cczReplayRecord_room _ true _ [] 0)
  have hAll (rs : List ℕ) (s : Option S) (hS : ∀ q ∈ s, (encodeState q).Fits wires nodes width ∧ valid q) :
      (rs.map record).foldl stepRecord (code s) =
        code (rs.foldl (fun s r => s.bind (advance r (raw r))) s) := by
    induction rs generalizing s with
    | nil => rfl
    | cons r rs ih =>
      let next := s.bind (advance r (raw r))
      have hNext (q : S) (hq : q ∈ next) : (encodeState q).Fits wires nodes width ∧ valid q := by
        cases s with
        | none => contradiction
        | some value => exact hFit r (raw r) value (hS value rfl).1 (hS value rfl).2 q hq
      have hOne : stepRecord (code s) (record r) = code next := by
        change (step (tup [record r,code s])).take (record r).length = _
        have hStep' : step (tup [record r,code s]) = code next := by
          change step (tup [verifierReplayRecord (cczReplayContext capacity false context) r (raw r),
            encOpt (s.map (NativeCCZVerifierState.code ∘ encodeState))]) = _
          rw [hStepAt]
          cases s with
          | none => rfl
          | some q => exact hMachineAt r (raw r) q (hS q rfl).1 (hS q rfl).2
        rw [hStep']
        exact List.take_of_length_le ((hCode next (fun q hq => (hNext q hq).1)).trans (cczReplayRecord_room _ false _ _ _))
      simp only [List.map_cons,List.foldl_cons,hOne]
      exact ih next hNext
  rw [hr]
  change (completed.map record).foldl stepRecord (boundedVerifierStep step seed []) = _
  rw [hInit]
  exact hAll completed (some initial) (fun q hq => by cases hq; exact ⟨hInitial,hValid⟩)

/-- Replay completed original CCZ rounds from a supplied physical pad store.
This starts a target injection with the current masks of its incoming
packets already installed. -/
theorem nativeCCZSeededChronologicalReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {context : Str} {wires nodes width : ℕ}
        {advance : ℕ → Str → NativeCCZVerifierState → Option NativeCCZVerifierState},
        ∀ (valid : NativeCCZVerifierState → Prop) (initial : NativeCCZVerifierState),
        initial.Fits wires nodes width → valid initial →
        (∀ r raw s, s.Fits wires nodes width → valid s →
          ∀ s' ∈ advance r raw s, s'.Fits wires nodes width ∧ valid s') →
        (∀ r raw s, s.Fits wires nodes width → valid s →
          machine (tup [verifierReplayRecord context r raw,s.code]) = encOpt ((advance r raw s).map NativeCCZVerifierState.code)) →
        ∀ start horizon lengthCap (tr : List (Str × Str)),
          let capacity := nativeCCZReplayCapacity wires nodes width
          let completed := List.range (min (tr.length-start) horizon)
          let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take lengthCap)
          let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some initial)
          f (tup (verifierReplayTranscript start horizon (cczReplaySeedState capacity initial)
            (cczReplayContext capacity false context) lengthCap tr)) = encOpt (state.map NativeCCZVerifierState.code) := by
  obtain ⟨f,hf,h⟩ := nativeCCZSeededMappedChronologicalReplay_polytime hMachine
  refine ⟨f,hf,?_⟩
  intro context wires nodes width advance valid initial hInitial hValid hFit hMachineAt start horizon lengthCap tr
  exact h id valid initial hInitial hValid hFit hMachineAt start horizon lengthCap tr

/-- Replay precisely the completed original CCZ rounds and their clipped
responses. Rejection is absorbing and successful states fit the fixed
arena by the dimensions and per-packet mask widths. -/
theorem nativeCCZChronologicalReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {context : Str} {wires nodes width : ℕ}
        {advance : ℕ → Str → NativeCCZVerifierState → Option NativeCCZVerifierState},
        ∀ (valid : NativeCCZVerifierState → Prop), valid (NativeCCZVerifierState.initial wires nodes) →
        (∀ r raw s, s.Fits wires nodes width → valid s →
          ∀ s' ∈ advance r raw s, s'.Fits wires nodes width ∧ valid s') →
        (∀ r raw s, s.Fits wires nodes width → valid s →
          machine (tup [verifierReplayRecord context r raw,s.code]) = encOpt ((advance r raw s).map NativeCCZVerifierState.code)) →
        ∀ start horizon lengthCap (tr : List (Str × Str)),
          let capacity := nativeCCZReplayCapacity wires nodes width
          let completed := List.range (min (tr.length-start) horizon)
          let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take lengthCap)
          let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some (NativeCCZVerifierState.initial wires nodes))
          f (tup (verifierReplayTranscript start horizon (cczReplaySeed capacity wires nodes)
            (cczReplayContext capacity false context) lengthCap tr)) = encOpt (state.map NativeCCZVerifierState.code) := by
  obtain ⟨f,hf,h⟩ := nativeCCZSeededChronologicalReplay_polytime hMachine
  refine ⟨f,hf,?_⟩
  intro context wires nodes width advance valid hValid hFit hMachineAt start horizon lengthCap tr
  exact h valid (NativeCCZVerifierState.initial wires nodes)
    (NativeCCZVerifierState.initial_fits wires nodes width) hValid hFit hMachineAt start horizon lengthCap tr

end QSampVerif
