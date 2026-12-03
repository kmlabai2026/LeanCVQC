import Theorems.Lem_QSampVerif_NativeAdaptiveRoundIntoTape
import Theorems.Lem_QSampVerif_NativeAdaptiveTranscript
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

/-- When a coherent sum has disjoint recorded packet values, measuring
a predicate of the packet is the sum of the original branch masses. -/
theorem withPacket_sum_event {n tape : ℕ} {I : Type} [Fintype I] (record : I → Qubits tape)
    (hRecord : Function.Injective record) (ψ : I → QState n) (event : Qubits tape → Bool) :
    (∑ x : Qubits (n+tape), if event (x ∘ packetWire n tape) then ‖(∑ p, withPacket (ψ p) (record p)) x‖^2 else 0) =
      ∑ p, if event (record p) then bornWeight (ψ p) else 0 := by
  let branch (p : I) := withPacket (ψ p) (record p)
  have hAt (p : I) (x : Qubits (n+tape)) (h : x ∘ packetWire n tape ≠ record p) : branch p x = 0 := by
    simp only [branch,withPacket,if_neg h]
  have hBorn (x : Qubits (n+tape)) : ‖(∑ p, branch p) x‖^2 = ∑ p, ‖branch p x‖^2 := by
    rw [Finset.sum_apply]
    by_cases hex : ∃ p, x ∘ packetWire n tape = record p
    · obtain ⟨p,hp⟩ := hex
      have hOther (q : I) (hq : q ≠ p) : branch q x = 0 :=
        hAt q x (fun he => hq (hRecord (he.symm.trans hp)))
      rw [Finset.sum_eq_single p (fun q _ hq => hOther q hq) (by simp),
        Finset.sum_eq_single p (fun q _ hq => by rw [hOther q hq]; simp) (by simp)]
    · have hz (p : I) : branch p x = 0 := hAt p x (fun he => hex ⟨p,he⟩)
      simp only [hz,Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∑ x : Qubits (n+tape), ∑ p : I,
        if event (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change (if event (x ∘ packetWire n tape) then ‖(∑ p, branch p) x‖^2 else 0) = _
      rw [hBorn]
      split <;> simp_all
    _ = ∑ p : I, ∑ x : Qubits (n+tape),
        if event (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      have hFilter :
          (∑ x : Qubits (n+tape), if event (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0) =
          ∑ x : Qubits (n+tape), if event (record p) then ‖branch p x‖^2 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases he : x ∘ packetWire n tape = record p
        · rw [show event (x ∘ packetWire n tape) = event (record p) from congrArg event he]
        · rw [hAt p x he]
          simp
      rw [hFilter]
      split
      · simpa only [branch,bornWeight,if_true] using withPacket_event (ψ p) (record p) (fun _ => true)
      · simp

/-- A native adaptive schedule retains a classical transcript tape.
Its round law accounts for every measured branch of the submitted
prover, including an omitted round's unique empty reply. -/
structure AdaptiveTapeSchedule (P : Prover) (tape : ℕ) where
  next : Transcript → Str
  read : ℕ → Qubits tape → Transcript
  ready : ℕ → Qubits tape → Prop
  stage : ℕ → Layered (P.n+tape)
  update : (i : ℕ) → Qubits tape → Outcome P.steps[i]? → Qubits tape
  advance : ∀ i a, ready i a → ∀ raw, ready (i+1) (update i a raw) ∧
    read (i+1) (update i a raw) = read i a++[(next (read i a),reply P.steps[i]? raw)]
  responseSum : ∀ i a, ready i a → ∀ ψ : QState P.n,
    runLayered (stage i) (withPacket ψ a) =
      ∑ raw : Outcome P.steps[i]?, withPacket (response P.steps[i]? (next (read i a)) ψ raw) (update i a raw)

namespace AdaptiveTapeSchedule

variable {P : Prover} {tape : ℕ} (T : AdaptiveTapeSchedule P tape)

def circuit : (i k : ℕ) → Layered (P.n+tape)
  | _,0 => []
  | i,k+1 => T.stage i ++ circuit (i+1) k

def tapeAt : (i k : ℕ) → Qubits tape → Path P i k → Qubits tape
  | _,0,a,_ => a
  | i,k+1,a,(raw,tail) => tapeAt (i+1) k (T.update i a raw) tail

/-- The tape of each coherent branch records the exact original
message and raw reply history. -/
theorem tapeAt_read (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) (p : Path P i k) (ψ : QState P.n) :
    T.read (i+k) (T.tapeAt i k a p) = (adaptivePath P T.next i k p (T.read i a) ψ).1 := by
  induction k generalizing i a ψ with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨raw,tail⟩
    obtain ⟨hNext,hRead⟩ := T.advance i a hReady raw
    change T.read (i+(k+1)) (T.tapeAt (i+1) k (T.update i a raw) tail) =
      (adaptivePath P T.next (i+1) k tail (T.read i a++[(T.next (T.read i a),reply P.steps[i]? raw)])
        (response P.steps[i]? (T.next (T.read i a)) ψ raw)).1
    rw [show i+(k+1) = i+1+k by omega,ih (i+1) _ hNext tail _,hRead]

/-- All stages compose coherently into the actual adaptive path sum. -/
theorem circuit_sum (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) (ψ : QState P.n) :
    runLayered (T.circuit i k) (withPacket ψ a) =
      ∑ p : Path P i k, withPacket (adaptivePath P T.next i k p (T.read i a) ψ).2 (T.tapeAt i k a p) := by
  have hAppend {m : ℕ} (left right : Layered m) (u : QState m) :
      runLayered (left++right) u = runLayered right (runLayered left u) := List.foldl_append
  have hSum {m : ℕ} (c : Layered m) {I : Type} [Fintype I] (states : I → QState m) :
      runLayered c (∑ p, states p) = ∑ p, runLayered c (states p) := by
    simpa only [nativeCircuitLinear_apply] using map_sum (nativeCircuitLinear c) states Finset.univ
  induction k generalizing i a ψ with
  | zero => simp only [circuit,runLayered,List.foldl_nil]; change _ = ∑ _ : Unit, withPacket ψ a; simp
  | succ k ih =>
    rw [circuit,hAppend,T.responseSum i a hReady ψ,hSum]
    change _ = ∑ p : Outcome P.steps[i]? × Path P (i+1) k,
      withPacket (adaptivePath P T.next (i+1) k p.2
          (T.read i a++[(T.next (T.read i a),reply P.steps[i]? p.1)])
          (response P.steps[i]? (T.next (T.read i a)) ψ p.1)).2
        (T.tapeAt (i+1) k (T.update i a p.1) p.2)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro raw _
    obtain ⟨hNext,hRead⟩ := T.advance i a hReady raw
    rw [ih (i+1) _ hNext,hRead]

private theorem reply_injective {n : ℕ} (s : Option (RoundStep n)) : Function.Injective (reply s) := by
  cases s with
  | none => intro a b _; exact Subsingleton.elim (α := Unit) a b
  | some s =>
    intro a b h
    exact List.ofFn_injective (n := s.outW.length) h

private theorem adaptivePath_raw (next : Transcript → Str) (i k : ℕ) (p : Path P i k)
    (tr : Transcript) (ψ : QState P.n) :
    (adaptivePath P next i k p tr ψ).1.map Prod.snd =
      tr.map Prod.snd ++ (pathTranscript P (fun _ => []) i k p).map Prod.snd := by
  induction k generalizing i tr ψ with
  | zero => simp [adaptivePath,pathTranscript]
  | succ k ih =>
    rcases p with ⟨raw,tail⟩
    rw [adaptivePath,ih]
    simp only [pathTranscript,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]

private theorem rawPath_injective (i k : ℕ) :
    Function.Injective (fun p : Path P i k => (pathTranscript P (fun _ => []) i k p).map Prod.snd) := by
  induction k generalizing i with
  | zero => intro a b _; exact Subsingleton.elim (α := Unit) a b
  | succ k ih =>
    intro a b h
    rcases a with ⟨raw,tail⟩
    rcases b with ⟨other,last⟩
    simp only [pathTranscript,List.map_cons,List.cons.injEq] at h
    have hRaw := reply_injective P.steps[i]? h.1
    have hTail := ih (i+1) h.2
    exact Prod.ext hRaw hTail

/-- Distinct measured paths give distinct raw transcript replays. -/
theorem tapeAt_replay_injective (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) :
    Function.Injective (fun p : Path P i k => T.read (i+k) (T.tapeAt i k a p)) := by
  intro p q h
  have hReplay := congrArg (List.map (Prod.snd : Str × Str → Str)) h
  change (T.read (i+k) (T.tapeAt i k a p)).map Prod.snd =
    (T.read (i+k) (T.tapeAt i k a q)).map Prod.snd at hReplay
  simp only [T.tapeAt_read i k a hReady p (zeroState P.n),T.tapeAt_read i k a hReady q (zeroState P.n),
    adaptivePath_raw] at hReplay
  exact rawPath_injective i k (List.append_cancel_left hReplay)

/-- Distinct original measured paths have distinct recorded tapes, even
when the verifier sends equal messages or the core states overlap. -/
theorem tapeAt_injective (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) :
    Function.Injective (T.tapeAt i k a) := by
  intro p q h
  exact T.tapeAt_replay_injective i k a hReady (congrArg (T.read (i+k)) h)

/-- Reading an output event from the final coherent tape gives the
literal adaptive interaction probability for an arbitrary input state. -/
theorem circuit_output (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a)
    (ψ : QState P.n) (decision : Transcript → Option Str) (output : Option Str) :
    runFrom (adaptiveParty T.next decision) P output i k (T.read i a) ψ =
      ∑ x : Qubits (P.n+tape),
        if decision (T.read (i+k) (x ∘ packetWire P.n tape)) = output then
          ‖runLayered (T.circuit i k) (withPacket ψ a) x‖^2 else 0 := by
  rw [runFrom_eq_adaptivePaths,T.circuit_sum i k a hReady ψ]
  let hist (p : Path P i k) := T.tapeAt i k a p
  let leaf (p : Path P i k) := adaptivePath P T.next i k p (T.read i a) ψ
  let event (a : Qubits tape) := decide (decision (T.read (i+k) a) = output)
  have hBorn := withPacket_sum_event hist (T.tapeAt_injective i k a hReady) (fun p => (leaf p).2) event
  simp only [event,decide_eq_true_eq] at hBorn
  rw [hBorn]
  apply Finset.sum_congr rfl
  intro p _
  change (if decision (leaf p).1 = output then bornWeight (leaf p).2 else 0) =
    if decision (T.read (i+k) (hist p)) = output then bornWeight (leaf p).2 else 0
  rw [show T.read (i+k) (hist p) = (leaf p).1 from T.tapeAt_read i k a hReady p ψ]

/-- Stage validity is preserved by compiling the full consecutive schedule. -/
theorem circuit_valid (i k : ℕ)
    (hValid : ∀ j, i ≤ j → j < i+k → ∀ l ∈ T.stage j, LayerOk l) :
    ∀ l ∈ T.circuit i k, LayerOk l := by
  induction k generalizing i with
  | zero => simp [circuit]
  | succ k ih =>
    intro l hl
    simp only [circuit,List.mem_append] at hl
    rcases hl with hl | hl
    · exact hValid i (Nat.le_refl i) (by omega) l hl
    · exact ih (i+1) (fun j hlo hhi => hValid j (by omega) (by omega)) l hl

/-- The physical gate cost is exactly the sum of the stage costs. -/
theorem circuit_numInstr (i k : ℕ) :
    numInstr (T.circuit i k) = ∑ j ∈ Finset.range k, numInstr (T.stage (i+j)) := by
  induction k generalizing i with
  | zero => simp [circuit,numInstr]
  | succ k ih =>
    simp only [circuit, show ∀ (u v : Layered (P.n+tape)), numInstr (u++v) = numInstr u+numInstr v by intro u v; simp [numInstr]]
    rw [ih,Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    exact Nat.add_comm _ _

end AdaptiveTapeSchedule

end QSampVerif.NativeFixedTranscript
