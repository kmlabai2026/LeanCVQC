import Theorems.Lem_QSampVerif_NativeSourceDeferredPhaseGuard
import Theorems.Lem_QSampVerif_NativeAdaptiveTapeSchedule

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- A physical stage on the full source chart, with its guard and
exact finite raw branches. Each branch updates the actual protected
tape and the unnormalized live ket. -/
structure NativeSourceRecordedStage (n tape : ℕ) where
  Report : Type
  finiteReport : Fintype Report
  circuit : Layered (n+tape)
  guard : Qubits (n+tape) → Bool
  next : Qubits tape → Report → Qubits tape
  state : Qubits tape → Report → QState n → QState n

namespace NativeSourceRecordedStage

variable {n tape : ℕ}

local instance (s : NativeSourceRecordedStage n tape) : Fintype s.Report := s.finiteReport

/-- Every report choice stays explicit even when the same raw word is
emitted by several stages. -/
def Path : List (NativeSourceRecordedStage n tape) → Type
  | [] => Unit
  | s::ss => s.Report × Path ss

noncomputable instance (ss : List (NativeSourceRecordedStage n tape)) : Fintype (Path ss) := by
  induction ss with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons s ss ih => exact inferInstanceAs (Fintype (s.Report × Path ss))

def outputs : (ss : List (NativeSourceRecordedStage n tape)) →
    Path ss → Qubits tape → QState n → Qubits tape × QState n
  | [],_,a,ψ => (a,ψ)
  | s::ss,p,a,ψ => outputs ss p.2 (s.next a p.1) (s.state a p.1 ψ)

/-- State the exact projected native response law only on reachable
protected tapes. All earlier raw data can appear in a later stage's
controls. -/
def Replays : List (NativeSourceRecordedStage n tape) → Qubits tape → Prop
  | [],_ => True
  | s::ss,a =>
    (∀ ψ : QState n, markedHistoryFiber s.guard true (runLayered s.circuit (withPacket ψ a)) =
      ∑ raw : s.Report, withPacket (s.state a raw ψ) (s.next a raw)) ∧
    (∀ raw, Replays ss (s.next a raw))

/-- Replay a live chart only on states reachable before that stage,
including the initialized quantum work cells of the next retained call. -/
def ReplaysState : List (NativeSourceRecordedStage n tape) → Qubits tape → QState n → Prop
  | [],_,_ => True
  | s::ss,a,ψ =>
    (markedHistoryFiber s.guard true (runLayered s.circuit (withPacket ψ a)) =
      ∑ raw : s.Report, withPacket (s.state a raw ψ) (s.next a raw)) ∧
    (∀ raw, ReplaysState ss (s.next a raw) (s.state a raw ψ))

theorem Replays.onState (ss : List (NativeSourceRecordedStage n tape))
    (a : Qubits tape) (ψ : QState n) (h : Replays ss a) : ReplaysState ss a ψ := by
  induction ss generalizing a ψ with
  | nil => trivial
  | cons s ss ih => exact ⟨h.1 ψ, fun r => ih _ _ (h.2 r)⟩

private noncomputable def guardedLinear {m : ℕ} (s : NativeGuardedSourceStage m) : QState m →ₗ[ℂ] QState m where
  toFun ψ := markedHistoryFiber s.2 true (runLayered s.1 ψ)
  map_add' ψ φ := by
    rw [← nativeCircuitLinear_apply,map_add]
    funext x
    by_cases h : s.2 x = true <;> simp [markedHistoryFiber,h,nativeCircuitLinear_apply]
  map_smul' c ψ := by
    rw [← nativeCircuitLinear_apply,map_smul]
    funext x
    by_cases h : s.2 x = true <;> simp [markedHistoryFiber,h,nativeCircuitLinear_apply]

private noncomputable def guardedRun {m : ℕ} (stages : List (NativeGuardedSourceStage m)) : QState m →ₗ[ℂ] QState m :=
  stages.foldr (fun s tail => tail.comp (guardedLinear s)) LinearMap.id

private theorem guardedRun_fold {m : ℕ} (ss : List (NativeGuardedSourceStage m)) (ψ : QState m) :
    guardedRun ss ψ = ss.foldl (fun χ s => markedHistoryFiber s.2 true (runLayered s.1 χ)) ψ := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons s ss ih =>
    change guardedRun ss (guardedLinear s ψ) = _
    rw [ih]
    rfl

private def stages (ss : List (NativeSourceRecordedStage n tape)) :=
  ss.map fun s => (s.circuit,s.guard)

/-- Chronological guarded execution is the coherent sum of all actual
recorded paths, with the same phase filter applied before each next
branch. The number of paths never enters the compiled gate count. -/
theorem guardedRun_eq_statePaths (ss : List (NativeSourceRecordedStage n tape))
    (a : Qubits tape) (ψ : QState n) (hReplay : ReplaysState ss a ψ) :
    guardedRun (stages ss) (withPacket ψ a) =
      ∑ p : Path ss, let out := outputs ss p a ψ; withPacket out.2 out.1 := by
  induction ss generalizing a ψ with
  | nil =>
    change withPacket ψ a = ∑ _ : Unit, withPacket ψ a
    simp
  | cons s ss ih =>
    obtain ⟨hStep,hTail⟩ := hReplay
    change guardedRun (stages ss) (markedHistoryFiber s.guard true (runLayered s.circuit (withPacket ψ a))) = _
    rw [hStep,map_sum]
    change _ = ∑ p : s.Report × Path ss,
      let out := outputs ss p.2 (s.next a p.1) (s.state a p.1 ψ)
      withPacket out.2 out.1
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun raw _ => ih _ _ (hTail raw))

theorem guardedRun_eq_paths (ss : List (NativeSourceRecordedStage n tape))
    (a : Qubits tape) (hReplay : Replays ss a) (ψ : QState n) :
    guardedRun (stages ss) (withPacket ψ a) =
      ∑ p : Path ss, let out := outputs ss p a ψ; withPacket out.2 out.1 :=
  guardedRun_eq_statePaths ss a ψ (Replays.onState ss a ψ hReplay)

/-- Deferred phase tests and the original final acceptance decision
give precisely the sum of Born weights of accepted physical histories.
One branch lives on each distinct protected tape. -/
theorem circuit_event_eq_statePaths (ss : List (NativeSourceRecordedStage n tape)) (a : Qubits tape) (ψ : QState n)
    (hReplay : ReplaysState ss a ψ)
    (hProtected : ss.Pairwise fun u v => ∀ l ∈ v.circuit, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.guard (Function.update x j b) = u.guard x)
    (hDistinct : Function.Injective (fun p => (outputs ss p a ψ).1)) (accept : Qubits tape → Bool) :
    (∑ x : Qubits (n+tape), if ss.all (fun s => s.guard x) && accept (x ∘ packetWire n tape) then
      ‖runLayered (ss.flatMap NativeSourceRecordedStage.circuit) (withPacket ψ a) x‖^2 else 0) =
      ∑ p : Path ss, let out := outputs ss p a ψ; if accept out.1 then bornWeight out.2 else 0 := by
  let H := stages ss
  have hGuards : H.Pairwise fun u v => ∀ l ∈ v.1, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.2 (Function.update x j b) = u.2 x := by
    unfold H stages
    rw [List.pairwise_map]
    exact hProtected
  have hRun := sourceGuardedStages_deferred H hGuards (withPacket ψ a)
  rw [← guardedRun_fold,guardedRun_eq_statePaths ss a ψ hReplay] at hRun
  simp only [H,stages,List.all_map,List.flatMap_map,Function.comp_def] at hRun
  calc
    _ = ∑ x : Qubits (n+tape), if accept (x ∘ packetWire n tape) then
      ‖markedHistoryFiber (fun y => ss.all (fun s => s.guard y)) true
        (runLayered (ss.flatMap NativeSourceRecordedStage.circuit) (withPacket ψ a)) x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      cases hg : ss.all (fun s => s.guard x) <;> cases ha : accept (x ∘ packetWire n tape) <;>
        simp [markedHistoryFiber,hg]
    _ = _ := by
      rw [hRun]
      exact withPacket_sum_event (fun p => (outputs ss p a ψ).1) hDistinct (fun p => (outputs ss p a ψ).2) accept

theorem circuit_event_eq_paths (ss : List (NativeSourceRecordedStage n tape)) (a : Qubits tape) (ψ : QState n)
    (hReplay : Replays ss a)
    (hProtected : ss.Pairwise fun u v => ∀ l ∈ v.circuit, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.guard (Function.update x j b) = u.guard x)
    (hDistinct : Function.Injective (fun p => (outputs ss p a ψ).1)) (accept : Qubits tape → Bool) :
    (∑ x : Qubits (n+tape), if ss.all (fun s => s.guard x) && accept (x ∘ packetWire n tape) then
      ‖runLayered (ss.flatMap NativeSourceRecordedStage.circuit) (withPacket ψ a) x‖^2 else 0) =
      ∑ p : Path ss, let out := outputs ss p a ψ; if accept out.1 then bornWeight out.2 else 0 :=
  circuit_event_eq_statePaths ss a ψ (Replays.onState ss a ψ hReplay) hProtected hDistinct accept

private theorem norm_sum_of_distinct_fibers {I X Key : Type*} [Fintype I]
    (read : X → Key) (key : I → Key) (φ : I → X → ℂ) (hKey : Function.Injective key)
    (hSupport : ∀ i x, read x ≠ key i → φ i x = 0) (x : X) :
    ‖∑ i, φ i x‖^2 = ∑ i, ‖φ i x‖^2 := by
  by_cases h : ∃ i, read x = key i
  · obtain ⟨i,hi⟩ := h
    have hZero (j : I) (hj : j ≠ i) : φ j x = 0 := hSupport j x fun he => hj (hKey (he.symm.trans hi))
    rw [Finset.sum_eq_single i (fun j _ hj => hZero j hj) (fun h => (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single i (fun j _ hj => by simp only [hZero j hj,norm_zero,zero_pow (by decide : 2 ≠ 0)])
        (fun h => (h (Finset.mem_univ i)).elim)]
  · push Not at h
    simp only [hSupport _ x (h _),norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]

/-- A terminal quantum continuation can use every earlier source
record as control. Preserving their keys and the source phase guards
makes the measured acceptance the sum of terminal path acceptances. -/
theorem circuit_event_with_terminal (ss : List (NativeSourceRecordedStage n tape)) (a : Qubits tape) (ψ : QState n)
    (hReplay : ReplaysState ss a ψ)
    (hProtected : ss.Pairwise fun u v => ∀ l ∈ v.circuit, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.guard (Function.update x j b) = u.guard x)
    {Key : Type*} (key : Qubits tape → Key)
    (hDistinct : Function.Injective (fun p => key (outputs ss p a ψ).1))
    (W : Layered (n+tape)) (accept : Qubits (n+tape) → Bool)
    (hGuard : ∀ s ∈ ss, ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, s.guard (Function.update x j b) = s.guard x)
    (hKey : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, key (Function.update x j b ∘ packetWire n tape) = key (x ∘ packetWire n tape)) :
    (∑ x : Qubits (n+tape), if ss.all (fun s => s.guard x) && accept x then
      ‖runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W) (withPacket ψ a) x‖^2 else 0) =
      ∑ p : Path ss, let out := outputs ss p a ψ
        ∑ x, if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0 := by
  let H := stages ss
  let guard (x : Qubits (n+tape)) := ss.all (fun s => s.guard x)
  let read (x : Qubits (n+tape)) := key (x ∘ packetWire n tape)
  let out (p : Path ss) := outputs ss p a ψ
  let φ (p : Path ss) := withPacket (out p).2 (out p).1
  let θ (p : Path ss) := runLayered W (φ p)
  have hGuards : H.Pairwise fun u v => ∀ l ∈ v.1, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.2 (Function.update x j b) = u.2 x := by
    unfold H stages
    rw [List.pairwise_map]
    exact hProtected
  have hSource := sourceGuardedStages_deferred H hGuards (withPacket ψ a)
  rw [← guardedRun_fold,guardedRun_eq_statePaths ss a ψ hReplay] at hSource
  have hSource' : markedHistoryFiber guard true
      (runLayered (ss.flatMap NativeSourceRecordedStage.circuit) (withPacket ψ a)) = ∑ p, φ p := by
    simpa only [H,stages,List.all_map,List.flatMap_map,Function.comp_def] using hSource
  have hGuardAll (l : List (Instr (n+tape))) (hl : l ∈ W) (g : Instr (n+tape)) (hg : g ∈ l)
      (j : Fin (n+tape)) (hj : historyMixingWire g = some j) (x : Qubits (n+tape)) (b : Bool) :
      guard (Function.update x j b) = guard x := by
    unfold guard
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    exact forall_congr' fun s => forall_congr' fun hs => by rw [hGuard s hs l hl g hg j hj x b]
  have hRun : markedHistoryFiber guard true
      (runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W) (withPacket ψ a)) = ∑ p, θ p := by
    rw [show runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W) (withPacket ψ a) =
      runLayered W (runLayered (ss.flatMap NativeSourceRecordedStage.circuit) (withPacket ψ a)) from List.foldl_append ..,
      runLayered_historyFiber guard true W hGuardAll,hSource',← nativeCircuitLinear_apply,map_sum]
    simp only [nativeCircuitLinear_apply,θ]
  have hSupport (p : Path ss) (x : Qubits (n+tape)) (hx : read x ≠ key (out p).1) : θ p x = 0 := by
    let good (u : Qubits (n+tape)) := decide (read u = key (out p).1)
    have hInitial : markedHistoryFiber good true (φ p) = φ p := by
      funext u
      by_cases h : u ∘ packetWire n tape = (out p).1
      · simp [markedHistoryFiber,good,read,h]
      · simp [markedHistoryFiber,φ,withPacket,h]
    have hPreserve (l : List (Instr (n+tape))) (hl : l ∈ W) (g : Instr (n+tape)) (hg : g ∈ l)
        (j : Fin (n+tape)) (hj : historyMixingWire g = some j) (u : Qubits (n+tape)) (b : Bool) :
        good (Function.update u j b) = good u := by
      exact congrArg (fun v => decide (v = key (out p).1)) (hKey l hl g hg j hj u b)
    have hg := congrFun (runLayered_historyFiber good true W hPreserve (φ p)) x
    rw [hInitial] at hg
    simpa only [markedHistoryFiber,good,decide_eq_false hx,Bool.false_eq_true,if_false,θ] using hg.symm
  calc
    _ = ∑ x : Qubits (n+tape), if accept x then
        ‖markedHistoryFiber guard true (runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W)
          (withPacket ψ a)) x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change (if guard x && accept x then _ else 0) = _
      cases hg : guard x <;> cases accept x <;> simp [markedHistoryFiber,hg]
    _ = _ := by
      rw [hRun,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.sum_apply]
      rw [norm_sum_of_distinct_fibers read (fun p => key (out p).1) θ hDistinct hSupport x]
      cases accept x <;> simp [θ,φ,out]

end NativeSourceRecordedStage

end QSampVerif.HNTest.NativeLabel
