import Theorems.Lem_QSampVerif_NativeSourceTapeBellFinish
import Theorems.Lem_QSampVerif_NativeSourceTapePathSum

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- A protected classical test keeps the same value throughout the
quantum continuation on each raw branch of the Bell response. -/
private theorem nativeSourceTerminal_fiber {n tape : ℕ} (W : Layered (n+tape))
    (accept : Qubits (n+tape) → Bool) (q : Fin tape) (a : Qubits tape) (ψ : QState n)
    (hTape : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (packetWire n tape j)) :
    (∑ x, if x (packetWire n tape q) && accept x then ‖runLayered W (withPacket ψ a) x‖^2 else 0) =
      if a q then ∑ x, if accept x then ‖runLayered W (withPacket ψ a) x‖^2 else 0 else 0 := by
  let key (x : Qubits (n+tape)) := x (packetWire n tape q)
  have hKeep : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ x b, key (Function.update x j b) = key x := by
    intro l hl g hg j hj x b
    apply Function.update_of_ne
    exact fun h => hTape l hl g hg q (h ▸ hj)
  have hInit : markedHistoryFiber key (a q) (withPacket ψ a) = withPacket ψ a := by
    funext x
    by_cases hx : x ∘ packetWire n tape = a
    · have h : key x = a q := congrFun hx q
      simp [markedHistoryFiber,h]
    · simp [withPacket,hx,markedHistoryFiber]
  have h := runLayered_historyFiber key (a q) W hKeep (withPacket ψ a)
  rw [hInit] at h
  have hZero (x : Qubits (n+tape)) (hx : key x ≠ a q) : runLayered W (withPacket ψ a) x = 0 := by
    have hp := congrFun h x
    simpa only [markedHistoryFiber,if_neg hx] using hp.symm
  by_cases ha : a q
  · rw [if_pos ha]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hb : key x with
    | false =>
      rw [hZero x (by simp [hb,ha])]
      change (if key x && accept x then _ else 0) = _
      rw [hb]
      simp
    | true =>
      change (if key x && accept x then _ else 0) = _
      simp only [hb,Bool.true_and]
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro x _
    cases hb : key x with
    | false =>
      change (if key x && accept x then _ else 0) = _
      rw [hb]
      rfl
    | true =>
      rw [hZero x (by simp [hb,ha])]
      simp

/-- Copying the original Bell raw report and computing its genuine
score guard allows the remaining continuation to use the complete
unnormalized branch. The test and raw report survive that continuation. -/
theorem nativeSourceBellTerminalEvent {n tape r : ℕ}
    (C W : Layered (n+tape)) (accept : Qubits (n+tape) → Bool) (ok : Fin tape)
    (a : Qubits tape) (ψ : QState n) (write : Qubits r → Qubits tape) (hWrite : Function.Injective write)
    (ket : Qubits r → QState n) (condition : Qubits r → Bool)
    (hCircuit : runLayered C (withPacket ψ a) = ∑ raw, withPacket (ket raw) (write raw))
    (hAccept : ∀ raw, write raw ok = condition raw)
    (hTape : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (packetWire n tape j)) :
    (∑ x, if x (packetWire n tape ok) && accept x then ‖runLayered (C++W) (withPacket ψ a) x‖^2 else 0) =
      ∑ raw, if condition raw then
        ∑ x, if accept x then ‖runLayered W (withPacket (ket raw) (write raw)) x‖^2 else 0 else 0 := by
  let s : NativeSourceRecordedStage n tape := {
    Report := Qubits r
    finiteReport := inferInstance
    circuit := C
    guard := fun _ => true
    next := fun _ raw => write raw
    state := fun _ raw _ => ket raw }
  let event (x : Qubits (n+tape)) := x (packetWire n tape ok) && accept x
  have hReplay : NativeSourceRecordedStage.ReplaysState [s] a ψ := by
    refine ⟨?_,fun _ => trivial⟩
    change markedHistoryFiber (fun _ => true) true (runLayered C (withPacket ψ a)) =
      ∑ raw : Qubits r, withPacket (ket raw) (write raw)
    exact hCircuit
  have hDistinct : Function.Injective (fun p => (NativeSourceRecordedStage.outputs [s] p a ψ).1) := by
    intro u v h
    change Qubits r × Unit at u v
    exact Prod.ext (hWrite h) (Subsingleton.elim (α := Unit) _ _)
  have hKey (l : List (Instr (n+tape))) (hl : l ∈ W) (g : Instr (n+tape)) (hg : g ∈ l)
      (j : Fin (n+tape)) (hj : historyMixingWire g = some j) (x : Qubits (n+tape)) (b : Bool) :
      Function.update x j b ∘ packetWire n tape = x ∘ packetWire n tape := by
    funext q
    apply Function.update_of_ne
    exact fun h => hTape l hl g hg q (h ▸ hj)
  have h := NativeSourceRecordedStage.circuit_event_with_terminal [s] a ψ hReplay (by simp)
    id hDistinct W event (fun s hs => (List.mem_singleton.mp hs) ▸ fun _ _ _ _ _ _ _ _ => rfl) hKey
  change (∑ x, if [s].all (fun u => u.guard x) && event x then
    ‖runLayered (([s].flatMap NativeSourceRecordedStage.circuit) ++ W) (withPacket ψ a) x‖^2 else 0) = _ at h
  rw [show [s].flatMap NativeSourceRecordedStage.circuit = C by simp [s]] at h
  simp only [show ∀ x, ([s].all (fun u => u.guard x) && event x) = event x by simp [s]] at h
  change (∑ x, if event x then ‖runLayered (C++W) (withPacket ψ a) x‖^2 else 0) = _
  rw [h]
  change (∑ raw : (Qubits r × Unit), ∑ x,
    if event x then ‖runLayered W (withPacket (ket raw.1) (write raw.1)) x‖^2 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  refine Finset.sum_congr rfl fun raw _ => ?_
  have hBranch := nativeSourceTerminal_fiber W accept ok (write raw) (ket raw) hTape
  rw [hAccept raw] at hBranch
  exact hBranch

end QSampVerif.HNTest.NativeLabel
