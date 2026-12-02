import Theorems.Lem_QSampVerif_NativePacketCircuit
import Theorems.Lem_QSampVerif_NativeClassicalFiber

set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

private def distinctReport {n : ℕ} (w : List (Fin n)) (h : w.Nodup) : Fin w.length ↪ Fin n :=
  ⟨w.get, (List.nodup_iff_injective_get.mp h)⟩

private theorem loadMask_at {n : ℕ} (w : List (Fin n)) (h : w.Nodup) (m : Str) (i : Fin w.length) :
    xmask w m (w.get i) = m.getD i.val false := by
  apply Bool.eq_iff_iff.mpr
  simp only [xmask, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, he, hj⟩
    have hij := (distinctReport w h).injective he
    simpa only [hij] using hj
  · exact fun hi => ⟨i, rfl, hi⟩

private theorem loadMask_off {n : ℕ} (w : List (Fin n)) (m : Str) (i : Fin n)
    (h : ¬∃ j, w.get j = i) : xmask w m i = false := by
  have hOff (j : Fin w.length) : w.get j ≠ i := fun he => h ⟨j, he⟩
  simp [xmask]
  exact fun j he => (hOff j he).elim

def transferLayout {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j) :
    NativeWireGather.Layout m w.length w.length where
  input := result
  output := (distinctReport w h).trans core
  disjoint := fun i j => hd i (w.get j)
  route := some

/-- Transfer the reconstructed packet into the original prover first-round input wires.
The source register is disjoint, so it can be retained without affecting quantum data. -/
def transfer {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j) : Layered m :=
  NativeWireGather.circuit (transferLayout w h core result hd)

theorem transfer_valid {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j) :
    ∀ l ∈ transfer w h core result hd, LayerOk l := NativeWireGather.circuit_valid _

theorem transfer_numInstr_le {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j) :
    numInstr (transfer w h core result hd) ≤ w.length := NativeWireGather.circuit_numInstr_le _

/-- A fixed value on the packet bank makes the physical CNOT transfer
identical to `loadX` on prover data, with arbitrary spectator amplitudes. -/
theorem transfer_run {n m : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (core : Fin n ↪ Fin m) (result : Fin w.length ↪ Fin m) (hd : ∀ i j, result i ≠ core j)
    (msg : Str) (ψ : QState m) (x : Qubits m) (hx : ∀ i, x (result i) = msg.getD i.val false) :
    runLayered (transfer w h core result hd) ψ x =
      loadX w msg (fun y => ψ (Steane.replaceBits core x y)) (x ∘ core) := by
  let L := transferLayout w h core result hd
  rw [transfer, NativeWireGather.run_circuit]
  unfold loadX
  apply congrArg ψ
  funext j
  by_cases hj : ∃ k, core k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    by_cases hk : ∃ i, w.get i = k
    · obtain ⟨i, rfl⟩ := hk
      change NativeWireGather.gatherBasis L x (L.output i) = xor (x (core (w.get i))) (xmask w msg (w.get i))
      rw [NativeWireGather.gatherBasis_output, loadMask_at w h msg i]
      exact congrArg (xor (x (core (w.get i)))) (hx i)
    · rw [NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨i, he⟩ => hk ⟨i, core.injective he⟩),
        loadMask_off w msg k hk, Bool.xor_false]
      rfl
  · rw [Steane.replaceBits_outside _ _ _ _ hj,
      NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨i, he⟩ => hj ⟨w.get i, he⟩)]

end QSampVerif.NativePacket
