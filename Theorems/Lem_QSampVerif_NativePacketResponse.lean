import Theorems.Lem_QSampVerif_NativePacketTransfer

set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire)
open scoped Classical

def coreWire (n packet : ℕ) : Fin n ↪ Fin (n + packet) := Fin.castAddEmb _

def packetWire (n packet : ℕ) : Fin packet ↪ Fin (n + packet) := Fin.natAddEmb _

private theorem disjoint (n packet : ℕ) (i : Fin n) (j : Fin packet) :
    packetWire n packet j ≠ coreWire n packet i := by
  intro h
  have hi := i.isLt
  have he := congrArg Fin.val h
  change n + j.val = i.val at he
  omega

/-- An external classical register in a fixed assignment, tensored with an
arbitrary data state. Its wires do not participate in the first prover response. -/
noncomputable def withPacket {n packet : ℕ} (ψ : QState n) (a : Qubits packet) : QState (n + packet) :=
  fun x => if x ∘ packetWire n packet = a then ψ (x ∘ coreWire n packet) else 0

private theorem packetFiber {n packet : ℕ} (ψ : QState n) (a : Qubits packet) (x : Qubits (n + packet))
    (y : Qubits n) : withPacket ψ a (Steane.replaceBits (coreWire n packet) x y) =
      if x ∘ packetWire n packet = a then ψ y else 0 := by
  have hCore : Steane.replaceBits (coreWire n packet) x y ∘ coreWire n packet = y :=
    funext (Steane.replaceBits_inside _ _ _)
  have hPacket : Steane.replaceBits (coreWire n packet) x y ∘ packetWire n packet = x ∘ packetWire n packet := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, he⟩ => disjoint n packet i j he.symm)
  simp only [withPacket, hCore, hPacket]

theorem withPacket_embed {n packet : ℕ} (p : Layered n) (ψ : QState n) (a : Qubits packet) :
    runLayered (Steane.embedCircuit (coreWire n packet) p) (withPacket ψ a) = withPacket (runLayered p ψ) a := by
  funext x
  rw [Steane.runEmbedded_apply]
  have hf : (fun y => withPacket ψ a (Steane.replaceBits (coreWire n packet) x y)) =
      (if x ∘ packetWire n packet = a then ψ else 0) := by
    funext y
    rw [packetFiber]
    split <;> rfl
  rw [hf]
  unfold withPacket
  by_cases h : x ∘ packetWire n packet = a
  · simp only [if_pos h]
  · simp only [if_neg h]
    exact congrFun (Steane.runLayered_zero p) _

theorem withPacket_compute {n packet : ℕ} (p : Layered packet) (a b : Qubits packet)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b) (ψ : QState n) :
    runLayered (Steane.embedCircuit (packetWire n packet) p) (withPacket ψ a) = withPacket ψ b := by
  rw [Steane.runEmbedded_classicalFiber _ _ _ _ hp _ (fun x hx => by simp [withPacket, hx])]
  funext x
  have hPacket : Steane.replaceBits (packetWire n packet) x a ∘ packetWire n packet = a :=
    funext (Steane.replaceBits_inside _ _ _)
  have hCore : Steane.replaceBits (packetWire n packet) x a ∘ coreWire n packet = x ∘ coreWire n packet := by
    funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, he⟩ => disjoint n packet i j he)
  simp only [withPacket, hPacket, hCore, if_true]

private def splitPacket (n packet : ℕ) : Qubits (n + packet) ≃ Qubits n × Qubits packet :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

/-- Adding a fixed basis register leaves every event on the original data unchanged. -/
theorem withPacket_event {n packet : ℕ} (ψ : QState n) (a : Qubits packet) (event : Qubits n → Bool) :
    (∑ x : Qubits (n + packet), if event (x ∘ coreWire n packet) then ‖withPacket ψ a x‖ ^ 2 else 0) =
      ∑ y : Qubits n, if event y then ‖ψ y‖ ^ 2 else 0 := by
  rw [Fintype.sum_equiv (splitPacket n packet) _
    (fun z => if event z.1 then ‖if z.2 = a then ψ z.1 else (0 : ℂ)‖ ^ 2 else 0)
    (by intro x; rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : event y
  · simp only [if_pos h]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · simp [h]

theorem withPacket_zero (n packet : ℕ) :
    withPacket (zeroState n) (fun _ : Fin packet => false) = zeroState (n + packet) := by
  funext x
  have h : x = (fun _ => false) ↔
      (x ∘ coreWire n packet = fun _ => false) ∧ (x ∘ packetWire n packet = fun _ => false) := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨hl, hr⟩
      funext i
      exact Fin.addCases (motive := fun i => x i = false) (congrFun hl) (congrFun hr) i
  by_cases hc : x ∘ coreWire n packet = (fun _ => false) <;>
    by_cases hp : x ∘ packetWire n packet = (fun _ => false) <;> simp [withPacket, zeroState, h, hc, hp]

theorem withPacket_transfer {n packet : ℕ} (w : List (Fin n)) (h : w.Nodup)
    (result : Fin w.length ↪ Fin packet) (msg : Str) (ψ : QState n) (a : Qubits packet)
    (ha : ∀ i, a (result i) = msg.getD i.val false) :
    runLayered (transfer w h (coreWire n packet) (result.trans (packetWire n packet))
      (fun i j => disjoint n packet j (result i))) (withPacket ψ a) = withPacket (loadX w msg ψ) a := by
  funext x
  let e := result.trans (packetWire n packet)
  have he (i : Fin w.length) (j : Fin n) : e i ≠ coreWire n packet j := disjoint n packet j (result i)
  change runLayered (transfer w h (coreWire n packet) e he) (withPacket ψ a) x = _
  by_cases hx : x ∘ packetWire n packet = a
  · have hx' (i : Fin w.length) : x (e i) = msg.getD i.val false :=
      (congrFun hx (result i)).trans (ha i)
    rw [transfer_run w h (coreWire n packet) e he msg (withPacket ψ a) x hx']
    have hf : (fun y => withPacket ψ a (Steane.replaceBits (coreWire n packet) x y)) = ψ := by
      funext y
      rw [packetFiber, if_pos hx]
    rw [hf]
    simp only [withPacket, if_pos hx]
  · let L := transferLayout w h (coreWire n packet) e he
    have hPreserve : NativeWireGather.gatherBasis L x ∘ packetWire n packet = x ∘ packetWire n packet := by
      funext j
      exact NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨i, he⟩ => disjoint n packet (w.get i) j he.symm)
    change runLayered (NativeWireGather.circuit L) (withPacket ψ a) x = _
    rw [NativeWireGather.run_circuit]
    simp only [withPacket, hPreserve, if_neg hx]

private theorem layered_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

/-- Reconstruct the native input and execute the original prover circuit.
The packet and its classical scratch occupy a separate bank throughout. -/
def response {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup) (keyCap cipherCap : ℕ) :
    Layered (n + width keyCap cipherCap first.inW.length) :=
  let m := width keyCap cipherCap first.inW.length
  let O := outputWire keyCap cipherCap first.inW.length
  Steane.embedCircuit (packetWire n m) (circuit keyCap cipherCap first.inW.length) ++
    transfer first.inW hIn (coreWire n m) (O.trans (packetWire n m)) (fun i j => disjoint n m j (O i)) ++
    Steane.embedCircuit (coreWire n m) first.circ

theorem response_numInstr_le {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup) (keyCap cipherCap : ℕ) :
    numInstr (response first hIn keyCap cipherCap) ≤
      (keyCap + 1) * (cipherCap + 1) * (first.inW.length * 1902058) + first.inW.length + numInstr first.circ := by
  let m := width keyCap cipherCap first.inW.length
  let o := outputWire keyCap cipherCap first.inW.length
  have hMove := transfer_numInstr_le first.inW hIn (coreWire n m) (o.trans (packetWire n m))
    (fun i j => disjoint n m j (o i))
  have hCircuit := circuit_numInstr_le keyCap cipherCap first.inW.length
  have hApp {d : ℕ} (u v : Layered d) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  simp only [response, hApp, NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (Nat.add_le_add hCircuit hMove) le_rfl

theorem response_run {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup) {keyCap cipherCap : ℕ}
    (ψ : QState n) (ek ct : Str) (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap)
    (x : Qubits (width keyCap cipherCap first.inW.length))
    (hInput : x ∘ inputWire keyCap cipherCap first.inW.length = inputWord keyCap cipherCap ek ct)
    (hRecords : ∀ i j, x ((Fin.natAddEmb (inputs keyCap cipherCap))
      (recordWire first.inW.length first.inW.length 5 i j)) = false)
    (hClean : ¬NativeProgramInterpreter.dirty (x ∘ Fin.natAddEmb (inputs keyCap cipherCap)))
    (hZero : ∀ i, x (outputWire keyCap cipherCap first.inW.length i) = false) :
    let bank := Steane.replaceBits (outputWire keyCap cipherCap first.inW.length) x
      (fun i => (padEnc (tup [ek, ct])).getD i.val false)
    runLayered (response first hIn keyCap cipherCap) (withPacket ψ x) =
      withPacket (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ)) bank := by
  dsimp only [response]
  rw [layered_append, layered_append]
  have hc := run_basis hs ht x hInput hRecords hClean
  simp only [hZero, Bool.false_xor] at hc
  rw [withPacket_compute _ _ _ hc, withPacket_transfer _ _ _ (padEnc (tup [ek, ct])) _ _
    (fun i => Steane.replaceBits_inside _ _ _ i), withPacket_embed]

end QSampVerif.NativePacket
