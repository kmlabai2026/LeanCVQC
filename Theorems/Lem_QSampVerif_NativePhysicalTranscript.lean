import Theorems.Lem_QSampVerif_NativeFixedTranscript
import Theorems.Lem_QSampVerif_NativeBlankRegister
import Theorems.Lem_QSampVerif_NativeResponse
import Theorems.Lem_QSampVerif_NativeFirstSuccessEffects

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix
open NativePacket (coreWire packetWire withPacket)

private theorem packet_ne_core (n r : ℕ) (i : Fin r) (j : Fin n) :
    packetWire n r i ≠ coreWire n r j := by
  intro he
  have hv := congrArg Fin.val he
  change n + i.val = j.val at hv
  have hj := j.isLt
  omega

private def reportLayout {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n)) :
    NativeWireGather.Layout (m + out.length) n out.length where
  input := data.trans (coreWire m out.length)
  output := packetWire m out.length
  disjoint := fun i j => (packet_ne_core m out.length j (data i)).symm
  route := fun j => some (out.get j)

/-- Copy the original measured wires into a separate raw-report bank.
Repeated measured wires are copied to separate report positions. -/
def copyReport {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n)) : Layered (m + out.length) :=
  NativeWireGather.circuit (reportLayout data out)

theorem copyReport_numInstr_le {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n)) :
    numInstr (copyReport data out) ≤ out.length := NativeWireGather.circuit_numInstr_le _

/-- The copy operation acts as the original computational-basis projection
on each report fiber, with arbitrary amplitudes on every spectator wire. -/
theorem copyReport_withPacket {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n))
    (ψ : QState m) (x : Qubits (m + out.length)) :
    runLayered (copyReport data out) (withPacket ψ (fun _ => false)) x =
      if ∀ j : Fin out.length,
        (x ∘ coreWire m out.length) (data (out.get j)) = (x ∘ packetWire m out.length) j
      then ψ (x ∘ coreWire m out.length) else 0 := by
  let L := reportLayout data out
  let y := NativeWireGather.gatherBasis L x
  rw [copyReport, NativeWireGather.run_circuit]
  change withPacket ψ (fun _ => false) y = _
  have hCore : y ∘ coreWire m out.length = x ∘ coreWire m out.length := by
    funext j
    exact NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨a, h⟩ => packet_ne_core m out.length a j h)
  have hReport : y ∘ packetWire m out.length = (fun _ => false) ↔
      ∀ j : Fin out.length,
        (x ∘ coreWire m out.length) (data (out.get j)) = (x ∘ packetWire m out.length) j := by
    have hBit (j : Fin out.length) :
        y (packetWire m out.length j) =
          xor (x (packetWire m out.length j)) ((x ∘ coreWire m out.length) (data (out.get j))) :=
      NativeWireGather.gatherBasis_output L x j
    have hXor (a b : Bool) : xor a b = false ↔ b = a := by cases a <;> cases b <;> decide
    constructor
    · intro h j
      exact (hXor _ _).mp ((hBit j).symm.trans (congrFun h j))
    · intro h
      funext j
      exact (hBit j).trans ((hXor _ _).mpr (h j))
  simp only [NativePacket.withPacket, hCore, hReport]

/-- Each raw-report fiber is the original projected quantum amplitude,
with all other scratch still in its zero-initialized embedding. -/
theorem copyReport_fiber {n m : ℕ} (data : Fin n ↪ Fin m) (out : List (Fin n))
    (ψ : QState n) (x : Qubits (m + out.length)) :
    runLayered (copyReport data out) (Steane.onRegister (data.trans (coreWire m out.length)) ψ) x =
      Steane.onRegister data (project out (x ∘ packetWire m out.length) ψ) (x ∘ coreWire m out.length) := by
  rw [← Steane.onRegister_comp, ← Steane.withPacket_zero_onRegister, copyReport_withPacket]
  by_cases h : ∀ j : Fin out.length,
      (x ∘ coreWire m out.length) (data (out.get j)) = (x ∘ packetWire m out.length) j
  · have h' : ∀ j : Fin out.length,
        ((x ∘ coreWire m out.length) ∘ data) (out.get j) = (x ∘ packetWire m out.length) j := h
    simp only [Steane.onRegister, project, if_pos h, if_pos h']
  · have h' : ¬ ∀ j : Fin out.length,
        ((x ∘ coreWire m out.length) ∘ data) (out.get j) = (x ∘ packetWire m out.length) j := h
    simp only [Steane.onRegister, project, if_neg h, if_neg h', ite_self]


private def reportList {n : ℕ} : Option (RoundStep n) → List (Fin n)
  | none => []
  | some s => s.outW

private def responseWord {n : ℕ} (m : Str) : Option (RoundStep n) → Layered n
  | none => []
  | some s => s.nativeResponse m

private def replyEquiv {n : ℕ} (s : Option (RoundStep n)) : Qubits (reportList s).length ≃ Outcome s := by
  cases s with
  | none =>
    exact ⟨fun _ => (), fun _ i => i.elim0, fun x => funext fun i => i.elim0, fun u => by cases u; rfl⟩
  | some s => exact Equiv.refl _

private theorem responseWord_project {n : ℕ} (s : Option (RoundStep n)) (m : Str) (ψ : QState n)
    (a : Qubits (reportList s).length) :
    project (reportList s) a (runLayered (responseWord m s) ψ) = response s m ψ (replyEquiv s a) := by
  cases s with
  | none => funext x; simp [responseWord, reportList, project, response, runLayered]
  | some s =>
    change project s.outW a (runLayered (s.nativeResponse m) ψ) =
      project s.outW a (runLayered s.circ (loadX s.inW (padEnc m) ψ))
    rw [s.nativeResponse_run, s.responseMatrix_mulVec]

private theorem append_run {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private def recordRound {n m : ℕ} (s : Option (RoundStep n)) (msg : Str)
    (data : Fin n ↪ Fin m) (tail : Layered m) : Layered (m + (reportList s).length) :=
  let r := (reportList s).length
  Steane.embedCircuit (data.trans (coreWire m r)) (responseWord msg s) ++
    copyReport data (reportList s) ++
    Steane.embedCircuit (coreWire m r) tail

private theorem recordRound_fiber {n m : ℕ} (s : Option (RoundStep n)) (msg : Str)
    (data : Fin n ↪ Fin m) (tail : Layered m) (ψ : QState n) (x : Qubits (m + (reportList s).length)) :
    let r := (reportList s).length
    runLayered (recordRound s msg data tail)
      (Steane.onRegister (data.trans (coreWire m r)) ψ) x =
    runLayered tail
      (Steane.onRegister data (response s msg ψ (replyEquiv s (x ∘ packetWire m r))))
        (x ∘ coreWire m r) := by
  let r := (reportList s).length
  let core := coreWire m r
  let record := packetWire m r
  let φ := runLayered (responseWord msg s) ψ
  dsimp only [recordRound]
  rw [append_run, append_run, Steane.run_onRegister, Steane.runEmbedded_apply]
  have hFiber :
      (fun y => runLayered (copyReport data (reportList s)) (Steane.onRegister (data.trans core) φ)
        (Steane.replaceBits core x y)) =
        Steane.onRegister data (response s msg ψ (replyEquiv s (x ∘ record))) := by
    funext y
    rw [copyReport_fiber]
    have hCore : Steane.replaceBits core x y ∘ core = y := funext (Steane.replaceBits_inside _ _ _)
    have hPacket : Steane.replaceBits core x y ∘ record = x ∘ record := by
      funext j
      exact Steane.replaceBits_outside _ _ _ _
        (fun ⟨i, hi⟩ => packet_ne_core m r j i hi.symm)
    change Steane.onRegister data
        (project (reportList s) (Steane.replaceBits core x y ∘ record) φ) (Steane.replaceBits core x y ∘ core) = _
    rw [hCore, hPacket, responseWord_project s msg ψ]
  exact congrArg (fun input => runLayered tail input (x ∘ core)) hFiber

/-- The quantum transcript recorder keeps only the original data and the
exact number of raw report bits in the requested round prefix. -/
def coherentWidth (P : Prover) : ℕ → ℕ → ℕ
  | _, 0 => P.n
  | i, k + 1 => coherentWidth P (i + 1) k + (reportList P.steps[i]?).length

def coherentDataWire (P : Prover) : (i k : ℕ) → Fin P.n ↪ Fin (coherentWidth P i k)
  | _, 0 => Function.Embedding.refl _
  | i, k + 1 => (coherentDataWire P (i + 1) k).trans
      (coreWire (coherentWidth P (i + 1) k) (reportList P.steps[i]?).length)

/-- An exact ordered transcript recording circuit for a fixed message tape. -/
def coherentCircuit (P : Prover) (message : ℕ → Str) : (i k : ℕ) → Layered (coherentWidth P i k)
  | _, 0 => []
  | i, k + 1 => recordRound P.steps[i]? (message i) (coherentDataWire P (i + 1) k)
      (coherentCircuit P message (i + 1) k)

def coherentPath (P : Prover) : (i k : ℕ) → Qubits (coherentWidth P i k) → Path P i k
  | _, 0, _ => ()
  | i, k + 1, x =>
    let m := coherentWidth P (i + 1) k
    let r := (reportList P.steps[i]?).length
    (replyEquiv P.steps[i]? (x ∘ packetWire m r),
      coherentPath P (i + 1) k (x ∘ coreWire m r))

/-- Each coherent native report fiber is exactly the corresponding
unnormalized branch of the quantum interaction. -/
theorem coherentCircuit_fiber (P : Prover) (message : ℕ → Str) (i k : ℕ) (ψ : QState P.n)
    (x : Qubits (coherentWidth P i k)) :
    runLayered (coherentCircuit P message i k) (Steane.onRegister (coherentDataWire P i k) ψ) x =
      pathState P message i k (coherentPath P i k x) ψ (x ∘ coherentDataWire P i k) := by
  induction k generalizing i ψ with
  | zero =>
    change Steane.onRegister (Function.Embedding.refl _) ψ x = ψ x
    have h : Steane.outsideZero (Function.Embedding.refl (Fin P.n)) x :=
      fun a ha => (ha ⟨a, rfl⟩).elim
    simp only [Steane.onRegister, if_pos h]
    rfl
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (reportList P.steps[i]?).length
    let core := coreWire m r
    let packet := packetWire m r
    let data := coherentDataWire P (i + 1) k
    let tail := coherentCircuit P message (i + 1) k
    let φ := response P.steps[i]? (message i) ψ (replyEquiv P.steps[i]? (x ∘ packet))
    change runLayered (recordRound P.steps[i]? (message i) data tail)
      (Steane.onRegister (data.trans core) ψ) x =
      pathState P message (i + 1) k (coherentPath P (i + 1) k (x ∘ core)) φ ((x ∘ core) ∘ data)
    exact (recordRound_fiber P.steps[i]? (message i) data tail ψ x).trans (ih _ _ _)

private def splitPacket (m r : ℕ) : Qubits (m + r) ≃ Qubits m × Qubits r :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

private def unitPrefix (α : Type) : α ≃ Unit × α where
  toFun := fun x => ((), x)
  invFun := Prod.snd
  left_inv := fun _ => rfl
  right_inv := fun ⟨(), _⟩ => rfl

private def rotatePrefix (α β γ : Type) : (α × β) × γ ≃ (γ × α) × β where
  toFun := fun x => ((x.2, x.1.1), x.1.2)
  invFun := fun x => ((x.1.2, x.2), x.1.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The ambient recorder basis splits into the original ordered report path
and the prover's remaining data. -/
def coherentBasisEquiv (P : Prover) : (i k : ℕ) → Qubits (coherentWidth P i k) ≃ Path P i k × Qubits P.n
  | _, 0 => unitPrefix _
  | i, k + 1 =>
    (splitPacket _ _).trans
      ((Equiv.prodCongr (coherentBasisEquiv P (i + 1) k) (replyEquiv P.steps[i]?)).trans (rotatePrefix _ _ _))

theorem coherentBasisEquiv_apply (P : Prover) (i k : ℕ) (x : Qubits (coherentWidth P i k)) :
    coherentBasisEquiv P i k x = (coherentPath P i k x, x ∘ coherentDataWire P i k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (reportList P.steps[i]?).length
    let core := coreWire m r
    let packet := packetWire m r
    let a := replyEquiv P.steps[i]? (x ∘ packet)
    change ((a, (coherentBasisEquiv P (i + 1) k (x ∘ core)).1),
      (coherentBasisEquiv P (i + 1) k (x ∘ core)).2) =
      ((a, coherentPath P (i + 1) k (x ∘ core)), (x ∘ core) ∘ coherentDataWire P (i + 1) k)
    rw [ih]

/-- A predicate of the coherently recorded reports has exactly the original
projected-path Born probability. -/
theorem coherentCircuit_event (P : Prover) (message : ℕ → Str) (i k : ℕ) (ψ : QState P.n)
    (event : Transcript → Bool) :
    (∑ x : Qubits (coherentWidth P i k), if event (pathTranscript P message i k (coherentPath P i k x)) then
      ‖runLayered (coherentCircuit P message i k) (Steane.onRegister (coherentDataWire P i k) ψ) x‖ ^ 2 else 0) =
    ∑ path : Path P i k, if event (pathTranscript P message i k path) then
      bornWeight (pathState P message i k path ψ) else 0 := by
  simp only [coherentCircuit_fiber]
  rw [Fintype.sum_equiv (coherentBasisEquiv P i k) _
    (fun z => if event (pathTranscript P message i k z.1) then
      ‖pathState P message i k z.1 ψ z.2‖ ^ 2 else 0)
    (by intro x; rw [coherentBasisEquiv_apply]), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro path _
  by_cases h : event (pathTranscript P message i k path) <;> simp [bornWeight, h]

private def responseCost {n : ℕ} : Option (RoundStep n) → ℕ
  | none => 0
  | some s => n + numInstr s.circ + s.outW.length

/-- A cost bound for compiling fixed-round messages, including the native
mask for the original possibly repeated input wires. -/
def coherentCost (P : Prover) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, k + 1 => responseCost P.steps[i]? + coherentCost P (i + 1) k

private theorem responseWord_cost {n : ℕ} (s : Option (RoundStep n)) (message : Str) :
    numInstr (responseWord message s) + (reportList s).length ≤ responseCost s := by
  cases s with
  | none => simp [responseWord, reportList, responseCost, numInstr]
  | some s => exact Nat.add_le_add_right (s.nativeResponse_numInstr_le message) _

private theorem numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

theorem coherentCircuit_numInstr_le (P : Prover) (message : ℕ → Str) (i k : ℕ) :
    numInstr (coherentCircuit P message i k) ≤ coherentCost P i k := by
  induction k generalizing i with
  | zero => simp [coherentCircuit, coherentCost, numInstr]
  | succ k ih =>
    let s := P.steps[i]?
    let data := coherentDataWire P (i + 1) k
    let tail := coherentCircuit P message (i + 1) k
    change numInstr (recordRound s (message i) data tail) ≤ _
    simp only [recordRound, numInstr_append, NativeRoutedLookup.embedCircuit_numInstr, coherentCost]
    have h := (Nat.add_le_add_left (copyReport_numInstr_le data (reportList s)) (numInstr (responseWord (message i) s))).trans
      (responseWord_cost s (message i))
    exact Nat.add_le_add h (ih (i + 1))

private theorem responseWord_valid {n : ℕ} (s : Option (RoundStep n)) (message : Str) :
    ∀ l ∈ responseWord message s, LayerOk l := by
  cases s with
  | none => simp [responseWord]
  | some s => exact s.nativeResponse_layerOk message

theorem coherentCircuit_valid (P : Prover) (message : ℕ → Str) (i k : ℕ) :
    ∀ l ∈ coherentCircuit P message i k, LayerOk l := by
  induction k generalizing i with
  | zero => simp [coherentCircuit]
  | succ k ih =>
    let s := P.steps[i]?
    let data := coherentDataWire P (i + 1) k
    let tail := coherentCircuit P message (i + 1) k
    change ∀ l ∈ recordRound s (message i) data tail, LayerOk l
    intro l hl
    simp only [recordRound, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (responseWord_valid s (message i)) _ hl
    · exact NativeWireGather.circuit_valid (reportLayout data (reportList s)) _ hl
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (ih (i + 1)) _ hl

private theorem stepCost_le_size (P : Prover) (s : RoundStep P.n) (h : s ∈ P.steps) :
    numInstr s.circ + s.outW.length ≤ P.size := by
  let cost : RoundStep P.n → ℕ := fun t => t.inW.length + numInstr t.circ + t.outW.length
  have hs : cost s ≤ (P.steps.map cost).sum := List.le_sum_of_mem (List.mem_map_of_mem h)
  change numInstr s.circ + s.outW.length ≤ P.n + (P.steps.map cost).sum
  dsimp only [cost] at hs ⊢
  omega

private theorem reportList_length_le_size (P : Prover) (i : ℕ) :
    (reportList P.steps[i]?).length ≤ P.size := by
  cases h : P.steps[i]? with
  | none => simp [reportList]
  | some s =>
    have hStep := stepCost_le_size P s (List.mem_of_getElem? h)
    simpa only [reportList] using (Nat.le_add_left s.outW.length (numInstr s.circ)).trans hStep

theorem coherentWidth_le (P : Prover) (i k : ℕ) :
    coherentWidth P i k ≤ P.n + k * P.size := by
  induction k generalizing i with
  | zero => simp [coherentWidth]
  | succ k ih =>
    rw [coherentWidth, Nat.succ_mul]
    exact (Nat.add_le_add (ih (i + 1)) (reportList_length_le_size P i)).trans_eq (by omega)

private theorem responseCost_le (P : Prover) (i : ℕ) :
    responseCost P.steps[i]? ≤ P.n + P.size := by
  cases h : P.steps[i]? with
  | none => simp [responseCost]
  | some s =>
    have hStep := stepCost_le_size P s (List.mem_of_getElem? h)
    change P.n + numInstr s.circ + s.outW.length ≤ P.n + P.size
    omega

theorem coherentCost_le (P : Prover) (i k : ℕ) :
    coherentCost P i k ≤ k * (P.n + P.size) := by
  induction k generalizing i with
  | zero => simp [coherentCost]
  | succ k ih =>
    rw [coherentCost, Nat.succ_mul]
    exact (Nat.add_le_add (responseCost_le P i) (ih (i + 1))).trans_eq (Nat.add_comm _ _)

private theorem replaceBits_trans_restrict {n m l : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin l)
    (x : Qubits l) (v : Qubits n) :
    Steane.replaceBits (e.trans f) x v ∘ f = Steane.replaceBits e (x ∘ f) v := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    exact (Steane.replaceBits_inside (e.trans f) x v i).trans
      (Steane.replaceBits_inside e (x ∘ f) v i).symm
  · have h' : f j ∉ Set.range (e.trans f) := by
      rintro ⟨i, hi⟩
      exact h ⟨i, f.injective hi⟩
    exact (Steane.replaceBits_outside (e.trans f) x v (f j) h').trans
      (Steane.replaceBits_outside e (x ∘ f) v j h).symm

theorem coherentPath_replaceData (P : Prover) (i k : ℕ)
    (x : Qubits (coherentWidth P i k)) (v : Qubits P.n) :
    coherentPath P i k (Steane.replaceBits (coherentDataWire P i k) x v) = coherentPath P i k x := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (reportList P.steps[i]?).length
    let data := coherentDataWire P (i + 1) k
    let core := coreWire m r
    let packet := packetWire m r
    let y := Steane.replaceBits (data.trans core) x v
    have hPacket : y ∘ packet = x ∘ packet := by
      funext j
      exact Steane.replaceBits_outside (data.trans core) x v (packet j)
        (fun ⟨a, ha⟩ => packet_ne_core m r j (data a) ha.symm)
    have hCore : y ∘ core = Steane.replaceBits data (x ∘ core) v :=
      replaceBits_trans_restrict data core x v
    change (replyEquiv P.steps[i]? (y ∘ packet), coherentPath P (i + 1) k (y ∘ core)) =
      (replyEquiv P.steps[i]? (x ∘ packet), coherentPath P (i + 1) k (x ∘ core))
    rw [hPacket, hCore, ih]

/-- The unnormalized payload selected by any transcript event agrees on
every operator expectation with the corresponding projected interaction.
The report registers persist when the embedded operator acts on the payload. -/
theorem coherentCircuit_effect (P : Prover) (message : ℕ → Str) (i k : ℕ) (ψ : QState P.n)
    (event : Transcript → Bool) (M : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let out := runLayered (coherentCircuit P message i k) (Steane.onRegister (coherentDataWire P i k) ψ)
    (∑ x : Qubits (coherentWidth P i k), if event (pathTranscript P message i k (coherentPath P i k x)) then
      star (out x) * (embedOp M (coherentDataWire P i k) *ᵥ out) x else 0) =
    ∑ path : Path P i k, if event (pathTranscript P message i k path) then
      ∑ y : Qubits P.n, star (pathState P message i k path ψ y) *
        (M *ᵥ pathState P message i k path ψ) y else 0 := by
  let out := runLayered (coherentCircuit P message i k) (Steane.onRegister (coherentDataWire P i k) ψ)
  let data := coherentDataWire P i k
  let branch := fun p => pathState P message i k p ψ
  let value := fun z : Path P i k × Qubits P.n =>
    if event (pathTranscript P message i k z.1) then star (branch z.1 z.2) * (M *ᵥ branch z.1) z.2 else 0
  have hFiber (x : Qubits (coherentWidth P i k)) : out x = branch (coherentPath P i k x) (x ∘ data) :=
    coherentCircuit_fiber P message i k ψ x
  dsimp only
  trans ∑ z : Path P i k × Qubits P.n, value z
  · refine Fintype.sum_equiv (coherentBasisEquiv P i k) _ _ (fun x => ?_)
    rw [coherentBasisEquiv_apply]
    change (if event (pathTranscript P message i k (coherentPath P i k x)) then
      star (out x) * (embedOp M data *ᵥ out) x else 0) = _
    simp only [value, hFiber, NativeFirstSuccess.embedOp_mulVec_fiber]
    congr 3
    funext v
    rw [coherentPath_replaceData]
    rw [show Steane.replaceBits data x v ∘ data = v from funext (Steane.replaceBits_inside data x v)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : event (pathTranscript P message i k p) <;> simp [value, branch, h]


/-- The physical report wires in chronological order. Their order and lengths
are exactly the original prover's report list, also for missing rounds. -/
def coherentReportWires (P : Prover) : (i k : ℕ) → List (List (Fin (coherentWidth P i k)))
  | _, 0 => []
  | i, k + 1 =>
    let m := coherentWidth P (i + 1) k
    let r := (reportList P.steps[i]?).length
    List.ofFn (packetWire m r : Fin r → Fin (m + r)) ::
      (coherentReportWires P (i + 1) k).map (fun row => row.map (coreWire m r))

private theorem replyEquiv_raw {n : ℕ} (s : Option (RoundStep n)) (a : Qubits (reportList s).length) :
    reply s (replyEquiv s a) = List.ofFn a := by cases s <;> rfl

theorem coherentReportWires_read (P : Prover) (message : ℕ → Str) (i k : ℕ) (x : Qubits (coherentWidth P i k)) :
    (coherentReportWires P i k).map (fun row => row.map x) =
      (pathTranscript P message i k (coherentPath P i k x)).map Prod.snd := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (reportList P.steps[i]?).length
    let core := coreWire m r
    let report := packetWire m r
    let tail := coherentReportWires P (i + 1) k
    let z : Qubits (m + r) := x
    let rhs := pathTranscript P message (i + 1) k (coherentPath P (i + 1) k (z ∘ core))
    change (List.ofFn (report : Fin r → Fin (m + r))).map z ::
      (tail.map (fun row => row.map core)).map (fun row => row.map z) =
      reply P.steps[i]? (replyEquiv P.steps[i]? (z ∘ report)) :: rhs.map Prod.snd
    rw [replyEquiv_raw, List.map_ofFn]
    congr 1
    simpa only [List.map_map, Function.comp_def, tail, rhs] using ih (i + 1) (z ∘ core)


/-- Physical report copies and the original persistent quantum data occupy
disjoint coordinates. Later private classifiers can read the report without
touching arbitrary core amplitudes. -/
theorem coherentReportWires_offData (P : Prover) (i k : ℕ) :
    ∀ row ∈ coherentReportWires P i k, ∀ j ∈ row, ∀ b : Fin P.n, j ≠ coherentDataWire P i k b := by
  induction k generalizing i with
  | zero => simp [coherentReportWires]
  | succ k ih =>
    let m := coherentWidth P (i + 1) k
    let r := (reportList P.steps[i]?).length
    let core := coreWire m r
    let report := packetWire m r
    let tail := coherentReportWires P (i + 1) k
    let data := coherentDataWire P (i + 1) k
    change ∀ row ∈ List.ofFn (report : Fin r → Fin (m + r)) :: tail.map (fun row => row.map core),
      ∀ j ∈ row, ∀ b : Fin P.n, j ≠ core (data b)
    intro row hRow j hJ b
    rcases List.mem_cons.mp hRow with rfl | hRow
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hJ
      exact packet_ne_core m r a (data b)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hRow
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hJ
      exact fun h => ih (i + 1) w hw j hj b (core.injective h)

end QSampVerif.NativeFixedTranscript
