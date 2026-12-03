import Theorems.Lem_QSampVerif_HonestSourceEvalPacket
import Theorems.Lem_QSampVerif_NativeEvalPipelineSerialization
import Theorems.Lem_QSampVerif_NativeFixedReport
import Theorems.Lem_QSampVerif_NativeEPR
import Theorems.Lem_QSampVerif_BoundedStackPaddedRound

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeEvalProgram NativeRoundSerializer

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Public bounds and the fixed honest first-response circuit. The encrypted
question remains the literal two-field packet supplied by the verifier. -/
structure RoundBounds where
  pipeline : PipelineBounds
  source : COCircuit
  packetLength : ℕ
  packetFits : (header pipeline.data pipeline.gates pipeline.reports source).length + packetLength ≤ pipeline.cap
  inputFits : source.k ≤ pipeline.data

def RoundBounds.headerCode (d : RoundBounds) : Str :=
  header d.pipeline.data d.pipeline.gates d.pipeline.reports d.source

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev RoundBounds.width (d : RoundBounds) := d.pipeline.width A + d.source.k

def RoundBounds.evalBank (d : RoundBounds) : Fin (d.pipeline.width A) ↪ Fin (d.width A) :=
  Fin.castAddEmb d.source.k

/-- The reference halves are live on the persistent core after reporting
the encrypted outcome. They are the inputs of the second-response tests. -/
def RoundBounds.reference (d : RoundBounds) : Fin d.source.k ↪ Fin (d.width A) :=
  Fin.natAddEmb (d.pipeline.width A)

def RoundBounds.quantumInput (d : RoundBounds) : Fin d.source.k ↪ Fin (d.width A) :=
  (Fin.castLEEmb d.inputFits).trans ((dataWire (d.pipeline.layout A)).trans (d.evalBank A))

theorem RoundBounds.reference_off_eval (d : RoundBounds) (i : Fin d.source.k) (j : Fin (d.pipeline.width A)) :
    d.reference A i ≠ d.evalBank A j := by
  intro h
  have he := congrArg Fin.val h
  change d.pipeline.width A + i.val = j.val at he
  have hj := j.isLt
  omega

def RoundBounds.eprWires (d : RoundBounds) : NativeEPR.Wires (d.width A) d.source.k where
  input := d.quantumInput A
  reference := d.reference A
  disjoint _i j := fun h => d.reference_off_eval A j _ h.symm

def RoundBounds.compilerInputBank (d : RoundBounds) : Fin (2 * d.pipeline.cap) ↪ Fin (d.width A) :=
  (d.pipeline.inputWire A).trans (d.evalBank A)

def RoundBounds.headerWires (d : RoundBounds) : Fin (2 * d.headerCode.length) ↪ Fin (d.width A) :=
  (Fin.castLEEmb (Nat.mul_le_mul_left 2 (by
    have h := d.packetFits
    change d.headerCode.length + d.packetLength ≤ d.pipeline.cap at h
    omega))).trans (d.compilerInputBank A)

/-- The incoming message begins immediately after the hardwired public fields. -/
def RoundBounds.packetWires (d : RoundBounds) : Fin (2 * d.packetLength) ↪ Fin (d.width A) :=
  (wireOffset (2 * d.headerCode.length) (by
    have h := d.packetFits
    change d.headerCode.length + d.packetLength ≤ d.pipeline.cap at h
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ h)).trans (d.compilerInputBank A)

def RoundBounds.reportWires (d : RoundBounds) : Fin d.pipeline.reports ↪ Fin (d.width A) :=
  (reportWire (d.pipeline.layout A)).trans (d.evalBank A)

theorem RoundBounds.header_off_packet (d : RoundBounds) (i : Fin (2 * d.headerCode.length))
    (j : Fin (2 * d.packetLength)) : d.headerWires A i ≠ d.packetWires A j := by
  intro h
  have he := congrArg Fin.val ((d.compilerInputBank A).injective h)
  change i.val = 2 * d.headerCode.length + j.val at he
  have hi := i.isLt
  omega

theorem RoundBounds.report_off_reference (d : RoundBounds) (i : Fin d.pipeline.reports) (j : Fin d.source.k) :
    d.reportWires A i ≠ d.reference A j := fun h => d.reference_off_eval A j _ h.symm

private theorem joined_input_mask {cap pre post n : ℕ} (e : Fin cap ↪ Fin n) (hFit : pre + post ≤ cap)
    (a b : Str) (ha : a.length = pre) (hb : b.length ≤ post) (x : Fin n) :
    xor (xmask (List.ofFn ((Fin.castLEEmb (le_trans (Nat.le_add_right pre post) hFit)).trans e)) a x)
      (xmask (List.ofFn ((wireOffset pre hFit).trans e)) b x) =
    xmask (List.ofFn e) (a ++ b) x := by
  let left : Fin pre ↪ Fin cap := Fin.castLEEmb (le_trans (Nat.le_add_right pre post) hFit)
  let right : Fin post ↪ Fin cap := wireOffset pre hFit
  simp only [Padded.xmask_ofFn]
  change xor (Steane.replaceBits (left.trans e) (fun _ => false) (fun i => a.getD i.val false) x)
    (Steane.replaceBits (right.trans e) (fun _ => false) (fun i => b.getD i.val false) x) = _
  by_cases he : ∃ i, e i = x
  · obtain ⟨i, rfl⟩ := he
    rw [Steane.replaceBits_inside]
    by_cases hi : i.val < pre
    · let j : Fin pre := ⟨i.val, hi⟩
      have hj : left j = i := Fin.ext rfl
      have hr : ¬∃ q, (right.trans e) q = e i := by
        rintro ⟨q, hq⟩
        have hh := congrArg Fin.val (e.injective hq)
        change pre + q.val = i.val at hh
        omega
      rw [Steane.replaceBits_outside _ _ _ _ hr, ← hj]
      change xor (Steane.replaceBits (left.trans e) (fun _ => false) (fun j => a.getD j.val false)
        ((left.trans e) j)) false = (a ++ b).getD i.val false
      rw [Steane.replaceBits_inside, Bool.xor_false, List.getD_append _ _ _ _ (by omega)]
    · have hl : ¬∃ q, (left.trans e) q = e i := by
        rintro ⟨q, hq⟩
        have hh := congrArg Fin.val (e.injective hq)
        change q.val = i.val at hh
        have hqLt := q.isLt
        omega
      rw [Steane.replaceBits_outside _ _ _ _ hl, Bool.false_xor,
        List.getD_append_right _ _ _ _ (by omega), ha]
      by_cases hMid : i.val - pre < post
      · let j : Fin post := ⟨i.val - pre, hMid⟩
        have hj : right j = i := by
          apply Fin.ext
          change pre + (i.val - pre) = i.val
          omega
        conv_lhs => rw [← hj]
        exact Steane.replaceBits_inside _ _ _ _
      · have hr : ¬∃ q, (right.trans e) q = e i := by
          rintro ⟨q, hq⟩
          have hh := congrArg Fin.val (e.injective hq)
          change pre + q.val = i.val at hh
          have hqLt := q.isLt
          omega
        rw [Steane.replaceBits_outside _ _ _ _ hr, List.getD_eq_default _ _ (by omega)]
  · have hl : ¬∃ q, (left.trans e) q = x := fun ⟨q, hq⟩ => he ⟨left q, hq⟩
    have hr : ¬∃ q, (right.trans e) q = x := fun ⟨q, hq⟩ => he ⟨right q, hq⟩
    rw [Steane.replaceBits_outside _ _ _ _ hl, Steane.replaceBits_outside _ _ _ _ hr,
      Steane.replaceBits_outside _ _ _ _ he]
    rfl

private theorem padded_length (a : Str) : (padEnc a).length = 2 * a.length := by
  induction a with
  | nil => rfl
  | cons b rest ih =>
    change ([true, b] ++ padEnc rest).length = 2 * (b :: rest).length
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem loadX_joined {m cap len : ℕ} (e : Fin (2 * cap) ↪ Fin m) (header packet : Str)
    (hPacket : packet.length ≤ len) (hFit : header.length + len ≤ cap) (ψ : QState m) :
    loadX (List.ofFn ((Fin.castLEEmb (Nat.mul_le_mul_left 2 ((Nat.le_add_right header.length len).trans hFit))).trans e))
      (padEnc header)
      (loadX (List.ofFn ((wireOffset (2 * header.length) (by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 2 hFit)).trans e)) (padEnc packet) ψ) =
    loadX (List.ofFn e) (padEnc (header ++ packet)) ψ := by
  have hMask := joined_input_mask e (by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left 2 hFit) (padEnc header) (padEnc packet) (padded_length _)
    (by rw [padded_length]; exact Nat.mul_le_mul_left 2 hPacket)
  funext x
  unfold loadX
  congr 1
  funext j
  rw [Bool.xor_assoc, show padEnc (header ++ packet) = padEnc header ++ padEnc packet from
    List.flatMap_append ..]
  exact congrArg (xor (x j)) (hMask j)

/-- The hardwired header and the incoming packet occupy the same compiler input
as their concatenation. Wires after the packet remain at their initial value. -/
theorem RoundBounds.load_input (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (ψ : QState (d.width A)) :
    loadX (List.ofFn (d.headerWires A)) (padEnc d.headerCode)
      (loadX (List.ofFn (d.packetWires A)) (padEnc packet) ψ) =
    loadX (List.ofFn (d.compilerInputBank A)) (padEnc (d.headerCode ++ packet)) ψ :=
  loadX_joined (d.compilerInputBank A) d.headerCode packet hPacket d.packetFits ψ

private theorem load_zero {m : ℕ} (w : List (Fin m)) (code : Str) :
    loadX w code (zeroState m) = NativeEPR.basis (xmask w code) := by
  funext y
  have h : (fun i => xor (y i) (xmask w code i)) = (fun _ => false) ↔ y = xmask w code := by
    constructor
    · intro he
      funext i
      have hi := congrFun he i
      cases hY : y i <;> cases hM : xmask w code i <;> simp_all
    · rintro rfl
      funext i
      cases xmask w code i <;> rfl
  simp only [loadX, zeroState, NativeEPR.basis, h]

def RoundBounds.loadedBasis (d : RoundBounds) (packet : Str) : Qubits (d.width A) :=
  xmask (List.ofFn (d.compilerInputBank A)) (padEnc (d.headerCode ++ packet))

theorem RoundBounds.loadedBasis_outside (d : RoundBounds) (packet : Str) (j : Fin (d.width A))
    (hj : ¬∃ i, d.compilerInputBank A i = j) : d.loadedBasis A packet j = false := by
  rw [RoundBounds.loadedBasis, Padded.xmask_ofFn, Steane.replaceBits_outside _ _ _ _ hj]

theorem RoundBounds.loadedBasis_input (d : RoundBounds) (packet : Str) (j : Fin d.source.k) :
    d.loadedBasis A packet (d.quantumInput A j) = false := by
  apply d.loadedBasis_outside A packet
  rintro ⟨i, h⟩
  have he := congrArg Fin.val h
  change (Padded.inputWire A d.pipeline.cap d.pipeline.time i).val = d.pipeline.compilerWidth A + j.val at he
  have hi := (Padded.inputWire A d.pipeline.cap d.pipeline.time i).isLt
  change (Padded.inputWire A d.pipeline.cap d.pipeline.time i).val < d.pipeline.compilerWidth A at hi
  omega

theorem RoundBounds.loadedBasis_reference (d : RoundBounds) (packet : Str) (j : Fin d.source.k) :
    d.loadedBasis A packet (d.reference A j) = false := by
  apply d.loadedBasis_outside A packet
  rintro ⟨i, h⟩
  exact d.reference_off_eval A j _ h.symm

theorem RoundBounds.loadedBasis_eq_initial (d : RoundBounds) (packet : Str) :
    d.loadedBasis A packet ∘ ((d.pipeline.compilerWires A).localBank.trans (d.evalBank A)) =
      Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet) := by
  rw [RoundBounds.loadedBasis, Padded.xmask_ofFn]
  funext j
  let w := Padded.inputWire A d.pipeline.cap d.pipeline.time
  let bank := (d.pipeline.compilerWires A).localBank.trans (d.evalBank A)
  change Steane.replaceBits (w.trans bank) (fun _ => false)
    (paddedBank d.pipeline.cap (d.headerCode ++ packet)) (bank j) = _
  by_cases h : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := h
    exact (Steane.replaceBits_inside (w.trans bank) _ _ i).trans (Steane.replaceBits_inside w _ _ i).symm
  · have h' : ¬∃ i, (w.trans bank) i = bank j := fun ⟨i, hi⟩ => h ⟨i, bank.injective hi⟩
    change Steane.replaceBits (w.trans bank) (fun _ => false)
      (paddedBank d.pipeline.cap (d.headerCode ++ packet)) (bank j) =
      Steane.replaceBits w (fun _ => false) (paddedBank d.pipeline.cap (d.headerCode ++ packet)) j
    rw [Steane.replaceBits_outside _ _ _ _ h', Steane.replaceBits_outside _ _ _ _ h]

/-- Load the fixed public prefix in the fresh bank, prepare the EPR input and
reference, and execute the coherent Eval pipeline. -/
def RoundBounds.prepare (d : RoundBounds) : Layered (d.width A) :=
  fixedReportCircuit (List.ofFn (d.headerWires A)) (padEnc d.headerCode) ++
    NativeEPR.circuit (d.eprWires A)

def RoundBounds.firstStep (d : RoundBounds) : RoundStep (d.width A) where
  inW := List.ofFn (d.packetWires A)
  circ := singletonLayers (d.prepare A ++ Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A))
  outW := List.ofFn (d.reportWires A)

theorem RoundBounds.firstStep_valid (d : RoundBounds) :
    (d.firstStep A).inW.Nodup ∧ (d.firstStep A).outW.Nodup ∧ ∀ l ∈ (d.firstStep A).circ, LayerOk l := by
  exact ⟨List.nodup_ofFn_ofInjective (d.packetWires A).injective,
    List.nodup_ofFn_ofInjective (d.reportWires A).injective, singletonLayers_layerOk _⟩

theorem RoundBounds.firstStep_run (d : RoundBounds) (packet : Str) (ψ : QState (d.width A)) :
    runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) ψ) =
      runLayered (Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A))
        (runLayered (NativeEPR.circuit (d.eprWires A))
          (loadX (List.ofFn (d.headerWires A)) (padEnc d.headerCode)
            (loadX (List.ofFn (d.packetWires A)) (padEnc packet) ψ))) := by
  have hAppend (a b : Layered (d.width A)) (v : QState (d.width A)) :
      runLayered (a ++ b) v = runLayered b (runLayered a v) := List.foldl_append ..
  simp only [RoundBounds.firstStep, singletonLayers_run, RoundBounds.prepare, hAppend, fixedReportCircuit_run]

/-- Immediately before Eval, the physical data and reference wires have one
EPR pair per source auxiliary qubit, and the compiler input is a basis word. -/
theorem RoundBounds.run_beforeEval (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (x : Qubits (d.width A)) :
    runLayered (d.prepare A)
      (loadX (List.ofFn (d.packetWires A)) (padEnc packet) (zeroState (d.width A))) x =
      if (∀ i, x (d.quantumInput A i) = x (d.reference A i)) ∧
          (∀ j, (¬∃ i, d.quantumInput A i = j) → (¬∃ i, d.reference A i = j) → x j = d.loadedBasis A packet j)
      then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d.source.k else 0 := by
  classical
  have hAppend (a b : Layered (d.width A)) (v : QState (d.width A)) :
      runLayered (a ++ b) v = runLayered b (runLayered a v) := List.foldl_append ..
  rw [RoundBounds.prepare, hAppend, fixedReportCircuit_run, d.load_input A packet hPacket, load_zero]
  exact NativeEPR.run_on_basis (d.eprWires A) (d.loadedBasis A packet) x
    (d.loadedBasis_input A packet) (d.loadedBasis_reference A packet)

/-- The first response relays the exact variable ciphertext prefix, while its
public measured wire list always has the same size. -/
theorem RoundBounds.reportWidth (d : RoundBounds) : (d.firstStep A).outW.length = d.pipeline.reports :=
  List.length_ofFn

end

end QSampVerif.HonestSourceEval
