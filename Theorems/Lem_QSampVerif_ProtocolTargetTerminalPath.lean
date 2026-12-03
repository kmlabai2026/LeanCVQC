import Theorems.Lem_QSampVerif_ProtocolTargetHonestReadout
import Theorems.Lem_QSampVerif_ProtocolTargetHonestMarginal

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 10100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ NativeEvalProgram RealCompilerLayout

/-- Read the packet currently occupying one logical slot of a physical
register, in the retained packet's original coordinate order. -/
def targetTerminalPacketPlace {n width ambient : ℕ} (place : Fin n × Fin width ↪ Fin ambient) (q : Fin n) :
    Fin 1 × Fin width ↪ Fin ambient :=
  ((⟨fun _ => q,fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin n).prodMap (Function.Embedding.refl _)).trans place

private def terminalPacketRecord {v n ambient gates reports : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin ambient)
    (q : Fin n) (raw : Qubits reports) : SharedEvalRecord ambient gates reports :=
  ⟨nativePacketReadEval .z (targetTerminalPacketPlace place q),le_rfl,Nat.zero_le gates,raw⟩

/-- The terminal slice of the original shared physical clock uses one
complete padded Z reply for each declared logical output wire. -/
def targetTerminalEvalRecords {v n ambient gates reports : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin ambient)
    (wires : List (Fin n)) (raw : Fin wires.length → Qubits reports) : List (SharedEvalRecord ambient gates reports) :=
  List.ofFn fun i => terminalPacketRecord place wires[i] (raw i)

/-- The suffix of Z-only physical commands is the original basis projection
onto the jointly recorded padded outcomes. -/
theorem targetTerminalEvalRecords_apply {v n ambient gates reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n))
    (raw : Fin wires.length → Qubits reports) (ψ : QState ambient) (y : Qubits ambient) :
    (targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep ψ y =
      if (fun i => evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports y) = raw then ψ y else 0 := by
  classical
  let emit (q : Fin n) := evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place q)) reports y
  let project (r : Fin n × Qubits reports) := terminalPacketRecord (gates := gates) place r.1 r.2
  have hFold (rs : List (Fin n × Qubits reports)) (φ : QState ambient) :
      (rs.map project).foldl sharedEvalCoreStep φ y =
        if ∀ r ∈ rs, emit r.1 = r.2 then φ y else 0 := by
    induction rs generalizing φ with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons,List.foldl_cons,ih,List.forall_mem_cons]
      have h := sharedEvalCoreStep_nativeTerminal (gates := gates) (targetTerminalPacketPlace place r.1) r.2 φ y
      change sharedEvalCoreStep φ (project r) y = (if emit r.1 = r.2 then φ y else 0) at h
      rw [h]
      by_cases hHead : emit r.1 = r.2
      · simp [hHead]
      · by_cases hTail : ∀ a ∈ rs, emit a.1 = a.2 <;> simp [hHead]
  let rs := List.ofFn fun i : Fin wires.length => (wires[i],raw i)
  have hList : targetTerminalEvalRecords (gates := gates) place wires raw = rs.map project := by
    simp only [targetTerminalEvalRecords,rs,List.map_ofFn,Function.comp_def,project]
  rw [hList,hFold]
  congr 1
  apply propext
  constructor
  · intro h
    funext i
    exact h (wires[i],raw i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact congrFun h i

/-- The actual verifier decodes the prefix of each literal padded report
using the key of that terminal logical output packet. -/
noncomputable def targetTerminalReplyOutput {v n reports : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (wires : List (Fin n)) (raw : Fin wires.length → Qubits reports) : Option Str :=
  targetTerminalOutput (List.ofFn fun i =>
    let word := List.ofFn (raw i)
    MeasurementBasis.z.decode v π (keys wires[i]) (nativeRawPacket (reports := 1) (fun j => word.getD j.val false) 0))

theorem targetTerminalReplyOutput_onBasis {v n ambient reports : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n)) (hCount : 3*7^v ≤ reports) (y : Qubits ambient) :
    targetTerminalReplyOutput π keys wires (fun i =>
      evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports y) =
      targetSelectedTerminalOutput π keys wires (ambientPacketBasis place y).1 := by
  unfold targetTerminalReplyOutput targetSelectedTerminalOutput
  apply congrArg targetTerminalOutput
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map]
  · intro j hj hj'
    simp only [List.getElem_ofFn,List.getElem_map]
    have hj : j < wires.length := by simpa only [List.length_map] using hj'
    let address := targetTerminalPacketPlace place (wires[j]'hj)
    have hRead := targetNativeTerminalReport address hCount y
    change MeasurementBasis.z.decode v π (keys (wires[j]'hj))
      (nativeRawPacket (reports := 1) (fun k => (List.ofFn (evalReport (nativePacketReadEval .z address) reports y)).getD k.val false) 0) =
      MeasurementBasis.z.decode v π (keys (wires[j]'hj)) ((ambientPacketBasis place y).1 (wires[j]'hj))
    rw [hRead]
    apply congrArg
    funext p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    rfl

/-- Summing the literal terminal Eval paths on the original core returns
exactly the verifier's ordered Born marginal, with no honest rejection. -/
theorem targetTerminalEvalRecords_born {v n ambient gates reports : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n)) (hCount : 3*7^v ≤ reports)
    (ψ : Qubits n → AmbientPacketReference place → ℂ) (sample : Option Str) :
    let input := ambientPacketState place (encodeRegister v n π keys ψ)
    (∑ raw : Fin wires.length → Qubits reports, if targetTerminalReplyOutput π keys wires raw = sample then
      bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) else 0) =
      ∑ ref : AmbientPacketReference place, ∑ y : Qubits n, if some (wires.map y) = sample then ‖ψ y ref‖^2 else 0 := by
  classical
  intro input
  let emit (y : Qubits ambient) (i : Fin wires.length) := evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports y
  let weight (y : Qubits ambient) := ‖input y‖^2
  let value (y : Qubits ambient) := if targetTerminalReplyOutput π keys wires (emit y) = sample then weight y else 0
  have hSlice (raw : Fin wires.length → Qubits reports) :
      (if targetTerminalReplyOutput π keys wires raw = sample then
        bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) else 0) =
      ∑ y : Qubits ambient, if raw = emit y then value y else 0 := by
    by_cases h : targetTerminalReplyOutput π keys wires raw = sample
    · rw [if_pos h]
      unfold bornWeight
      apply Finset.sum_congr rfl
      intro y _
      rw [targetTerminalEvalRecords_apply]
      by_cases he : raw = emit y
      · subst raw
        change ‖(if emit y = emit y then input y else 0)‖^2 = if emit y = emit y then value y else 0
        simp only [value,h,if_true,weight]
      · have he' : emit y ≠ raw := Ne.symm he
        change ‖(if emit y = raw then input y else 0)‖^2 = _
        simp [he,he']
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro y _
      by_cases he : raw = emit y
      · subst raw
        simp [value,h]
      · simp [he]
  simp only [hSlice]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  calc
    (∑ y : Qubits ambient, value y) = ∑ z, value ((ambientPacketBasis place).symm z) :=
      ((ambientPacketBasis place).symm.sum_comp value).symm
    _ = ∑ raw : RegisterBasis v n, ∑ ref : AmbientPacketReference place,
        if targetSelectedTerminalOutput π keys wires raw = sample then ‖encodeRegister v n π keys ψ raw ref‖^2 else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro r _
      simp only [value,emit,targetTerminalReplyOutput_onBasis π keys place wires hCount,weight,input,ambientPacketState,Equiv.apply_symm_apply]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ref _ => targetSelectedTerminalOutput_weight π keys wires ψ ref sample

/-- The literal guarded terminal callback on the original transcript sees the
exact same padded reports as the shared physical record array. -/
theorem targetTerminalReplyOutput_ofTranscript {v n reports : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (wires : List (Fin n)) (raw : Fin wires.length → Qubits reports) (tr : List (Str × Str)) (start cap : ℕ)
    (hRounds : start+wires.length ≤ tr.length) (hCount : 3*7^v ≤ reports)
    (hRaw : ∀ i : Fin wires.length, (tr[start+i.val]'(by have := i.isLt; omega)).2.take cap = List.ofFn (raw i)) :
    targetTerminalOutput (List.ofFn fun i : Fin wires.length =>
      let word := (tr[start+i.val]'(by have := i.isLt; omega)).2.take cap
      if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys wires[i])
        (nativeRawPacket (reports := 1) (fun j => word.getD j.val false) 0) else none) =
      targetTerminalReplyOutput π keys wires raw := by
  apply congrArg targetTerminalOutput
  apply congrArg List.ofFn
  funext i
  dsimp only
  rw [hRaw i,List.length_ofFn,if_pos hCount]

/-- A physical terminal suffix fed by the compiled logical state gives its
exact Born law. The original unmeasured reference contributes its norm
squared, allowing a subnormalized earlier preparation branch. -/
theorem targetTerminalEvalRecords_compiledBorn {v ambient gates reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient)
    (hCount : 3*7^v ≤ reports) (ξ : AmbientPacketReference place → ℂ) (sample : Option Str) :
    let wires := targetTerminalWires lam C
    let logical (y : Qubits (ambientWidth C.n (targetTicketBits lam C))) := RealInstr.run (compiledTargetWord lam C) (fun _ => false) y
    let input := ambientPacketState place (encodeRegister v _ π keys (fun y r => (logical y : ℂ) * ξ r))
    (∑ raw : Fin wires.length → Qubits reports, if targetTerminalReplyOutput π keys wires raw = sample then
      bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) else 0) =
      (∑ ref : AmbientPacketReference place, ‖ξ ref‖^2) * compiledTargetLaw lam C sample := by
  classical
  intro wires logical input
  have h := targetTerminalEvalRecords_born (gates := gates) π keys place wires hCount (fun y r => (logical y : ℂ) * ξ r) sample
  change (∑ raw : Fin wires.length → Qubits reports, if targetTerminalReplyOutput π keys wires raw = sample then
      bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) else 0) = _
  rw [h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ref _
  change (∑ y, if some (wires.map y) = sample then ‖(logical y : ℂ) * ξ ref‖^2 else 0) =
    ‖ξ ref‖^2 * (∑ y, if ambientReadout (targetTicketBits lam C) C y = sample then (logical y)^2 else 0)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [show some (wires.map y) = ambientReadout (targetTicketBits lam C) C y from targetTerminalWires_readout lam C y]
  by_cases hy : ambientReadout (targetTicketBits lam C) C y = sample
  · rw [if_pos hy,if_pos hy,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
  · simp [hy]

end QSampVerif
