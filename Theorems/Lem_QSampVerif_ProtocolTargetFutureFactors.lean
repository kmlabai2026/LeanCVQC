import Theorems.Lem_QSampVerif_NativeSharedCoreFactors
import Theorems.Lem_QSampVerif_CCZNativeCompactPlacement
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSharedReadout
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardGeometry

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode HonestSourceEval TriorthogonalCCZ RealCompilerLayout
open NativeEvalProgram Steane

noncomputable section

private theorem targetPacketRecord_placed {roles width ambient gates reports : ℕ}
    (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin width ↪ Fin ambient) (raw : Qubits reports)
    (hGates : ops.length*width ≤ gates) :
    let E := packetCliffordEval ops reads place
    let record : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,(packetCliffordEval_sizes ops reads place).1.le.trans hGates,raw⟩
    let e := finProdFinEquiv.symm.toEmbedding.trans place
    ∃ small : SharedEvalRecord (roles*width) gates reports, small.Placed e record := by
  intro E record e
  let loc : Fin roles × Fin width ↪ Fin (roles*width) := finProdFinEquiv.toEmbedding
  let F := packetCliffordEval ops reads loc
  let small : SharedEvalRecord (roles*width) gates reports := ⟨F,le_rfl,
    (packetCliffordEval_sizes ops reads loc).1.le.trans hGates,raw⟩
  have hPlace : loc.trans e = place := by
    apply Function.Embedding.ext
    intro p
    exact congrArg place (finProdFinEquiv.symm_apply_apply p)
  have hEval : E = fullEval (embedCircuit e F.circ) (F.outW.map e) := by
    change packetCliffordEval ops reads place = _
    rw [← hPlace]
    change EvalCircuit.mk ambient (packetCliffordEval ops reads (loc.trans e)).circ
      (packetCliffordEval ops reads (loc.trans e)).outW = _
    rw [embeddedPacketCircuit,embeddedPacketOutputs]
  exact ⟨small,small.placed_of_embed e record hEval rfl⟩

/-- A packet's native gates and ordered readout preserve every resource
amplitude depending on wires outside that packet placement. -/
theorem sharedEvalCoreStep_packet_factor {roles width ambient gates reports : ℕ}
    (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin width ↪ Fin ambient) (raw : Qubits reports)
    (hGates : ops.length*width ≤ gates) (ψ factor : QState ambient)
    (hOutside : ∀ x y : Qubits ambient, (∀ j ∉ Set.range place, x j = y j) → factor x = factor y) :
    let E := packetCliffordEval ops reads place
    let record : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,(packetCliffordEval_sizes ops reads place).1.le.trans hGates,raw⟩
    sharedEvalCoreStep (fun x => factor x * ψ x) record =
      fun x => factor x * sharedEvalCoreStep ψ record x := by
  intro E record
  obtain ⟨small,hRecord⟩ := targetPacketRecord_placed ops reads place raw hGates
  apply hRecord.step_factor ψ factor
  intro x y hEq
  exact hOutside x y (fun j hj => hEq j (fun ⟨i,hi⟩ => hj ⟨finProdFinEquiv.symm i,hi⟩))

/-- A native packet operation preserves independence from any region
whose wires are untouched during its gates and readout. -/
theorem sharedEvalCoreStep_packet_ignores {roles width ambient gates reports : ℕ}
    (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin width ↪ Fin ambient) (raw : Qubits reports)
    (hGates : ops.length*width ≤ gates) (ψ : QState ambient) (later : Set (Fin ambient))
    (hDisjoint : ∀ p, place p ∉ later)
    (hInput : ∀ x y : Qubits ambient, (∀ j ∉ later, x j = y j) → ψ x = ψ y) :
    let E := packetCliffordEval ops reads place
    let record : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,(packetCliffordEval_sizes ops reads place).1.le.trans hGates,raw⟩
    ∀ x y : Qubits ambient, (∀ j ∉ later, x j = y j) →
      sharedEvalCoreStep ψ record x = sharedEvalCoreStep ψ record y := by
  intro E record
  obtain ⟨small,hRecord⟩ := targetPacketRecord_placed ops reads place raw hGates
  exact hRecord.step_ignores ψ later (fun j => hDisjoint (finProdFinEquiv.symm j)) hInput

/-- Every target CCZ cut leaves the same future-resource factor on the
original wires outside the entire injection bank. -/
theorem targetCCZSharedUsePrefix_factor {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (ψ factor : QState ambient)
    (hOutside : ∀ x y : Qubits ambient, (∀ j ∉ Set.range place, x j = y j) → factor x = factor y)
    (s : Fin 11) :
    targetCCZSharedUsePrefix place split tracks member raw hCount hGates (fun x => factor x * ψ x) s =
      fun x => factor x * targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s x := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    unfold targetCCZSharedUsePrefix at ih ⊢
    rw [Fin.induction_succ,Fin.induction_succ,ih]
    let reading := targetCCZReadPlacement split tracks (member s) s place
    let bits := paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s))
    apply sharedEvalCoreStep_packet_factor (cczUseReadGateWord s) (cczUseReadWord s) reading bits (hGates s)
    intro x y hEq
    apply hOutside x y
    intro j hj
    apply hEq j
    rintro ⟨⟨r,k⟩,he⟩
    exact hj ⟨(targetCCZReadAddress split tracks (member s) s r,k),he⟩


/-- All ten native target CCZ cuts ignore spectators that are already
independent of the current amplitude and outside the whole bank. -/
theorem targetCCZSharedUsePrefix_ignores {v ambient gates reports : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates)
    (ψ : QState ambient) (later : Set (Fin ambient)) (hDisjoint : ∀ p, place p ∉ later)
    (hInput : ∀ x y : Qubits ambient, (∀ j ∉ later, x j = y j) → ψ x = ψ y)
    (s : Fin 11) :
    ∀ x y : Qubits ambient, (∀ j ∉ later, x j = y j) →
      targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s x =
      targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s y := by
  induction s using Fin.induction with
  | zero => exact hInput
  | succ s ih =>
    unfold targetCCZSharedUsePrefix at ih ⊢
    simp only [Fin.induction_succ]
    let reading := targetCCZReadPlacement split tracks (member s) s place
    let bits := paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s))
    apply sharedEvalCoreStep_packet_ignores (cczUseReadGateWord s) (cczUseReadWord s) reading bits (hGates s) _ later _ ih
    rintro ⟨r,k⟩
    exact hDisjoint (targetCCZReadAddress split tracks (member s) s r,k)

/-- Preserve any joint amplitude on roster packets after the current CCZ
instruction. The actual injection bank addresses can depend on the
earlier live chart and the original private member order. -/
theorem targetCCZSharedUsePrefix_afterCut {v depth ambient gates reports cut : ℕ}
    {jobs : List PreparationTreeKind}
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient)
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (hEarlier : ∀ p, ∃ a : PreparedRosterAddress v depth jobs, a.1.val < cut ∧ global a = place p)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 10 → Fin 3 → Bool)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates) (ψ : QState ambient)
    (later : ({a : PreparedRosterAddress v depth jobs // cut ≤ a.1.val} → Bool) → ℂ)
    (s : Fin 11) :
    let factor (x : Qubits ambient) := later (fun a => x (global a.val))
    targetCCZSharedUsePrefix place split tracks member raw hCount hGates (fun x => factor x * ψ x) s =
      fun x => factor x * targetCCZSharedUsePrefix place split tracks member raw hCount hGates ψ s x := by
  intro factor
  apply targetCCZSharedUsePrefix_factor place split tracks member raw hCount hGates ψ factor _ s
  intro x y h
  apply congrArg later
  funext a
  apply h (global a.val)
  rintro ⟨p,hp⟩
  obtain ⟨b,hb,he⟩ := hEarlier p
  have hEq : b = a.val := global.injective (he.trans hp)
  exact (Nat.not_lt_of_ge a.2) (hEq ▸ hb)

/-- The original live data and first H endpoint lie strictly before the
next roster cursor, so the Bell command preserves later resource columns. -/
theorem targetHadamardLiveBank_beforeNext {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    let place := (targetHadamardLiveAddress i q hGate chart).trans global
    ∀ p, ∃ a : PreparedRosterAddress v depth (protocolPreparationJobs lam C),
      a.1.val < targetInstructionRosterBase lam C (i.val+1) ∧ global a = place p := by
  intro place p
  have hCut : targetInstructionRosterBase lam C i.val < targetInstructionRosterBase lam C (i.val+1) := by
    rw [targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag]
    simp [gatePreparationJobs]
  rcases p with ⟨r,j⟩
  fin_cases r
  · exact ⟨chart.place (q,j),(chart.earlier q j).trans hCut,rfl⟩
  · refine ⟨targetHadamardResourceAddress v depth lam C i q hGate (0,j),?_,rfl⟩
    rw [targetHadamardResourceAddress_job]
    exact hCut

end

end QSampVerif
