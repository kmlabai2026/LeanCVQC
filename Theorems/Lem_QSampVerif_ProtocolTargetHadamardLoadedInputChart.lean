import Theorems.Lem_QSampVerif_ProtocolTargetHadamardSuccessor
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardClearStep

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Join the two original H resource endpoints and the entire incoming
live data bank, using their literal physical preparation addresses. -/
def targetHadamardLoadedPlace {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    Fin (2+Width lam C) × Fin (3*7^v) ↪ Fin ambient := by
  let E : Fin 2 ⊕ Fin (Width lam C) ≃ Fin (2+Width lam C) := finSumFinEquiv
  let resource := targetHadamardResourceAddress v depth lam C i q hGate
  let cell (p : (Fin 2 ⊕ Fin (Width lam C)) × Fin (3*7^v)) : PreparedRosterAddress v depth (protocolPreparationJobs lam C) :=
    match p.1 with
    | .inl r => resource (r,p.2)
    | .inr a => chart.place (a,p.2)
  have hDisjoint (r : Fin 2) (a : Fin (Width lam C)) (j k : Fin (3*7^v)) : resource (r,j) ≠ chart.place (a,k) := by
    intro he
    have h := congrArg (fun a => a.1.val) he
    have hf := chart.earlier a k
    change (targetHadamardResourceAddress v depth lam C i q hGate (r,j)).1.val = (chart.place (a,k)).1.val at h
    rw [targetHadamardResourceAddress_job] at h
    omega
  have hCell : Function.Injective cell := by
    rintro ⟨r,j⟩ ⟨s,k⟩ h
    cases r with
    | inl r =>
      cases s with
      | inl s =>
        have e : (r,j) = (s,k) := resource.injective h
        have hPos : j = k := congrArg Prod.snd e
        exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst e)) hPos
      | inr s => exact (hDisjoint r s j k h).elim
    | inr r =>
      cases s with
      | inl s => exact (hDisjoint s r k j h.symm).elim
      | inr s =>
        have e : (r,j) = (s,k) := chart.place.injective h
        have hPos : j = k := congrArg Prod.snd e
        exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst e)) hPos
  exact ((E.symm.toEmbedding.prodMap (Function.Embedding.refl _)).trans ⟨cell,hCell⟩).trans global

theorem targetHadamardLoadedPlace_fresh {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (r : Fin 2) (j : Fin (3*7^v)) :
    targetHadamardLoadedPlace i q hGate chart global (finSumFinEquiv (.inl r),j) =
      global (targetHadamardResourceAddress v depth lam C i q hGate (r,j)) := by
  unfold targetHadamardLoadedPlace
  simp only [Function.Embedding.trans_apply,Function.Embedding.coe_prodMap,Prod.map,
    Equiv.toEmbedding_apply,Function.Embedding.refl_apply,Equiv.symm_apply_apply]
  rfl

theorem targetHadamardLoadedPlace_live {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (r : Fin (Width lam C)) (j : Fin (3*7^v)) :
    targetHadamardLoadedPlace i q hGate chart global (finSumFinEquiv (.inr r),j) = global (chart.place (r,j)) := by
  unfold targetHadamardLoadedPlace
  simp only [Function.Embedding.trans_apply,Function.Embedding.coe_prodMap,Prod.map,
    Equiv.toEmbedding_apply,Function.Embedding.refl_apply,Equiv.symm_apply_apply]
  rfl

private def targetHadamardTwoPackets (v : ℕ) : (Fin 2 → Report v) ≃ BellRecord v where
  toFun f := (f 0,f 1)
  invFun p := ![p.1,p.2]
  left_inv f := by funext j; fin_cases j <;> rfl
  right_inv p := rfl

/-- The original H input basis exposes its two prepared endpoints, the
full live register, and every coordinate outside their joint footprint. -/
noncomputable def targetHadamardLoadedInputEquiv {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    Qubits ambient ≃ LoadedHadamardBasis v (Width lam C) (AmbientPacketReference (targetHadamardLoadedPlace i q hGate chart global)) :=
  let E : Fin 2 ⊕ Fin (Width lam C) ≃ Fin (2+Width lam C) := finSumFinEquiv
  let placed := ambientPacketBasis (targetHadamardLoadedPlace i q hGate chart global)
  let split := (Equiv.arrowCongr E.symm (Equiv.refl (Report v))).trans (Equiv.sumArrowEquivProdArrow _ _ (Report v))
  placed.trans (((split.trans ((targetHadamardTwoPackets v).prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The H gadget pair and incoming live coordinates in the loaded basis
are literally the original roster packet words and preserve the original
H gate's left, right and surviving slot order. -/
theorem targetHadamardLoadedInputEquiv_at {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) (x : Qubits ambient) :
    let E := targetHadamardLoadedInputEquiv i q hGate chart global
    let fresh := (ambientPacketBasis ((targetHadamardResourceAddress v depth lam C i q hGate).trans global) x).1
    (E x).1 = (fresh 0,fresh 1) ∧ (E x).2.1 = (ambientPacketBasis (chart.place.trans global) x).1 := by
  intro E fresh
  let F : Fin 2 ⊕ Fin (Width lam C) ≃ Fin (2+Width lam C) := finSumFinEquiv
  let place := targetHadamardLoadedPlace i q hGate chart global
  have hFresh (r : Fin 2) (p : Positions v) :
      (ambientPacketBasis place x).1 (F (.inl r)) p = fresh r p := by
    rw [ambientPacketBasis_used]
    have hAt := targetHadamardLoadedPlace_fresh i q hGate chart global r (finProdFinEquiv p)
    change place (F (.inl r),finProdFinEquiv p) = _ at hAt
    rw [hAt]
    rfl
  have hLive (a : Fin (Width lam C)) (p : Positions v) :
      (ambientPacketBasis place x).1 (F (.inr a)) p = (ambientPacketBasis (chart.place.trans global) x).1 a p := by
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hAt := targetHadamardLoadedPlace_live i q hGate chart global a (finProdFinEquiv p)
    change place (F (.inr a),finProdFinEquiv p) = _ at hAt
    rw [hAt]
    rfl
  exact ⟨Prod.ext (funext (hFresh 0)) (funext (hFresh 1)),funext fun a => funext (hLive a)⟩

end QSampVerif
