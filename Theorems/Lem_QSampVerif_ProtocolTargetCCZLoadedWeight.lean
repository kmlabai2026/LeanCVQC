import Theorems.Lem_QSampVerif_ProtocolTargetCCZPreparedWeight
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedWeight

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 512

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ HonestSourceEval
open CCZInjection Distillation
open scoped Classical BigOperators

/-- The normalized resources and original working register have the
same total Born weight as the logical state and its untouched history. -/
theorem targetCCZLoaded_weight {v logical ambient : ℕ}
    (bank : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before : Fin logical × Fin (3*7^v) ↪ Fin ambient)
    (magic : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v logical) (magicKeys : RegisterKeys v 3)
    (auxKey : UseBankPacket → Pad (Positions v)) (ψ : QState logical)
    (history : (TargetCCZOutside bank before → Bool) → ℂ) (φ : QState ambient)
    (hMagic : ∀ (i : Fin 3) j, bank (useBankPacketIndex (.inl (Fin.castAdd 3 i)),j) = magic (i,j))
    (hData : ∀ (i : Fin 3) j, bank (useBankPacketIndex (.inl (Fin.natAdd 3 i)),j) = before (operand i,j))
    (hOutside : ∀ (i : OutsideSelection operand) j, before (i.val,j) ∉ Set.range bank)
    (hLoaded : ∀ x, φ x = authenticatedMagicColumn π magicKeys (ambientPacketBasis magic x).1 *
      encodeRegister v logical π old (fun z (_ : Unit) => ψ z) (ambientPacketBasis before x).1 () *
      (targetCCZPreparedAuxColumn π auxKey (ambientPacketBasis bank x).1 * history (fun w => x w.val))) :
    bornWeight φ = bornWeight ψ * ∑ ext, ‖history ext‖ ^ 2 := by
  let hIn (i : Fin 3) (j : Fin (3*7^v)) : before (operand i,j) ∈ Set.range bank :=
    ⟨(useBankPacketIndex (.inl (Fin.natAdd 3 i)),j),hData i j⟩
  let basis := ambientPacketBasis bank
  let out := targetCCZOutsideEquiv bank before operand hIn hOutside
  let index := selectedRegister operand (Report v)
  let split : RegisterBasis v (Fintype.card UseBankPacket) ≃
      (RegisterBasis v 3 × RegisterBasis v 3) × (UseBankAux → Report v) :=
    ((Equiv.arrowCongr useBankPacketIndex.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      (((Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (Equiv.refl _)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _)).prodCongr (Equiv.refl _))
  let packed := basis.trans (split.prodCongr out)
  let value (m : RegisterBasis v 3) (d : RegisterBasis v 3) (aux : UseBankAux → Report v)
      (other : OutsideSelection operand → Report v) (ext : TargetCCZOutside bank before → Bool) :=
    ‖authenticatedMagicColumn π magicKeys m‖ ^ 2 *
      ‖encodeRegister v logical π old (fun z (_ : Unit) => ψ z) (index.symm (d,other)) ()‖ ^ 2 *
      (‖targetCCZPreparedAuxColumn π auxKey (Sum.elim (Sum.elim m d ∘ (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm)
          aux ∘ useBankPacketIndex.symm)‖ ^ 2 * ‖history ext‖ ^ 2)
  have hAt (x : Qubits ambient) :
      ‖φ x‖ ^ 2 = value (packed x).1.1.1 (packed x).1.1.2 (packed x).1.2 (packed x).2.1 (packed x).2.2 := by
    let a := basis x
    have hM : (packed x).1.1.1 = (ambientPacketBasis magic x).1 := by
      funext i j
      change a.1 (useBankPacketIndex (.inl (Fin.castAdd 3 i))) j =
        (ambientPacketBasis magic x).1 i j
      rw [show a.1 _ j = _ from ambientPacketBasis_used bank x _ j,ambientPacketBasis_used,hMagic]
    have hD : (packed x).1.1.2 = (ambientPacketBasis before x).1 ∘ operand := by
      funext i j
      change a.1 (useBankPacketIndex (.inl (Fin.natAdd 3 i))) j =
        (ambientPacketBasis before x).1 (operand i) j
      rw [show a.1 _ j = _ from ambientPacketBasis_used bank x _ j,ambientPacketBasis_used,hData]
    have hO : (packed x).2.1 = fun i : OutsideSelection operand => (ambientPacketBasis before x).1 i.val := by
      funext i j
      change (out a.2).1 i j = (ambientPacketBasis before x).1 i.val j
      rw [show out a.2 = _ from targetCCZOutsideEquiv_apply bank before operand hIn hOutside a.2,ambientPacketBasis_used]
      exact congrArg packetBit (ambientPacketBasis_unused bank x _)
    have hE : (packed x).2.2 = fun w : TargetCCZOutside bank before => x w.val := by
      funext w
      change (out a.2).2 w = x w.val
      rw [show out a.2 = _ from targetCCZOutsideEquiv_apply bank before operand hIn hOutside a.2]
      exact ambientPacketBasis_unused bank x _
    have hLive : index.symm ((packed x).1.1.2,(packed x).2.1) = (ambientPacketBasis before x).1 := by
      rw [hD,hO]
      have hh := index.symm_apply_apply (ambientPacketBasis before x).1
      rw [show index (ambientPacketBasis before x).1 =
        ((ambientPacketBasis before x).1 ∘ operand,fun i : OutsideSelection operand => (ambientPacketBasis before x).1 i.val)
        from Prod.ext (selectedRegister_apply_used ..) (selectedRegister_apply_unused ..)] at hh
      exact hh
    have hAux : Sum.elim (Sum.elim (packed x).1.1.1 (packed x).1.1.2 ∘
        (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm) (packed x).1.2 ∘ useBankPacketIndex.symm = a.1 :=
      split.symm_apply_apply _
    rw [hLoaded x]
    dsimp only [value]
    rw [hAux,hM,hLive,hE]
    simp only [norm_mul,mul_pow]
    rfl
  unfold bornWeight at ⊢
  simp only [hAt]
  let f (p : ((RegisterBasis v 3 × RegisterBasis v 3) × (UseBankAux → Report v)) ×
      ((OutsideSelection operand → Report v) × (TargetCCZOutside bank before → Bool))) :=
    value p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2
  change (∑ x, f (packed x)) = _
  rw [Equiv.sum_comp packed f]
  simp only [f,Fintype.sum_prod_type,value]
  let w (m d : RegisterBasis v 3) (u : UseBankAux → Report v) :=
    ‖targetCCZPreparedAuxColumn π auxKey (Sum.elim (Sum.elim m d ∘ (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm)
      u ∘ useBankPacketIndex.symm)‖ ^ 2
  let q (d : RegisterBasis v 3) (o : OutsideSelection operand → Report v) :=
    ‖encodeRegister v logical π old (fun z (_ : Unit) => ψ z) (index.symm (d,o)) ()‖ ^ 2
  let t := ∑ ext : TargetCCZOutside bank before → Bool, ‖history ext‖ ^ 2
  let cm (m : RegisterBasis v 3) := ‖authenticatedMagicColumn π magicKeys m‖ ^ 2
  let qsum (d : RegisterBasis v 3) := ∑ o, q d o
  have hExt (m d a o) : (∑ ext : TargetCCZOutside bank before → Bool, cm m * q d o * (w m d a * ‖history ext‖ ^ 2)) =
      cm m * q d o * (w m d a * t) := by
    simp only [t,← Finset.mul_sum]
  have hOther (m d a) : (∑ o, cm m * q d o * (w m d a * t)) = qsum d * (cm m * (w m d a * t)) := by
    rw [Finset.sum_congr rfl (fun o _ => show cm m * q d o * (w m d a * t) = q d o * (cm m * (w m d a * t)) from by ac_rfl)]
    exact (Finset.sum_mul ..).symm
  change (∑ m : RegisterBasis v 3, ∑ d : RegisterBasis v 3, ∑ a : UseBankAux → Report v,
      ∑ o : OutsideSelection operand → Report v, ∑ ext : TargetCCZOutside bank before → Bool,
        cm m * q d o * (w m d a * ‖history ext‖ ^ 2)) = _
  simp only [hExt,hOther]
  have hAux (m d : RegisterBasis v 3) : (∑ a, w m d a) = 1 := by
    exact targetCCZPreparedAux_weight π auxKey (Sum.elim m d ∘ (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm)
  have hDataWeight : (∑ d, ∑ o, q d o) = ∑ z : Qubits logical, ‖ψ z‖ ^ 2 := by
    let wData (a : RegisterBasis v logical) := ‖encodeRegister v logical π old (fun z (_ : Unit) => ψ z) a ()‖ ^ 2
    have hSplit := Fintype.sum_prod_type (fun p : RegisterBasis v 3 × (OutsideSelection operand → Report v) =>
      wData (index.symm p))
    exact hSplit.symm.trans ((Equiv.sum_comp index.symm wData).trans (encodeRegister_total_weight v logical π old _ ()))
  have hAllAux (m d) : (∑ a, qsum d * (cm m * (w m d a * t))) = qsum d * (cm m * t) := by
    simp only [← Finset.mul_sum,← Finset.sum_mul,hAux,one_mul]
  simp only [hAllAux,← Finset.sum_mul,← Finset.mul_sum,show ∑ d, qsum d = _ from hDataWeight,
    show ∑ m, cm m = 1 from authenticatedMagicColumn_weight π magicKeys,one_mul,t]

end QSampVerif
