import Theorems.Lem_QSampVerif_CCZNativeOriginalUseReadout
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeComplete

set_option autoImplicit false
set_option maxRecDepth 10200
set_option maxHeartbeats 3250000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection
open NativeEvalProgram

/-- A fixed-width physical reply can be tested through any injective
unpadding and regrouping of the exact measured wires. -/
theorem sharedEvalCoreStep_paddedObserver {gates reports count : ℕ} {A : Type*} [DecidableEq A]
    (E : EvalCircuit) (hWidth : E.outW.length = count) (hCount : count ≤ reports)
    (hGates : E.circ.flatten.length ≤ gates) (observe : Qubits count → A) (hObserve : Function.Injective observe)
    (raw : Qubits count) (ψ : QState E.N) :
    sharedEvalCoreStep ψ (⟨E,le_rfl,hGates,paddedOutcome hCount raw⟩ : SharedEvalRecord E.N gates reports) =
      fun x => if observe (evalReport E count x) = observe raw then runLayered E.circ ψ x else 0 := by
  classical
  funext x
  rw [sharedEvalCoreStep_fullWidth E hGates,evalReport_isPadded E hWidth hCount x]
  exact if_congr ((paddedOutcome hCount).injective.eq_iff.trans hObserve.eq_iff.symm) rfl rfl

theorem syndromeRawPackets_injective (v : ℕ) : Function.Injective (@syndromeRawPackets v) := by
  intro a b h
  apply (nativeRawPacketEquiv v 36).injective
  funext j
  obtain ⟨p,rfl⟩ := syndromeReadIndex.surjective j
  rcases p with ⟨r,c⟩ | ⟨r,c⟩
  · exact congrArg (fun s : SyndromeRegisters (Report v) => s.2 r c) h
  · exact congrArg (fun s : SyndromeRegisters (Report v) => s.1 r c) h

theorem nativeBellRawPair_injective (v : ℕ) :
    Function.Injective (fun raw : Qubits ((1*2)*(3*7^v)) => nativeBellRawPair (pairs := 1) raw 0) := by
  intro a b h
  apply (nativeRawPacketEquiv v 2).injective
  funext j
  fin_cases j
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- Canonical serialization of the original 36 syndrome packet reports. -/
def nativeSyndromeRawEquiv (v : ℕ) : Qubits (36*(3*7^v)) ≃ SyndromeRegisters (Report v) where
  toFun := syndromeRawPackets
  invFun raw := (nativeRawPacketEquiv v 36).symm (fun j =>
    match syndromeReadIndex.symm j with
    | .inl (r,c) => raw.2 r c
    | .inr (r,c) => raw.1 r c)
  right_inv := by
    intro raw
    have he (a : Fin 36) : nativeRawPacket ((nativeRawPacketEquiv v 36).symm (fun j =>
        match syndromeReadIndex.symm j with
        | .inl (r,c) => raw.2 r c
        | .inr (r,c) => raw.1 r c)) a =
        match syndromeReadIndex.symm a with
        | .inl (r,c) => raw.2 r c
        | .inr (r,c) => raw.1 r c :=
      congrFun ((nativeRawPacketEquiv v 36).apply_symm_apply _) a
    apply Prod.ext <;> funext r c
    · change nativeRawPacket _ (syndromeReadIndex (.inr (r,c))) = _
      rw [he,Equiv.symm_apply_apply]
    · change nativeRawPacket _ (syndromeReadIndex (.inl (r,c))) = _
      rw [he,Equiv.symm_apply_apply]
  left_inv a := syndromeRawPackets_injective v (by
    apply Prod.ext <;> funext r c
    · change nativeRawPacket ((nativeRawPacketEquiv v 36).symm _) (syndromeReadIndex (.inr (r,c))) = _
      rw [show nativeRawPacket ((nativeRawPacketEquiv v 36).symm _) = _ from
        (nativeRawPacketEquiv v 36).apply_symm_apply _,Equiv.symm_apply_apply]
    · change nativeRawPacket ((nativeRawPacketEquiv v 36).symm _) (syndromeReadIndex (.inl (r,c))) = _
      rw [show nativeRawPacket ((nativeRawPacketEquiv v 36).symm _) = _ from
        (nativeRawPacketEquiv v 36).apply_symm_apply _,Equiv.symm_apply_apply])

/-- Canonical serialization of the original X/Z Bell packet pair. -/
def nativeSingleBellRawEquiv (v : ℕ) : Qubits (2*(3*7^v)) ≃ BellRecord v where
  toFun raw := nativeBellRawPair (pairs := 1) raw 0
  invFun raw := (nativeRawPacketEquiv v 2).symm ![raw.1,raw.2]
  right_inv raw := by
    have he : nativeRawPacket ((nativeRawPacketEquiv v 2).symm ![raw.1,raw.2]) = ![raw.1,raw.2] :=
      (nativeRawPacketEquiv v 2).apply_symm_apply _
    apply Prod.ext
    · change nativeRawPacket _ 0 = _
      rw [he]
      rfl
    · change nativeRawPacket _ 1 = _
      rw [he]
      rfl
  left_inv a := nativeBellRawPair_injective v (by
    have he : nativeRawPacket ((nativeRawPacketEquiv v 2).symm
        ![(nativeBellRawPair (pairs := 1) a 0).1,(nativeBellRawPair (pairs := 1) a 0).2]) = _ :=
      (nativeRawPacketEquiv v 2).apply_symm_apply _
    apply Prod.ext
    · change nativeRawPacket _ 0 = _
      rw [he]
      rfl
    · change nativeRawPacket _ 1 = _
      rw [he]
      rfl)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

theorem syndromeSharedReadout {gates reports : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (raw : SyndromeRegisters (Report v)) (hCount : 36*(3*7^v) ≤ reports) (ψ : QState ambient) :
    let E := nativeSyndromeEval (P.syndromePlace node member)
    let reply := paddedOutcome hCount ((nativeSyndromeRawEquiv v).symm raw)
    ∀ (hGates : E.circ.flatten.length ≤ gates),
      sharedEvalCoreStep ψ (⟨E,le_rfl,hGates,reply⟩ : SharedEvalRecord ambient gates reports) =
        P.syndromeDecoderBranch node member raw ψ := by
  classical
  intro E reply hGates
  have hWidth : E.outW.length = 36*(3*7^v) := (packetCliffordEval_sizes _ _ _).2
  have h := sharedEvalCoreStep_paddedObserver E hWidth hCount hGates (nativeSyndromeRawEquiv v)
    (nativeSyndromeRawEquiv v).injective ((nativeSyndromeRawEquiv v).symm raw) ψ
  exact h.trans (by simp only [Equiv.apply_symm_apply]; rfl)

theorem decoderHSharedReadout {gates reports : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (raw : Fin 11 → BellRecord v) (g : Fin 11) (hCount : 2*(3*7^v) ≤ reports) (ψ : QState ambient) :
    let E := nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)
    let reply := paddedOutcome hCount ((nativeSingleBellRawEquiv v).symm (raw g))
    ∀ (hGates : E.circ.flatten.length ≤ gates),
      sharedEvalCoreStep ψ (⟨E,le_rfl,hGates,reply⟩ : SharedEvalRecord ambient gates reports) =
        P.decoderReadBranch node member raw g ψ := by
  classical
  intro E reply hGates
  have hWidth : E.outW.length = 2*(3*7^v) := (packetCliffordEval_sizes _ _ _).2
  have hObs := sharedEvalCoreStep_paddedObserver E hWidth hCount hGates (nativeSingleBellRawEquiv v)
    (nativeSingleBellRawEquiv v).injective ((nativeSingleBellRawEquiv v).symm (raw g)) ψ
  refine hObs.trans ?_
  simp only [Equiv.apply_symm_apply]
  funext x
  have h : (nativeSingleBellRawEquiv v) (evalReport E (2*(3*7^v)) x) = P.decoderBasisBellReport node member g x :=
    congrFun (nativeBellReadEval_rawPairs (pairs := 1) (P.decoderBellPlace node member g) x) 0
  rw [h]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
