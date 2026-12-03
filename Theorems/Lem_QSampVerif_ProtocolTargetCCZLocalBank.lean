import Theorems.Lem_QSampVerif_CCZNativeLocalUseBank
import Theorems.Lem_QSampVerif_ProtocolTargetCCZTypedReplay

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TriorthogonalCCZ CCZInjection

/-- The target gate and the native single-invocation proof use identical
packet slots. The latter numbers its full bank before selecting a member. -/
def targetCCZLocalBank : UseBankPacket ≃ (Fin 6 ⊕ TargetCCZAuxPacket) where
  toFun
    | .inl r => .inl r
    | .inr (.inl (g,s)) => .inr (.hadamard g s)
    | .inr (.inr (.inl (g,e))) => .inr (.gadget g e)
    | .inr (.inr (.inr (g,s))) => .inr (.lower g s)
  invFun
    | .inl r => .inl r
    | .inr (.hadamard g s) => .inr (.inl (g,s))
    | .inr (.gadget g e) => .inr (.inr (.inl (g,e)))
    | .inr (.lower g s) => .inr (.inr (.inr (g,s)))
  left_inv := by rintro (r | (⟨g,s⟩ | (⟨g,e⟩ | ⟨g,s⟩))) <;> rfl
  right_inv := by rintro (r | (⟨g,s⟩ | ⟨g,e⟩ | ⟨g,s⟩)) <;> rfl

theorem targetCCZLocalBank_apply (p : UseBankPacket) :
    targetCCZLocalBank p = Sum.map id TargetCCZAuxPacket.fromUseAddress (nativeLocalBankResolve 0 p) := by
  rcases p with r | (⟨g,s⟩ | (⟨g,e⟩ | ⟨g,s⟩))
  · rfl
  · exact congrArg Sum.inr (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g s)).symm
  · rfl
  · rfl

/-- Every chronologically selected member of a target CCZ uses the same
relative read slot as the physical single-invocation gadget. -/
theorem targetCCZLocalBank_readRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    targetCCZLocalBank (nativeLocalUseRole split tracks selected 0 s r) = targetCCZReadAddress split tracks selected s r := by
  rw [targetCCZLocalBank_apply,nativeLocalUseRole_resolve]
  rfl

/-- The checked single-invocation operator acts on the same physical wires
as the target command, including all of its selected auxiliary packets. -/
noncomputable def targetCCZLocalBankPlace {width ambient : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin width ↪ Fin ambient) :
    Fin (Fintype.card UseBankPacket) × Fin width ↪ Fin ambient :=
  (((useBankPacketIndex.symm.trans targetCCZLocalBank).toEmbedding).prodMap (Function.Embedding.refl _)).trans place

theorem targetCCZLocalBank_eval {v ambient : ℕ}
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (s : Fin 10) :
    nativeLocalUseEval split tracks selected 0 s (targetCCZLocalBankPlace place) =
      packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (targetCCZReadPlacement split tracks selected s place) := by
  dsimp only [nativeLocalUseEval]
  apply congrArg (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s))
  apply Function.Embedding.ext
  intro p
  change place (targetCCZLocalBank (useBankPacketIndex.symm (useBankPacketIndex (nativeLocalUseRole split tracks selected 0 s p.1))),p.2) =
    place (targetCCZReadAddress split tracks selected s p.1,p.2)
  rw [Equiv.symm_apply_apply,targetCCZLocalBank_readRole]

end QSampVerif
