import Theorems.Lem_QSampVerif_CCZNativeHonestUseEnvironment
import Theorems.Lem_QSampVerif_CCZNativeHonestControlledUse
import Theorems.Lem_QSampVerif_CCZNativeHonestFirstUse

set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 2050000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose Distillation
open scoped BigOperators

private theorem resourceEndpoint_not_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (a : BellResourceSite (controlledInputSites split tracks)) (r : Fin 2) :
    controlledEndpointEquiv split tracks (.inl a.1) ≠ .inl r := by
  intro h
  have he := (controlledEndpointEquiv split tracks).injective (h.trans (controlledEndpointEquiv_data split tracks r).symm)
  exact a.2 ⟨r,(Sum.inl.inj he).symm⟩

/-- A measured resource coordinate, with the two live data inputs
excluded by the Bell resource-site chart. -/
def nativeControlledResourceRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (a : BellResourceSite (controlledInputSites split tracks)) : GadgetMemberEndpoint 2 ⊕ Fin 2 :=
  match h : controlledEndpointEquiv split tracks (.inl a.1) with
  | .inl r => (resourceEndpoint_not_data split tracks a r h).elim
  | .inr b => b

theorem nativeControlledResourceRole_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (a : BellResourceSite (controlledInputSites split tracks)) :
    controlledEndpointEquiv split tracks (.inl a.1) = .inr (nativeControlledResourceRole split tracks a) := by
  unfold nativeControlledResourceRole
  split
  · rename_i r hr
    exact (resourceEndpoint_not_data split tracks a r hr).elim
  · assumption

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- The honest H resource on its original physical endpoints. -/
noncomputable def literalUseHadamardColumn (π : Equiv.Perm (Positions v)) (keys : Fin 4 → Fin 2 → Pad (Positions v))
    (h : Fin 4) (x : Qubits ambient) : ℂ :=
  let a := (ambientPacketBasis (P.originalUseHadamardPairPlace node member i h) x).1
  encryptedHadamardResource v π (keys h 0) (keys h 1) (a 0) (a 1)

/-- The honest selected controlled member on all its original measured
auxiliary endpoints and both retained tracks, including lower zero inputs. -/
noncomputable def literalUseControlledColumn (π : Equiv.Perm (Positions v))
    (p q : Fin 3 → Fin 8 → Pad (Positions v)) (out : Fin 3 → Fin 4 → Pad (Positions v))
    (g : Fin 3) (x : Qubits ambient) : ℂ :=
  controlledResourceCipher split tracks π (p g) (q g) (out g) (member node i g)
    (fun a => P.useControlledBellPackets node member split tracks i g x a.1)
    (fun s => P.decoderPacketReport x (useControlledOutputPacket node member tracks i g s))

private def futureControlledSlot (s : Fin 10) (g : Fin 3) (h : s.val < (cczUseControlCut g).val)
    (e : GadgetMemberEndpoint 2 ⊕ Fin 2) : {a : CCZNodeAuxPacket // FutureUsePacket i s a} := by
  refine ⟨controlledUseResourceAddress node member i g e,?_⟩
  cases e with
  | inl e => exact FutureUsePacket.gadget g ((member node i g,e.1),e.2) h
  | inr e => exact FutureUsePacket.lower g e h

private theorem literalUseControlledColumn_future (π : Equiv.Perm (Positions v))
    (p q : Fin 3 → Fin 8 → Pad (Positions v)) (out : Fin 3 → Fin 4 → Pad (Positions v))
    (s : Fin 10) (g : Fin 3) (h : s.val < (cczUseControlCut g).val) (x : Qubits ambient) :
    P.literalUseControlledColumn node member split tracks i π p q out g x =
      controlledResourceCipher split tracks π (p g) (q g) (out g) (member node i g)
        (fun a => P.futureUseBasis node i s x
          (futureControlledSlot node member i s g h (nativeControlledResourceRole split tracks a)))
        (fun r => P.futureUseBasis node i s x (futureControlledSlot node member i s g h (.inl ((false,tracks r),1)))) := by
  unfold literalUseControlledColumn
  congr 1
  funext a r
  rw [P.useControlledBellPackets_at node member split tracks i g x a.1 r]
  rw [P.useReadPlace_controlled_resource node member i split tracks g a.1 (nativeControlledResourceRole split tracks a)
    (nativeControlledResourceRole_eq split tracks a) (finProdFinEquiv r)]
  rfl

/-- Pending honest auxiliary factors on the original physical bank, after
`n` groups have consumed their fresh resources. -/
noncomputable def literalUseResourceTail (π : Equiv.Perm (Positions v))
    (H : Fin 4 → Fin 2 → Pad (Positions v)) (p q : Fin 3 → Fin 8 → Pad (Positions v))
    (out : Fin 3 → Fin 4 → Pad (Positions v)) (n : Fin 11) (x : Qubits ambient) : ℂ :=
  (∏ h : Fin 4, if n.val ≤ (cczUseOpenHadamard h).val then P.literalUseHadamardColumn node member i π H h x else 1) *
    (∏ g : Fin 3, if n.val ≤ (cczUseControlCut g).val then P.literalUseControlledColumn node member split tracks i π p q out g x else 1)

/-- A literal command leaves every unopened later resource factor unchanged.
All amplitudes are kept coherent, including the selected lower outputs. -/
theorem runUseGroup_mul_resourceTail (π : Equiv.Perm (Positions v))
    (H : Fin 4 → Fin 2 → Pad (Positions v)) (p q : Fin 3 → Fin 8 → Pad (Positions v))
    (out : Fin 3 → Fin 4 → Pad (Positions v)) (s : Fin 10) (ψ : QState ambient) :
    P.runUseGroup node member split tracks i s
      (fun x => ψ x * P.literalUseResourceTail node member split tracks i π H p q out s.succ x) =
      fun x => P.runUseGroup node member split tracks i s ψ x * P.literalUseResourceTail node member split tracks i π H p q out s.succ x := by
  let R := {a : CCZNodeAuxPacket // FutureUsePacket i s a} → Report v
  let Hadamard (basis : R) :=
    ∏ h : Fin 4, if ht : s.val < (cczUseOpenHadamard h).val then
      encryptedHadamardResource v π (H h 0) (H h 1)
        (basis ⟨CCZNodeAuxPacket.useH i h 0,FutureUsePacket.hadamard h 0 ht⟩)
        (basis ⟨CCZNodeAuxPacket.useH i h 1,FutureUsePacket.hadamard h 1 ht⟩) else 1
  let Controlled (basis : R) :=
    ∏ g : Fin 3, if ht : s.val < (cczUseControlCut g).val then
      controlledResourceCipher split tracks π (p g) (q g) (out g) (member node i g)
        (fun a => basis (futureControlledSlot node member i s g ht (nativeControlledResourceRole split tracks a)))
        (fun r => basis (futureControlledSlot node member i s g ht (.inl ((false,tracks r),1)))) else 1
  let F (basis : R) := Hadamard basis * Controlled basis
  have hTail (x : Qubits ambient) : P.literalUseResourceTail node member split tracks i π H p q out s.succ x =
      F (P.futureUseBasis node i s x) := by
    unfold literalUseResourceTail F
    apply congrArg₂ (fun a b : ℂ => a * b)
    · unfold Hadamard
      apply Finset.prod_congr rfl
      intro h _
      by_cases hh : s.val < (cczUseOpenHadamard h).val
      · rw [if_pos (show s.succ.val ≤ (cczUseOpenHadamard h).val from hh),dif_pos hh]
        rfl
      · rw [if_neg (show ¬ s.succ.val ≤ (cczUseOpenHadamard h).val from hh),dif_neg hh]
    · unfold Controlled
      apply Finset.prod_congr rfl
      intro g _
      by_cases hg : s.val < (cczUseControlCut g).val
      · rw [if_pos (show s.succ.val ≤ (cczUseControlCut g).val from hg),dif_pos hg]
        exact P.literalUseControlledColumn_future node member split tracks i π p q out s g hg x
      · rw [if_neg (show ¬ s.succ.val ≤ (cczUseControlCut g).val from hg),dif_neg hg]
  simp only [hTail]
  exact P.runUseGroup_mul_future node member split tracks i s ψ F

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
