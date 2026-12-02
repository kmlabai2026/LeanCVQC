import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister
import Theorems.Lem_QSampVerif_ParallelEncryptedBell

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

private theorem cipherBasis_entry (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (a : Report v) (b : Bool) :
    cipherBasis v π p b a = sign (p.z ⬝ᵥ (a + p.x)) *
      if zeroTraps (rawZIndex π p a) then plusTrapScale (Fin (7 ^ v)) *
        (CSS.logicalState v b).ofLp (bitsOfZMod (dataPart (rawZIndex π p a))) else 0 := by
  classical
  unfold cipherBasis encrypt encodeWithTraps
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem encodedPairKernel_eq_tensor (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (a b : Report v) (label : BellLabel) :
    encodedPairKernel v π p q a b label = cipherBasis v π p label.1 a * cipherBasis v π q label.2 b := by
  unfold encodedPairKernel
  rw [cipherBasis_entry, cipherBasis_entry, sign_add]
  by_cases ha : zeroTraps (rawZIndex π p a) <;> by_cases hb : zeroTraps (rawZIndex π q b) <;>
    simp only [ha,hb,and_true,and_false,if_true,if_false,mul_zero,zero_mul]
  ring

/-- Label a consumed Bell packet by its original pair number and its left or
right member. This is only a change of basis addresses. -/
def bellPacketBits (N : ℕ) : (Fin N → BellLabel) ≃ (Fin N × Bool → Bool) where
  toFun b p := if p.2 then (b p.1).2 else (b p.1).1
  invFun x i := (x (i,false),x (i,true))
  left_inv b := rfl
  right_inv x := by
    funext p
    rcases p with ⟨i,b⟩
    cases b <;> rfl

abbrev BellResourceSite {I : Type*} {m : ℕ} (readData : Fin m ↪ I) := {i : I // i ∉ Set.range readData}

/-- Separate the selected first-layer upper input sites from all resource
packets, with the audited physical and logical wire order preserved. -/
noncomputable def bellPacketSplit {m N : ℕ} (readData : Fin m ↪ Fin N × Bool) :
    (Fin N → BellLabel) ≃ (Qubits m × (BellResourceSite readData → Bool)) :=
  let E := ((Equiv.ofInjective readData readData.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl fun j => j ∈ Set.range readData)
  (bellPacketBits N).trans ((Equiv.arrowCongr E.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ Bool))

def packetData {A : Type*} {N : ℕ} (left right : Fin N → A) (p : Fin N × Bool) : A :=
  if p.2 then right p.1 else left p.1

/-- The literally supplied data ciphertext factors from a fresh gadget's
encoded resource packets before any physical Bell read. -/
theorem encodeBellPairs_selected_factor {Ref : Type*} {v m N : ℕ} (readData : Fin m ↪ Fin N × Bool)
    (π : Equiv.Perm (Positions v)) (p q : Fin N → Pad (Positions v))
    (ψ : Qubits m → Ref → ℂ) (resource : (BellResourceSite readData → Bool) → Ref → ℂ)
    (raw : Fin N → BellRecord v) (r : Ref) :
    let k := packetData p q
    let a := packetData (fun i => (raw i).1) (fun i => (raw i).2)
    encodeBellPairs v N π p q (fun l t => ψ ((bellPacketSplit readData l).1) t *
      resource ((bellPacketSplit readData l).2) t) raw r =
      encodeRegister v m π (k ∘ readData) ψ (a ∘ readData) r *
        (∑ b : BellResourceSite readData → Bool, (∏ i : BellResourceSite readData, cipherBasis v π (k i.1) (b i) (a i.1)) *
          resource b r) := by
  classical
  dsimp only
  let κ := packetData p q
  let α := packetData (fun i => (raw i).1) (fun i => (raw i).2)
  let E : Fin m ⊕ BellResourceSite readData ≃ Fin N × Bool :=
    ((Equiv.ofInjective readData readData.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl fun j => j ∈ Set.range readData)
  let S := bellPacketSplit readData
  unfold encodeBellPairs encodeRegister
  rw [← Equiv.sum_comp S.symm, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  let l := S.symm (u,z)
  have hs : S l = (u,z) := S.apply_symm_apply (u,z)
  have ha (i : Fin m) : bellPacketBits N l (readData i) = u i :=
    congrFun (congrArg Prod.fst hs) i
  have hb (i : BellResourceSite readData) : bellPacketBits N l i.1 = z i :=
    congrFun (congrArg Prod.snd hs) i
  have hPacket : (∏ i, encodedPairKernel v π (p i) (q i) (raw i).1 (raw i).2 (l i)) =
      (∏ i, cipherBasis v π (κ (readData i)) (u i) (α (readData i))) *
        (∏ i : BellResourceSite readData, cipherBasis v π (κ i.1) (z i) (α i.1)) := by
    let f := fun x : Fin N × Bool => cipherBasis v π (κ x) (bellPacketBits N l x) (α x)
    have hAll : (∏ x, f x) = ∏ i, encodedPairKernel v π (p i) (q i) (raw i).1 (raw i).2 (l i) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [encodedPairKernel_eq_tensor, Fintype.prod_bool]
      exact mul_comm _ _
    rw [← hAll, ← Equiv.prod_comp E f, Fintype.prod_sum_type]
    change (∏ i, cipherBasis v π (κ (readData i)) (bellPacketBits N l (readData i)) (α (readData i))) *
      (∏ i : BellResourceSite readData, cipherBasis v π (κ i.1) (bellPacketBits N l i.1) (α i.1)) = _
    simp only [ha,hb]
  change (∏ i, encodedPairKernel v π (p i) (q i) (raw i).1 (raw i).2 (l i)) *
      (ψ (S l).1 r * resource (S l).2 r) = _
  rw [hPacket, hs]
  ac_rfl

end QSampVerif.TrapCode
