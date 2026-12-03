import Theorems.Lem_QSampVerif_RealCopyTeleportation

set_option autoImplicit false

namespace QSampVerif

private abbrev OriginalRowKeys := (ZMod 2 × ZMod 8 × ZMod 2 × ZMod 8) × ZMod 2
private abbrev BeforeRead := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 8 × ZMod 8
private abbrev AfterRead := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 8 × ZMod 8 × ZMod 2

/-- Decode the raw bit at a fixed actual mask and recover the same raw
bit in the reverse calculation. -/
def mbqcReportDecodeEquiv (r : ZMod 2) : Bool ≃ ZMod 2 where
  toFun := fun b => decodedTeleportBit b r
  invFun := fun d => xor (decide (d = 1)) (decide (r = 1))
  left_inv := by revert r; decide
  right_inv := by revert r; decide

/-- Replace only the consumed report bit and the surviving private key.
The public masked command is retained unchanged along with all prior
key-independent raw records. -/
def mbqcAfterReadKeyEquiv (feedback : Bool) : BeforeRead × Bool ≃ AfterRead where
  toFun p :=
    let r := p.1.1
    let d := mbqcReportDecodeEquiv r p.2
    let old := (p.1.2.2.1,p.1.2.2.2.1)
    let new := if feedback then teleportOutputKeyEquiv d old else old
    (r,p.1.2.1,new.1,new.2,p.1.2.2.2.2,d)
  invFun p :=
    let r := p.1
    let d := p.2.2.2.2.2
    let new := (p.2.2.1,p.2.2.2.1)
    let old := if feedback then (teleportOutputKeyEquiv d).symm new else new
    ((r,p.2.1,old.1,old.2,p.2.2.2.2.1),(mbqcReportDecodeEquiv r).symm d)
  left_inv := by
    rintro ⟨⟨r,x,s,a,δ⟩,b⟩
    cases feedback <;> simp only [Bool.false_eq_true,if_false,if_true,Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨r,x,s,a,δ,d⟩
    cases feedback <;> simp only [Bool.false_eq_true,if_false,if_true,Prod.mk.eta,Equiv.apply_symm_apply]

/-- Reindex the four original MBQC pad coordinates, the independent
measurement mask, and the actual raw reply bit. The new coordinates
are the consumed Pauli masks, surviving key, command, and decoded bit. -/
def mbqcMeasuredKeyEquiv (γ : ZMod 8) (feedback : Bool) : OriginalRowKeys × Bool ≃ AfterRead :=
  ((teleportKeyEquiv γ).prodCongr (Equiv.refl Bool)).trans (mbqcAfterReadKeyEquiv feedback)

/-- The original key average with outcome weights intact can be rewritten
using the exact command and surviving key, for any matrix or density
value of the branch. The outgoing raw bit remains recoverable through
the mask and decoded report. -/
theorem mbqcMeasuredKeyEquiv_sum {A : Type*} [AddCommMonoid A] (γ : ZMod 8) (feedback : Bool)
    (branch : OriginalRowKeys × Bool → A) :
    (∑ old, branch old) = ∑ new, branch ((mbqcMeasuredKeyEquiv γ feedback).symm new) :=
  ((mbqcMeasuredKeyEquiv γ feedback).symm.sum_comp branch).symm

end QSampVerif
