import Theorems.Lem_QSampVerif_ProtocolTargetCCZGateRegisterChart
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardLoadedInputChart

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

def targetGateFreshBasisAt (v : ℕ) {n : ℕ} : Option (RealInstr n) → Type
  | some (.h _) => BellRecord v
  | some (.ccz _ _ _) => TargetCCZGateFreshBasis v
  | none => Unit

def targetGateFreshBasis (v lam : ℕ) (C : TargetCircuit) (i : ℕ) : Type :=
  targetGateFreshBasisAt v (compiledTargetWord lam C)[i]?

def targetGateRetiredBasisAt (v : ℕ) {n : ℕ} : Option (RealInstr n) → Type
  | some (.ccz _ _ _) => TargetCCZGateRetiredBasis v
  | _ => Unit

def targetGateRetiredBasis (v lam : ℕ) (C : TargetCircuit) (i : ℕ) : Type :=
  targetGateRetiredBasisAt v (compiledTargetWord lam C)[i]?

noncomputable instance targetGateFreshBasisFintype (v lam : ℕ) (C : TargetCircuit) (i : ℕ) : Fintype (targetGateFreshBasis v lam C i) := by
  unfold targetGateFreshBasis targetGateFreshBasisAt
  split <;> infer_instance

noncomputable instance targetGateRetiredBasisFintype (v lam : ℕ) (C : TargetCircuit) (i : ℕ) : Fintype (targetGateRetiredBasis v lam C i) := by
  unfold targetGateRetiredBasis targetGateRetiredBasisAt
  split <;> infer_instance

/-- The original fresh packets are arranged in compiled instruction order. -/
def targetGateFutureBasis (v lam : ℕ) (C : TargetCircuit) : ℕ → ℕ → Type
  | _,0 => Unit
  | i,h+1 => targetGateFreshBasis v lam C i × targetGateFutureBasis v lam C (i+1) h

/-- Retired packets are carried without changing their original values. -/
def targetGatePastBasis (v lam : ℕ) (C : TargetCircuit) (R : Type) : ℕ → Type
  | 0 => R
  | i+1 => targetGateRetiredBasis v lam C i × targetGatePastBasis v lam C R i

noncomputable instance targetGateFutureBasisFintype (v lam : ℕ) (C : TargetCircuit) : ∀ i h, Fintype (targetGateFutureBasis v lam C i h)
  | _,0 => inferInstanceAs (Fintype Unit)
  | i,h+1 => @instFintypeProd _ _ inferInstance (targetGateFutureBasisFintype v lam C (i+1) h)

noncomputable instance targetGatePastBasisFintype (v lam : ℕ) (C : TargetCircuit) (R : Type) [Fintype R] : ∀ i, Fintype (targetGatePastBasis v lam C R i)
  | 0 => inferInstanceAs (Fintype R)
  | i+1 => @instFintypeProd _ _ inferInstance (targetGatePastBasisFintype v lam C R i)

/-- Each whole-gate boundary retains the full compiled register, the
original unopened state and all earlier retired packets. -/
abbrev TargetGateBoundaryBasis (v lam : ℕ) (C : TargetCircuit) (R : Type) (i : ℕ) :=
  RegisterBasis v (Width lam C) ×
    (targetGateFutureBasis v lam C i ((compiledTargetWord lam C).length-i) × targetGatePastBasis v lam C R i)

abbrev TargetGateOutside (v lam : ℕ) (C : TargetCircuit) (R : Type) (i : ℕ) :=
  targetGateFutureBasis v lam C (i+1) ((compiledTargetWord lam C).length-(i+1)) × targetGatePastBasis v lam C R i

theorem targetGateRemaining_succ {lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) :
    (compiledTargetWord lam C).length-i.val = (compiledTargetWord lam C).length-(i.val+1)+1 := by
  have hi := i.isLt
  omega

noncomputable def targetGateBoundaryOpen {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) :
    TargetGateBoundaryBasis v lam C R i ≃
      RegisterBasis v (Width lam C) × targetGateFreshBasis v lam C i × TargetGateOutside v lam C R i :=
  let length := Equiv.cast (congrArg (targetGateFutureBasis v lam C i.val) (targetGateRemaining_succ i))
  (Equiv.refl _).prodCongr ((length.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

def targetGateBoundaryClose {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) :
    (RegisterBasis v (Width lam C) × targetGateRetiredBasis v lam C i × TargetGateOutside v lam C R i) ≃
      TargetGateBoundaryBasis v lam C R (i.val+1) where
  toFun x := (x.1,x.2.2.1,x.2.1,x.2.2.2)
  invFun x := (x.1,x.2.2.1,x.2.1,x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem targetGateFresh_hadamard {lam : ℕ} {C : TargetCircuit}
    (v : ℕ) (i : Fin (compiledTargetWord lam C).length) (r : Fin (Width lam C))
    (h : (compiledTargetWord lam C)[i] = .h r) : targetGateFreshBasis v lam C i = BellRecord v := by
  change (compiledTargetWord lam C)[i.val] = _ at h
  rw [targetGateFreshBasis,List.getElem?_eq_getElem i.isLt,h]
  rfl

theorem targetGateRetired_hadamard {lam : ℕ} {C : TargetCircuit}
    (v : ℕ) (i : Fin (compiledTargetWord lam C).length) (r : Fin (Width lam C))
    (h : (compiledTargetWord lam C)[i] = .h r) : targetGateRetiredBasis v lam C i = Unit := by
  change (compiledTargetWord lam C)[i.val] = _ at h
  rw [targetGateRetiredBasis,List.getElem?_eq_getElem i.isLt,h]
  rfl

private theorem targetGateFresh_ccz {lam : ℕ} {C : TargetCircuit}
    (v : ℕ) (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (Width lam C))
    (h : (compiledTargetWord lam C)[i] = .ccz x y z) : targetGateFreshBasis v lam C i = TargetCCZGateFreshBasis v := by
  change (compiledTargetWord lam C)[i.val] = _ at h
  rw [targetGateFreshBasis,List.getElem?_eq_getElem i.isLt,h]
  rfl

theorem targetGateRetired_ccz {lam : ℕ} {C : TargetCircuit}
    (v : ℕ) (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (Width lam C))
    (h : (compiledTargetWord lam C)[i] = .ccz x y z) : targetGateRetiredBasis v lam C i = TargetCCZGateRetiredBasis v := by
  change (compiledTargetWord lam C)[i.val] = _ at h
  rw [targetGateRetiredBasis,List.getElem?_eq_getElem i.isLt,h]
  rfl

/-- The literal H local matrix opens its two original fresh packet
coordinates and leaves future and retired coordinates as its reference. -/
noncomputable def targetGateHadamardInput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (r : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .h r) :
    TargetGateBoundaryBasis v lam C R i ≃ LoadedHadamardBasis v (Width lam C) (TargetGateOutside v lam C R i) :=
  (targetGateBoundaryOpen R i).trans (((Equiv.prodAssoc _ _ _).symm).trans
    ((((Equiv.prodComm _ _).trans ((Equiv.cast (targetGateFresh_hadamard v i r h)).prodCongr (Equiv.refl _))).prodCongr
      (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

noncomputable def targetGateHadamardOutput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (r : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .h r) :
    (RegisterBasis v (Width lam C) × TargetGateOutside v lam C R i) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
  let insert : TargetGateOutside v lam C R i ≃ targetGateRetiredBasis v lam C i × TargetGateOutside v lam C R i :=
    (Equiv.uniqueProd _ Unit).symm.trans ((Equiv.cast (targetGateRetired_hadamard v i r h).symm).prodCongr (Equiv.refl _))
  ((Equiv.refl _).prodCongr insert).trans (targetGateBoundaryClose R i)

abbrev TargetCCZGateOutside (v lam : ℕ) (C : TargetCircuit) (R : Type) (i : ℕ)
    (operand : Fin 3 ↪ Fin (Width lam C)) :=
  (Fin 3 → GadgetMemberEndpoint 2 → Report v) × ((OutsideSelection operand → Report v) × TargetGateOutside v lam C R i)

noncomputable instance targetCCZGateOutsideFintype {lam : ℕ} {C : TargetCircuit} (v : ℕ) (R : Type) [Fintype R]
    (i : Fin (compiledTargetWord lam C).length) (operand : Fin 3 ↪ Fin (Width lam C)) :
    Fintype (TargetCCZGateOutside v lam C R i operand) := by
  let selectedComplement : Fintype (OutsideSelection operand) :=
    Fintype.ofInjective (fun j : OutsideSelection operand => j.val) Subtype.val_injective
  let unknown : Fintype (OutsideSelection operand → Report v) :=
    @Pi.instFintype _ _ (Classical.decEq _) selectedComplement (fun _ => inferInstance)
  let inactive : Fintype (Fin 3 → GadgetMemberEndpoint 2 → Report v) := Pi.instFintype
  let future := targetGateFutureBasisFintype v lam C (i.val+1) ((compiledTargetWord lam C).length-(i.val+1))
  let past := targetGatePastBasisFintype v lam C R i.val
  exact @instFintypeProd _ _ inactive (@instFintypeProd _ _ unknown (@instFintypeProd _ _ future past))

noncomputable def targetGateCCZInput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz x y z)
    (operand : Fin 3 ↪ Fin (Width lam C))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) :
    TargetGateBoundaryBasis v lam C R i ≃ NativeUseRegister v split tracks 0 (TargetCCZGateOutside v lam C R i operand) :=
  (targetGateBoundaryOpen R i).trans (((Equiv.refl _).prodCongr ((Equiv.cast (targetGateFresh_ccz v i x y z h)).prodCongr
    (Equiv.refl _))).trans (targetCCZSelectedRegisterInput v operand split tracks selected _))

noncomputable def targetGateCCZOutput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz x y z)
    (operand : Fin 3 ↪ Fin (Width lam C))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    NativeUseRegister v split tracks 10 (TargetCCZGateOutside v lam C R i operand) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
  (targetCCZSelectedRegisterOutput v operand split tracks _).trans
    (((Equiv.refl _).prodCongr ((Equiv.cast (targetGateRetired_ccz v i x y z h).symm).prodCongr (Equiv.refl _))).trans
      (targetGateBoundaryClose R i))

end QSampVerif
