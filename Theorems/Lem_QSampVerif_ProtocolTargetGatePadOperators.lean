import Theorems.Lem_QSampVerif_ProtocolTargetGateBasis
import Theorems.Lem_QSampVerif_ProtocolTargetReadPadTape

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private abbrev PadPair (v : ℕ) := Report v × Report v

/-- The original retained ciphertext pads of one CCZ gate, on the lower
outputs and every unopened member endpoint. -/
noncomputable def targetCCZGateRetiredPad {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : UseDiscardedPads (PadPair v) × TargetCCZInactivePads v) :
    Matrix (TargetCCZGateRetiredBasis v) (TargetCCZGateRetiredBasis v) ℂ :=
  let lower := packetBankPadMatrix π (fun j : Fin 6 =>
    let s := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm j
    padComponents _ (p.1 s.1 s.2))
  let inactive := (packetBankPadMatrix π (fun s : Fin 3 × GadgetMemberEndpoint 2 =>
    padComponents _ (p.2 s.1 s.2))).submatrix (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
  lower ⊗ₖ inactive

/-- The actual fresh pads on a whole original CCZ bank, in physical
packet coordinates prior to opening the selected member. -/
noncomputable def targetCCZGateFreshPad {v : ℕ} (π : Equiv.Perm (Positions v)) (p : TargetCCZPhysicalFreshPads v) :
    Matrix (TargetCCZGateFreshBasis v) (TargetCCZGateFreshBasis v) ℂ :=
  packetBankPadMatrix π (padComponents _ ∘ p.1) ⊗ₖ packetBankPadMatrix π (padComponents _ ∘ p.2)

/-- The original compiled fresh pad fields indexed by the actual gate. -/
private def targetGateFreshKeysAt (v : ℕ) {n : ℕ} : Option (RealInstr n) → Type
  | some (.h _) => PadPair v × PadPair v
  | some (.ccz _ _ _) => TargetCCZPhysicalFreshPads v
  | none => Unit

private theorem targetGateFreshKeysAt_actual {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) :
    (targetCompiledGatePadCut π split tracks b i).Fresh = targetGateFreshKeysAt v (compiledTargetWord lam C)[i]? := by
  by_cases hi : i < (compiledTargetWord lam C).length
  · let j : Fin (compiledTargetWord lam C).length := ⟨i,hi⟩
    cases hGate : (compiledTargetWord lam C)[i] with
    | h r =>
      have h : (compiledTargetWord lam C)[j] = .h r := hGate
      rw [targetCompiledGatePadCut_hadamard π split tracks b j r h,List.getElem?_eq_getElem hi,hGate]
      rfl
    | ccz x y z =>
      let op : Fin 3 → Fin (Width lam C) := ![x,y,z]
      have h : (compiledTargetWord lam C)[j] = .ccz (op 0) (op 1) (op 2) := hGate
      rw [targetCompiledGatePadCut_ccz π split tracks b j op h,List.getElem?_eq_getElem hi,hGate]
      rfl
  · rw [targetCompiledGatePadCut,dif_neg hi,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hi)]
    rfl

private noncomputable def targetGateFreshPadAt {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    (g : Option (RealInstr n)) → targetGateFreshKeysAt v g →
      Matrix (targetGateFreshBasisAt v g) (targetGateFreshBasisAt v g) ℂ
  | some (.h _), p => packetPairPadMatrix v π (padComponents _ p.1) (padComponents _ p.2)
  | some (.ccz _ _ _), p => targetCCZGateFreshPad π p
  | none, _ => 1

/-- Every original gate's fresh pad matrix acts on its actual prepared
coordinate type, using the same key fields as the compiled tape. -/
noncomputable def targetGateFreshPad {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    Matrix (targetGateFreshBasis v lam C i) (targetGateFreshBasis v lam C i) ℂ :=
  targetGateFreshPadAt π (compiledTargetWord lam C)[i]?
    (cast (targetGateFreshKeysAt_actual π split tracks b i) p)

private theorem targetGateFreshPadAt_reindex {v n : ℕ} (π : Equiv.Perm (Positions v))
    {g g' : Option (RealInstr n)} (e : g = g') (p : targetGateFreshKeysAt v g) :
    let E := Equiv.cast (congrArg (targetGateFreshBasisAt v) e)
    (targetGateFreshPadAt π g p).submatrix E.symm E.symm =
      targetGateFreshPadAt π g' (cast (congrArg (targetGateFreshKeysAt v) e) p) := by
  cases e
  rfl

theorem targetGateFreshPad_hadamard {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (r : Fin (Width lam C))
    (h : (compiledTargetWord lam C)[i] = .h r) (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    let E := Equiv.cast (targetGateFresh_hadamard v i r h)
    let p' : PadPair v × PadPair v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard π split tracks b i r h)) p
    (targetGateFreshPad π split tracks b i p).submatrix E.symm E.symm =
      packetPairPadMatrix v π (padComponents _ p'.1) (padComponents _ p'.2) := by
  intro E p'
  have hTag : (compiledTargetWord lam C)[i.val]? = some (.h r) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some h)
  have hMain := targetGateFreshPadAt_reindex π hTag (cast (targetGateFreshKeysAt_actual π split tracks b i) p)
  change (targetGateFreshPad π split tracks b i p).submatrix E.symm E.symm = _ at hMain
  rw [hMain]
  have hp := cast_cast (targetGateFreshKeysAt_actual π split tracks b i) (congrArg (targetGateFreshKeysAt v) hTag) p
  exact congrArg (fun key : PadPair v × PadPair v => packetPairPadMatrix v π
    (padComponents _ key.1) (padComponents _ key.2)) hp

theorem targetGateFreshPad_ccz {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (op : Fin 3 → Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2))
    (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    let E := Equiv.cast (targetGateFresh_ccz v i (op 0) (op 1) (op 2) h)
    let p' : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i op h)) p
    (targetGateFreshPad π split tracks b i p).submatrix E.symm E.symm = targetCCZGateFreshPad π p' := by
  intro E p'
  have hTag : (compiledTargetWord lam C)[i.val]? = some (.ccz (op 0) (op 1) (op 2)) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some h)
  have hMain := targetGateFreshPadAt_reindex π hTag (cast (targetGateFreshKeysAt_actual π split tracks b i) p)
  change (targetGateFreshPad π split tracks b i p).submatrix E.symm E.symm = _ at hMain
  rw [hMain]
  exact congrArg (targetCCZGateFreshPad π)
    (cast_cast (targetGateFreshKeysAt_actual π split tracks b i) (congrArg (targetGateFreshKeysAt v) hTag) p)

/-- The retired pad coordinates of a compiled instruction. -/
def targetGateRetiredKeysAt (v : ℕ) {n : ℕ} : Option (RealInstr n) → Type
  | some (.ccz _ _ _) => UseDiscardedPads (PadPair v) × TargetCCZInactivePads v
  | _ => Unit

theorem targetGateRetiredKeysAt_actual (v lam : ℕ) (C : TargetCircuit) (i : ℕ) :
    targetReadRetiredPads v lam C i = targetGateRetiredKeysAt v (compiledTargetWord lam C)[i]? := by
  unfold targetReadRetiredPads
  cases (compiledTargetWord lam C)[i]? with
  | none => rfl
  | some g => cases g <;> rfl

noncomputable def targetGateRetiredPadAt {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    (g : Option (RealInstr n)) → targetGateRetiredKeysAt v g →
      Matrix (targetGateRetiredBasisAt v g) (targetGateRetiredBasisAt v g) ℂ
  | some (.ccz _ _ _), p => targetCCZGateRetiredPad π p
  | some (.h _), _ => 1
  | none, _ => 1

/-- Each gate retires precisely the original unconsumed pad fields. -/
noncomputable def targetGateRetiredPad {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (i : ℕ) (p : targetReadRetiredPads v lam C i) :
    Matrix (targetGateRetiredBasis v lam C i) (targetGateRetiredBasis v lam C i) ℂ :=
  targetGateRetiredPadAt π (compiledTargetWord lam C)[i]? (cast (targetGateRetiredKeysAt_actual v lam C i) p)

private theorem targetGateRetiredPadAt_reindex {v n : ℕ} (π : Equiv.Perm (Positions v))
    {g g' : Option (RealInstr n)} (e : g = g') (p : targetGateRetiredKeysAt v g) :
    let E := Equiv.cast (congrArg (targetGateRetiredBasisAt v) e)
    (targetGateRetiredPadAt π g p).submatrix E.symm E.symm =
      targetGateRetiredPadAt π g' (cast (congrArg (targetGateRetiredKeysAt v) e) p) := by
  cases e
  rfl

/-- The canonical carried CCZ retired pad includes exactly both original
fields produced by the reindexed local pad history. -/
theorem targetGateRetiredPad_ccz {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    {i : ℕ} {x y z : Fin (Width lam C)} (h : (compiledTargetWord lam C)[i]? = some (.ccz x y z))
    (p : targetReadRetiredPads v lam C i) :
    let E := Equiv.cast (congrArg (targetGateRetiredBasisAt v) h)
    let key := cast ((targetGateRetiredKeysAt_actual v lam C i).trans (congrArg (targetGateRetiredKeysAt v) h)) p
    (targetGateRetiredPad π i p).submatrix E.symm E.symm = targetCCZGateRetiredPad π key :=
  (targetGateRetiredPadAt_reindex π h (cast (targetGateRetiredKeysAt_actual v lam C i) p)).trans
    (congrArg (targetCCZGateRetiredPad π)
      (cast_cast (targetGateRetiredKeysAt_actual v lam C i) (congrArg (targetGateRetiredKeysAt v) h) p))

theorem targetGateRetiredPad_hadamard {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    {i : ℕ} {x : Fin (Width lam C)} (h : (compiledTargetWord lam C)[i]? = some (.h x))
    (p : targetReadRetiredPads v lam C i) :
    let E := Equiv.cast (congrArg (targetGateRetiredBasisAt v) h)
    (targetGateRetiredPad π i p).submatrix E.symm E.symm = 1 :=
  targetGateRetiredPadAt_reindex π h (cast (targetGateRetiredKeysAt_actual v lam C i) p)

/-- The independent original fresh keys act as a tensor in compiled
order, including both members of every unopened gadget. -/
noncomputable def targetGateFuturePad {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    (i h : ℕ) → targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h →
      Matrix (targetGateFutureBasis v lam C i h) (targetGateFutureBasis v lam C i h) ℂ
  | _,0,_ => 1
  | i,h+1,p => targetGateFreshPad π split tracks b i p.1 ⊗ₖ targetGateFuturePad π split tracks b (i+1) h p.2

/-- The same original fresh key fields are available for every strict
refinement and every trap permutation. -/
def targetGateFreshRefinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i : ℕ) :
    (targetCompiledGatePadCut π split tracks b i).Fresh ≃
      (targetCompiledGatePadCut π' split tracks d i).Fresh :=
  (Equiv.cast (targetGateFreshKeysAt_actual π split tracks b i)).trans
    (Equiv.cast (targetGateFreshKeysAt_actual π' split tracks d i)).symm

/-- The fresh-key equivalence only transports the type of the same
original key fields. -/
theorem targetGateFreshRefinementEquiv_apply_cast {v lam : ℕ} {C : TargetCircuit}
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i : ℕ)
    (h : (targetCompiledGatePadCut π split tracks b i).Fresh = (targetCompiledGatePadCut π' split tracks d i).Fresh)
    (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    targetGateFreshRefinementEquiv π π' split tracks b d i p = cast h p := by
  change cast _ (cast _ p) = cast h p
  simp only [cast_cast]

/-- Reuse the original fresh key tape under another choice of saved
strict reports, preserving every packet key in chronological order. -/
def targetGateFutureRefinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) :
    (i h : ℕ) → targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h ≃
      targetFreshPadSuffix (targetCompiledGatePadCut π' split tracks d) i h
  | _,0 => Equiv.refl Unit
  | i,h+1 => (targetGateFreshRefinementEquiv π π' split tracks b d i).prodCongr
      (targetGateFutureRefinementEquiv π π' split tracks b d (i+1) h)

theorem targetGateFreshPad_refinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i : ℕ) (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    targetGateFreshPad π split tracks b i p =
      targetGateFreshPad π split tracks d i (targetGateFreshRefinementEquiv π π split tracks b d i p) := by
  let eB := Equiv.cast (targetGateFreshKeysAt_actual π split tracks b i)
  let eD := Equiv.cast (targetGateFreshKeysAt_actual π split tracks d i)
  let P := targetGateFreshPadAt π (compiledTargetWord lam C)[i]?
  change P (eB p) = P (eD (eD.symm (eB p)))
  rw [eD.apply_symm_apply]

/-- The whole unopened physical bank is padded by the same operator
under each strict refinement of the original reports. -/
theorem targetGateFuturePad_refinementEquiv {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i h : ℕ)
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h) :
    targetGateFuturePad π split tracks b i h p =
      targetGateFuturePad π split tracks d i h (targetGateFutureRefinementEquiv π π split tracks b d i h p) := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    exact congrArg₂ (· ⊗ₖ ·) (targetGateFreshPad_refinementEquiv π split tracks b d i p.1) (ih (i+1) p.2)

/-- The carried retired keys are recorded at the same whole-gate
boundaries as their corresponding physical ciphertext packets. -/
def targetGatePastKeys (v lam : ℕ) (C : TargetCircuit) : ℕ → Type
  | 0 => Unit
  | i+1 => targetReadRetiredPads v lam C i × targetGatePastKeys v lam C i

noncomputable def targetGatePastPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (T : Matrix R R ℂ) :
    (i : ℕ) → targetGatePastKeys v lam C i → Matrix (targetGatePastBasis v lam C R i) (targetGatePastBasis v lam C R i) ℂ
  | 0,_ => T
  | i+1,p => targetGateRetiredPad π i p.1 ⊗ₖ targetGatePastPad π T i p.2

/-- At a whole-gate boundary, encrypt the original live bank, unopened
resources and retired packets in their continued joint chart. -/
noncomputable def targetGateBoundaryPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) (T : Matrix R R ℂ)
    (keys : Fin (Width lam C) → PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i ((compiledTargetWord lam C).length-i))
    (past : targetGatePastKeys v lam C i) :
    Matrix (TargetGateBoundaryBasis v lam C R i) (TargetGateBoundaryBasis v lam C R i) ℂ :=
  packetBankPadMatrix π (padComponents _ ∘ keys) ⊗ₖ
    (targetGateFuturePad π split tracks b i _ future ⊗ₖ targetGatePastPad π T i past)

private theorem targetGateFuturePad_reindexLength {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) {h j : ℕ} (e : h = j)
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h) :
    let E := Equiv.cast (congrArg (targetGateFutureBasis v lam C i) e)
    (targetGateFuturePad π split tracks b i h p).submatrix E.symm E.symm =
      targetGateFuturePad π split tracks b i j (cast (congrArg (targetFreshPadSuffix
        (targetCompiledGatePadCut π split tracks b) i) e) p) := by
  cases e
  rfl

/-- At a gate input, opening one fresh packet block is exactly a change
of product coordinates in the original joint pad matrix. -/
theorem targetGateBoundaryPad_open {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (T : Matrix R R ℂ)
    (keys : Fin (Width lam C) → PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i ((compiledTargetWord lam C).length-i.val))
    (past : targetGatePastKeys v lam C i) :
    let E := targetGateBoundaryOpen R (v := v) i
    let expanded := cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i)) future
    (targetGateBoundaryPad π split tracks b i T keys future past).submatrix E.symm E.symm =
      packetBankPadMatrix π (padComponents _ ∘ keys) ⊗ₖ (targetGateFreshPad π split tracks b i expanded.1 ⊗ₖ
        (targetGateFuturePad π split tracks b (i.val+1) _ expanded.2 ⊗ₖ targetGatePastPad π T i past)) := by
  intro E expanded
  let e := Equiv.cast (congrArg (targetGateFutureBasis v lam C i.val) (targetGateRemaining_succ i))
  have h := targetGateFuturePad_reindexLength π split tracks b i (targetGateRemaining_succ i) future
  ext a d
  have he (x : RegisterBasis v (Width lam C) × targetGateFreshBasis v lam C i × TargetGateOutside v lam C R i) :
      E.symm x = (x.1,e.symm (x.2.1,x.2.2.1),x.2.2.2) := rfl
  have ht := congrArg (fun K => K (a.2.1,a.2.2.1) (d.2.1,d.2.2.1)) h
  change targetGateFuturePad π split tracks b i _ future (e.symm (a.2.1,a.2.2.1)) (e.symm (d.2.1,d.2.2.1)) =
    (targetGateFreshPad π split tracks b i expanded.1 ⊗ₖ targetGateFuturePad π split tracks b (i.val+1) _ expanded.2)
      (a.2.1,a.2.2.1) (d.2.1,d.2.2.1) at ht
  simp only [Matrix.submatrix_apply,targetGateBoundaryPad,he,Matrix.kroneckerMap_apply,ht,mul_assoc]

/-- Closing one original gate retains the packet pads of its actual
live output and moves only the new retired factor into the past bank. -/
theorem targetGateBoundaryPad_close {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) (T : Matrix R R ℂ)
    (keys : Fin (Width lam C) → PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (i.val+1)
      ((compiledTargetWord lam C).length-(i.val+1)))
    (new : targetReadRetiredPads v lam C i) (past : targetGatePastKeys v lam C i) :
    let E := targetGateBoundaryClose R (v := v) i
    (targetGateBoundaryPad π split tracks b (i.val+1) T keys future (new,past)).submatrix E E =
      packetBankPadMatrix π (padComponents _ ∘ keys) ⊗ₖ (targetGateRetiredPad π i new ⊗ₖ
        (targetGateFuturePad π split tracks b (i.val+1) _ future ⊗ₖ targetGatePastPad π T i past)) := by
  intro E
  ext a d
  have he (x : RegisterBasis v (Width lam C) × targetGateRetiredBasis v lam C i × TargetGateOutside v lam C R i) :
      E x = (x.1,x.2.2.1,x.2.1,x.2.2.2) := rfl
  let fresh := targetGateFuturePad π split tracks b (i.val+1) _ future
  let keep := targetGateRetiredPad π i new
  let previous := targetGatePastPad π T i past
  let data := packetBankPadMatrix π (padComponents _ ∘ keys)
  rw [Matrix.submatrix_apply,he,he]
  change data a.1 d.1 * (fresh a.2.2.1 d.2.2.1 * (keep a.2.1 d.2.1 * previous a.2.2.2 d.2.2.2)) =
    data a.1 d.1 * (keep a.2.1 d.2.1 * (fresh a.2.2.1 d.2.2.1 * previous a.2.2.2 d.2.2.2))
  ring

end QSampVerif
