import Theorems.Lem_QSampVerif_ProtocolTargetClearFresh
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledContinuation

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The full freshly opened clear packet column is determined by the
actual compiled gate and its original member order. -/
noncomputable def targetClearGateFreshAt (v : ℕ) {n : ℕ} (order : Fin 3 → Bool) :
    (g : Option (RealInstr n)) → targetGateFreshBasisAt v g → ℂ
  | some (.h _), x => encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2
  | some (.ccz _ _ _), x => targetClearCCZFresh order x
  | none, _ => 1

noncomputable def targetClearGateFresh (v lam : ℕ) (C : TargetCircuit) (orders : ℕ → Fin 3 → Bool) (i : ℕ) :
    targetGateFreshBasis v lam C i → ℂ :=
  targetClearGateFreshAt v (orders i) (compiledTargetWord lam C)[i]?

private theorem targetClearGateFreshAt_cast {v n : ℕ} (order : Fin 3 → Bool) {g g' : Option (RealInstr n)}
    (h : g = g') (x : targetGateFreshBasisAt v g) :
    targetClearGateFreshAt v order g x =
      targetClearGateFreshAt v order g' (cast (congrArg (targetGateFreshBasisAt v) h) x) := by
  cases h
  rfl

theorem targetClearGateFresh_hadamard {v lam : ℕ} {C : TargetCircuit} (orders : ℕ → Fin 3 → Bool)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (x : targetGateFreshBasis v lam C i) :
    let p := cast (targetGateFresh_hadamard v i wire hGate) x
    targetClearGateFresh v lam C orders i x =
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ p.1 p.2 := by
  have hAt : (compiledTargetWord lam C)[i.val]? = some (.h wire) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some hGate)
  exact targetClearGateFreshAt_cast (orders i) hAt x

theorem targetClearGateFresh_ccz {v lam : ℕ} {C : TargetCircuit} (orders : ℕ → Fin 3 → Bool)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (x : targetGateFreshBasis v lam C i) :
    targetClearGateFresh v lam C orders i x =
      targetClearCCZFresh (orders i) (cast (targetGateFresh_ccz v i a d e hGate) x) := by
  have hAt : (compiledTargetWord lam C)[i.val]? = some (.ccz a d e) :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some hGate)
  exact targetClearGateFreshAt_cast (orders i) hAt x

/-- All unopened clear preparations, in the order of the original
compiled schedule. Each gate consumes precisely one head factor. -/
noncomputable def targetClearGateFuture (v lam : ℕ) (C : TargetCircuit) (orders : ℕ → Fin 3 → Bool) :
    (i h : ℕ) → targetGateFutureBasis v lam C i h → ℂ
  | _,0,_ => 1
  | i,h+1,x => targetClearGateFresh v lam C orders i x.1 * targetClearGateFuture v lam C orders (i+1) h x.2

private theorem targetClearGateFuture_cast {v lam : ℕ} {C : TargetCircuit} (orders : ℕ → Fin 3 → Bool)
    (i : ℕ) {h h' : ℕ} (e : h = h') (x : targetGateFutureBasis v lam C i h) :
    targetClearGateFuture v lam C orders i h x = targetClearGateFuture v lam C orders i h'
      (cast (congrArg (targetGateFutureBasis v lam C i) e) x) := by
  cases e
  rfl

/-- The carried clear boundary holds the compiled live column, all
remaining fresh resources, and the same previously retired amplitude. -/
noncomputable def targetClearGateState (v lam : ℕ) (C : TargetCircuit) {R : Type}
    (orders : ℕ → Fin 3 → Bool) (i : ℕ) (ξ : targetGatePastBasis v lam C R i → ℂ)
    (x : TargetGateBoundaryBasis v lam C R i) : ℂ :=
  encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun c (_ : Unit) => targetLogicalStateAt lam C i c) x.1 () *
    (targetClearGateFuture v lam C orders i (Last lam C-i) x.2.1 * ξ x.2.2)

/-- The original gate-input chart opens its own fresh column and keeps
all subsequent original columns and retired registers in the reference. -/
theorem targetClearGateState_open {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (orders : ℕ → Fin 3 → Bool) (i : Fin (Last lam C)) (ξ : targetGatePastBasis v lam C R i → ℂ)
    (x : TargetGateBoundaryBasis v lam C R i) :
    let z := targetGateBoundaryOpen R i x
    targetClearGateState v lam C orders i ξ x =
      encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
        (fun c r => targetLogicalStateAt lam C i c *
          (targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) r.1 * ξ r.2)) z.1 z.2.2 *
      targetClearGateFresh v lam C orders i z.2.1 := by
  intro z
  let changeLen := targetGateRemaining_succ i
  have hFuture := targetClearGateFuture_cast orders i changeLen x.2.1
  change targetClearGateFuture v lam C orders i (Last lam C-i.val) x.2.1 =
    targetClearGateFresh v lam C orders i z.2.1 *
      targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) z.2.2.1 at hFuture
  let f (r : TargetGateOutside v lam C R i) :=
    targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) r.1 * ξ r.2
  have hEnc := encodeRegister_mulRef v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun c (_ : Unit) => targetLogicalStateAt lam C i c) (fun _ : TargetGateOutside v lam C R i => ()) f z.1 z.2.2
  have hMove : (fun c r => targetLogicalStateAt lam C i c * f r) =
      fun c r => f r * targetLogicalStateAt lam C i c := by funext c r; exact mul_comm _ _
  unfold targetClearGateState
  rw [hFuture]
  change _ = encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun c r => targetLogicalStateAt lam C i c * f r) z.1 z.2.2 * targetClearGateFresh v lam C orders i z.2.1
  rw [hMove,hEnc]
  change _ = (f z.2.2 * encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun c (_ : Unit) => targetLogicalStateAt lam C i c) x.1 ()) * targetClearGateFresh v lam C orders i z.2.1
  change _ = (targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) z.2.2.1 * ξ x.2.2) * _ * _
  ac_rfl

private theorem nativePlainMass_product {A B : Type*} [Fintype A] [Fintype B] (u : A → ℂ) (w : B → ℂ) :
    nativePlainMass (fun s : A × B => u s.1 * w s.2) = nativePlainMass u * nativePlainMass w := by
  unfold nativePlainMass
  rw [Fintype.sum_prod_type]
  simp only [norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]

private theorem targetClearHadamard_mass (v : ℕ) :
    nativePlainMass (fun r : BellRecord v => encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ r.1 r.2) = 1 := by
  have hRead (a : Report v) : rawZIndex (Equiv.refl (Positions v)) ⟨0,0⟩ a = a := by
    funext j
    simp [rawZIndex]
  have hZero (r : BellRecord v) : encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ r.1 r.2 =
      hadamardOutputResource v (Equiv.refl _) ⟨0,0⟩ r.1 r.2 := by
    rw [encryptedHadamardResource_outputOnly,hRead]
    simp only [zero_dotProduct,PauliBinary.sign_zero,one_mul]
  unfold nativePlainMass
  simp only [hZero,hadamardOutputResource_weight]

theorem targetClearGateFresh_mass (v lam : ℕ) (C : TargetCircuit) (orders : ℕ → Fin 3 → Bool) (i : ℕ) :
    nativePlainMass (targetClearGateFresh v lam C orders i) = 1 := by
  cases hAt : (compiledTargetWord lam C)[i]? with
  | none =>
    let hEq : targetGateFreshBasis v lam C i = Unit := by rw [targetGateFreshBasis,hAt]; rfl
    let E := Equiv.cast hEq
    have h : targetClearGateFresh v lam C orders i = (fun _ : Unit => (1 : ℂ)) ∘ E :=
      funext fun x => targetClearGateFreshAt_cast (orders i) hAt x
    rw [h]
    exact (E.sum_comp (fun _ => ‖(1 : ℂ)‖^2)).trans (by simp)
  | some gate =>
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hAt
    let j : Fin (Last lam C) := ⟨i,hi⟩
    cases gate with
    | h wire =>
      let E := Equiv.cast (targetGateFresh_hadamard v j wire he)
      let u (r : BellRecord v) := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ r.1 r.2
      have h : targetClearGateFresh v lam C orders i = u ∘ E :=
        funext (targetClearGateFresh_hadamard orders j wire he)
      rw [h]
      exact (E.sum_comp (fun r => ‖u r‖^2)).trans (targetClearHadamard_mass v)
    | ccz a d e =>
      let E := Equiv.cast (targetGateFresh_ccz v j a d e he)
      let u := targetClearCCZFresh (v := v) (orders i)
      have h : targetClearGateFresh v lam C orders i = u ∘ E :=
        funext (targetClearGateFresh_ccz orders j a d e he)
      rw [h]
      exact (E.sum_comp (fun r => ‖u r‖^2)).trans (targetClearCCZFresh_mass v (orders i))

theorem targetClearGateFuture_mass (v lam : ℕ) (C : TargetCircuit) (orders : ℕ → Fin 3 → Bool) (i h : ℕ) :
    nativePlainMass (targetClearGateFuture v lam C orders i h) = 1 := by
  induction h generalizing i with
  | zero =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | succ h ih =>
    change nativePlainMass (fun x : targetGateFreshBasis v lam C i × targetGateFutureBasis v lam C (i+1) h =>
      targetClearGateFresh v lam C orders i x.1 * targetClearGateFuture v lam C orders (i+1) h x.2) = 1
    rw [nativePlainMass_product,targetClearGateFresh_mass,ih,one_mul]

/-- Loading the original unopened normalized resources and compiled
register preserves the incoming retained clear mass. -/
theorem targetClearGateState_mass {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (orders : ℕ → Fin 3 → Bool) (i : ℕ) (ξ : targetGatePastBasis v lam C R i → ℂ) :
    nativePlainMass (targetClearGateState v lam C orders i ξ) = nativePlainMass ξ := by
  let ψ (c : Qubits (Width lam C)) (_ : Unit) := targetLogicalStateAt lam C i c
  let enc (s : RegisterBasis v (Width lam C)) := encodeRegister v (Width lam C) (Equiv.refl _)
    (fun _ => ⟨0,0⟩) ψ s ()
  have hEnc : nativePlainMass enc = 1 :=
    (encodeRegister_total_weight v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ ()).trans
      (targetLogicalStateAt_weight lam C i)
  let future := targetClearGateFuture v lam C orders i (Last lam C-i)
  let history (x : targetGateFutureBasis v lam C i (Last lam C-i) × targetGatePastBasis v lam C R i) :=
    future x.1 * ξ x.2
  change nativePlainMass (fun t : RegisterBasis v (Width lam C) × _ => enc t.1 * history t.2) = _
  have hHistory : nativePlainMass history = nativePlainMass future * nativePlainMass ξ := nativePlainMass_product future ξ
  rw [nativePlainMass_product,hHistory,hEnc,show nativePlainMass future = 1 from targetClearGateFuture_mass v lam C orders i _,one_mul,one_mul]

end QSampVerif
