import Theorems.Lem_QSampVerif_Section11HonestResources

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.Distillation

open PauliBinary
open scoped Matrix Classical

private abbrev Block (v : ℕ) := 3 * 7 ^ v
private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- Coordinates inside one selected member, keeping its layer, track,
position and endpoint labels from the transmitted ordered pair. -/
abbrev GadgetMemberSlot (m : ℕ) := Bool × Bool × Fin m
abbrev GadgetMemberEndpoint (m : ℕ) := GadgetMemberSlot m × Fin 2
abbrev GadgetMemberBasis (v m : ℕ) := GadgetMemberEndpoint m × Fin (Block v) → ZMod 2

def splitGadgetMembers {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) :
    Word w ≃ (Bool → GadgetMemberBasis v m) where
  toFun x b | (⟨slot,side⟩,j) => x (layout (((b,slot),side),j))
  invFun x j :=
    let e := layout.symm j
    x e.1.1.1 ((e.1.1.2,e.1.2),e.2)
  left_inv x := by
    funext i
    obtain ⟨⟨⟨⟨b,slot⟩,side⟩,j⟩,rfl⟩ := layout.surjective i
    simp
  right_inv x := by
    funext b p
    rcases p with ⟨⟨slot,side⟩,j⟩
    simp

/-- The routed member swaps precisely its first endpoints between tracks. -/
def memberSwapEndpoint {m : ℕ} (routeBit : Bool) : Equiv.Perm (GadgetMemberEndpoint m) where
  toFun e := let ⟨⟨input,lower,i⟩,side⟩ := e
    if side = 0 then ((input,lower ^^ routeBit,i),side) else e
  invFun e := let ⟨⟨input,lower,i⟩,side⟩ := e
    if side = 0 then ((input,lower ^^ routeBit,i),side) else e
  left_inv e := by
    rcases e with ⟨⟨input,lower,i⟩,side⟩
    fin_cases side <;> cases lower <;> cases routeBit <;> rfl
  right_inv e := by
    rcases e with ⟨⟨input,lower,i⟩,side⟩
    fin_cases side <;> cases lower <;> cases routeBit <;> rfl

/-- The exact native endpoint coordinate map of each routed member slot. -/
def memberSlotCoordinates (v m : ℕ) (routeBit : Bool) :
    GadgetMemberSlot m × Fin (2 * Block v) ≃ GadgetMemberEndpoint m × Fin (Block v) :=
  ((Equiv.refl (GadgetMemberSlot m)).prodCongr (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ _).symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((memberSwapEndpoint routeBit).prodCongr (Equiv.refl _)))

private theorem gadgetMember_read {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (order b : Bool) (s : GadgetMemberSlot m) (x : Word w) (j : Fin (2 * Block v)) :
    gadgetSlotRead layout order (b,s) x j =
      splitGadgetMembers layout x b (memberSlotCoordinates v m (b ^^ order) (s,j)) := by
  rcases s with ⟨input,lower,i⟩
  obtain ⟨⟨side,t⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ _).surjective j
  let e : Fin 2 × Fin (Block v) ≃ Fin (2 * Block v) := finProdFinEquiv
  change x (layout (gadgetEndpointLayout order ((b,input,lower,i),(e.symm (e (side,t))).1),
    (e.symm (e (side,t))).2)) = splitGadgetMembers layout x b
      (memberSlotCoordinates v m (b ^^ order) ((input,lower,i),e (side,t)))
  have hc : memberSlotCoordinates v m (b ^^ order) ((input,lower,i),e (side,t)) =
      (memberSwapEndpoint (b ^^ order) ((input,lower,i),side),t) := by
    simp [memberSlotCoordinates,e]
  rw [hc,e.symm_apply_apply]
  fin_cases side <;> rfl

/-- The physical column of one member in its native endpoint coordinates. -/
noncomputable def gadgetMemberPhysicalAmplitudes {v m : ℕ} (routeBit targetH : Bool) (x : GadgetMemberBasis v m) : ℂ :=
  ∏ s : GadgetMemberSlot m, if targetH && s.1 && s.2.1 then
    trapHadamardAmplitudes v (fun j => x (memberSlotCoordinates v m routeBit (s,j)))
  else trapPairAmplitudes v false (fun j => x (memberSlotCoordinates v m routeBit (s,j)))

theorem gadgetWholePairPhysical_memberFactors {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (order targetH : Bool) (x : Word w) :
    gadgetWholePairPhysicalAmplitudes layout order targetH x =
      ∏ b : Bool, gadgetMemberPhysicalAmplitudes (b ^^ order) targetH (splitGadgetMembers layout x b) := by
  rw [gadgetWholePairPhysicalAmplitudes, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro s _
  have h := funext (gadgetMember_read layout order b s x)
  rw [h]
  rfl

theorem gadgetMemberPhysical_weight {v m : ℕ} (routeBit targetH : Bool) :
    (∑ x : GadgetMemberBasis v m, ‖gadgetMemberPhysicalAmplitudes routeBit targetH x‖ ^ 2) = 1 := by
  let e := (Equiv.arrowCongr (memberSlotCoordinates v m routeBit).symm (Equiv.refl (ZMod 2))).trans
    (Equiv.curry (GadgetMemberSlot m) (Fin (2 * Block v)) (ZMod 2))
  let f (s : GadgetMemberSlot m) (x : Word (2 * Block v)) :=
    ‖(if targetH && s.1 && s.2.1 then trapHadamardAmplitudes v else trapPairAmplitudes v false) x‖ ^ 2
  have h (x : GadgetMemberBasis v m) : ‖gadgetMemberPhysicalAmplitudes routeBit targetH x‖ ^ 2 =
      ∏ s, f s (e x s) := by
    simp only [gadgetMemberPhysicalAmplitudes, norm_prod, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro s _
    dsimp only [f,e,Equiv.trans_apply]
    by_cases hs : (targetH && s.1 && s.2.1) = true
    · simp only [if_pos hs]; rfl
    · simp only [if_neg hs]; rfl
  rw [Finset.sum_congr rfl (fun x _ => h x), Equiv.sum_comp e (fun a => ∏ s, f s (a s)),
    ← Fintype.prod_sum f]
  exact (Finset.prod_congr rfl (fun s _ => gadgetSlotPhysical_normalized v _)).trans (by simp)

/-- A public selection uses the localized physical member at exactly its
intended route bit. The other member remains an independent tensor factor. -/
theorem gadgetWholePairPhysical_maskedFactors {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (control order targetH : Bool) (x : Word w) :
    gadgetWholePairPhysicalAmplitudes layout order targetH x =
      gadgetMemberPhysicalAmplitudes control targetH (splitGadgetMembers layout x (control ^^ order)) *
      gadgetMemberPhysicalAmplitudes (!control) targetH (splitGadgetMembers layout x (!(control ^^ order))) := by
  rw [gadgetWholePairPhysical_memberFactors, Fintype.prod_bool]
  cases control <;> cases order <;> simp [mul_comm]

/-- The original bitwise lower-input-track terminal gate, in one member. -/
def memberTerminalCnot {v m : ℕ} (control target : Fin m) (x : GadgetMemberBasis v m) :
    GadgetMemberBasis v m :=
  fun (((input,lower,i),side),j) =>
    if input && lower && decide (side = 1) && decide (i = target) then
      x (((input,lower,i),side),j) + x (((input,lower,control),side),j)
    else x (((input,lower,i),side),j)

private theorem memberTerminalCnot_involutive {v m : ℕ} (control target : Fin m) (h : control ≠ target) :
    Function.Involutive (memberTerminalCnot (v := v) control target) := by
  intro x
  funext q
  rcases q with ⟨⟨⟨input,lower,i⟩,side⟩,j⟩
  by_cases ht : input && lower && decide (side = 1) && decide (i = target)
  · simp only [memberTerminalCnot, ht, if_true, h, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
    rw [add_assoc, show ∀ a : ZMod 2, a + a = 0 by decide, add_zero]
  · simp only [memberTerminalCnot, ht, Bool.false_eq_true, if_false]

theorem splitGadgetMembers_terminal {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (control target : Fin m) (h : control ≠ target) (x : Word w) (b : Bool) :
    splitGadgetMembers layout ((gadgetTerminalLowerCNOT layout control target h).pullback x) b =
      memberTerminalCnot control target (splitGadgetMembers layout x b) := by
  funext q
  rcases q with ⟨⟨⟨input,lower,i⟩,side⟩,j⟩
  exact gadgetTerminalLowerCNOT_at layout control target h x b input lower i side j

private theorem memberTerminalCnot_weight {v m : ℕ} (control target : Fin m) (h : control ≠ target)
    (f : GadgetMemberBasis v m → ℂ) :
    (∑ x, ‖f (memberTerminalCnot control target x)‖ ^ 2) = ∑ x, ‖f x‖ ^ 2 :=
  Equiv.sum_comp (memberTerminalCnot_involutive (v := v) control target h).toPerm (fun x => ‖f x‖ ^ 2)

/-- The usual physical X/Z pad applied in the selected member's coordinates. -/
noncomputable def wordGadgetMemberPad {v m : ℕ} (kx kz : GadgetMemberBasis v m)
    (f : GadgetMemberBasis v m → ℂ) (x : GadgetMemberBasis v m) : ℂ :=
  sign (kz ⬝ᵥ (x + kx)) * f (x + kx)

private theorem wordGadgetMemberPad_weight {v m : ℕ} (kx kz : GadgetMemberBasis v m)
    (f : GadgetMemberBasis v m → ℂ) :
    (∑ x, ‖wordGadgetMemberPad kx kz f x‖ ^ 2) = ∑ x, ‖f x‖ ^ 2 := by
  have hs (t : ZMod 2) : ‖sign t‖ = 1 := by
    unfold sign
    split <;> simp
  simp only [wordGadgetMemberPad, norm_mul, hs, one_mul]
  exact Equiv.sum_comp (Equiv.addRight kx) (fun x => ‖f x‖ ^ 2)

/-- The literal selected member stays normalized after the terminal
lower-track CNOT and arbitrary physical pad. -/
theorem gadgetMemberDecoratedPad_weight {v m : ℕ} (control target : Fin m) (h : control ≠ target)
    (routeBit targetH : Bool) (kx kz : GadgetMemberBasis v m) :
    (∑ x, ‖wordGadgetMemberPad kx kz
      (gadgetMemberPhysicalAmplitudes routeBit targetH ∘ memberTerminalCnot control target) x‖ ^ 2) = 1 := by
  rw [wordGadgetMemberPad_weight]
  exact (memberTerminalCnot_weight control target h
    (gadgetMemberPhysicalAmplitudes routeBit targetH)).trans (gadgetMemberPhysical_weight routeBit targetH)

private def memberSlotLayout (v m : ℕ) :
    Bool × (GadgetMemberEndpoint m × Fin (Block v)) ≃ GadgetEndpoint m × Fin (Block v) where
  toFun | (b,((slot,side),j)) => (((b,slot),side),j)
  invFun | (((b,slot),side),j) => (b,((slot,side),j))
  left_inv := by rintro ⟨b,⟨⟨s,i⟩,j⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨b,s⟩,i⟩,j⟩; rfl

private theorem splitGadgetMembers_dot {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (q x : Word w) : q ⬝ᵥ x = ∑ b : Bool, splitGadgetMembers layout q b ⬝ᵥ splitGadgetMembers layout x b := by
  unfold dotProduct
  rw [← Equiv.sum_comp ((memberSlotLayout v m).trans layout), Fintype.sum_prod_type]
  rfl

private theorem splitGadgetMembers_add {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (x y : Word w) (b : Bool) : splitGadgetMembers layout (x+y) b =
      splitGadgetMembers layout x b + splitGadgetMembers layout y b := by
  funext p
  rcases p with ⟨⟨s,side⟩,j⟩
  rfl

private theorem wordPad_splitGadgetMembers {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (k : Word w × Word w) (f : Word w → ℂ) (g : Bool → GadgetMemberBasis v m → ℂ)
    (h : ∀ x, f x = ∏ b : Bool, g b (splitGadgetMembers layout x b)) (x : Word w) :
    (wordPadMatrix k *ᵥ f) x = ∏ b : Bool,
      wordGadgetMemberPad (splitGadgetMembers layout k.1 b) (splitGadgetMembers layout k.2 b)
        (g b) (splitGadgetMembers layout x b) := by
  rw [wordPadMatrix_apply,h,splitGadgetMembers_dot]
  simp only [wordGadgetMemberPad, Fintype.sum_bool, Fintype.prod_bool,
    splitGadgetMembers_add, PauliBinary.sign_add]
  ring

end QSampVerif.Distillation

namespace QSampVerif

open Distillation
open scoped Classical

/-- One physically selected member of the honestly distilled ordered pair,
under the original root pads, including the real terminal CNOT decoration. -/
noncomputable def Section11GadgetTrial.memberTarget {v : ℕ} (g : Section11GadgetTrial v) (b : Bool) :
    GadgetMemberBasis v g.arity → ℂ :=
  match g.kind with
  | .hadamard =>
    let key := (distillationTreePadEquiv (gadgetPublicPattern g.layout true) g.depth g.keys).1
    wordGadgetMemberPad (splitGadgetMembers g.layout key.1 b) (splitGadgetMembers g.layout key.2 b)
      (gadgetMemberPhysicalAmplitudes (b ^^ g.order) true)
  | .cnot control target h =>
    let bareKey := (distillationTreePadEquiv (gadgetPublicPattern g.layout false) g.depth g.keys).1
    let key := (gadgetTerminalLowerCNOT g.layout control target h).padUpdate bareKey
    wordGadgetMemberPad (splitGadgetMembers g.layout key.1 b) (splitGadgetMembers g.layout key.2 b)
      (gadgetMemberPhysicalAmplitudes (b ^^ g.order) false ∘ memberTerminalCnot control target)

theorem Section11GadgetTrial.memberTarget_weight {v : ℕ} (g : Section11GadgetTrial v) (b : Bool) :
    (∑ x, ‖g.memberTarget b x‖ ^ 2) = 1 := by
  unfold Section11GadgetTrial.memberTarget
  cases g.kind with
  | hadamard => rw [wordGadgetMemberPad_weight, gadgetMemberPhysical_weight]
  | cnot control target h =>
    rw [wordGadgetMemberPad_weight]
    simp only [Function.comp_apply]
    rw [memberTerminalCnot_weight control target h, gadgetMemberPhysical_weight]

theorem Section11GadgetTrial.target_memberFactors {v : ℕ} (g : Section11GadgetTrial v) (x : Fin g.width → ZMod 2) :
    g.target x = ∏ b : Bool, g.memberTarget b (splitGadgetMembers g.layout x b) := by
  unfold Section11GadgetTrial.target Section11GadgetTrial.memberTarget
  cases g.kind with
  | hadamard => exact wordPad_splitGadgetMembers _ _ _ _ (gadgetWholePairPhysical_memberFactors _ _ _) _
  | cnot control target h =>
    apply wordPad_splitGadgetMembers _ _ _ _
    intro z
    simp only [Function.comp_apply, gadgetWholePairPhysical_memberFactors, splitGadgetMembers_terminal]

private def joinSelectedGadgetMember {v m w : ℕ} (layout : GadgetEndpoint m × Fin (3 * 7 ^ v) ≃ Fin w)
    (b : Bool) (chosen unused : GadgetMemberBasis v m) : Fin w → ZMod 2 :=
  (splitGadgetMembers layout).symm (fun key => if key = b then chosen else unused)

private theorem Section11GadgetTrial.target_joinSelected {v : ℕ} (g : Section11GadgetTrial v) (b : Bool)
    (chosen unused : GadgetMemberBasis v g.arity) :
    g.target (joinSelectedGadgetMember g.layout b chosen unused) =
      g.memberTarget b chosen * g.memberTarget (!b) unused := by
  rw [g.target_memberFactors,joinSelectedGadgetMember,Equiv.apply_symm_apply,Fintype.prod_bool]
  cases b <;> simp [mul_comm]

/-- The masked selector reads the designated physical member of the actual
ordered gadget trial. Tracing the other member leaves its exact ciphertext
dyad and the original aggregate over raw distillation outcomes. -/
theorem Section11GadgetTrial.maskedMember_density {v : ℕ} (g : Section11GadgetTrial v) (control : Bool)
    (a b : GadgetMemberBasis v g.arity) :
    let selector := control ^^ g.order
    (∑ u, ∑ raw, g.branch raw (joinSelectedGadgetMember g.layout selector a u) *
      star (g.branch raw (joinSelectedGadgetMember g.layout selector b u))) =
      g.memberTarget selector a * star (g.memberTarget selector b) := by
  dsimp only
  simp only [g.output.2, g.target_joinSelected]
  let f := g.memberTarget (!(control ^^ g.order))
  let c := g.memberTarget (control ^^ g.order) a * star (g.memberTarget (control ^^ g.order) b)
  have hNorm (u : GadgetMemberBasis v g.arity) : f u * star (f u) = ((‖f u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.mul_conj _
  calc
    _ = ∑ u, c * (f u * star (f u)) := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [f,c,star_mul]
      ring
    _ = c := by
      rw [← Finset.mul_sum]
      simp only [hNorm, ← Complex.ofReal_sum, show (∑ u, ‖f u‖ ^ 2) = 1 from g.memberTarget_weight _,
        Complex.ofReal_one, mul_one]

end QSampVerif
