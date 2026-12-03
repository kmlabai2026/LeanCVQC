import Theorems.Lem_QSampVerif_GadgetMaskedMember
import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister
import Theorems.Lem_QSampVerif_AuthenticatedBellPacketFactor
import Theorems.Lem_QSampVerif_EncryptedGardenHose
import Theorems.Lem_QSampVerif_AuthenticatedControlledResource

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary Distillation
open scoped Classical

/-- The basis column used by the authenticated evaluator is precisely the
physical flat trap-code column used by distillation, with the original pad
phase and both physical permutations in the same convention. -/
theorem cipherBasis_frame_flat (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (b : Bool) (a : Report v) :
    cipherBasis v π p b a = sign (p.z ⬝ᵥ (a + p.x)) *
      framedTrapLogical v 1 b (flatTrapReport (rawZIndex π p a)) := by
  unfold cipherBasis encrypt encodeWithTraps framedTrapLogical
  let x := rawZIndex π p a
  have hData : trapBlock (flatTrapReport x) 0 = dataPart x := by
    funext j
    change x ((finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)).symm (finProdFinEquiv (0,j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hZero : trapBlock (flatTrapReport x) 1 = 0 ↔ zeroTraps x := by
    rw [funext_iff]
    apply forall_congr'
    intro j
    change x ((finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)).symm (finProdFinEquiv (1,j))) = 0 ↔ x (1,j) = 0
    rw [Equiv.symm_apply_apply]
  have hScale : plusTrapScale (Fin (7 ^ v)) = plusTrapAmplitude (7 ^ v) := by
    simp [plusTrapScale,plusTrapAmplitude]
  change sign (p.z ⬝ᵥ (a + p.x)) * (if zeroTraps x then _ else _) =
    sign (p.z ⬝ᵥ (a + p.x)) * (_ * (if trapBlock (flatTrapReport x) 1 = 0 then 1 else 0) * _)
  rw [hData,hScale]
  by_cases h : zeroTraps x
  · simp only [if_pos h,if_pos (hZero.mpr h),mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · simp only [if_neg h,if_neg (fun hz => h (hZero.mp hz)),mul_zero,zero_mul]

/-- Logical amplitudes of a normalized Bell pair. -/
noncomputable def bellPairLogical (a b : Bool) : ℂ :=
  if a = b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- The bare Bell slot in the original distillation program is the same
trap-encoded two-qubit basis vector used by the physical Bell evaluator. -/
theorem trapPairAmplitudes_eq_pairKernel (v : ℕ) (a b : Report v) :
    trapPairAmplitudes v false (pairJoin ![flatTrapReport a,flatTrapReport b]) =
      ∑ n : Bool, ∑ m : Bool, bellPairLogical n m *
        framedTrapLogical v 1 n (flatTrapReport a) * framedTrapLogical v 1 m (flatTrapReport b) := by
  simp only [trapPairAmplitudes, pairBlock_pairJoin, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, if_false, bellPairLogical, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The normalized H slot prepared by distillation is exactly the native H
resource amplitude, after translating the two original flat coordinates to
unpermuted native trap blocks and reinstating their independent pad phases. -/
theorem encryptedHadamardResource_pairChart (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (a b : Report v) :
    encryptedHadamardResource v π p q a b =
      sign (p.z ⬝ᵥ (a+p.x) + q.z ⬝ᵥ (b+q.x)) * trapHadamardAmplitudes v
        (pairJoin ![flatTrapReport (rawZIndex π p a),flatTrapReport (rawZIndex π q b)]) := by
  let ψ : Bool × Bool → Unit → ℂ := fun x _ => hadamardPair x.1 x.2
  change encodedPair v π p q ψ a b () = _
  rw [encodedPair_as_kernel,trapHadamardAmplitudes_eq_encoded,Fintype.sum_prod_type]
  simp only [pairBlock_pairJoin,Matrix.cons_val_zero,Matrix.cons_val_one,Finset.mul_sum,ψ]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  rw [encodedPairKernel_eq_tensor, cipherBasis_frame_flat, cipherBasis_frame_flat, sign_add]
  ring

end QSampVerif.TrapCode

namespace QSampVerif.GardenHose

open PauliBinary TrapCode
open scoped Matrix Classical

/-- The computational amplitude for one Bell pair in its two original
endpoint coordinates. -/
noncomputable def bellEndpointValue (a b : ZMod 2) : ℂ :=
  if a = b then (Real.sqrt 2 : ℂ)⁻¹ else 0

private theorem bellEndpointValue_prod {ι : Type*} [Fintype ι] (a b : BinaryWord ι) :
    (∏ i, bellEndpointValue (a i) (b i)) = if a = b then plusTrapScale ι else 0 := by
  by_cases h : a = b
  · subst b
    simp [bellEndpointValue, plusTrapScale]
  · have hn : ∃ i, a i ≠ b i := by
      simpa only [funext_iff, not_forall] using h
    obtain ⟨i,hi⟩ := hn
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (show bellEndpointValue (a i) (b i) = 0 from if_neg hi)).trans
      (if_neg h).symm

/-- An undecorated layer uses exactly two bundles of independent routed
Bell endpoints, in the same orientation as the Bell measurement inputs. -/
theorem resourceLayer_identity_bellEndpoints {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (first second : Tracks ι) :
    resourceLayer c (1 : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) second first =
      (∏ i, bellEndpointValue ((route c first).1 i) (second.1 i)) *
      (∏ i, bellEndpointValue ((route c first).2 i) (second.2 i)) := by
  rw [bellEndpointValue_prod,bellEndpointValue_prod]
  unfold resourceLayer
  simp only [Matrix.one_apply]
  by_cases h₁ : (route c first).1 = second.1 <;> by_cases h₂ : (route c first).2 = second.2 <;>
    simp [eq_comm (a := second.1),eq_comm (a := second.2),h₁,h₂,pow_two]

private theorem bundleCNOTWord_twice (a : BinaryWord (Fin 2)) : bundleCNOTWord (bundleCNOTWord a) = a := by
  funext i
  have h (x y : ZMod 2) : x + y + y = x := by decide +revert
  fin_cases i <;> simp [bundleCNOTWord,h]

/-- The physical lower-input-track terminal CNOT decorates the first layer
by pulling back its second endpoints, exactly as `bundleCNOT` in the native
route-specific gadget. -/
theorem resourceLayer_cnot_bellEndpoints (c : Bool) (first second : Tracks (Fin 2)) :
    resourceLayer c bundleCNOT second first =
      (∏ i, bellEndpointValue ((route c first).1 i) (second.1 i)) *
      (∏ i, bellEndpointValue ((route c first).2 i) (bundleCNOTWord second.2 i)) := by
  rw [bellEndpointValue_prod,bellEndpointValue_prod]
  unfold resourceLayer bundleCNOT
  have hCnot : bundleCNOTWord (route c first).2 = second.2 ↔ (route c first).2 = bundleCNOTWord second.2 := by
    constructor
    · intro h
      rw [← h,bundleCNOTWord_twice]
    · intro h
      rw [h,bundleCNOTWord_twice]
  simp only [hCnot]
  by_cases h₁ : (route c first).1 = second.1 <;> by_cases h₂ : (route c first).2 = bundleCNOTWord second.2 <;>
    simp [eq_comm (a := second.1),h₁,h₂,pow_two]

/-- The actual native input amplitude is the live data and lower zero
product, times exactly the selected member's two routed Bell layers. -/
theorem gadgetInputs_bundleCNOT_endpointValues {Ref : Type*}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (control : Bool)
    (ψ : Tracks (Fin 2) → Ref → ℂ) (l : Fin 8 → BellLabel)
    (out : Tracks (Fin 2)) (r : Ref) :
    let i := (splitLayerLabels split l).1
    let o := (splitLayerLabels split l).2
    let first := route control (endpoints tracks i)
    let second := controls tracks o
    let next := route control (endpoints tracks o)
    gadgetInputs split tracks control bundleCNOT ψ l (out,r) =
      (ψ (controls tracks i) r *
        ((∏ j, bellEndpointValue (first.1 j) (second.1 j)) *
          (∏ j, bellEndpointValue (first.2 j) (bundleCNOTWord second.2 j)))) *
        ((∏ j, bellEndpointValue (next.1 j) (out.1 j)) *
          (∏ j, bellEndpointValue (next.2 j) (out.2 j))) := by
  simp only [gadgetInputs,layerInputs,controls,endpoints,resourceLayer_cnot_bellEndpoints,
    resourceLayer_identity_bellEndpoints]

end QSampVerif.GardenHose

namespace QSampVerif.GardenHose

open TrapCode Distillation

/-- The consumed Bell-block addresses and live second endpoints of the
second layer, before the data and lower zero blocks are split out. -/
abbrev NativeControlledEndpoint := (Fin 8 × Bool) ⊕ Fin 4

/-- The three original disjoint input groups of an arity-two controlled call. -/
abbrev OrderedControlledEndpoint := Fin 2 ⊕ (GadgetMemberEndpoint 2 ⊕ Fin 2)

private def countControlledEndpoint (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    NativeControlledEndpoint → OrderedControlledEndpoint
  | .inr endpoint => .inr (.inl ((false,tracks endpoint),1))
  | .inl (packet,side) => match split packet with
    | .inl i =>
      if side then .inr (.inl ((true,tracks i),0)) else
        let (lower,j) := tracks i
        if lower then .inr (.inr j) else .inl j
    | .inr i =>
      if side then .inr (.inl ((false,tracks i),0)) else .inr (.inl ((true,tracks i),1))

private def locateControlledEndpoint (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    OrderedControlledEndpoint → NativeControlledEndpoint
  | .inl i => .inl (split.symm (.inl (tracks.symm (false,i))),false)
  | .inr (.inr i) => .inl (split.symm (.inl (tracks.symm (true,i))),false)
  | .inr (.inl ((layer,lower,i),side)) =>
    if layer then
      if side = 0 then .inl (split.symm (.inl (tracks.symm (lower,i))),true)
      else .inl (split.symm (.inr (tracks.symm (lower,i))),false)
    else
      if side = 0 then .inl (split.symm (.inr (tracks.symm (lower,i))),true)
      else .inr (tracks.symm (lower,i))

/-- The original physical Bell and leftover output coordinates are exactly
2 data blocks, the selected 16-endpoint member and 2 lower zero blocks. -/
def controlledEndpointEquiv (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    NativeControlledEndpoint ≃ OrderedControlledEndpoint where
  toFun := countControlledEndpoint split tracks
  invFun := locateControlledEndpoint split tracks
  left_inv x := by
    rcases x with ⟨a,s⟩ | i
    · obtain ⟨b,rfl⟩ := split.symm.surjective a
      rcases b with i | i
      · obtain ⟨⟨lower,j⟩,rfl⟩ := tracks.symm.surjective i
        cases lower <;> cases s <;> simp [countControlledEndpoint,locateControlledEndpoint]
      · cases s <;> simp [countControlledEndpoint,locateControlledEndpoint]
    · simp [countControlledEndpoint,locateControlledEndpoint]
  right_inv x := by
    rcases x with i | (⟨⟨layer,lower,j⟩,side⟩ | i)
    · simp [locateControlledEndpoint,countControlledEndpoint]
    · cases layer <;> fin_cases side <;> simp [locateControlledEndpoint,countControlledEndpoint]
    · simp [locateControlledEndpoint,countControlledEndpoint]

@[simp] theorem controlledEndpointEquiv_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (j : Fin 2) :
    controlledEndpointEquiv split tracks (.inl (controlledInputSites split tracks j)) = .inl j := by
  change countControlledEndpoint split tracks (.inl (split.symm (.inl (tracks.symm (false,j))),false)) = _
  simp [countControlledEndpoint]

@[simp] theorem controlledEndpointEquiv_dummy (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (j : Fin 2) :
    controlledEndpointEquiv split tracks (.inl (split.symm (.inl (tracks.symm (true,j))),false)) = .inr (.inr j) := by
  simp [controlledEndpointEquiv,countControlledEndpoint]

@[simp] theorem controlledEndpointEquiv_output (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 4) :
    controlledEndpointEquiv split tracks (.inr i) = .inr (.inl ((false,tracks i),1)) := rfl

end QSampVerif.GardenHose
