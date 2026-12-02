import Theorems.Lem_QSampVerif_EncryptedGardenHoseFrames

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Assemble the upper/lower ciphertext coordinates for the fixed wire arrangement. -/
def joinCipherTracks {n m : ℕ} {A : Type*} (tr : Fin n ≃ Bool × Fin m)
    (up down : Fin m → A) (i : Fin n) : A :=
  if (tr i).1 then down (tr i).2 else up (tr i).2

/-- Keys of a single output track in its original wire order. -/
def trackKeys {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (k : Fin n → Pad (Positions v)) (side : Bool) (i : Fin m) : Pad (Positions v) :=
  k (tr.symm (side, i))

private noncomputable def leafEncoder (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (b : Bool) (a : Report v) : ℂ :=
  encrypt π k (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0)) a ()

private noncomputable def singleTrackKernel {m : ℕ} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Fin m → Pad (Positions v)) (z : BinaryWord (Fin m)) (a : Fin m → Report v) : ℂ :=
  ∏ i, leafEncoder v π (k i) (bitsOfZMod z i) (a i)

/-- Encode the surviving data or ancillary bundle under its independently specified keys. -/
noncomputable def encodeSingleTrack {Ref : Type*} {m : ℕ} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Fin m → Pad (Positions v)) (ψ : BinaryWord (Fin m) → Ref → ℂ)
    (a : Fin m → Report v) (r : Ref) : ℂ :=
  ∑ z, singleTrackKernel v π k z a * ψ z r

private theorem outputKernel_joinCipherTracks {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (z : Tracks (Fin m)) (up down : Fin m → Report v) :
    outputKernel tr v π k z (joinCipherTracks tr up down) =
      singleTrackKernel v π (trackKeys tr k false) z.1 up *
        singleTrackKernel v π (trackKeys tr k true) z.2 down := by
  unfold outputKernel
  rw [← Equiv.prod_comp tr.symm, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [trackBitsEquiv, Equiv.trans_apply, bitsEquiv_apply, trackWordEquiv, Equiv.coe_fn_mk,
    bitsOfZMod, joinCipherTracks, Equiv.apply_symm_apply, if_true, Bool.false_eq_true, if_false,
    singleTrackKernel, trackKeys, leafEncoder]
  exact mul_comm _ _

/-- Encoding commutes with a tensor product across the independent data and ancilla tracks. -/
theorem encodeTracks_tensor {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (up down : Fin m → Report v) (r : Ref) :
    encodeTracks tr v π k (tensorTracks ψ χ) (joinCipherTracks tr up down) r =
      encodeSingleTrack v π (trackKeys tr k false) ψ up r *
        encodeSingleTrack v π (trackKeys tr k true) χ down r := by
  simp only [encodeTracks, encodeSingleTrack, Fintype.sum_prod_type, outputKernel_joinCipherTracks,
    tensorTracks, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem leafEncoder_gram (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (b c : Bool) :
    (∑ a, leafEncoder v π k b a * star (leafEncoder v π k c a)) = if b = c then 1 else 0 := by
  by_cases h : b = c
  · subst c
    rw [if_pos rfl]
    have hn : (∑ a, ‖leafEncoder v π k b a‖ ^ 2) = 1 := by
      unfold leafEncoder
      rw [encrypt_preserves_weight, encodeWithTraps_preserves_weight]
      cases b <;> simp
    have hTerm (a : Report v) :
        leafEncoder v π k b a * star (leafEncoder v π k b a) = (↑(‖leafEncoder v π k b a‖ ^ 2) : ℂ) := by
      rw [Complex.sq_norm]
      change _ * (starRingEnd ℂ) _ = _
      exact Complex.mul_conj _
    rw [Finset.sum_congr rfl (fun a _ => hTerm a), ← Complex.ofReal_sum, hn, Complex.ofReal_one]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    unfold leafEncoder
    rw [decodeRawZ_branch, decodeRawZ_branch]
    cases d : decodeRawZ (strictDecZ (Steane.checks v)) π k a with
    | none => simp
    | some u =>
      by_cases hb : u = b
      · have hc : u ≠ c := hb ▸ h
        simp [hc]
      · simp [hb]

private theorem singleTrackKernel_gram {m v : ℕ} (π : Equiv.Perm (Positions v))
    (k : Fin m → Pad (Positions v)) (x y : BinaryWord (Fin m)) :
    (∑ a, singleTrackKernel v π k x a * star (singleTrackKernel v π k y a)) = if x = y then 1 else 0 := by
  unfold singleTrackKernel
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin m) (a : Report v) =>
    leafEncoder v π (k i) (bitsOfZMod x i) a * star (leafEncoder v π (k i) (bitsOfZMod y i) a))]
  simp only [leafEncoder_gram]
  by_cases h : x = y
  · simp [h]
  · rw [if_neg h]
    have hd : ∃ i, bitsOfZMod x i ≠ bitsOfZMod y i := by
      by_contra! he
      exact h ((bitsEquiv m).injective (funext he))
    obtain ⟨i, hi⟩ := hd
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem kernel_weight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (K : B → A → ℂ) (w : B → ℂ)
    (hG : ∀ x y, (∑ a, K x a * star (K y a)) = if x = y then 1 else 0) :
    (∑ a, (∑ x, K x a * w x) * star (∑ y, K y a * w y)) = ∑ x, w x * star (w x) := by
  calc
    _ = ∑ a, ∑ x, ∑ y, K x a * w x * (star (w y) * star (K y a)) := by
      simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ a, K x a * w x * (star (w y) * star (K y a)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ x, ∑ y, ((∑ a, K x a * star (K y a)) * (w x * star (w y))) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [hG, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem encodeSingleTrack_weight {Ref : Type*} {m v : ℕ} (π : Equiv.Perm (Positions v))
    (k : Fin m → Pad (Positions v)) (ψ : BinaryWord (Fin m) → Ref → ℂ) (r : Ref) :
    (∑ a, encodeSingleTrack v π k ψ a r * star (encodeSingleTrack v π k ψ a r)) =
      ∑ z, ψ z r * star (ψ z r) :=
  kernel_weight (singleTrackKernel v π k) (fun a => ψ a r) (singleTrackKernel_gram π k)

/-- Physical partial trace of a normalized, independent ancillary track leaves exactly the
ciphertext density of the upper track under its retained key. -/
theorem traceEncodedLowerTrack {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (hχ : (∑ z, χ z * star (χ z)) = 1) (up up' : Fin m → Report v) (r s : Ref) :
    (∑ down : Fin m → Report v, encodeTracks tr v π k (tensorTracks ψ (fun z _ => χ z))
      (joinCipherTracks tr up down) r * star (encodeTracks tr v π k (tensorTracks ψ (fun z _ => χ z))
        (joinCipherTracks tr up' down) s)) =
      encodeSingleTrack v π (trackKeys tr k false) ψ up r *
        star (encodeSingleTrack v π (trackKeys tr k false) ψ up' s) := by
  let U := encodeSingleTrack v π (trackKeys tr k false) ψ up r
  let V := encodeSingleTrack v π (trackKeys tr k false) ψ up' s
  let C (a : Fin m → Report v) := encodeSingleTrack v π (trackKeys tr k true) (fun z (_ : Unit) => χ z) a ()
  simp only [encodeTracks_tensor]
  change (∑ down, (U * C down) * star (V * C down)) = U * star V
  calc
    _ = (U * star V) * ∑ down, C down * star (C down) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [star_mul]
      ring
    _ = _ := by
      have h : (∑ down, C down * star (C down)) = 1 := by
        dsimp only [C]
        rw [encodeSingleTrack_weight]
        exact hχ
      rw [h, mul_one]

/-- After the lower track is discarded, the conditional gate acts only on the
retained upper ciphertext. The lower input and its decorated image must be normalized. -/
theorem traceEncodedControlledLower {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (c : Bool) (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (hχ : (∑ z, χ z * star (χ z)) = 1)
    (hE : (∑ z, trackGate E (fun a (_ : Unit) => χ a) z () *
      star (trackGate E (fun a (_ : Unit) => χ a) z ())) = 1)
    (up up' : Fin m → Report v) (r s : Ref) :
    (∑ down : Fin m → Report v, encodeTracks tr v π k (idealControlledGadget c E ψ (fun z _ => χ z))
      (joinCipherTracks tr up down) r * star (encodeTracks tr v π k (idealControlledGadget c E ψ (fun z _ => χ z))
        (joinCipherTracks tr up' down) s)) =
      let φ := if c then trackGate E ψ else ψ
      encodeSingleTrack v π (trackKeys tr k false) φ up r *
        star (encodeSingleTrack v π (trackKeys tr k false) φ up' s) := by
  cases c
  · exact traceEncodedLowerTrack tr π k ψ (fun z => trackGate E (fun a (_ : Unit) => χ a) z ()) hE up up' r s
  · exact traceEncodedLowerTrack tr π k (trackGate E ψ) χ hχ up up' r s

end QSampVerif.GardenHose
