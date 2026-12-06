import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAnswerAverage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Classical

/-- The actual unnormalized sum over free source replies becomes the
uniform original analytic graph seed and untouched spectator average.
The sweep mask is included in the seed and the original marked-answer
indicator remains on the same physical first replies. -/
theorem nativeSourceOriginalGraphComputation_seedMaskAverage {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (mode : Fin m → Bool) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let marked := Finset.univ.filter (fun j : Fin m => addr (.inl j) ∈ marks)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let Keys := Fin m → Key
    let Mask := Qubits m
    let Seed := Keys × Mask
    ∀ (word : ↥marked → Bool) (read : Seed → Unused → Y),
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    let G := nativeSourceComputationKeyTableRegroup mode
    let active (c : Comp) (j : {j : Fin m // j ∉ marked}) := (F c).1 ⟨j.val,by
      simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let tickets (axis : Fin m → Qubits 2) (comp : Comp) (pad : Fin m → Qubits 4) :=
      fun j => ((axis j,nativeSourceComputationMarkedAnswers marked word (active comp) j),pad j)
    (Fintype.card (Fin m → Qubits 2) : ℂ)⁻¹ • ∑ axis : Fin m → Qubits 2, ∑ comp : Comp,
      (Fintype.card (Fin m → Qubits 4) : ℂ)⁻¹ • ∑ pad : Fin m → Qubits 4,
        (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, read ((G (tickets axis comp pad)).1,mask) (F comp).2 =
    ((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) • ((Fintype.card Unused : ℂ)⁻¹ • ∑ unused : Unused,
      (Fintype.card Seed : ℂ)⁻¹ • ∑ seed : Seed,
        if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (seed.1 j.val)).2) = word then
          read seed unused else 0) := by
  intro addr marked Comp Unused Keys Mask Seed word read F G active tickets
  let allow (key : Keys) : Prop := (fun j : ↥marked =>
    (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word
  let pay (key : Keys) (u : Unused) := (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, read (key,mask) u
  have hMean := nativeSourceOriginalGraphComputation_seedAverage hFit marks mode word pay
  let c := (Fintype.card Comp : ℂ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hScale := congrArg (c • ·) hMean
  let cA := (Fintype.card (Fin m → Qubits 2) : ℂ)⁻¹
  let cP := (Fintype.card (Fin m → Qubits 4) : ℂ)⁻¹
  let cU := (Fintype.card Unused : ℂ)⁻¹
  let cK := (Fintype.card Keys : ℂ)⁻¹
  let cell (axis : Fin m → Qubits 2) (comp : Comp) :=
    cP • ∑ pad : Fin m → Qubits 4, pay (G (tickets axis comp pad)).1 (F comp).2
  change c • (cA • ∑ axis, c⁻¹ • ∑ comp, cell axis comp) =
    c • ((2 : ℂ)^marked.card • (cU • ∑ u : Unused, cK • ∑ key : Keys, if allow key then pay key u else 0)) at hScale
  have hLeft : c • (cA • ∑ axis, c⁻¹ • ∑ comp, cell axis comp) =
      cA • ∑ axis, ∑ comp, cell axis comp := by
    simp only [← Finset.smul_sum,smul_smul]
    rw [show c*(cA*c⁻¹) = cA by rw [mul_left_comm,mul_inv_cancel₀ hc,mul_one]]
  have hSeed (u : Unused) :
      cK • (∑ key : Keys, if allow key then pay key u else 0) =
        (Fintype.card Seed : ℂ)⁻¹ • ∑ seed : Seed, if allow seed.1 then read seed u else 0 := by
    let raw (seed : Seed) := if allow seed.1 then read seed u else 0
    have hJoint := nativeMBQCUniform_reindex_split (Equiv.refl Seed) raw
      (fun key mask => raw (key,mask)) (fun _ _ => rfl)
    refine Eq.trans ?_ hJoint.symm
    apply congrArg (cK • ·)
    refine Finset.sum_congr rfl fun key _ => ?_
    by_cases h : allow key <;> simp only [raw,pay,h,if_true,if_false,Finset.sum_const_zero,smul_zero]
  rw [hLeft,smul_smul] at hScale
  exact hScale.trans (congrArg ((c*(2 : ℂ)^marked.card) • ·)
    (congrArg (cU • ·) (Finset.sum_congr rfl fun u _ => hSeed u)))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
