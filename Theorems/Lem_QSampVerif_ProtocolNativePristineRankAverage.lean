import Theorems.Lem_QSampVerif_ProtocolNativePreparationTailSections

set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 240000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

attribute [local irreducible] protocolNativePristineSourceTailValue protocolNativePristineSourceReadout
  protocolPreparationGeometry protocolPreparationCoinWidths protocolScale

private abbrev GraphSeed (vertices : ℕ) := Qubits (4*vertices) × Qubits vertices
private abbrev RosterSeed (slots : List PreparationCoinSlot) (bits : ℕ) :=
  Qubits (slots.map (fun s => s.width bits)).sum

private def preparationRankWord {vertices bits : ℕ} {slots : List PreparationCoinSlot}
    (seed : GraphSeed vertices × RosterSeed slots bits) : Str :=
  List.ofFn seed.1.1++List.ofFn seed.1.2++List.ofFn seed.2

private noncomputable def fairAverage (I : Type) [Fintype I] : (I → ℝ) →ₗ[ℝ] ℝ :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i : I, LinearMap.proj i

private theorem fairAverage_apply (I : Type) [Fintype I] (x : I → ℝ) :
    fairAverage I x = (Fintype.card I : ℝ)⁻¹ * ∑ i, x i := by
  simp only [fairAverage, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]

private theorem fairAverage_const (I : Type) [Fintype I] [Nonempty I] (c : ℝ) :
    fairAverage I (fun _ => c) = c := by
  rw [fairAverage_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := I)
  rw [inv_mul_cancel₀ h, one_mul]

private theorem fairAverage_equiv {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (g : J → ℝ) :
    fairAverage I (g ∘ e) = fairAverage J g := by
  rw [fairAverage_apply,fairAverage_apply,Fintype.card_congr e]
  exact congrArg ((Fintype.card J : ℝ)⁻¹ * ·) (e.sum_comp g)

private theorem fairAverage_prod {I J : Type} [Fintype I] [Fintype J] (g : I → J → ℝ) :
    fairAverage (I × J) (fun p => g p.1 p.2) = fairAverage I (fun i => fairAverage J (g i)) := by
  simp only [fairAverage_apply,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type,← Finset.mul_sum]
  ring

private noncomputable def preparationRankResample (vertices bits : ℕ) (slots : List PreparationCoinSlot) :
    GraphSeed vertices × RosterSeed slots bits → PreparationPermutations slots → Str :=
  fun w π => preparationRankWord (w.1, preparationCoinSlotsSetRanks slots bits w.2 π)

/-- The signed continuation on the same physical private tape, averaged
after assigning independent exact ranks to each original slot. -/
noncomputable def nativePreparationRankAverage (vertices bits : ℕ) (slots : List PreparationCoinSlot) :
    (Str → ℝ) →ₗ[ℝ] ℝ :=
  let Seed := GraphSeed vertices × RosterSeed slots bits
  let Perms := PreparationPermutations slots
  (Fintype.card Seed : ℝ)⁻¹ • ∑ w : Seed,
    (Fintype.card Perms : ℝ)⁻¹ • ∑ π : Perms, LinearMap.proj (preparationRankResample vertices bits slots w π)

private theorem nativePreparationRankAverage_apply (vertices bits : ℕ) (slots : List PreparationCoinSlot)
    (pay : Str → ℝ) :
    nativePreparationRankAverage vertices bits slots pay =
      fairAverage (GraphSeed vertices × RosterSeed slots bits)
        (fun w => fairAverage (PreparationPermutations slots)
          (fun π => pay (preparationRankResample vertices bits slots w π))) := by
  simp only [nativePreparationRankAverage, fairAverage_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, smul_eq_mul]

/-- When the physical continuation uses the decoded roster, its
exact-rank average is the product of the original independent graph
pads, sweep masks, exact slot bits and uniform slot permutations. -/
theorem nativePreparationRankAverage_decoded (vertices bits : ℕ) (slots : List PreparationCoinSlot)
    (pay : Str → ℝ)
    (value : Qubits (4*vertices) → Qubits vertices → PreparationExactCoins slots → PreparationPermutations slots → ℝ)
    (hValue : ∀ (key : Qubits (4*vertices)) (mask : Qubits vertices) (seed : RosterSeed slots bits) π,
      pay (List.ofFn key++List.ofFn mask++List.ofFn (preparationCoinSlotsSetRanks slots bits seed π)) =
        value key mask (decodePreparationCoins slots bits seed).1 π) :
    nativePreparationRankAverage vertices bits slots pay =
      ((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ *
        (Fintype.card (PreparationExactCoins slots) : ℝ)⁻¹ * (Fintype.card (PreparationPermutations slots) : ℝ)⁻¹ *
        ∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ exactBits : PreparationExactCoins slots,
          ∑ π : PreparationPermutations slots, value key mask exactBits π := by
  let R := RosterSeed slots bits
  let E := PreparationExactCoins slots
  let P := PreparationPermutations slots
  let chart := preparationCoinExactPriorityEquiv slots bits
  let forward (key : Qubits (4*vertices)) (mask : Qubits vertices) (w : R) (π : P) :=
    value key mask (chart w).1 π
  have hValue' (w : GraphSeed vertices × R) (π : P) :
      pay (preparationRankResample vertices bits slots w π) = forward w.1.1 w.1.2 w.2 π := hValue _ _ _ _
  have hRoster (key : Qubits (4*vertices)) (mask : Qubits vertices) :
      fairAverage R (fun w => fairAverage P (forward key mask w)) =
        fairAverage E (fun exactBits => fairAverage P (value key mask exactBits)) := by
    rw [show (fun w : R => fairAverage P (forward key mask w)) =
      (fun w => fairAverage P (value key mask w.1)) ∘ chart from rfl,fairAverage_equiv]
    refine (fairAverage_prod (fun (e : E) _ => fairAverage P (value key mask e))).trans ?_
    exact congrArg (fairAverage E) (funext fun e => fairAverage_const _ _)
  rw [nativePreparationRankAverage_apply]
  simp only [hValue']
  rw [fairAverage_prod (fun (w : GraphSeed vertices) (seed : R) => fairAverage P (forward w.1 w.2 seed))]
  simp only [hRoster]
  rw [fairAverage_prod (fun (key : Qubits (4*vertices)) (mask : Qubits vertices) =>
    fairAverage E (fun e => fairAverage P (value key mask e)))]
  have hCard (n : ℕ) : (Fintype.card (Qubits n) : ℝ) = (2 : ℝ)^n := by
    simp only [Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  simp only [fairAverage_apply,hCard,← Finset.mul_sum]
  ring

/-- Priority collisions change any signed weighted readout by at most
twice its absolute range times the original rounding probability. -/
theorem nativePreparationRankAverage_diff_le (vertices bits : ℕ) (slots : List PreparationCoinSlot)
    (pay : Str → ℝ) (B : ℝ) (hB : 0 < B) (hPay : ∀ s, |pay s| ≤ B) :
    let width := (slots.map (fun s => s.width bits)).sum
    |((2 : ℝ)^(4*vertices+vertices+width))⁻¹ *
        (∑ tape : Qubits (4*vertices+vertices+width), pay (List.ofFn tape)) -
        nativePreparationRankAverage vertices bits slots pay| ≤
      2*B*(slots.length : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro width
  let Seed := GraphSeed vertices × RosterSeed slots bits
  let Perms := PreparationPermutations slots
  let word : Seed → Str := preparationRankWord
  let resample := preparationRankResample vertices bits slots
  let raw := fairAverage Seed (fun w => pay (word w))
  let ranked := nativePreparationRankAverage vertices bits slots pay
  have hCard (n : ℕ) : (Fintype.card (Qubits n) : ℝ) = (2 : ℝ)^n := by
    simp only [Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  have hRaw : ((2 : ℝ)^(4*vertices+vertices+width))⁻¹ *
        (∑ tape : Qubits (4*vertices+vertices+width), pay (List.ofFn tape)) = raw := by
    rw [protocolNativePreparationTailSections_average, show raw = fairAverage Seed (fun w => pay (word w)) from rfl,
      fairAverage_apply]
    simp only [Seed,GraphSeed,RosterSeed,Fintype.card_prod,Nat.cast_mul,hCard,mul_inv_rev,Fintype.sum_prod_type]
    have hSum : (∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ r : Qubits width,
          pay (word ((key,mask),r))) =
        ∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ r : Qubits width,
          pay (List.ofFn key++List.ofFn mask++List.ofFn r) := rfl
    rw [hSum]
    ring
  let test (w : Seed) := (pay (word w)+B)/(2*B)
  have hTest (w : Seed) : test w ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hPay (word w))
    have hDen : 0 < 2*B := by positivity
    exact ⟨div_nonneg (by linarith) hDen.le, (div_le_one hDen).mpr (by linarith)⟩
  have hSwitch := preparationCoinSlots_originalTape_expectation_le slots bits test
    (fun w => (hTest w).1) (fun w => (hTest w).2)
  have hSmall :
      |fairAverage Seed test - fairAverage Seed (fun w =>
        fairAverage Perms (fun π => test (w.1,preparationCoinSlotsSetRanks slots bits w.2 π)))| ≤
        (slots.length : ℝ)*((2 : ℝ)^bits)⁻¹ := by
    simpa only [fairAverage_apply] using hSwitch
  have hTestEq (w : Seed) : test w = (2*B)⁻¹*(pay (word w)+B) := by
    simp only [test,div_eq_mul_inv,mul_comm _ ((2*B)⁻¹)]
  have hAffine {I : Type} [Fintype I] [Nonempty I] (g : I → ℝ) :
      fairAverage I (fun i => (2*B)⁻¹*(g i+B)) = (2*B)⁻¹*(fairAverage I g+B) := by
    change fairAverage I ((2*B)⁻¹ • (g+(fun _ => B))) = _
    rw [map_smul,map_add,fairAverage_const,smul_eq_mul]
  have hLeft : fairAverage Seed test = (2*B)⁻¹*(raw+B) := by
    rw [show test = _ from funext hTestEq]
    exact hAffine _
  have hRight : fairAverage Seed (fun w =>
      fairAverage Perms (fun π => test (w.1,preparationCoinSlotsSetRanks slots bits w.2 π))) =
        (2*B)⁻¹*(ranked+B) := by
    simp only [hTestEq]
    have hPoint (w : Seed) : fairAverage Perms
        (fun π => (2*B)⁻¹*(pay (resample w π)+B)) =
        (2*B)⁻¹*(fairAverage Perms (fun π => pay (resample w π))+B) := hAffine _
    change fairAverage Seed (fun w => fairAverage Perms (fun π => (2*B)⁻¹*(pay (resample w π)+B))) = _
    simp only [hPoint]
    rw [hAffine]
    exact congrArg (fun n : ℝ => (2*B)⁻¹*(n+B))
      (nativePreparationRankAverage_apply vertices bits slots pay).symm
  rw [hLeft,hRight] at hSmall
  have hDen : 0 < 2*B := by positivity
  have hDiff : (2*B)⁻¹*(raw+B)-(2*B)⁻¹*(ranked+B) = (2*B)⁻¹*(raw-ranked) := by ring
  rw [hDiff,abs_mul,abs_of_pos (inv_pos.mpr hDen)] at hSmall
  rw [hRaw]
  have h := mul_le_mul_of_nonneg_left hSmall hDen.le
  rw [← mul_assoc, mul_inv_cancel₀ hDen.ne',one_mul] at h
  exact h.trans_eq (by ring)

/-- A single signed output on the actual post-source tape after replacing
its priority ranks by the corresponding independent uniform permutations. -/
noncomputable def protocolNativePristineRankReadout (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) : Qubits width → ℂ :=
  let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
  let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
  let slots := protocolPreparationCoinSlots lam C
  fun o => (nativePreparationRankAverage vertices bits slots (fun tape =>
    protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference
      width tape (fun i => if i = o then 1 else 0)) : ℝ)

attribute [local irreducible] protocolNativePristineRankReadout nativePreparationRankAverage

/-- A bounded final test of the common exact-rank output reads the same
weighted continuation on every reranked original tape. -/
theorem acceptedExpectation_protocolNativePristineRankReadout (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (D : QDistinguisher) :
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let Y := protocolNativePristineRankReadout S b V suffix offset family lam C P reference width
    acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)) =
      nativePreparationRankAverage vertices bits slots (fun tape =>
        protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width tape
          (fun o => D.accept (some (nativeOutputBits width o)))) := by
  intro vertices bits slots Y
  rw [acceptedExpectation_nativeOutput]
  let read := fun tape => protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width tape
  let weight (o : Qubits width) := D.accept (some (nativeOutputBits width o))
  let row (o : Qubits width) (tape : Str) := read tape (fun i => if i = o then 1 else 0)
  let average := nativePreparationRankAverage vertices bits slots
  have hY (o : Qubits width) : (Y o).re = average (row o) := by
    simp only [Y,protocolNativePristineRankReadout,Complex.ofReal_re]
    rfl
  have hRead : (fun tape => read tape weight) = ∑ o, weight o • row o := by
    funext tape
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      protocolNativePristineSourceTailValue_weighted S b V suffix offset family lam C P reference width tape weight
  change (∑ o, weight o*(Y o).re) = average (fun tape => read tape weight)
  rw [hRead,map_sum]
  simp only [hY,map_smul,smul_eq_mul]

/-- The reranked fixed output and the original private-tape output give
the same bounded test up to the signed priority-collision allowance. -/
theorem protocolNativePristineRankReadout_test_diff {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCoin : V.coinLen = front.coinLen) (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9)
    (width : ℕ) (D : QDistinguisher) (B : ℝ) (hB : 0 < B)
    (hPay : ∀ tape, |protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width tape
      (fun o => D.accept (some (nativeOutputBits width o)))| ≤ B) :
    let original := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width
    let ranked := protocolNativePristineRankReadout S b V suffix offset family lam C P reference width
    let value (Y : Qubits width → ℂ) := finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)
    |acceptedExpectation D (value original)-acceptedExpectation D (value ranked)| ≤
      2*B*((protocolPreparationJobs lam C).length+1)*((2 : ℝ)^protocolCoinPrecision (protocolScale lam C.encode.length))⁻¹ := by
  intro original ranked value
  let x := commonInput lam C
  let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
  let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
  let slots := protocolPreparationCoinSlots lam C
  let n := V.coinLen x-protocolNativeSourceCoinWidth S b lam C
  let pay (tape : Str) := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width tape
    (fun o => D.accept (some (nativeOutputBits width o)))
  have hOriginal : acceptedExpectation D (value original) = ((2 : ℝ)^n)⁻¹ *
      ∑ extra : Qubits n, pay (List.ofFn extra) :=
    acceptedExpectation_protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width D
  have hRanked : acceptedExpectation D (value ranked) = nativePreparationRankAverage vertices bits slots pay :=
    acceptedExpectation_protocolNativePristineRankReadout S b V suffix offset family lam C P reference width D
  have hSlots : (slots.map (fun s => s.width bits)).sum = (protocolPreparationCoinWidths lam C).sum :=
    congrArg List.sum (protocolPreparationCoinSlots_widths lam C)
  have hN : n = 4*vertices+vertices+(slots.map (fun s => s.width bits)).sum := by
    rw [hSlots]
    exact protocolNativePreparationTailWidth_eq hFront hCoin lam C
  have hCount : (slots.length : ℝ) = (protocolPreparationJobs lam C).length+1 := by
    simp only [slots,protocolPreparationCoinSlots,List.length_cons,List.length_map,Nat.cast_add,Nat.cast_one]
  let average (m : ℕ) := ((2 : ℝ)^m)⁻¹ * ∑ extra : Qubits m, pay (List.ofFn extra)
  have hDiff := nativePreparationRankAverage_diff_le vertices bits slots pay B hB hPay
  have hChange (a : ℝ) := congrArg (fun m => |average m-a|) hN
  exact ((congrArg₂ (fun a b : ℝ => |a-b|) hOriginal hRanked).trans (hChange _)).trans_le
    (hDiff.trans_eq (congrArg (fun j : ℝ => 2*B*j*((2 : ℝ)^bits)⁻¹) hCount))

end QSampVerif.HNTest.NativeMeasurement
