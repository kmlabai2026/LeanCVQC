import Theorems.Lem_QSampVerif_HNNativeTwirlChannels

set_option autoImplicit false
set_option maxRecDepth 8500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePauliTag
open scoped Matrix

private theorem nativeWordChannel_globalPhase {m : ℕ} (a b : Layered m) (z : ℂ) (hz : ‖z‖ = 1)
    (h : ∀ v : QState m, runLayered a v = z • runLayered b v) :
    nativeWordChannel a = nativeWordChannel b := by
  let U := (nativeCircuitLinear a).toMatrix'
  let V := (nativeCircuitLinear b).toMatrix'
  have hW : U = z • V := by
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.smul_mulVec, show U *ᵥ v = runLayered a v from wordOperator_mulVec a v,
      show V *ᵥ v = runLayered b v from wordOperator_mulVec b v, h v]
  have hOne : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  apply LinearMap.ext
  intro ρ
  change U * ρ * Uᴴ = V * ρ * Vᴴ
  rw [hW, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, mul_comm (star z), hOne, one_smul]

private theorem flipAt_twice {m : ℕ} (i : Fin m) (x : Qubits m) :
    flipAt i (flipAt i x) = x := by
  simp only [flipAt, Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]

private theorem flipAt_commutes {m : ℕ} (i j : Fin m) (x : Qubits m) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [flipAt, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    exact Function.update_comm (Ne.symm h) _ _ _

private theorem bitFlip_sq {m : ℕ} (i : Fin m) (v : QState m) :
    bitFlip i (bitFlip i v) = v := by
  funext x
  exact congrArg v (flipAt_twice i x)

private theorem bitPhase_sq {m : ℕ} (i : Fin m) (v : QState m) :
    bitPhase i (bitPhase i v) = v := by
  funext x
  cases hx : x i <;> simp [bitPhase, answerSign, hx]

private theorem bitPhase_flip {m : ℕ} (i j : Fin m) (v : QState m) :
    bitPhase i (bitFlip j v) =
      answerSign (decide (i = j)) • bitFlip j (bitPhase i v) := by
  funext x
  by_cases h : i = j
  · subst j
    simp only [bitPhase, bitFlip, flipAt_apply_eq, decide_true, Pi.smul_apply, smul_eq_mul]
    cases x i <;> simp [answerSign]
  · simp only [bitPhase, bitFlip, show decide (i = j) = false from decide_eq_false h, Pi.smul_apply, smul_eq_mul, flipAt_apply_ne h,
      show answerSign false = 1 from rfl, one_mul]

private def wirePauliWord {m : ℕ} (i : Fin m) (phase : Bool) : Layered m :=
  if phase then bitPhaseWord i else bitFlipWord i

private noncomputable def wirePauliAd {m : ℕ} (i : Fin m) (phase : Bool) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] Matrix (Qubits m) (Qubits m) ℂ :=
  nativeWordChannel (wirePauliWord i phase)

private theorem wirePauliAd_square {m : ℕ} (i : Fin m) (phase : Bool) :
    (wirePauliAd i phase).comp (wirePauliAd i phase) = LinearMap.id := by
  change (nativeWordChannel _).comp (nativeWordChannel _) = _
  rw [← nativeWordChannel_append, ← nativeWordChannel_nil m]
  apply nativeWordChannel_globalPhase _ _ 1 (by simp)
  intro v
  cases phase
  · have h : runLayered (bitFlipWord i ++ bitFlipWord i) v =
        runLayered (bitFlipWord i) (runLayered (bitFlipWord i) v) := List.foldl_append
    change runLayered (bitFlipWord i ++ bitFlipWord i) v = 1 • v
    rw [h, run_bitFlipWord, run_bitFlipWord, bitFlip_sq, one_smul]
  · have h : runLayered (bitPhaseWord i ++ bitPhaseWord i) v =
        runLayered (bitPhaseWord i) (runLayered (bitPhaseWord i) v) := List.foldl_append
    change runLayered (bitPhaseWord i ++ bitPhaseWord i) v = 1 • v
    rw [h, run_bitPhaseWord, run_bitPhaseWord, bitPhase_sq, one_smul]

private theorem wirePauliAd_commute {m : ℕ} (i j : Fin m) (a b : Bool) :
    (wirePauliAd i a).comp (wirePauliAd j b) = (wirePauliAd j b).comp (wirePauliAd i a) := by
  change (nativeWordChannel _).comp (nativeWordChannel _) = (nativeWordChannel _).comp (nativeWordChannel _)
  rw [← nativeWordChannel_append, ← nativeWordChannel_append]
  have hRun (c d : Layered m) (v : QState m) : runLayered (c ++ d) v = runLayered d (runLayered c v) :=
    List.foldl_append
  cases a <;> cases b
  · apply nativeWordChannel_globalPhase _ _ 1 (by simp)
    intro v
    simp only [wirePauliWord, Bool.false_eq_true, if_false, hRun, run_bitFlipWord, one_smul]
    funext x
    exact congrArg v (flipAt_commutes _ _ _)
  · symm
    apply nativeWordChannel_globalPhase _ _ (answerSign (decide (j = i)))
    · cases (decide (j = i)) <;> simp [answerSign]
    · intro v
      simp only [wirePauliWord, Bool.false_eq_true, if_false, if_true, hRun, run_bitFlipWord, run_bitPhaseWord]
      exact bitPhase_flip j i v
  · apply nativeWordChannel_globalPhase _ _ (answerSign (decide (i = j)))
    · cases (decide (i = j)) <;> simp [answerSign]
    · intro v
      simp only [wirePauliWord, Bool.false_eq_true, if_false, if_true, hRun, run_bitFlipWord, run_bitPhaseWord]
      exact bitPhase_flip i j v
  · apply nativeWordChannel_globalPhase _ _ 1 (by simp)
    intro v
    simp only [wirePauliWord, if_true, hRun, run_bitPhaseWord, one_smul]
    funext x
    simp only [bitPhase]
    ring

private theorem nativeGenerator_site {n k : ℕ} (hk : k < 18) :
    nativeTwirlGenerator n k =
      wirePauliAd (retainedDataWire n ⟨k / 2, by omega⟩) (decide (k % 2 ≠ 0)) := by
  have h19 : k < 19 := by omega
  change nativeWordChannel (if h : k < 19 then nativeSourceTwirlWord n ⟨k, h⟩ else []) = _
  rw [dif_pos h19]
  unfold nativeSourceTwirlWord wirePauliAd wirePauliWord
  simp only [hk, dif_pos]
  by_cases he : k % 2 = 0 <;> simp [he]

private theorem correctedY_globalPhase {n : ℕ} (v : QState (regularTagWidth n)) :
    runLayered (nativeCorrectedY n 0) v =
      Complex.I • runLayered
        (bitPhaseWord (retainedDataWire n 0) ++ bitFlipWord (retainedDataWire n 0) ++ bitPhaseWord (retainedFlagWire n)) v := by
  let i := retainedDataWire n 0
  let j := retainedFlagWire n
  have hLocal : runLayered ([[.s i], [.s i], [.s i], [.x i], [.s i]] : Layered (regularTagWidth n)) v =
      Complex.I • bitFlip i (bitPhase i v) := by
    funext x
    have hX (w : QState (regularTagWidth n)) (y : Qubits (regularTagWidth n)) :
        (Instr.x i).apply w y = w (flipAt i y) := congrFun (run_bitFlipWord i w) y
    change (Instr.s i).apply ((Instr.x i).apply
      ((Instr.s i).apply ((Instr.s i).apply ((Instr.s i).apply v)))) x = _
    simp only [nativePhaseGate_run, hX, bitFlip, bitPhase, Pi.smul_apply, smul_eq_mul, flipAt_apply_eq]
    cases x i <;> simp [answerSign]
    ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul], neg_mul]
  have hRun (c d : Layered (regularTagWidth n)) (u : QState (regularTagWidth n)) :
      runLayered (c ++ d) u = runLayered d (runLayered c u) := List.foldl_append
  change runLayered ([[.s i], [.s i], [.s i], [.x i], [.s i]] ++ bitPhaseWord j) v =
    Complex.I • runLayered (bitPhaseWord i ++ bitFlipWord i ++ bitPhaseWord j) v
  rw [hRun, hLocal, Steane.runLayered_smul]
  simp only [hRun, run_bitFlipWord, run_bitPhaseWord]

private theorem nativeGenerator_Y (n : ℕ) :
    nativeTwirlGenerator n 18 =
      (wirePauliAd (retainedFlagWire n) true).comp
        ((nativeTwirlGenerator n 0).comp (nativeTwirlGenerator n 1)) := by
  have h0 := nativeGenerator_site (n := n) (k := 0) (by decide)
  have h1 := nativeGenerator_site (n := n) (k := 1) (by decide)
  rw [h0, h1]
  change nativeWordChannel (nativeCorrectedY n 0) =
    (nativeWordChannel (bitPhaseWord (retainedFlagWire n))).comp
      ((nativeWordChannel (bitFlipWord (retainedDataWire n 0))).comp (nativeWordChannel (bitPhaseWord (retainedDataWire n 0))))
  rw [← nativeWordChannel_append, ← nativeWordChannel_append]
  apply nativeWordChannel_globalPhase _ _ Complex.I (by simp)
  exact correctedY_globalPhase

private theorem prefix_commutes_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : ℕ → E →ₗ[ℝ] E) (R : E →ₗ[ℝ] E) (k : ℕ)
    (h : ∀ j < k, (A j).comp R = R.comp (A j)) (x : E) :
    sourceTwirlPrefix A k (R x) = R (sourceTwirlPrefix A k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hAt := LinearMap.congr_fun (h k (Nat.lt_succ_self _)) x
    simp only [LinearMap.comp_apply] at hAt
    have ht (j : ℕ) (hj : j < k) := h j (hj.trans (Nat.lt_succ_self _))
    simp only [sourceTwirlPrefix, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, hAt, ← map_add, ← map_smul]
    exact ih ht _

private theorem prefix_absorbs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : ℕ → E →ₗ[ℝ] E) (i k : ℕ) (hi : i < k)
    (hSquare : (A i).comp (A i) = LinearMap.id)
    (h : ∀ j < k, (A j).comp (A i) = (A i).comp (A j)) (x : E) :
    sourceTwirlPrefix A k (A i x) = sourceTwirlPrefix A k x := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases hki : k = i
    · subst k
      have hh := LinearMap.congr_fun hSquare x
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hh
      simp only [sourceTwirlPrefix, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, hh, add_comm]
    · have hAt := LinearMap.congr_fun (h k (Nat.lt_succ_self _)) x
      simp only [LinearMap.comp_apply] at hAt
      have ht (j : ℕ) (hj : j < k) := h j (hj.trans (Nat.lt_succ_self _))
      simp only [sourceTwirlPrefix, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.id_apply, hAt, ← map_add, ← map_smul]
      exact ih (by omega) ht _

private theorem nativeTwirlGenerators_commute (n i j : ℕ) (hi : i < 18) (hj : j < 18) :
    (nativeTwirlGenerator n i).comp (nativeTwirlGenerator n j) =
      (nativeTwirlGenerator n j).comp (nativeTwirlGenerator n i) := by
  rw [nativeGenerator_site hi, nativeGenerator_site hj]
  exact wirePauliAd_commute _ _ _ _

/-- Full data twirling absorbs the Y data action, leaving only conjugation
by the physically retained flag wire. -/
theorem nativeFullTwirl_correctedY (n : ℕ) :
    (sourceTwirlPrefix (nativeTwirlGenerator n) 18).comp (nativeTwirlGenerator n 18) =
      (nativeWordChannel (bitPhaseWord (retainedFlagWire n))).comp
        (sourceTwirlPrefix (nativeTwirlGenerator n) 18) := by
  let D := sourceTwirlPrefix (nativeTwirlGenerator n) 18
  let A := nativeTwirlGenerator n
  let F := wirePauliAd (retainedFlagWire n) true
  have hF (k : ℕ) (hk : k < 18) : (A k).comp F = F.comp (A k) := by
    unfold A
    rw [nativeGenerator_site hk]
    exact wirePauliAd_commute _ _ _ _
  have hAbs (i : ℕ) (hi : i < 18) (x : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
      D (A i x) = D x := by
    apply prefix_absorbs A i 18 hi
    · unfold A
      rw [nativeGenerator_site hi]
      exact wirePauliAd_square _ _
    · exact fun j hj => nativeTwirlGenerators_commute n j i hj hi
  apply LinearMap.ext
  intro ρ
  have hY := LinearMap.congr_fun (nativeGenerator_Y n) ρ
  simp only [LinearMap.comp_apply] at hY
  change D (A 18 ρ) = F (D ρ)
  rw [hY, prefix_commutes_right A F 18 hF, hAbs 0 (by decide), hAbs 1 (by decide)]

/-- The eighteen physical data averages followed by physical flag
dephasing give the exact nineteen-term telescoping identity. -/
theorem nativeSourceTwirl_telescopes {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ρ - ((1 / 2 : ℝ) • (LinearMap.id + nativeWordChannel (bitPhaseWord (retainedFlagWire n))) :
      Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ →ₗ[ℝ]
        Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
      (sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ) =
        ∑ j : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) j.val ρ := by
  have h := sourceTwirl_difference (nativeTwirlGenerator n) 18 (nativeTwirlGenerator n 18)
    (nativeWordChannel (bitPhaseWord (retainedFlagWire n))) (nativeFullTwirl_correctedY n) ρ
  rw [Fin.sum_univ_eq_sum_range (fun j => sourceTwirlTerm (nativeTwirlGenerator n) j ρ) 19, Finset.sum_range_succ]
  rw [h, sourceTwirlTerm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]

end QSampVerif.HNTest
