import Theorems.Lem_QSampVerif_CCZUseHonestWeight

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option pp.maxSteps 4000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose

universe u

private theorem packetBranch_apply {v : ℕ} (raw : UseRawRecord v) (d : Fin 3 → Fin 2 → Report v) :
    nativeUseBranchEquiv v (raw,d) =
      ((),(),raw.1 0,(),raw.2.2 0,raw.1 1,(raw.2.1 0,d 0),raw.1 2,(),raw.2.2 1,
        (raw.2.1 1,d 1),(),raw.2.2 2,(raw.2.1 2,d 2),(),raw.1 3,()) := rfl

private def requiredLabel {A : Type*} (o : Option Bool) (b : Bool) (a : A) : Option A :=
  if o = some b then some a else none

private noncomputable def NativeUseInstruction.branchKey {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    (op : NativeUseInstruction) → NativeUseKeys v → UseInstructionBranch v op → Option (NativeUseKeys v)
  | .cnot i j h, key, _ => some (useCNOTKeys i j h key)
  | .hadamard i g, key, raw =>
    (decodeBell v π (key (useWire i)) (aux.1 g) raw).map fun b => useHKeys π i g b key
  | .measure i .x j, key, raw =>
    requiredLabel (decodeRawX (strictDecX (Steane.checks v)) π (key (useWire i)) raw) (useDecodedBit reports j) key
  | .measure i .z j, key, raw =>
    requiredLabel (decodeRawZ (strictDecZ (Steane.checks v)) π (key (useWire i)) raw) (useDecodedBit reports j) key
  | .controlledCNOT g i j _ label, key, raw =>
    (decodeNativeControlledCNOT split tr π (aux.2 g) key i j raw.1).map fun b =>
      useControlledCNOTKeys split tr π g i j (useDecodedBit reports label) b key
  | .pauli i x z label, key, _ =>
    some (usePauliKeys π i (x && useDecodedBit reports label) (z && useDecodedBit reports label) key)

private theorem branchFactor_map_key {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) (op : NativeUseInstruction)
    (key : NativeUseKeys v) (raw : UseInstructionBranch v op) :
    (op.branchFactor split tr π aux reports key raw).map Prod.fst = op.branchKey split tr π aux reports key raw := by
  cases op with
  | measure i basis j => cases basis <;> simp [NativeUseInstruction.branchFactor, NativeUseInstruction.branchKey, requiredLabel]
  | hadamard i g => simp [NativeUseInstruction.branchFactor, NativeUseInstruction.branchKey, Option.map_map, Function.comp_def]
  | controlledCNOT g i j h label =>
    simp [NativeUseInstruction.branchFactor, NativeUseInstruction.branchKey, decodeNativeControlledCNOT,
      Option.map_map, Function.comp_def]
  | cnot _ _ _ | pauli _ _ _ _ => rfl

private noncomputable def nativeUseKeyRun {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    (ops : List NativeUseInstruction) → UseInstructionBranches v ops → NativeUseKeys v → Option (NativeUseKeys v)
  | [], _, k => some k
  | op :: ops, raw, k =>
    (op.branchKey split tr π aux reports k raw.1).bind fun k' =>
      nativeUseKeyRun split tr π aux reports ops raw.2 k'

private theorem nativeUseFactors_map_key {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (ops : List NativeUseInstruction) (raw : UseInstructionBranches v ops) (key : NativeUseKeys v) :
    (nativeUseFactors split tr π aux reports ops raw key).map Prod.fst =
      nativeUseKeyRun split tr π aux reports ops raw key := by
  induction ops generalizing key with
  | nil => rfl
  | cons op ops ih =>
    rw [nativeUseFactors, nativeUseKeyRun, ← branchFactor_map_key, Option.bind_map, Option.map_bind]
    apply Option.bind_congr
    intro c hc
    rw [Function.comp_apply, Function.comp_apply, Option.map_map]
    exact ih raw.2 c.1

private theorem bind_requiredLabel {A B : Type*} (o : Option Bool) (b : Bool) (a : A) (f : A → Option B) :
    (requiredLabel o b a).bind f = if o = some b then f a else none := by
  unfold requiredLabel
  split <;> rfl

private theorem bind_keep {A B : Type*} (o : Option A) (p : Prop) [Decidable p] (f : A → Option B) :
    (o.bind fun a => if p then f a else none) = if p then o.bind f else none := by
  cases o <;> split <;> rfl

private theorem bind_restricted {A B : Type*} [DecidableEq A] (o : Option A) (a : A) (f : A → Option B) :
    (o.bind fun x => if x = a then f x else none) = if o = some a then f a else none := by
  cases o with
  | none => simp
  | some x => by_cases h : x = a <;> simp [h]

private theorem flatten_bind {A B C : Type u} (x : Option A) (f : A → Option B) (g : B → Option C) :
    (x >>= f).bind g = x.bind (fun a => (f a).bind g) := Option.bind_assoc _ _ _

private theorem pure_bind_option {A B : Type u} (x : A) (f : A → Option B) :
    (pure x : Option A).bind f = f x := rfl

/-- The keys produced by the chronological scalar factors are exactly the
verified key trajectory on the same original raw record. -/
theorem nativeUseFactors_finalKey {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v)
    (raw : UseRawRecord v) (down : Fin 3 → Fin 2 → Report v) (reports : Reports) :
    (nativeUseFactors split tr π aux reports nativeUseInstructions
      (nativeUseBranchEquiv v (raw,down)) initial).map Prod.fst =
      (decodeNativeUse split tr π aux initial raw).bind fun b =>
        if b.2.2 = reports then some (useKeyTrajectory split tr π b.1 b.2.1 b.2.2 initial) else none := by
  classical
  rcases reports with ⟨u,wB,wA⟩
  rw [nativeUseFactors_map_key, packetBranch_apply]
  simp (config := {maxSteps := 100000}) only [nativeUseInstructions, nativeUseKeyRun,
    NativeUseInstruction.branchKey, decodeNativeUse, decodeNativeControlledCNOT, Option.bind_some,
    Option.bind_map, Function.comp_apply, bind_requiredLabel, flatten_bind, pure_bind_option,
    useDecodedBit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Bool.false_and, Bool.true_and, Prod.mk.injEq,
    ite_and, bind_keep, bind_restricted, useKeyTrajectory, useKeyStages, List.foldl_cons, List.foldl_nil,
    Equiv.coe_trans, Equiv.refl_apply]
  rfl

private theorem nativeUseFactors_isSome_iff {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v)
    (raw : UseRawRecord v) (down : Fin 3 → Fin 2 → Report v) (reports : Reports) :
    (nativeUseFactors split tr π aux reports nativeUseInstructions
      (nativeUseBranchEquiv v (raw,down)) initial).isSome =
      (decodeNativeUse split tr π aux initial raw).any (fun b => decide (b.2.2 = reports)) := by
  classical
  rw [← Option.isSome_map (f := Prod.fst), nativeUseFactors_finalKey]
  cases h : decodeNativeUse split tr π aux initial raw with
  | none => rfl
  | some b =>
    by_cases hEq : b.2.2 = reports <;> simp [hEq]

/-- The exact scalar of a native physical branch after strict chronological
decoding, including the ideal CCZ branch scale. Only the discarded lower
basis words remain as internal measurement indices. -/
noncomputable def nativeAcceptedCoeff {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v)
    (raw : UseRawRecord v) (down : Fin 3 → Fin 2 → Report v) : ℂ :=
  (decodeNativeUse split tr π aux initial raw).elim 0 fun b =>
    (branchScale : ℂ) *
      (nativeUseFactors split tr π aux b.2.2 nativeUseInstructions
        (nativeUseBranchEquiv v (raw,down)) initial).elim 0 Prod.snd

private theorem branchScale_norm_sq : ‖(branchScale : ℂ)‖ ^ 2 = (1/8 : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, branchScale, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), one_div]

/-- Every prescribed decoded control triple has the same normalized
weight on the original accepted raw fibers. Its selected resource bank
and original working pads may be fixed independently of other triples. -/
theorem nativeAcceptedCoeff_fiber_weight {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) (reports : Reports) :
    (∑ raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v),
      if (decodeNativeUse split tr π aux initial raw.1).any (fun b => decide (b.2.2 = reports))
      then ‖nativeAcceptedCoeff split tr π aux initial raw.1 raw.2‖ ^ 2 else 0) = (1/8 : ℝ) := by
  classical
  let F (r : UseRawRecord v × (Fin 3 → Fin 2 → Report v)) :=
    nativeUseFactors split tr π aux reports nativeUseInstructions (nativeUseBranchEquiv v r) initial
  have hSum : (∑ r, useFactorWeight (F r)) = 1 := by
    have h := Equiv.sum_comp (nativeUseBranchEquiv v) (fun raw =>
      useFactorWeight (nativeUseFactors split tr π aux reports nativeUseInstructions raw initial))
    exact h.trans (nativeUseFactors_sum split tr π aux reports nativeUseInstructions initial)
  trans (∑ r, (1/8 : ℝ) * useFactorWeight (F r))
  swap
  · rw [← Finset.mul_sum,hSum,mul_one]
  apply Finset.sum_congr rfl
  intro r _
  let dec := decodeNativeUse split tr π aux initial r.1
  let factor (t : Reports) := nativeUseFactors split tr π aux t nativeUseInstructions (nativeUseBranchEquiv v r) initial
  have h := nativeUseFactors_isSome_iff split tr π aux initial r.1 r.2 reports
  change (factor reports).isSome = dec.any (fun b => decide (b.2.2 = reports)) at h
  change (if dec.any (fun b => decide (b.2.2 = reports)) then
    ‖dec.elim 0 (fun b => (branchScale : ℂ) * (factor b.2.2).elim 0 Prod.snd)‖ ^ 2 else 0) =
      (1/8 : ℝ) * useFactorWeight (factor reports)
  by_cases hOk : dec.any (fun b => decide (b.2.2 = reports))
  · rw [if_pos hOk]
    cases hD : dec with
    | none => simp [hD] at hOk
    | some b =>
      have he : b.2.2 = reports := by simpa only [hD,Option.any_some,decide_eq_true_eq] using hOk
      rw [Option.elim_some,he]
      cases hF : factor reports with
      | none => simp [useFactorWeight]
      | some f => simp only [Option.elim_some,useFactorWeight,norm_mul,mul_pow,branchScale_norm_sq]
  · rw [if_neg hOk]
    have hf : factor reports = none := by
      cases hF : factor reports with
      | none => rfl
      | some f =>
        rw [hF,Option.isSome_some] at h
        exact (hOk h.symm).elim
    simp [hf,useFactorWeight]

/-- Choosing a separate original resource-key table on each logical
control triple preserves the total normalized strict coefficient mass. -/
theorem nativeAcceptedCoeff_fiber_selected_weight {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : Reports → UseAuxiliaryPads (Pad (Positions v))) (initial : Reports → NativeUseKeys v) :
    (∑ reports : Reports, ∑ raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v),
      if (decodeNativeUse split tr π (aux reports) (initial reports) raw.1).any (fun b => decide (b.2.2 = reports))
      then ‖nativeAcceptedCoeff split tr π (aux reports) (initial reports) raw.1 raw.2‖ ^ 2 else 0) = 1 := by
  simp only [nativeAcceptedCoeff_fiber_weight]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool]

/-- Summing over original reports and internal lower words already sums
exactly once over the accepted logical triples found by the verifier. -/
theorem nativeAcceptedCoeff_total {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) :
    (∑ raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v),
      ‖nativeAcceptedCoeff split tr π aux initial raw.1 raw.2‖ ^ 2) = 1 := by
  classical
  have h := nativeUse_originalBranch_sum split tr π aux initial
  simp only [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans h
  let dec := decodeNativeUse split tr π aux initial raw.1
  let F := fun reports => nativeUseFactors split tr π aux reports nativeUseInstructions
    (nativeUseBranchEquiv v raw) initial
  have hSupport (reports : Reports) :
      (F reports).isSome = dec.any (fun b => decide (b.2.2 = reports)) :=
    nativeUseFactors_isSome_iff split tr π aux initial raw.1 raw.2 reports
  change ‖dec.elim 0 (fun b => (branchScale : ℂ) * (F b.2.2).elim 0 Prod.snd)‖ ^ 2 =
    ∑ reports, (1/8 : ℝ) * useFactorWeight (F reports)
  cases hD : dec with
  | none =>
    have hz (reports : Reports) : F reports = none := by
      have hF := hSupport reports
      rw [hD] at hF
      cases h : F reports <;> simp_all
    simp [hz,useFactorWeight]
  | some b =>
    have hz (reports : Reports) (hn : reports ≠ b.2.2) : F reports = none := by
      have hF := hSupport reports
      rw [hD] at hF
      cases h : F reports <;> simp_all [Ne.symm hn]
    rw [Finset.sum_eq_single b.2.2]
    · cases h : F b.2.2 with
      | none => simp [h,useFactorWeight]
      | some x => simp only [h, Option.elim_some, useFactorWeight, norm_mul, mul_pow, branchScale_norm_sq]
    · intro reports _ hn
      simp [hz reports hn,useFactorWeight]
    · simp

end QSampVerif.CCZInjection
