import Theorems.Lem_QSampVerif_CCZUseHonestVerifier
import Theorems.Lem_QSampVerif_CCZPhysicalHonestControlled
import Theorems.Lem_QSampVerif_HonestAuthenticatedHadamard

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose
open scoped Matrix

/-- A chronological branch includes one internal lower-track basis label for
each controlled CNOT. Deterministic instructions add no data. -/
abbrev UseInstructionBranch (v : ℕ) : NativeUseInstruction → Type
  | .cnot _ _ _ | .pauli _ _ _ _ => Unit
  | .hadamard _ _ => BellRecord v
  | .measure _ _ _ => Report v
  | .controlledCNOT _ _ _ _ _ => (Fin 8 → BellRecord v) × (Fin 2 → Report v)

noncomputable instance {v : ℕ} (op : NativeUseInstruction) : Fintype (UseInstructionBranch v op) := by
  cases op <;> infer_instance

/-- One exact report coefficient and current verifier key. Direct readouts
are filtered to one specified logical triple; each such application's raw
weight sums to one, while the logical CCZ branch itself supplies its weight. -/
noncomputable def NativeUseInstruction.branchFactor {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    (op : NativeUseInstruction) → NativeUseKeys v → UseInstructionBranch v op →
      Option (NativeUseKeys v × ℂ)
  | .cnot i j h, key, _ => some (useCNOTKeys i j h key,1)
  | .hadamard i g, key, raw =>
    (decodeBell v π (key (useWire i)) (aux.1 g) raw).map fun b =>
      (useHKeys π i g b key, authenticatedHadamardCoeff v π (key (useWire i))
        (aux.1 g) (key (useHadamardEndpoint g)) raw b)
  | .measure i .x j, key, raw =>
    if decodeRawX (strictDecX (Steane.checks v)) π (key (useWire i)) raw = some (useDecodedBit reports j)
    then some (key, xBranchScale v (key (useWire i)) raw) else none
  | .measure i .z j, key, raw =>
    if decodeRawZ (strictDecZ (Steane.checks v)) π (key (useWire i)) raw = some (useDecodedBit reports j)
    then some (key, zBranchScale v (key (useWire i)) raw) else none
  | .controlledCNOT g i j _ label, key, raw =>
    let pq := nativeControlledReadKeys split tr (aux.2 g) key i j
    let out := fun a => key (useControlledEndpoint g a)
    let c := useDecodedBit reports label
    (decodeBellPairs v 8 π pq.1 pq.2 raw.1).map fun b =>
      (useControlledCNOTKeys split tr π g i j c b key,
        controlledCNOTRawScalar split tr π pq.1 pq.2 out c raw.1 b raw.2)
  | .pauli i x z label, key, _ =>
    let x' := x && useDecodedBit reports label
    let z' := z && useDecodedBit reports label
    some (usePauliKeys π i x' z' key, PauliBinary.sign ((key (useWire i)).z ⬝ᵥ logicalPhysicalMask π x'))

noncomputable def useFactorWeight {K : Type*} (trace : Option (K × ℂ)) : ℝ :=
  trace.elim 0 (fun t => ‖t.2‖ ^ 2)

private theorem useSign_norm (b : ZMod 2) : ‖PauliBinary.sign b‖ = 1 := by
  by_cases h : b = 0 <;> simp [PauliBinary.sign,h]

/-- Every physical subroutine has total raw weight one for its current keys.
For a prescribed direct X/Z label, the corresponding fixed-label physical
read coefficients also have total weight one. -/
theorem NativeUseInstruction.branchFactor_sum {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (op : NativeUseInstruction) (key : NativeUseKeys v) :
    (∑ raw, useFactorWeight (op.branchFactor split tr π aux reports key raw)) = 1 := by
  classical
  cases op with
  | cnot i j h => simp [NativeUseInstruction.branchFactor,useFactorWeight]
  | pauli i x z q => simp [NativeUseInstruction.branchFactor,useFactorWeight,useSign_norm]
  | hadamard i g =>
    let hx := key (useWire i)
    let ha := aux.1 g
    let hb := key (useHadamardEndpoint g)
    have he (raw : BellRecord v) :
        useFactorWeight ((NativeUseInstruction.hadamard i g).branchFactor split tr π aux reports key raw) =
          ‖authenticatedHadamardScale v π hx ha hb raw‖ ^ 2 := by
      unfold NativeUseInstruction.branchFactor authenticatedHadamardScale useFactorWeight
      change ((decodeBell v π hx ha raw).map (fun b => (_,authenticatedHadamardCoeff v π hx ha hb raw b))).elim 0
        (fun t => ‖t.2‖ ^ 2) = _
      cases decodeBell v π hx ha raw <;> simp
    exact (Finset.sum_congr rfl fun raw _ => he raw).trans (authenticatedHadamardScale_weight v π hx ha hb)
  | measure i basis q =>
    let p := key (useWire i)
    let b := useDecodedBit reports q
    cases basis with
    | x =>
      let dec := decodeRawX (strictDecX (Steane.checks v)) π p
      let scale := xBranchScale v p
      have hh := xBranchScale_weight v π p b
      rw [reportWeight_eq_sum_ite] at hh
      refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans hh
      change useFactorWeight (if dec raw = some b then some (key, scale raw) else none) =
        if dec raw = some b then ‖scale raw‖ ^ 2 else 0
      by_cases he : dec raw = some b <;> simp [he, useFactorWeight]
    | z =>
      let dec := decodeRawZ (strictDecZ (Steane.checks v)) π p
      let scale := zBranchScale v p
      have hh := zBranchScale_weight v π p b
      rw [reportWeight_eq_sum_ite] at hh
      refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans hh
      change useFactorWeight (if dec raw = some b then some (key, scale raw) else none) =
        if dec raw = some b then ‖scale raw‖ ^ 2 else 0
      by_cases he : dec raw = some b <;> simp [he, useFactorWeight]
  | controlledCNOT g i j h q =>
    let pq := nativeControlledReadKeys split tr (aux.2 g) key i j
    let out := fun a => key (useControlledEndpoint g a)
    let c := useDecodedBit reports q
    rw [show (∑ raw, useFactorWeight ((NativeUseInstruction.controlledCNOT g i j h q).branchFactor
      split tr π aux reports key raw)) =
        ∑ raw : (Fin 8 → BellRecord v) × (Fin 2 → Report v),
          ‖(decodeBellPairs v 8 π pq.1 pq.2 raw.1).elim 0
            (fun b => controlledCNOTRawScalar split tr π pq.1 pq.2 out c raw.1 b raw.2)‖ ^ 2 from
      Finset.sum_congr rfl (fun raw _ => by
        unfold NativeUseInstruction.branchFactor useFactorWeight
        dsimp only
        change ((decodeBellPairs v 8 π pq.1 pq.2 raw.1).map
          (fun b => (_,controlledCNOTRawScalar split tr π pq.1 pq.2 out c raw.1 b raw.2))).elim 0
            (fun t => ‖t.2‖ ^ 2) = _
        cases decodeBellPairs v 8 π pq.1 pq.2 raw.1 <;> simp)]
    rw [Fintype.sum_prod_type]
    exact controlledCNOTRawScalar_total_weight split tr π pq.1 pq.2 out c

/-- The complete internal branch index in actual instruction order. -/
abbrev UseInstructionBranches (v : ℕ) : List NativeUseInstruction → Type
  | [] => Unit
  | op :: ops => UseInstructionBranch v op × UseInstructionBranches v ops

noncomputable instance {v : ℕ} (ops : List NativeUseInstruction) : Fintype (UseInstructionBranches v ops) := by
  induction ops with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons op ops ih =>
    letI := ih
    exact inferInstanceAs (Fintype (UseInstructionBranch v op × UseInstructionBranches v ops))

/-- The original physical record and its three internal lower-track indices
give exactly one complete chronological branch. Deterministic gates contribute
no extra indices. -/
def nativeUseBranchEquiv (v : ℕ) :
    (UseRawRecord v × (Fin 3 → Fin 2 → Report v)) ≃ UseInstructionBranches v nativeUseInstructions where
  toFun p :=
    let h := p.1.1
    let c := p.1.2.1
    let r := p.1.2.2
    let d := p.2
    ((),(),h 0,(),r 0,h 1,(c 0,d 0),h 2,(),r 1,(c 1,d 1),(),r 2,(c 2,d 2),(),h 3,())
  invFun q :=
    let ⟨_,_,h0,_,r0,h1,⟨c0,d0⟩,h2,_,r1,⟨c1,d1⟩,_,r2,⟨c2,d2⟩,_,h3,_⟩ := q
    ((![h0,h1,h2,h3],![c0,c1,c2],![r0,r1,r2]),![d0,d1,d2])
  left_inv p := by
    rcases p with ⟨⟨h, c, r⟩, d⟩
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext j <;> fin_cases j <;> rfl
  right_inv q := by
    rcases q with ⟨⟨⟩,⟨⟩,h0,⟨⟩,r0,h1,⟨c0,d0⟩,h2,⟨⟩,r1,⟨c1,d1⟩,⟨⟩,r2,⟨c2,d2⟩,⟨⟩,h3,⟨⟩⟩
    rfl

noncomputable def nativeUseFactors {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    (ops : List NativeUseInstruction) → UseInstructionBranches v ops → NativeUseKeys v →
      Option (NativeUseKeys v × ℂ)
  | [], _, key => some (key,1)
  | op :: ops, raw, key =>
    (op.branchFactor split tr π aux reports key raw.1).bind fun next =>
      (nativeUseFactors split tr π aux reports ops raw.2 next.1).map fun final =>
        (final.1,next.2 * final.2)

/-- The exact chronological product of fixed-key subroutine factors sums to
one for every prescribed direct logical report and every original input key. -/
theorem nativeUseFactors_sum {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (ops : List NativeUseInstruction) (key : NativeUseKeys v) :
    (∑ raw, useFactorWeight (nativeUseFactors split tr π aux reports ops raw key)) = 1 := by
  induction ops generalizing key with
  | nil =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | cons op ops ih =>
    rw [Fintype.sum_prod_type]
    have he (raw : UseInstructionBranch v op) :
        (∑ tail : UseInstructionBranches v ops,
          useFactorWeight (nativeUseFactors split tr π aux reports (op :: ops) (raw,tail) key)) =
          useFactorWeight (op.branchFactor split tr π aux reports key raw) := by
      cases h : op.branchFactor split tr π aux reports key raw with
      | none => simp [nativeUseFactors, h, useFactorWeight]
      | some next =>
        have hf (tail : UseInstructionBranches v ops) :
            useFactorWeight (nativeUseFactors split tr π aux reports (op :: ops) (raw,tail) key) =
              ‖next.2‖ ^ 2 * useFactorWeight (nativeUseFactors split tr π aux reports ops tail next.1) := by
          change useFactorWeight ((op.branchFactor split tr π aux reports key raw).bind fun t =>
            (nativeUseFactors split tr π aux reports ops tail t.1).map fun final =>
              (final.1,t.2 * final.2)) = _
          rw [h]
          let t := nativeUseFactors split tr π aux reports ops tail next.1
          change useFactorWeight (t.map (fun final => (final.1,next.2 * final.2))) = ‖next.2‖ ^ 2 * useFactorWeight t
          cases t <;> simp [useFactorWeight, mul_pow]
        rw [Finset.sum_congr rfl (fun tail _ => hf tail), ← Finset.mul_sum, ih next.1, mul_one]
        rfl
    rw [Finset.sum_congr rfl (fun raw _ => he raw)]
    exact op.branchFactor_sum split tr π aux reports key

/-- The eight ideal decoded CCZ branches have squared scale 1/8. Adding
those weights to the exact physical chronological branches yields total one. -/
theorem nativeUse_withIdealBranch_sum {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (key : NativeUseKeys v) :
    (∑ reports : Reports, (1/8 : ℝ) * ∑ raw,
      useFactorWeight (nativeUseFactors split tr π aux reports nativeUseInstructions raw key)) = 1 := by
  simp only [nativeUseFactors_sum, mul_one]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem nativeUse_originalBranch_sum {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (key : NativeUseKeys v) :
    (∑ reports : Reports, (1/8 : ℝ) * ∑ raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v),
      useFactorWeight (nativeUseFactors split tr π aux reports nativeUseInstructions (nativeUseBranchEquiv v raw) key)) = 1 := by
  refine (Finset.sum_congr rfl (fun reports _ => ?_)).trans (nativeUse_withIdealBranch_sum split tr π aux key)
  exact congrArg ((1/8 : ℝ) * ·) (Equiv.sum_comp (nativeUseBranchEquiv v) (fun raw =>
    useFactorWeight (nativeUseFactors split tr π aux reports nativeUseInstructions raw key)))

end QSampVerif.CCZInjection
