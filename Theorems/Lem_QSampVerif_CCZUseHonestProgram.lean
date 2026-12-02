import Theorems.Lem_QSampVerif_CCZUseHonestStages

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose

/-- The typed native chronological schedule. The checked primitive keeps
track of its input/output dimensions, while the raw indices remain indexed
by the exact original instruction list. -/
inductive HonestUseProgram (v : ℕ) (Ref : Type*) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    {n m : ℕ} → (n ≤ 6) → (m ≤ 6) → List NativeUseInstruction → Type _
  | nil {n : ℕ} (hn : n ≤ 6) : HonestUseProgram v Ref split tr π aux reports hn hn []
  | cons {n k m : ℕ} {hn : n ≤ 6} {hk : k ≤ 6} {hm : m ≤ 6}
      {op : NativeUseInstruction} {ops : List NativeUseInstruction}
      (stage : HonestUseStage v Ref split tr π aux reports hn hk op)
      (tail : HonestUseProgram v Ref split tr π aux reports hk hm ops) :
      HonestUseProgram v Ref split tr π aux reports hn hm (op :: ops)

/-- The literal physical stages of Figure 10, including its decreasing live
register sizes and each checked single-axis verifier update. -/
noncomputable def nativeHonestUseProgram {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (t : Reports) :
    HonestUseProgram v Ref split tr π aux t (by decide : 6 ≤ 6) (by decide : 3 ≤ 6) nativeUseInstructions :=
  .cons (cnotUseStage (by decide : 6 ≤ 6) split tr π aux t 0 3 (by decide)) <|
  .cons (cnotUseStage (by decide : 6 ≤ 6) split tr π aux t 1 4 (by decide)) <|
  .cons (hadamardUseStage (by decide : 6 ≤ 6) split tr π aux t 5 0) <|
  .cons (cnotUseStage (by decide : 6 ≤ 6) split tr π aux t 5 2 (by decide)) <|
  .cons (measureUseStage (by decide : 5+1 ≤ 6) split tr π aux t .x 0) <|
  .cons (hadamardUseStage (by decide : 5 ≤ 6) split tr π aux t 1 1) <|
  .cons (controlledUseStage (by decide : 5 ≤ 6) split tr π aux t 0 1 (by decide) 0 0) <|
  .cons (hadamardUseStage (by decide : 5 ≤ 6) split tr π aux t 1 2) <|
  .cons (pauliUseStage (by decide : 5 ≤ 6) split tr π aux t 2 false true (by decide) 0) <|
  .cons (measureUseStage (by decide : 4+1 ≤ 6) split tr π aux t .z 1) <|
  .cons (controlledUseStage (by decide : 4 ≤ 6) split tr π aux t 0 2 (by decide) 1 1) <|
  .cons (pauliUseStage (by decide : 4 ≤ 6) split tr π aux t 1 true false (by decide) 1) <|
  .cons (measureUseStage (by decide : 3+1 ≤ 6) split tr π aux t .z 2) <|
  .cons (controlledUseStage (by decide : 3 ≤ 6) split tr π aux t 1 2 (by decide) 2 2) <|
  .cons (pauliUseStage (by decide : 3 ≤ 6) split tr π aux t 0 true false (by decide) 2) <|
  .cons (hadamardUseStage (by decide : 3 ≤ 6) split tr π aux t 2 3) <|
  .nil _

variable {v : ℕ} {Ref : Type*} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tr : Fin 4 ≃ Bool × Fin 2}
    {π : Equiv.Perm (Positions v)} {aux : UseAuxiliaryPads (Pad (Positions v))} {t : Reports}

/-- Apply the decoded logical schedule in real chronological order, dropping
the measured suffix coordinates at their original positions. -/
noncomputable def HonestUseProgram.logical :
    {n m : ℕ} → {hn : n ≤ 6} → {hm : m ≤ 6} → {ops : List NativeUseInstruction} →
    HonestUseProgram v Ref split tr π aux t hn hm ops → UsePlain n Ref → UsePlain m Ref
  | _,_,_,_,_,.nil _, f => f
  | _,_,_,_,_,.cons op tail, f => tail.logical (op.logical f)

/-- Compose the actual physical maps in order after applying the acceptance
conditions. Both the original raw report and the internal discarded basis
labels are passed to each addressed stage unchanged. -/
noncomputable def HonestUseProgram.physical :
    {n m : ℕ} → {hn : n ≤ 6} → {hm : m ≤ 6} → {ops : List NativeUseInstruction} →
    HonestUseProgram v Ref split tr π aux t hn hm ops →
      NativeUseKeys v → UseInstructionBranches v ops → UseCipher v n Ref →ₗ[ℂ] UseCipher v m Ref
  | _,_,_,_,_,.nil _, _, _ => LinearMap.id
  | _,_,_,_,_ :: _,.cons op tail, key, raw =>
    match NativeUseInstruction.branchFactor split tr π aux t _ key raw.1 with
    | none => 0
    | some (next,_) => (tail.physical next raw.2).comp (op.physical key raw.1)

theorem HonestUseProgram.physical_factor {n m : ℕ} {hn : n ≤ 6} {hm : m ≤ 6}
    {ops : List NativeUseInstruction} (P : HonestUseProgram v Ref split tr π aux t hn hm ops)
    (key : NativeUseKeys v) (raw : UseInstructionBranches v ops) (ψ : UsePlain n Ref) :
    P.physical key raw (encodeRegister v n π (activeUseKeys hn key) ψ) =
      match nativeUseFactors split tr π aux t ops raw key with
      | none => 0
      | some (next,c) => c • encodeRegister v m π (activeUseKeys hm next) (P.logical ψ) := by
  induction P generalizing key with
  | nil hn => simp [HonestUseProgram.physical, HonestUseProgram.logical, nativeUseFactors]
  | @cons n k m hn hk hm op ops head tail ih =>
    cases h : op.branchFactor split tr π aux t key raw.1 with
    | none => simp [HonestUseProgram.physical, nativeUseFactors, h]
    | some p =>
      rcases p with ⟨next,coeff⟩
      simp only [HonestUseProgram.physical, HonestUseProgram.logical, nativeUseFactors, h, LinearMap.comp_apply]
      rw [head.factor key raw.1 next coeff h ψ, map_smul, ih]
      cases hc : nativeUseFactors split tr π aux t ops raw.2 next with
      | none => simp [hc]
      | some q =>
        rcases q with ⟨k,c⟩
        simp only [Option.bind_some, hc, Option.map_some, mul_smul]

end QSampVerif.CCZInjection
