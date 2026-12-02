import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister
import Theorems.Lem_QSampVerif_CCZUseRecordProfile

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

/-- The desired logical gate action with arbitrary reference. The real
compiler's instructions act complex-linearly on the authenticated amplitudes. -/
noncomputable def logicalInstruction {Ref : Type*} {n : ℕ} (g : RealInstr n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits n) (r : Ref) : ℂ :=
  match g with
  | .h i => logicalHadamardAt i ψ x r
  | .ccz i j k => if x i && x j && x k then -ψ x r else ψ x r

theorem logicalInstruction_real {Ref : Type*} {n : ℕ} (g : RealInstr n)
    (ψ : Qubits n → Ref → ℝ) (x : Qubits n) (r : Ref) :
    logicalInstruction g (fun b t => (ψ b t : ℂ)) x r = (g.apply (fun b => ψ b r) x : ℂ) := by
  cases g with
  | h i => exact logicalHadamardAt_real i (fun b => ψ b r) x
  | ccz i j k =>
    cases hi : x i <;> cases hj : x j <;> cases hk : x k <;>
      simp [logicalInstruction, RealInstr.apply, hi, hj, hk]

/-- The original report type transmitted to the verifier. -/
abbrev InstructionRawReport (v : ℕ) {n : ℕ} : RealInstr n → Type
  | .h _ => Report v × Report v
  | .ccz _ _ _ => CCZInjection.UseRawRecord v

/-- The branch index includes the original report and, for CCZ, the internal
basis indices tracing out the three unused lower tracks. Those indices are
never transmitted or used for verifier key updates. -/
abbrev InstructionReport (v : ℕ) {n : ℕ} : RealInstr n → Type
  | .h _ => Report v × Report v
  | .ccz _ _ _ => CCZInjection.UseRawRecord v × (Fin 3 → Fin 2 → Report v)

def InstructionReport.original {v n : ℕ} : {g : RealInstr n} → InstructionReport v g → InstructionRawReport v g
  | .h _, raw => raw
  | .ccz _ _ _, branch => branch.1

noncomputable instance {v n : ℕ} (g : RealInstr n) : Fintype (InstructionReport v g) := by
  cases g with
  | h i => exact inferInstanceAs (Fintype (Report v × Report v))
  | ccz i j k => exact inferInstanceAs (Fintype (CCZInjection.UseRawRecord v × (Fin 3 → Fin 2 → Report v)))

private abbrev CipherState (v n : ℕ) (Ref : Type*) := RegisterBasis v n → Ref → ℂ
private abbrev PlainState (n : ℕ) (Ref : Type*) := Qubits n → Ref → ℂ

/-- A literal keyed instrument and its semantic witness for one target
instruction. Fresh magic-state and gadget keys are instantiated by the
particular instrument. -/
structure HonestAuthenticatedStep (v n : ℕ) (Ref : Type*) (π : Equiv.Perm (Positions v)) (g : RealInstr n) where
  physical : RegisterKeys v n → InstructionReport v g → CipherState v n Ref →ₗ[ℂ] CipherState v n Ref
  update : RegisterKeys v n → InstructionReport v g → Option (RegisterKeys v n)
  scale : RegisterKeys v n → InstructionReport v g → ℂ
  factor : ∀ k raw ψ, physical k raw (encodeRegister v n π k ψ) =
    match update k raw with
    | none => 0
    | some next => scale k raw • encodeRegister v n π next (logicalInstruction g ψ)
  rejectScale : ∀ k raw, update k raw = none → scale k raw = 0
  totalScale : ∀ k, (∑ raw, ‖scale k raw‖ ^ 2) = 1

private noncomputable def hadamardAtLinear {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (first second : Pad (Positions v)) (raw : Report v × Report v) :
    CipherState v n Ref →ₗ[ℂ] CipherState v n Ref where
  toFun := physicalHadamardAt v n π i first second raw
  map_add' f g := by
    funext a r
    simp only [physicalHadamardAt, fourier, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext a r
    simp only [physicalHadamardAt, fourier, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h (x : Report v) : PauliBinary.sign (raw.1 ⬝ᵥ x) *
        (c * f (Function.update a i x) r * encryptedHadamardResource v π first second (raw.2+x) (a i)) =
        c * (PauliBinary.sign (raw.1 ⬝ᵥ x) *
          (f (Function.update a i x) r * encryptedHadamardResource v π first second (raw.2+x) (a i))) := by ac_rfl
    simp only [h, ← Finset.mul_sum]
    ac_rfl

/-- The checked H primitive supplies a complete local witness for the honest
logical schedule, with its original two measured strings and exact new key. -/
noncomputable def honestHadamardStep {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (first second : Pad (Positions v)) : HonestAuthenticatedStep v n Ref π (.h i) where
  physical _ := hadamardAtLinear v n π i first second
  update k raw := (decodeBell v π (k i) first raw).map
    (fun b => Function.update k i (absorbLogicalFrame π second b.1 b.2))
  scale k := authenticatedHadamardScale v π (k i) first second
  factor k raw ψ := by
    funext a r
    have h := physicalHadamardAt_factor v n π k i first second raw ψ a r
    change physicalHadamardAt v n π i first second raw (encodeRegister v n π k ψ) a r = _
    rw [h]
    unfold authenticatedHadamardScale
    cases he : decodeBell v π (k i) first raw <;> rfl
  rejectScale k raw h := by
    have hNone : decodeBell v π (k i) first raw = none := by
      cases he : decodeBell v π (k i) first raw <;> simp [he] at h ⊢
    simp [authenticatedHadamardScale, hNone]
  totalScale k := authenticatedHadamardScale_weight v π (k i) first second

/-- A schedule contains one physically instantiated instrument for every
instruction at its original location. -/
inductive HonestAuthenticatedSchedule (v n : ℕ) (Ref : Type*) (π : Equiv.Perm (Positions v)) :
    List (RealInstr n) → Type _
  | nil : HonestAuthenticatedSchedule v n Ref π []
  | cons {g gs} :
      HonestAuthenticatedStep v n Ref π g → HonestAuthenticatedSchedule v n Ref π gs →
        HonestAuthenticatedSchedule v n Ref π (g :: gs)

/-- Keep each original report and each internal partial-trace index at its
actual instruction position. -/
abbrev InstructionRecords (v : ℕ) {n : ℕ} : List (RealInstr n) → Type
  | [] => Unit
  | g :: gs => InstructionReport v g × InstructionRecords v gs

noncomputable instance {v n : ℕ} (gs : List (RealInstr n)) : Fintype (InstructionRecords v gs) := by
  induction gs with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons g gs ih =>
    letI := ih
    exact inferInstanceAs (Fintype (InstructionReport v g × InstructionRecords v gs))

/-- Execute the original physical instruments in chronological order. A failed
verifier check marks that report history as rejected. -/
noncomputable def HonestAuthenticatedSchedule.runPhysical {v n : ℕ} {Ref : Type*} {π : Equiv.Perm (Positions v)} :
    {gs : List (RealInstr n)} → HonestAuthenticatedSchedule v n Ref π gs →
      InstructionRecords v gs → RegisterKeys v n → CipherState v n Ref →
      Option (RegisterKeys v n × CipherState v n Ref)
  | _, .nil, _, k, f => some (k,f)
  | _, .cons s ss, raw, k, f =>
    match s.update k raw.1 with
    | none => none
    | some k' => ss.runPhysical raw.2 k' (s.physical k raw.1 f)

/-- The verifier's retained keys and the product of all actual report
coefficients, with no measurement report replaced by a decoded re-sampling. -/
noncomputable def HonestAuthenticatedSchedule.frameTrace {v n : ℕ} {Ref : Type*} {π : Equiv.Perm (Positions v)} :
    {gs : List (RealInstr n)} → HonestAuthenticatedSchedule v n Ref π gs →
      InstructionRecords v gs → RegisterKeys v n → Option (RegisterKeys v n × ℂ)
  | _, .nil, _, k => some (k,1)
  | _, .cons s ss, raw, k =>
    match s.update k raw.1 with
    | none => none
    | some k' =>
      (ss.frameTrace raw.2 k').map (fun pair => (pair.1, s.scale k raw.1 * pair.2))

/-- The literal honest instruction schedule, for a fixed sequence of original
reports, has exactly the target H/CCZ state beneath its current key. -/
theorem HonestAuthenticatedSchedule.runPhysical_factor {v n : ℕ} {Ref : Type*}
    {π : Equiv.Perm (Positions v)} {gs : List (RealInstr n)} (P : HonestAuthenticatedSchedule v n Ref π gs)
    (raw : InstructionRecords v gs) (k : RegisterKeys v n) (ψ : PlainState n Ref) (c : ℂ) :
    P.runPhysical raw k (c • encodeRegister v n π k ψ) =
      (P.frameTrace raw k).map (fun out =>
        (out.1, (c * out.2) • encodeRegister v n π out.1 (gs.foldl (fun φ g => logicalInstruction g φ) ψ))) := by
  induction P generalizing k ψ c with
  | nil => simp [HonestAuthenticatedSchedule.runPhysical, HonestAuthenticatedSchedule.frameTrace]
  | @cons g gs s ss ih =>
    unfold HonestAuthenticatedSchedule.runPhysical HonestAuthenticatedSchedule.frameTrace
    cases h : s.update k raw.1 with
    | none => rfl
    | some k' =>
      simp only [h, LinearMap.map_smul, s.factor, smul_smul, List.foldl_cons]
      rw [ih]
      cases ss.frameTrace raw.2 k' <;> simp [mul_assoc]

noncomputable def acceptedTraceWeight {K : Type*} (r : Option (K × ℂ)) : ℝ :=
  match r with
  | none => 0
  | some a => ‖a.2‖ ^ 2

/-- Sum all original report histories. The honest instruction sequence has
acceptance weight one and the branch factorization needs no conditioning. -/
theorem HonestAuthenticatedSchedule.traceWeight_sum {v n : ℕ} {Ref : Type*} {π : Equiv.Perm (Positions v)}
    {gs : List (RealInstr n)} (P : HonestAuthenticatedSchedule v n Ref π gs) (k : RegisterKeys v n) :
    (∑ raw, acceptedTraceWeight (P.frameTrace raw k)) = 1 := by
  induction P generalizing k with
  | nil =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | @cons g gs s ss ih =>
    change (∑ raw : InstructionReport v g × InstructionRecords v gs,
      acceptedTraceWeight ((HonestAuthenticatedSchedule.cons s ss).frameTrace raw k)) = 1
    rw [Fintype.sum_prod_type]
    have hWeight (r : InstructionReport v g) :
        (∑ tail : InstructionRecords v gs,
          acceptedTraceWeight ((HonestAuthenticatedSchedule.cons s ss).frameTrace (r,tail) k)) =
            ‖s.scale k r‖ ^ 2 := by
      cases hk : s.update k r with
      | none =>
        simp [HonestAuthenticatedSchedule.frameTrace, hk, acceptedTraceWeight, s.rejectScale k r hk]
      | some k' =>
        have h (tail : InstructionRecords v gs) :
            acceptedTraceWeight ((HonestAuthenticatedSchedule.cons s ss).frameTrace (r,tail) k) =
              ‖s.scale k r‖ ^ 2 * acceptedTraceWeight (ss.frameTrace tail k') := by
          simp only [HonestAuthenticatedSchedule.frameTrace, hk]
          cases ss.frameTrace tail k' <;> simp [acceptedTraceWeight, mul_pow]
        simp only [h, ← Finset.mul_sum, ih k', mul_one]
    rw [Finset.sum_congr rfl (fun r _ => hWeight r)]
    exact s.totalScale k

end QSampVerif.TrapCode
