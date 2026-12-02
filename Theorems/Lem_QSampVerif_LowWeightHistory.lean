import Theorems.Lem_QSampVerif_TrapCodeLowWeight

set_option autoImplicit false

namespace QSampVerif.TrapCode

/-- An adaptive comparison after the locally translated pads have been averaged.
A report refines the complete retained state; its live map is either the honest map or zero. -/
inductive LowWeightHistory (Report V W : Type*) [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] : ℕ → Type _
  | done (output : V →ₗ[ℂ] W) : LowWeightHistory Report V W 0
  | round {n : ℕ} (honest : Report → V →ₗ[ℂ] V) (passes : Report → Bool)
      (next : Report → LowWeightHistory Report V W n) : LowWeightHistory Report V W (n + 1)

namespace LowWeightHistory

variable {Report V W : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
variable {n : ℕ}

/-- Continue the honest instrument down one complete public transcript. -/
noncomputable def honestAt : {n : ℕ} → LowWeightHistory Report V W n →
    (Fin n → Report) → V →ₗ[ℂ] W
  | _, .done out, _ => out
  | _, .round honest _ next, t => ((next (t 0)).honestAt (fun i => t i.succ)).comp (honest (t 0))

/-- The accepted map on an actual complete public transcript. -/
noncomputable def liveAt : {n : ℕ} → LowWeightHistory Report V W n →
    (Fin n → Report) → V →ₗ[ℂ] W
  | _, .done out, _ => out
  | _, .round honest passes next, t =>
    if passes (t 0) then ((next (t 0)).liveAt (fun i => t i.succ)).comp (honest (t 0)) else 0

/-- Check the Pauli history along the original transcript, with no continuation after rejection. -/
def passesAt : {n : ℕ} → LowWeightHistory Report V W n → (Fin n → Report) → Bool
  | _, .done _, _ => true
  | _, .round _ passes next, t => passes (t 0) && (next (t 0)).passesAt (fun i => t i.succ)

/-- Recording the full transcript commutes with the adaptive identity-or-rejection reduction. -/
theorem liveAt_eq (p : LowWeightHistory Report V W n) (t : Fin n → Report) :
    p.liveAt t = if p.passesAt t then p.honestAt t else 0 := by
  induction p with
  | done out => rfl
  | round honest passes next ih =>
    simp only [liveAt, honestAt, passesAt, ih]
    by_cases h : passes (t 0) = true
    · simp [h]
      split <;> simp
    · have hf : passes (t 0) = false := Bool.eq_false_of_not_eq_true h
      simp [hf]

/-- An initial branch coefficient commutes through all matching live branches, including
a terminal map retaining arbitrary prover workspace. -/
theorem liveAt_scaled (p : LowWeightHistory Report V W n) (t : Fin n → Report) (c : ℂ) (u : V) :
    p.liveAt t (c • u) = if p.passesAt t then c • p.honestAt t u else 0 := by
  rw [liveAt_eq]
  split <;> simp

variable [Fintype Report]

/-- Sum the complete preserved ideal outputs over all potential paths. -/
noncomputable def honestOutput : {n : ℕ} → LowWeightHistory Report V W n → V →ₗ[ℂ] W
  | _, .done out => out
  | _, .round honest _ next => ∑ r, (next r).honestOutput.comp (honest r)

private def splitTranscript (n : ℕ) : (Fin (n + 1) → Report) ≃ Report × (Fin n → Report) where
  toFun t := (t 0, fun i => t i.succ)
  invFun t := Fin.cons t.1 t.2
  left_inv t := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  right_inv t := by
    apply Prod.ext
    · rfl
    · funext j
      rfl

/-- Sum the actually live maps, following the same raw reports as the honest execution. -/
noncomputable def liveOutput : {n : ℕ} → LowWeightHistory Report V W n → V →ₗ[ℂ] W
  | _, .done out => out
  | _, .round honest passes next => ∑ r,
      if passes r then (next r).liveOutput.comp (honest r) else 0

private theorem liveOutput_eq_sum (p : LowWeightHistory Report V W n) :
    p.liveOutput = ∑ t : Fin n → Report, p.liveAt t := by
  induction p with
  | done out =>
    simp [liveOutput, liveAt]
  | @round k honest passes next ih =>
    rw [← Equiv.sum_comp (splitTranscript (Report := Report) k).symm, Fintype.sum_prod_type]
    ext z
    simp only [liveOutput, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hp : passes r = true
    · have h (t : Fin k → Report) :
          ((LowWeightHistory.round honest passes next).liveAt
            ((splitTranscript (Report := Report) k).symm (r,t))) z =
          (next r).liveAt t (honest r z) := by
        simp [splitTranscript, liveAt, hp]
      simp only [h, hp, if_true, LinearMap.comp_apply]
      rw [ih r, LinearMap.sum_apply]
    · have h (t : Fin k → Report) :
          ((LowWeightHistory.round honest passes next).liveAt
            ((splitTranscript (Report := Report) k).symm (r,t))) z = 0 := by
        simp [splitTranscript, liveAt, hp]
      simp [h, hp]

/-- Exact sum over all completed ideal transcripts, retaining only the branches
whose fixed Pauli history passes along that same transcript. -/
theorem liveOutput_normalForm (p : LowWeightHistory Report V W n) :
    p.liveOutput = ∑ t : Fin n → Report, if p.passesAt t then p.honestAt t else 0 := by
  simp only [liveOutput_eq_sum, liveAt_eq]

/-- Probability mass sent to the canonical rejection register by the absorbing execution. -/
noncomputable def absorbingReject (traceV : V →ₗ[ℂ] ℂ) :
    {n : ℕ} → LowWeightHistory Report V W n → V →ₗ[ℂ] ℂ
  | _, .done _ => 0
  | _, .round honest passes next => ∑ r,
      if passes r then ((next r).absorbingReject traceV).comp (honest r)
      else traceV.comp (honest r)

/-- The rejection mass computed by completing the corresponding ideal paths. -/
noncomputable def completedReject (traceW : W →ₗ[ℂ] ℂ) :
    {n : ℕ} → LowWeightHistory Report V W n → V →ₗ[ℂ] ℂ
  | _, .done _ => 0
  | _, .round honest passes next => ∑ r,
      if passes r then ((next r).completedReject traceW).comp (honest r)
      else (traceW.comp (next r).honestOutput).comp (honest r)

/-- Conservation at every honest measurement and at the terminal discard. -/
def TracePreserving (traceV : V →ₗ[ℂ] ℂ) (traceW : W →ₗ[ℂ] ℂ) :
    {n : ℕ} → LowWeightHistory Report V W n → Prop
  | _, .done out => traceW.comp out = traceV
  | _, .round honest _ next => (∑ r, traceV.comp (honest r)) = traceV ∧
      ∀ r, (next r).TracePreserving traceV traceW

theorem honestOutput_trace (p : LowWeightHistory Report V W n)
    (traceV : V →ₗ[ℂ] ℂ) (traceW : W →ₗ[ℂ] ℂ)
    (hp : p.TracePreserving traceV traceW) : traceW.comp p.honestOutput = traceV := by
  induction p with
  | done out => exact hp
  | round honest passes next ih =>
    have hn := hp.2
    have hN (r : Report) (z : V) : traceW ((next r).honestOutput z) = traceV z :=
      DFunLike.congr_fun (ih r (hn r)) z
    ext z
    simp only [honestOutput, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, hN]
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using DFunLike.congr_fun hp.1 z

/-- Completing the matching ideal transcript after a rejecting measurement is exactly
equivalent to sending that measurement's mass directly to canonical rejection. -/
theorem absorbingReject_eq_completedReject (p : LowWeightHistory Report V W n)
    (traceV : V →ₗ[ℂ] ℂ) (traceW : W →ₗ[ℂ] ℂ)
    (hp : p.TracePreserving traceV traceW) :
    p.absorbingReject traceV = p.completedReject traceW := by
  induction p with
  | done out => rfl
  | round honest passes next ih =>
    simp only [absorbingReject, completedReject, ih _ (hp.2 _),
      honestOutput_trace _ traceV traceW (hp.2 _)]

end LowWeightHistory
end QSampVerif.TrapCode
