import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

/-- Add the full fresh suffix to a selection of the original coordinates. -/
def appendScratchPlacement {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) : Fin (k + q) ↪ Fin (m + q) where
  toFun := Fin.addCases (fun i => Fin.castAdd q (e i)) (Fin.natAdd m)
  inj' := by
    intro a b he
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left] at he
        have hv : (e i).val = (e j).val := congrArg (fun z : Fin (m + q) => z.val) he
        exact congrArg (Fin.castAdd q) (e.injective (Fin.ext hv))
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        have hv := congrArg Fin.val he
        change (e i).val = m + j.val at hv
        exact (Nat.not_lt_of_ge (by omega) (e i).isLt).elim
    | right i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Fin.addCases_right] at he
        have hv := congrArg Fin.val he
        change m + i.val = (e j).val at hv
        exact (Nat.not_lt_of_ge (by omega) (e j).isLt).elim
      | right j =>
        simp only [Fin.addCases_right] at he
        exact congrArg (Fin.natAdd k) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))

@[simp] theorem appendScratchPlacement_data {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) (i : Fin k) :
    appendScratchPlacement e q (Fin.castAdd q i) = Fin.castAdd q (e i) := by
  change Fin.addCases (motive := fun _ : Fin (k + q) => Fin (m + q))
    (fun j => Fin.castAdd q (e j)) (Fin.natAdd m) (Fin.castAdd q i) = _
  exact Fin.addCases_left i

@[simp] theorem appendScratchPlacement_scratch {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) (i : Fin q) :
    appendScratchPlacement e q (Fin.natAdd k i) = Fin.natAdd m i := by
  change Fin.addCases (motive := fun _ : Fin (k + q) => Fin (m + q))
    (fun j => Fin.castAdd q (e j)) (Fin.natAdd m) (Fin.natAdd k i) = _
  exact Fin.addCases_right i

/-- A prefix run may be embedded into a bigger core initialized with these
extra zero qubits. -/
def appendZeroState {m : ℕ} (ψ : QState m) (q : ℕ) : QState (m + q) :=
  fun x => ψ (x ∘ Fin.castAdd q) * zeroState q (x ∘ Fin.natAdd m)

/-- An embedded prefix round keeps the appended scratch exactly zero
after every literal measured outcome. -/
theorem remapStep_reply_appendZero {m : ℕ} (q : ℕ) (step : RoundStep m)
    (message : Str) (a : Qubits step.outW.length) (ψ : QState m) :
    let e : Fin m ↪ Fin (m + q) := Fin.castLEEmb (Nat.le_add_right m q)
    let moved := remapStep e step
    project moved.outW (outcomeRemap e step a)
      (runLayered moved.circ (loadX moved.inW (padEnc message) (appendZeroState ψ q))) =
    appendZeroState (project step.outW a (runLayered step.circ (loadX step.inW (padEnc message) ψ))) q := by
  let e : Fin m ↪ Fin (m + q) := Fin.castLEEmb (Nat.le_add_right m q)
  let split := wireSubsetBasisEquiv e
  let moved := remapStep e step
  let ψ' := appendZeroState ψ q
  let ψ₀ := project step.outW a (runLayered step.circ (loadX step.inW (padEnc message) ψ))
  let φ := project moved.outW (outcomeRemap e step a)
    (runLayered moved.circ (loadX moved.inW (padEnc message) ψ'))
  change φ = appendZeroState ψ₀ q
  funext x
  let u := x ∘ e
  let s := (split x).2
  let c := zeroState q (x ∘ Fin.natAdd m)
  have hx : split.symm (u, s) = x := split.symm_apply_apply x
  have hSlice : (fun v => ψ' (split.symm (v, s))) = c • ψ := by
    funext v
    let y := split.symm (v, s)
    have hy := split.apply_symm_apply (v, s)
    have hFirst : y ∘ Fin.castAdd q = v := congrArg Prod.fst hy
    have hTail : y ∘ Fin.natAdd m = x ∘ Fin.natAdd m := by
      funext i
      have hi : Fin.natAdd m i ∉ Set.range e := by
        rintro ⟨j, hj⟩
        have he := congrArg Fin.val hj
        change j.val = m + i.val at he
        have hLt := j.isLt
        omega
      exact congrFun (congrArg Prod.snd hy) ⟨Fin.natAdd m i, hi⟩
    change ψ (y ∘ Fin.castAdd q) * zeroState q (y ∘ Fin.natAdd m) = c * ψ v
    rw [hFirst, hTail, mul_comm]
  have hFiber := congrFun (remap_reply_fiber e step message a ψ' s) u
  change φ (split.symm (u, s)) = _ at hFiber
  rw [hx, hSlice] at hFiber
  rw [hFiber]
  have hLoad : loadX step.inW (padEnc message) (c • ψ) = c • loadX step.inW (padEnc message) ψ := rfl
  rw [hLoad, Steane.runLayered_smul]
  change project step.outW a (c • runLayered step.circ (loadX step.inW (padEnc message) ψ)) u = ψ₀ u * c
  unfold ψ₀ project
  split <;> simp [mul_comm]

private def appendScratchSpectators {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) :
    {j : Fin m // j ∉ Set.range e} ≃ {j : Fin (m + q) // j ∉ Set.range (appendScratchPlacement e q)} := by
  let append (j : {j : Fin m // j ∉ Set.range e}) :
      {j : Fin (m + q) // j ∉ Set.range (appendScratchPlacement e q)} :=
    ⟨Fin.castAdd q j.val, fun ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left u =>
        rw [appendScratchPlacement_data] at hi
        have hv : (e u).val = j.val.val := congrArg (fun z : Fin (m + q) => z.val) hi
        exact j.property ⟨u, Fin.ext hv⟩
      | right u =>
        rw [appendScratchPlacement_scratch] at hi
        have he := congrArg Fin.val hi
        change m + u.val = j.val.val at he
        have hj := j.val.isLt
        omega⟩
  refine Equiv.ofBijective append ⟨?_, ?_⟩
  · intro i j h
    exact Subtype.ext (Fin.ext (congrArg (fun p => p.val.val) h))
  · rintro ⟨j, hj⟩
    induction j using Fin.addCases with
    | left u =>
      refine ⟨⟨u, fun ⟨i, hi⟩ => hj ⟨Fin.castAdd q i, ?_⟩⟩, rfl⟩
      exact (appendScratchPlacement_data e q i).trans (congrArg (Fin.castAdd q) hi)
    | right u =>
      exact (hj ⟨Fin.natAdd k u, appendScratchPlacement_scratch e q u⟩).elim

/-- Tracing an extended core to the retained data and its fresh scratch
gives the old ordered marginal tensored with the exact all-zero scratch. -/
theorem referenceMarginal_appendZero {m k : ℕ} (e : Fin k ↪ Fin m) (q : ℕ) (ψ : QState m) :
    let full := appendZeroState ψ q
    let old := referenceMarginal e (Matrix.vecMulVec ψ (star ψ))
    referenceMarginal (appendScratchPlacement e q) (Matrix.vecMulVec full (star full)) =
      Matrix.of fun x y =>
        old (x ∘ Fin.castAdd q) (y ∘ Fin.castAdd q) *
          (zeroState q (x ∘ Fin.natAdd k) * star (zeroState q (y ∘ Fin.natAdd k))) := by
  let E := appendScratchPlacement e q
  let split := wireSubsetBasisEquiv e
  let split' := wireSubsetBasisEquiv E
  let off := appendScratchSpectators e q
  let S := {j : Fin m // j ∉ Set.range e} → Bool
  let T := {j : Fin (m+q) // j ∉ Set.range E} → Bool
  let extend : S ≃ T := Equiv.arrowCongr off (Equiv.refl Bool)
  let full := appendZeroState ψ q
  have hCore (u : Qubits (k + q)) (s : S) :
      split'.symm (u, extend s) ∘ Fin.castAdd q = split.symm (u ∘ Fin.castAdd q, s) := by
    let x := split'.symm (u, extend s)
    have hx := split'.apply_symm_apply (u, extend s)
    apply split.injective
    rw [split.apply_symm_apply]
    apply Prod.ext
    · funext i
      have h := congrFun (congrArg Prod.fst hx) (Fin.castAdd q i)
      change x (E (Fin.castAdd q i)) = u (Fin.castAdd q i) at h
      rw [appendScratchPlacement_data] at h
      exact h
    · funext i
      have h := congrFun (congrArg Prod.snd hx) (off i)
      change x (off i).val = (extend s) (off i) at h
      rw [show (extend s) (off i) = s i from congrArg s (off.symm_apply_apply i)] at h
      exact h
  have hScratch (u : Qubits (k + q)) (s : S) :
      split'.symm (u, extend s) ∘ Fin.natAdd m = u ∘ Fin.natAdd k := by
    let x := split'.symm (u, extend s)
    have hx := split'.apply_symm_apply (u, extend s)
    funext i
    have h := congrFun (congrArg Prod.fst hx) (Fin.natAdd k i)
    change x (E (Fin.natAdd k i)) = u (Fin.natAdd k i) at h
    rw [appendScratchPlacement_scratch] at h
    exact h
  have hAmp (u : Qubits (k + q)) (s : S) :
      full (split'.symm (u, extend s)) =
        ψ (split.symm (u ∘ Fin.castAdd q, s)) * zeroState q (u ∘ Fin.natAdd k) := by
    unfold full appendZeroState
    rw [hCore, hScratch]
  ext u v
  let coeff := zeroState q (u ∘ Fin.natAdd k) * star (zeroState q (v ∘ Fin.natAdd k))
  change (∑ s : T, full (split'.symm (u, s)) * star (full (split'.symm (v, s)))) =
    (∑ s : S, ψ (split.symm (u ∘ Fin.castAdd q, s)) * star (ψ (split.symm (v ∘ Fin.castAdd q, s)))) * coeff
  rw [← extend.sum_comp (fun s => full (split'.symm (u, s)) * star (full (split'.symm (v, s)))),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [hAmp, hAmp, star_mul]
  unfold coeff
  ring

end

end QSampVerif.HNTest.NativeMeasurement
