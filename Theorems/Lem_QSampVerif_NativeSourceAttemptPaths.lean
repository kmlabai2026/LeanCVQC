import Theorems.Lem_QSampVerif_NativeSourcePathNormalization

set_option autoImplicit false
set_option maxRecDepth 4300
set_option maxHeartbeats 550000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest
open scoped BigOperators

/-- The original outcomes grouped by attempts, with the exact two raw
prover replies at each chronological position. -/
def AttemptPath (P : Prover) : ℕ → ℕ → Type
  | _, 0 => Unit
  | j, n+1 => (Outcome P.steps[j]? × Outcome P.steps[j+1]?) × AttemptPath P (j+1+1) n

instance (P : Prover) (j n : ℕ) : Fintype (AttemptPath P j n) := by
  induction n generalizing j with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih (j+1+1)
    exact inferInstanceAs (Fintype ((Outcome P.steps[j]? × Outcome P.steps[j+1]?) × AttemptPath P (j+1+1) n))

/-- Grouping each consecutive pair is a bijection on the actual joint
raw reply histories, including rounds with no submitted prover step. -/
def pathAttemptEquiv (P : Prover) : (j n : ℕ) → Path P j (2*n) ≃ AttemptPath P j n
  | _, 0 => Equiv.refl _
  | j, n+1 => {
      toFun := fun p => ((p.1,p.2.1),pathAttemptEquiv P (j+1+1) n p.2.2)
      invFun := fun p => (p.1.1,p.1.2,(pathAttemptEquiv P (j+1+1) n).symm p.2)
      left_inv := by rintro ⟨a,b,t⟩; simp only [Equiv.symm_apply_apply]; rfl
      right_inv := by rintro ⟨⟨a,b⟩,t⟩; simp only [Equiv.apply_symm_apply]; rfl }

/-- State replay with one scalar per completed attempt. The measured
second reply retains its original position and is not independently weighted. -/
noncomputable def weightedAttemptPathState (P : Prover) (msg : ℕ → Str) (scale : ℕ → ℂ) :
    (i n : ℕ) → AttemptPath P (2*i) n → QState P.n → QState P.n
  | _, 0, _, ψ => ψ
  | i,n+1, ((a,b),t), ψ =>
    weightedAttemptPathState P msg scale (i+1) n
      ((show 2*(i+1) = (2*i)+1+1 from rfl) ▸ t)
      (response P.steps[2*i+1]? (msg (2*i+1)) (scale i • response P.steps[2*i]? (msg (2*i)) ψ a) b)

/-- The attempt grouping preserves the original weighted path state,
with the amplitude attached to precisely the encrypted first response. -/
theorem weightedAttemptPathState_cipher (P : Prover) (S : QFHEScheme) (κ L : ℕ) (msg : ℕ → Str)
    (i n : ℕ) (p : Path P (2*i) (2*n)) (ψ : QState P.n) :
    let weight (i : ℕ) := sourceCipherAmplitude S κ L (2*i)
    weightedAttemptPathState P msg weight i n (pathAttemptEquiv P (2*i) n p) ψ =
      weightedPathState P msg (sourceCipherAmplitude S κ L) (2*i) (2*n) p ψ := by
  induction n generalizing i ψ with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨a,b,t⟩
    have hSecond : sourceCipherAmplitude S κ L (2*i+1) = 1 := by
      simp [sourceCipherAmplitude]
    let φ := response P.steps[2*i+1]? (msg (2*i+1))
      (sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? (msg (2*i)) ψ a) b
    change weightedAttemptPathState P msg (fun k => sourceCipherAmplitude S κ L (2*k)) (i+1) n
      (pathAttemptEquiv P (2*(i+1)) n t) φ =
      weightedPathState P msg (sourceCipherAmplitude S κ L) (2*(i+1)) (2*n) t
        (sourceCipherAmplitude S κ L (2*i+1) • φ)
    rw [hSecond,one_smul]
    exact ih (i+1) t φ

/-- Both original raw replies and their original messages remain in
chronological order when grouping into attempts. -/
def attemptPathTranscript (P : Prover) (msg : ℕ → Str) :
    (j n : ℕ) → AttemptPath P j n → Transcript
  | _,0,_ => []
  | j,n+1,((a,b),tail) =>
    (msg j,reply P.steps[j]? a) :: (msg (j+1),reply P.steps[j+1]? b) ::
      attemptPathTranscript P msg (j+1+1) n tail

theorem attemptPathTranscript_eq (P : Prover) (msg : ℕ → Str) (j n : ℕ)
    (p : Path P j (2*n)) :
    attemptPathTranscript P msg j n (pathAttemptEquiv P j n p) = pathTranscript P msg j (2*n) p := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨a,b,tail⟩
    change (msg j,reply P.steps[j]? a) :: (msg (j+1),reply P.steps[j+1]? b) ::
      attemptPathTranscript P msg (j+1+1) n (pathAttemptEquiv P (j+1+1) n tail) =
      (msg j,reply P.steps[j]? a) :: (msg (j+1),reply P.steps[j+1]? b) ::
        pathTranscript P msg (j+1+1) (2*n) tail
    rw [ih]

/-- Successive finite weighted sums of the literal branch maps are
equal to one average over the full independent array of choices. -/
theorem dependentChronologicalApply_independentChoices {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (k : ℕ) (initial : V 0) (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (weight : ∀ i, X i → ℝ) (call : ∀ i, X i → V i.val →ₗ[ℝ] V (i.val+1)) :
    dependentChronologicalApply V initial k (fun i => ∑ r, weight i r • call i r) =
      ∑ tape : ∀ i, X i, (∏ i, weight i (tape i)) •
        dependentChronologicalApply V initial k (fun i => call i (tape i)) := by
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro tape _
  exact MultilinearMap.map_smul_univ (dependentChronologicalApply V initial k)
    (fun i => weight i (tape i)) (fun i => call i (tape i))

end QSampVerif.NativeFixedTranscript
