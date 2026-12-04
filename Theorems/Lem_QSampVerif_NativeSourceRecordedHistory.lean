import Theorems.Lem_QSampVerif_NativeSourceAttemptPaths
import Theorems.Lem_QSampVerif_NativeSourceRealWindowPaths

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open NativeFixedTranscript
open scoped Classical

variable {B : Type*} {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]

/-- Lift one definite response to the original classical register. Its
physical map may depend on every record preceding this response. -/
noncomputable def nativeSourceRecordedBranch {k : ℕ} (join : B → B) (K : B → V k →ₗ[ℝ] V (k+1)) :
    (B →₀ V k) →ₗ[ℝ] (B →₀ V (k+1)) :=
  Finsupp.lsum ℝ fun h => (Finsupp.lsingle (join h)).comp (K h)

private theorem nativeSourceRecordedBranch_apply {k : ℕ} (join : B → B) (K : B → V k →ₗ[ℝ] V (k+1))
    (h : B) (ρ : V k) :
    nativeSourceRecordedBranch join K (Finsupp.single h ρ) = Finsupp.single (join h) (K h ρ) := by
  rw [nativeSourceRecordedBranch,Finsupp.lsum_single]
  rfl

/-- Read a complete variable-width response history without changing
the chronology of any of the original classical selections. -/
def nativeSourceRecordedHistory {N : ℕ} {R : Fin N → Type*}
    (join : ∀ i, R i → B → B) (raw : ∀ i, R i) (initial : B) : ℕ → B
  | 0 => initial
  | k+1 => if h : k < N then join ⟨k,h⟩ (raw ⟨k,h⟩) (nativeSourceRecordedHistory join raw initial k)
    else nativeSourceRecordedHistory join raw initial k

theorem nativeSourceRecordedHistory_succ {N : ℕ} {R : Fin N → Type*}
    (join : ∀ i, R i → B → B) (raw : ∀ i, R i) (initial : B) (i : Fin N) :
    nativeSourceRecordedHistory join raw initial (i.val+1) =
      join i (raw i) (nativeSourceRecordedHistory join raw initial i.val) := dif_pos i.isLt

/-- Expand the chronological physical response on each complete raw
history. Both the actual classical record and the exact successive
physical maps remain available on that history. -/
theorem nativeSourceRecordedHistory_apply {N : ℕ} {R : Fin N → Type*} [∀ i, Fintype (R i)]
    (join : ∀ i, R i → B → B) (K : ∀ i : Fin N, R i → B → V i.val →ₗ[ℝ] V (i.val+1))
    (F : ∀ i : Fin N, (B →₀ V i.val) →ₗ[ℝ] (B →₀ V (i.val+1)))
    (hF : ∀ i h ρ, F i (Finsupp.single h ρ) = ∑ raw : R i,
      Finsupp.single (join i raw h) (K i raw h ρ))
    (initial : B) (ρ : V 0) :
    dependentChronologicalApply (fun i => B →₀ V i) (Finsupp.single initial ρ) N F =
      ∑ raw : ∀ i, R i,
        let history := nativeSourceRecordedHistory join raw initial
        Finsupp.single (history N)
          (dependentChronologicalApply V ρ N (fun i => K i (raw i) (history i.val))) := by
  let branch (i : Fin N) (u : R i) := nativeSourceRecordedBranch (join i u) (K i u)
  have hBranch (i : Fin N) : F i = ∑ raw : R i, (1 : ℝ) • branch i raw := by
    apply Finsupp.lhom_ext
    intro h x
    rw [hF]
    simp only [LinearMap.sum_apply, one_smul, branch, nativeSourceRecordedBranch_apply]
  rw [funext hBranch, dependentChronologicalApply_independentChoices]
  simp only [Finset.prod_const_one, one_smul]
  apply Finset.sum_congr rfl
  intro raw _
  let history := nativeSourceRecordedHistory join raw initial
  let φ (i : ℕ) : V i →ₗ[ℝ] (B →₀ V i) := Finsupp.lsingle (history i)
  symm
  exact dependentChronologicalApply_map φ ρ N (fun i => K i (raw i) (history i.val))
    (fun i => branch i (raw i)) (fun i x => by
      change Finsupp.single (history (i.val+1)) (K i (raw i) (history i.val) x) =
        nativeSourceRecordedBranch (join i (raw i)) (K i (raw i)) (Finsupp.single (history i.val) x)
      rw [nativeSourceRecordedBranch_apply,
        show history (i.val+1) = join i (raw i) (history i.val) from nativeSourceRecordedHistory_succ join raw initial i])

end QSampVerif.HNTest.NativeLabel
