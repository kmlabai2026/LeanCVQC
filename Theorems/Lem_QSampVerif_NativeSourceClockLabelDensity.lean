import Theorems.Lem_QSampVerif_NativeSourceLoggedPlacement
import Theorems.Lem_QSampVerif_NativeSourceLocalCallDensity
import Theorems.Lem_QSampVerif_NativeSourceLabelChronology

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

namespace NativeSourceLoggedCall

/-- Only the original vote or private retained label is exposed to
the verifier's final control. Both raw replies still act on the
complete live quantum density. -/
noncomputable def labelStep {n m tape : ℕ} (T : NativeSourceLoggedCall n m tape) :
    (List (Qubits 9) →₀ Matrix (Qubits n) (Qubits n) ℂ) →ₗ[ℝ]
      (List (Qubits 9) →₀ Matrix (Qubits m) (Qubits m) ℂ) :=
  T.call.publicDensityStep fun prev raw => prev++[T.label (T.call.record raw)]

/-- Reassigning a local call to its literal output rank transports
its whole quantum density without changing its protected label. -/
theorem withOutputWidth_labelStep {n m m' tape : ℕ} (T : NativeSourceLoggedCall n m tape)
    (h : m = m') (ρ : List (Qubits 9) →₀ Matrix (Qubits n) (Qubits n) ℂ) :
    (T.withOutputWidth h).labelStep ρ =
      cast (congrArg (fun u => List (Qubits 9) →₀ Matrix (Qubits u) (Qubits u) ℂ) h) (T.labelStep ρ) := by
  subst m'
  rfl

end NativeSourceLoggedCall

/-- After the last original source attempt its literal clock chart
is exactly the final chart used by the original retained windows. -/
theorem nativeSourceAttemptChart_final (n : ℕ) (windows : RSPKeepWindows) :
    nativeSourceAttemptChart n windows windows.tagged.length =
      (finCongr (congrArg (nativeSourceWidth n) (nativeSourceAttemptRank_final windows))).toEmbedding := by
  apply Function.Embedding.ext
  intro j
  apply Fin.ext
  rw [nativeSourceAttemptChart_val]
  change j.val+(windows.before.length-nativeSourceAttemptRank windows windows.tagged.length)*(headTagTail 9+2) = j.val
  have hSlack : windows.before.length-nativeSourceAttemptRank windows windows.tagged.length = 0 :=
    Nat.sub_eq_zero_of_le (nativeSourceAttemptRank_final windows).symm.le
  rw [hSlack,zero_mul,add_zero]

/-- On a literal clock stage, a checked pure ket replay already
determines its density on every original finite quantum path. -/
theorem nativeSourceClockLabel_step {n i j : ℕ} {A : Type*} [Fintype A]
    (K : NativeSourceKetHistory n i →ₗ[ℝ] NativeSourceKetHistory n j)
    (work : A → ℕ) (T : ∀ a, NativeSourceLoggedCall (nativeSourceWidth n i) (nativeSourceWidth n j) (work a))
    (weight : A → ℝ)
    (h : ∀ (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n i)),
      nativeSourceLabelKetDensity n j (K (Finsupp.single (history,ψ) 1)) =
        ∑ a, weight a • (T a).labelStep (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ)))) :
    ∀ x, nativeSourceLabelKetDensity n j (K x) =
      (∑ a, weight a • (T a).labelStep) (nativeSourceLabelKetDensity n i x) := by
  apply nativeSourceLabelKetDensity_intertwine K
  intro history ψ
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply] using h history ψ

end QSampVerif.HNTest.NativeLabel
