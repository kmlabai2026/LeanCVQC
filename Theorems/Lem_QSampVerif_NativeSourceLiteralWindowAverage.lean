import Theorems.Lem_QSampVerif_NativeSourceGrowingWindowOrder
import Theorems.Lem_QSampVerif_NativeSourceFixedDensityAdvice
import Theorems.Lem_QSampVerif_NativeSourceTapeOriginalSchedule

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript

private theorem nativeSourceSigma_cast {V : ℕ → Type*} {i j : ℕ} (e : i = j)
    {x : V i} {y : V j} (h : (⟨j,y⟩ : Sigma V) = ⟨i,x⟩) : y = cast (congrArg V e) x := by
  subst j
  exact eq_of_heq (Sigma.mk.inj h).2

private theorem nativeSourceCast_weightedSum {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {A : Type*} [Fintype A] {i j : ℕ} (e : i = j) (weight : A → ℝ) (value : A → V i) :
    cast (congrArg V e) (∑ a, weight a • value a) = ∑ a, weight a • cast (congrArg V e) (value a) := by
  subst j
  rfl

/-- Split private advice over the original literal attempt clock. The
growing chart ranks mediate between the original retained windows and
the circuit's individual test, retained and surplus calls. -/
theorem nativeSourceLiteralWindow_independentAdvice {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (windows : RSPKeepWindows) (init : V 0)
    (unretained : ∀ k, ℕ → V k →ₗ[ℝ] V k) (retained : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1))
    (Advice : Fin windows.tagged.length → Type*) [∀ i, Fintype (Advice i)]
    (weight : ∀ i, Advice i → ℝ)
    (call : ∀ i, Advice i → V (nativeSourceAttemptRank windows i.val) →ₗ[ℝ] V (nativeSourceAttemptRank windows (i.val+1))) :
    let N := windows.tagged.length
    let K := windows.before.length
    let rank := nativeSourceAttemptRank windows
    let result := nativeAttemptWindow (unretained K) windows.after
      (dependentChronologicalApply V init K (fun i => (retained i.val (windows.before.get i).2).comp
        (nativeAttemptWindow (unretained i.val) (windows.before.get i).1)))
    let emit (s : Sigma V) (tag : ℕ × Bool) : Sigma V :=
      if tag.2 then ⟨s.1+1,retained s.1 tag.1 s.2⟩ else ⟨s.1,unretained s.1 tag.1 s.2⟩
    (∀ (i : Fin N) (u : V (rank i.val)), emit ⟨rank i.val,u⟩ (windows.tagged.get i) =
      ⟨rank (i.val+1),(∑ a, weight i a • call i a) u⟩) →
    result = ∑ a : ∀ i, Advice i, (∏ i, weight i (a i)) •
      cast (congrArg V (nativeSourceAttemptRank_final windows))
        (dependentChronologicalApply (fun i => V (rank i)) init N (fun i => call i (a i))) := by
  intro N K rank result emit hCall
  have hWindow : (⟨K,result⟩ : Sigma V) = windows.tagged.foldl emit ⟨0,init⟩ :=
    nativeSourceGrowingWindowOrder windows init unretained retained
  let average (i : Fin N) := ∑ a, weight i a • call i a
  have hClock : (⟨rank N,dependentChronologicalApply (fun i => V (rank i)) init N average⟩ : Sigma V) =
      windows.tagged.foldl emit ⟨0,init⟩ :=
    dependentChronologicalApply_tagged windows.tagged rank init average emit hCall
  rw [nativeSourceSigma_cast (nativeSourceAttemptRank_final windows) (hWindow.trans hClock.symm)]
  change cast (congrArg V (nativeSourceAttemptRank_final windows))
    (dependentChronologicalApply (fun i => V (rank i)) init N (fun i => ∑ a, weight i a • call i a)) = _
  rw [dependentChronologicalApply_independentChoices (V := fun i => V (rank i)) N init Advice weight call]
  exact nativeSourceCast_weightedSum (V := V) (nativeSourceAttemptRank_final windows) _ _

end QSampVerif.HNTest.NativeLabel
