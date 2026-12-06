import Theorems.Lem_QSampVerif_ProtocolNativePristineSourceSectors
import Theorems.Lem_QSampVerif_NativeSourceCanonicalActualDensity
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceConjugatedPrefix

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

noncomputable section

/-- The sign on the shared minority Pauli tape. The low-source guard
ensures the fixed tape can address all minority computation qubits. -/
def nativeSourceMinorityPauliSign {A : Type*} {t : ℕ} (U : Finset A) (q : Fin t → Fin 4) : ℂ :=
  if h : U.card ≤ t then ∏ v : U, orientationPauliSign ((minorityOrientationTape U h q).1 v) else 1

private theorem orientationPauliSigns_eq {A : Type*} (s : Finset A) (f : A → Fin 4) :
    (∏ a ∈ s, orientationPauliSign (f a)) = 1 ∨ (∏ a ∈ s, orientationPauliSign (f a)) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,orientationPauliSign]
    by_cases h : f a = 2 <;> rcases ih with hTail | hTail <;> simp [h,hTail]

theorem nativeSourceMinorityPauliSign_eq {A : Type*} {t : ℕ} (U : Finset A) (q : Fin t → Fin 4) :
    nativeSourceMinorityPauliSign U q =
      if nativeSourceMinorityPauliSign U q = -1 then -1 else 1 := by
  have hSign : nativeSourceMinorityPauliSign U q = 1 ∨ nativeSourceMinorityPauliSign U q = -1 := by
    unfold nativeSourceMinorityPauliSign
    split
    · rename_i h
      exact orientationPauliSigns_eq Finset.univ (minorityOrientationTape U h q).1
    · exact Or.inl rfl
  rcases hSign with h | h <;> simp [h]

/-- Marked-source replacement can set either supplied orientation at
marked sites without changing the minority set or its Pauli sign. -/
theorem NativeSourceOrientationHistory.graphBankOrientation_minoritySites
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (b : Bool) :
    nativeSourceMinoritySites r marks (X.graphBankOrientation marks b) =
      nativeSourceMinoritySites r marks (X.orientation marks) := by
  unfold nativeSourceMinoritySites
  rw [X.graphBankOrientation_majority marks b]
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : v ∈ marks <;> simp [h,NativeSourceOrientationHistory.graphBankOrientation]

/-- All finite branch choices can be taken outside the original
canonical source fold, with their common raw branch retained. -/
theorem nativeSourceCanonicalPristineLowReadout_sum {S : QFHEScheme} {B J : Type*}
    [AddCommMonoid B] [Module ℝ B] [Fintype J]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : J → NativeSourceCanonicalBranchReader (S := S) P p N B) :
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
      (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
        ∑ j, read j pick marks hFull modes hMarked path hKeep s a log ρ) =
      ∑ j, nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f (read j) := by
  let coord (j : J) : (J → B) →ₗ[ℝ] B := LinearMap.proj j
  let total : (J → B) →ₗ[ℝ] B := ∑ j, coord j
  let row : NativeSourceCanonicalBranchReader (S := S) P p N (J → B) :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ j => read j pick marks hFull modes hMarked path hKeep s a log ρ
  let W := nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f row
  have hTotal := nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor t T f row total
  have hCoord (j : J) : coord j W =
      nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f (read j) :=
    nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor t T f row (coord j)
  have hSum : total W = ∑ j, coord j W := by simp only [total,LinearMap.sum_apply]
  rw [hSum] at hTotal
  simp only [hCoord] at hTotal
  simpa only [total,LinearMap.sum_apply,coord,LinearMap.proj_apply,row] using hTotal.symm

/-- The actual Pauli sign, majority and proposed marked answers can be
recorded in separate sums. A conjugated cut contributes the same real
value after taking the real part of the accepted signed output. -/
theorem nativeSourceCanonicalPristineLowReadout_pauliSectors {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℕ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (physical : (Fin t → Fin 4) → NativeSourceCanonicalBranchReader (S := S) P p N ℂ) :
    let majority := nativeSourceCanonicalMajority (S := S) P p N
    let answers := nativeSourceCanonicalMarkedAnswers (S := S) P p N hK T
    let phase (marks : Finset (RSPTagVertex p.side)) (s : Fin (p.side*p.side) → Bool) :=
      nativeSourceMinorityPauliSign (nativeSourceMinoritySites p.side marks (nativeSourceCopiedOrientation marks s))
    let scale : ℝ := 2^t/(4 : ℝ)^t
    let low := nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
    (low (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      let Y := (scale : ℂ) * ∑ q, phase marks s q * physical q pick marks hFull modes hMarked path hKeep s a log ρ
      if majority pick marks hFull modes hMarked path hKeep s a log ρ then star Y else Y)).re =
      scale * ∑ b : Bool, ∑ q : Fin t → Fin 4, ∑ word : ↥T → Qubits 9, ∑ neg : Bool,
        (if neg then -1 else 1) *
          (low (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
            if (majority pick marks hFull modes hMarked path hKeep s a log ρ,
                answers pick marks hFull modes hMarked path hKeep s a log ρ, decide (phase marks s q = -1)) = (b,word,neg)
            then physical q pick marks hFull modes hMarked path hKeep s a log ρ else 0)).re := by
  intro majority answers phase scale low
  let lowR := nativeSourceCanonicalPristineLowReadout (B := ℝ) P p N hK setupCoins cipher reference anchor t T f
  let cut (q : Fin t → Fin 4) (b : Bool) (word : ↥T → Qubits 9) (neg : Bool) :
      NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      if (majority pick marks hFull modes hMarked path hKeep s a log ρ,
          answers pick marks hFull modes hMarked path hKeep s a log ρ, decide (phase marks s q = -1)) = (b,word,neg)
      then physical q pick marks hFull modes hMarked path hKeep s a log ρ else 0
  have hLinear (read : NativeSourceCanonicalBranchReader (S := S) P p N ℂ) (c : ℝ) :
      c * (low read).re = lowR (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
        c*(read pick marks hFull modes hMarked path hKeep s a log ρ).re) := by
    simpa only [low,lowR,LinearMap.smul_apply,smul_eq_mul,Complex.reLm_coe] using
      nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor t T f read (c • Complex.reLm)
  change _ = scale * ∑ b : Bool, ∑ q : Fin t → Fin 4, ∑ word : ↥T → Qubits 9, ∑ neg : Bool,
    (if neg then -1 else 1) * (low (cut q b word neg)).re
  simp only [hLinear,lowR]
  simp_rw [← nativeSourceCanonicalPristineLowReadout_sum P p N hK setupCoins cipher reference anchor (t : ℝ) T f]
  let read : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      let Y := (scale : ℂ) * ∑ q, phase marks s q * physical q pick marks hFull modes hMarked path hKeep s a log ρ
      if majority pick marks hFull modes hMarked path hKeep s a log ρ then star Y else Y
  have hReal := hLinear read 1
  have hScale := nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor (t : ℝ) T f
    (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      ∑ b, ∑ q, ∑ word, ∑ neg, (if neg then -1 else 1) *
        (cut q b word neg pick marks hFull modes hMarked path hKeep s a log ρ).re)
    (scale • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  simp only [one_mul] at hReal
  change (low read).re = _
  rw [hReal]
  have hScale' : (scale • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (lowR (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
      ∑ b, ∑ q, ∑ word, ∑ neg, (if neg then -1 else 1) *
        (cut q b word neg pick marks hFull modes hMarked path hKeep s a log ρ).re)) = _ := hScale
  simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul] at hScale'
  rw [hScale']
  apply nativeSourceCanonicalPristineLowReadout_congr
  intro pick marks hFull modes hMarked path hKeep s a log ρ _
  let b₀ := majority pick marks hFull modes hMarked path hKeep s a log ρ
  let word₀ := answers pick marks hFull modes hMarked path hKeep s a log ρ
  let value (q : Fin t → Fin 4) := physical q pick marks hFull modes hMarked path hKeep s a log ρ
  have hCut (q : Fin t → Fin 4) (b : Bool) (word : ↥T → Qubits 9) (neg : Bool) :
      (cut q b word neg pick marks hFull modes hMarked path hKeep s a log ρ).re =
        if (b₀,word₀,decide (phase marks s q = -1)) = (b,word,neg) then (value q).re else 0 := by
    change (if (b₀,word₀,decide (phase marks s q = -1)) = (b,word,neg) then value q else 0).re = _
    split <;> rfl
  simp only [read,hCut]
  rw [show (if b₀ then star ((scale : ℂ)*∑ q, phase marks s q*value q) else
      (scale : ℂ)*∑ q, phase marks s q*value q).re = ((scale : ℂ)*∑ q, phase marks s q*value q).re by
    cases b₀ <;> simp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))]
  refine congrArg (scale * ·) (Finset.sum_congr rfl fun q _ => ?_)
  let z := decide (phase marks s q = -1)
  have hSign : phase marks s q = ((if z then -1 else 1 : ℝ) : ℂ) := by
    have h := nativeSourceMinorityPauliSign_eq
      (nativeSourceMinoritySites p.side marks (nativeSourceCopiedOrientation marks s)) q
    change phase marks s q = (if phase marks s q = -1 then -1 else 1) at h
    by_cases hz : phase marks s q = -1
    · simp [z,hz]
    · rw [h,if_neg hz]
      simp [z,hz]
  change (phase marks s q).re * (value q).re - (phase marks s q).im * (value q).im =
    ∑ b : Bool, ∑ word : ↥T → Qubits 9, ∑ neg : Bool,
      (if neg then -1 else 1) * (if (b₀,word₀,z) = (b,word,neg) then (value q).re else 0)
  conv_lhs => rw [hSign]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  cases b₀ <;> cases z <;> simp [Prod.mk.injEq, mul_ite]

end

end QSampVerif.HNTest.NativeMeasurement
