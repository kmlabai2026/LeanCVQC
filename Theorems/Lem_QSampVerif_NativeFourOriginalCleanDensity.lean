import Theorems.Lem_QSampVerif_NativeFourOriginalCleanHistory

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 10500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev End (d : ℕ) := (fourTreeNodeOrder d).length
private abbrev Clear {d n : ℕ} (pattern : Fin n → Bool) (V : AddSubgroup (Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((fourTreeNodeOrder d).take k)

private theorem fourDensity_smul {A : Type*} (c : ℂ) (u : A → ℂ) :
    amplitudeDensity (c • u) = ((‖c‖^2 : ℝ) : ℂ) • amplitudeDensity u := by
  ext i j
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,
    Pi.smul_apply,smul_eq_mul,star_mul]
  have hc : c * star c = ((‖c‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← hc]
  ring

/-- A below-threshold original Four tree has the ideal padded physical
root on every complete fixed raw and Pauli history. All accepted clear
refinements enter its scalar, and the physical Kraus operator is the
same on every refinement. -/
theorem nativeFourOriginalFixedRootRawPath_cleanDensity {ambient d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (3*n)) (ready : ℕ → Bool) (root : Key n)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n 0 × S) ℂ)
    (F : Clear (d := d) pattern V s 0) (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault)
    (hLow : (Finset.univ.filter (fun j => fault j = true)).card < 2^d)
    (hUnit : vectorWeight (mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)) = 1) :
    let m := fun _ => 3*n
    let N := End d
    let accept (j : ℕ) := if ready j then Finset.univ.filter (fun y : Word (3*n) => supportedCSSReport V (trapBlock y)) else ∅
    let E := fourOriginalChronologicalKeyEquiv (d := d) pattern
    let ideal := mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)
    let W (q : Fin N → Key (3*n)) :=
      (fourOriginalFramedHistory pattern step msg raw select G F N (fourOriginalLabelAt q) (fun _ => 0)).1
    ∃ κ : (Fin N → Key (3*n)) → ℝ,
      (∀ q, 0 ≤ κ q ∧ κ q ≤ F.weight) ∧
      (Fintype.card (FutureUseMasks m 0 N) : ℂ)⁻¹ • (∑ tape : FutureUseMasks m 0 N,
        nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
          (amplitudeDensity (G *ᵥ F.padded (E.symm (root,tape)) aux))) =
      ∑ q, (κ q : ℂ) • amplitudeDensity (W q *ᵥ fourOriginalIdealRootColumn (d := d) ideal root aux) := by
  intro m N accept E ideal W
  let row (q : Fin N → Key (3*n)) := fourOriginalLabelAt q
  let Y := Fin N → Word (3*n)
  have hLocal (q : Fin N → Key (3*n)) :=
    fourOriginalClearPath_terminal hs F (row q) fault hF hLow hUnit
  dsimp only at hLocal
  choose c hc hMass using hLocal
  let good (y : Y) := ∀ j : Fin N, y j ∈ accept j.val
  let amount (q : Fin N → Key (3*n)) (y : Y) := if good y then ‖c q y‖^2 else 0
  let κ (q : Fin N → Key (3*n)) := ∑ y : Y, amount q y
  have h0 (q : Fin N → Key (3*n)) (y : Y) : 0 ≤ amount q y := by
    by_cases hy : good y
    · simp only [amount,if_pos hy]
      positivity
    · simp only [amount,if_neg hy,le_refl]
  have hLe (q : Fin N → Key (3*n)) (y : Y) : amount q y ≤ ‖c q y‖^2 := by
    by_cases hy : good y
    · simp only [amount,if_pos hy,le_refl]
    · simp only [amount,if_neg hy]
      positivity
  refine ⟨κ,fun q => ⟨Finset.sum_nonneg (fun y _ => h0 q y),
    (Finset.sum_le_sum (fun y _ => hLe q y)).trans (hMass q)⟩,?_⟩
  rw [nativeFourOriginalFixedRootRawPath_eq pattern V s hs aux step msg raw select ready root G F]
  let outer := fourOriginalFixedRawResidual pattern step msg raw select (d := d) (V := V) (s := s) (S := S)
  let advance := fourOriginalClearAdvance pattern V s (d := d)
  let finish (k : ℕ) (ψ : Clear (d := d) pattern V s k) := ψ.padded (fun _ => root) aux
  change nativeFourFramedSuffix m accept outer advance finish 0 N G F = _
  rw [nativeFourFramedSuffix_complete_histories accept outer advance finish N G F]
  let u := fourOriginalIdealRootColumn (d := d) ideal root aux
  apply Finset.sum_congr rfl
  intro q _
  have hQ : (fun i : Fin N => row q i.val) = q := by
    funext i
    have hi : i.val < End d := i.isLt
    change (if h : i.val < End d then q ⟨i.val,h⟩ else 0) = q i
    exact dif_pos hi
  have hOne (y : Y) :
      (if good y then amplitudeDensity ((fourOriginalFramedHistory pattern step msg raw select G F N (row q) y).1 *ᵥ
        finish N (fourOriginalFramedHistory pattern step msg raw select G F N (row q) y).2) else 0) =
      (amount q y : ℂ) • amplitudeDensity (W q *ᵥ u) := by
    by_cases hy : good y
    · simp only [if_pos hy,amount]
      have hCommon := (fourOriginalFramedHistory_common pattern step msg raw select G F F rfl N (row q) y (fun _ => 0)).1
      have hClear := fourOriginalFramedHistory_clear pattern step msg raw select G F N (row q) y
      have hPadded := fourOriginalPaddedTerminal_eq (fourOriginalClearPath F (row q) N y) ideal (c q y)
        root aux (hc q y)
      change (fourOriginalClearPath F (row q) N y).padded (fun _ => root) aux = c q y • u at hPadded
      change (fourOriginalFramedHistory pattern step msg raw select G F N (row q) y).1 = W q at hCommon
      rw [hCommon,hClear,show finish N (fourOriginalClearPath F (row q) N y) = c q y • u from hPadded,
        Matrix.mulVec_smul,fourDensity_smul]
    · simp only [if_neg hy,amount,Complex.ofReal_zero,zero_smul]
  rw [show (κ q : ℂ) = ∑ y : Y, (amount q y : ℂ) from Complex.ofReal_sum _ _,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← hOne]
  unfold fourOriginalFramedHistory
  have hTape : (fun i : Fin N => (row q i.val,y i)) = (fun i => (q i,y i)) :=
    congrArg (fun p i => (p i,y i)) hQ
  rw [hTape]

end QSampVerif.Distillation
