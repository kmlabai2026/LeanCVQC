import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyCoherentStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterMass

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2
private abbrev At (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev Ch := MBQCOriginalKeyCharacter

private theorem zero_cz_characters : mbqcOriginalCZCharacter (0,0) (0,0) = ((0,0),(0,0)) := by decide

/-- The original unused source modes do not create new equatorial
Fourier positions during horizontal CZ and readout. -/
theorem mbqcOriginalHorizontalCharacters_equator {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (f : At rows cols k → Ch)
    (z : At rows cols (k+1)) :
    (mbqcOriginalHorizontalCharacters h f z).1 = (f (mbqcOriginalHorizontalSurvivors h z).val).1 := by
  let j := mbqcOriginalHorizontalRight h
  let l := mbqcOriginalHorizontalLeft h
  let A := mbqcOriginalHorizontalSurvivors h
  change (Function.update (fun v => f (A v).val) j (mbqcOriginalCZCharacter (f l) (f (A j).val)).2 z).1 = _
  by_cases he : z = j
  · subst z
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne he]

/-- A vertical CZ preserves each originally live equatorial Fourier
position and only transfers binary signs. -/
theorem mbqcOriginalVerticalCharacters_equator {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (f : At rows cols k → Ch) (z : At rows cols k) :
    (mbqcOriginalVerticalCharacters h f z).1 = (f z).1 := by
  let a := mbqcOriginalVerticalEndpoints h 0
  let b := mbqcOriginalVerticalEndpoints h 1
  let t := mbqcOriginalCZCharacter (f a) (f b)
  change (Function.update (Function.update f a t.1) b t.2 z).1 = _
  by_cases hb : z = b
  · subst z
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne hb]
    by_cases ha : z = a
    · subst z
      rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne ha]

/-- Each original uncharged horizontal clear factor is exactly its
genuine assigned plaintext path. Its other Fourier branch is zero. -/
theorem mbqcOriginalHorizontalCharacterClear_zero {R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (ψ : W × (Bool × R) → ℂ) (b : Bool) (q : W × W) (d : W) :
    mbqcOriginalHorizontalCharacterClear mode ψ (0,0) (0,0) b q d =
      if b then 0 else nativeMBQCOriginalHorizontalClearRow mode ψ q d := by
  cases b
  · simp only [mbqcOriginalHorizontalCharacterClear,mbqcOriginalHorizontalCharacterLocal_zero,Bool.false_eq_true,
      if_false,mbqcOriginalHorizontalCharacterGaugeIndex_zero,mbqcMeasuredCharacterGauge_zero,
      Matrix.conjTranspose_one,Matrix.one_mulVec,one_smul]
    cases mode <;> rfl
  · simp only [mbqcOriginalHorizontalCharacterClear,mbqcOriginalHorizontalCharacterLocal_zero,if_true,zero_smul]

/-- A zero source Fourier charge leaves the original public ciphertext
coefficient unchanged in its single supported branch. -/
theorem mbqcOriginalHorizontalCharacterOuter_zero {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (δ : ZMod 8) (G : Matrix (Qubits n) (W × (Bool × R)) ℂ)
    (raw : Qubits s.outW.length) (q : W × W) :
    mbqcOriginalHorizontalCharacterOuter s cap δ G raw (0,0) (0,0) false q =
      nativeMBQCOriginalHorizontalOuter s cap δ G raw q := by
  let E := nativeMBQCMeasuredChart R
  let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix E E
  let msg := List.ofFn (phaseBits δ)
  let K : Matrix (W × Qubits n) (W × (Bool × R)) ℂ := nativeMBQCDirectRound s cap msg (G*V) raw
  have h : K * (1 : Matrix (W × (Bool × R)) (W × (Bool × R)) ℂ) = K := Matrix.mul_one K
  simp only [mbqcOriginalHorizontalCharacterOuter,mbqcOriginalHorizontalCharacterGaugeIndex_zero,
    mbqcMeasuredCharacterGauge_zero,equatorCharacter,zero_mul,ZMod.val_zero,pow_zero,one_smul,
    nativeMBQCOriginalHorizontalOuter]
  change measuredPauliCoeff (K * (1 : Matrix (W × (Bool × R)) (W × (Bool × R)) ℂ)) q = _
  rw [h]
  exact nativeMBQCDirectRound_measuredPauliCoeff s cap msg (G*V) raw q

/-- No odd Fourier branch survives the original horizontal read when
its measured equatorial frequency is zero, even if binary signs have
arrived there from adjacent source vertices. -/
theorem mbqcOriginalHorizontalCharacterClear_zeroOdd {R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (ψ : W × (Bool × R) → ℂ) (f g : Ch) (q : W × W) (d : W) (h : f.1 = 0) :
    mbqcOriginalHorizontalCharacterClear mode ψ f g true q d = 0 := by
  have hz : angleComponent f.1 mode.angle true = 0 := by rw [h]; norm_num [angleComponent,equatorCharacter]
  simp only [mbqcOriginalHorizontalCharacterClear,mbqcOriginalHorizontalCharacterLocal,hz,mul_zero,zero_smul]

/-- The all-zero charge table remains zero on either original graph
edge, before any additionally chosen original Pauli or raw word. -/
theorem mbqcOriginalCopyCoherentAdvance_charge_zero {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (h : u.charge = fun _ => (0,0))
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) × NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)) (b : Bool) :
    (mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b).charge = fun _ => (0,0) := by
  unfold mbqcOriginalCopyCoherentAdvance
  split
  · simp only [MBQCOriginalCopyCoherentSide.horizontal,mbqcOriginalHorizontalCharacters,h,zero_cz_characters,
      Function.update_eq_self]
  · simp only [MBQCOriginalCopyCoherentSide.vertical,mbqcOriginalVerticalCharacters,h,zero_cz_characters,
      Function.update_eq_self]
    rfl
  · rfl

/-- The exact copy clear state with all source charges zero agrees
with the original native copy step in its sole surviving branch. -/
theorem mbqcOriginalCopyCoherentAdvance_clear_uncharged {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < (brickworkEdges rows cols).length)
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (h : u.charge = fun _ => (0,0))
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) × NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)) (b : Bool) :
    (mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b).clear =
      if b then 0 else mbqcOriginalCopyPlainAdvance rows cols S mode k u.clear q d := by
  have he := List.getElem?_eq_getElem hk
  cases ht : (brickworkEdges rows cols)[k] with
  | horizontal r c =>
    have hEdge := he.trans (congrArg some ht)
    rw [mbqcOriginalCopyCoherentAdvance_horizontal hEdge,mbqcOriginalCopyPlainAdvance_horizontal hEdge]
    cases b <;>
      simp only [MBQCOriginalCopyCoherentSide.horizontal,h,mbqcOriginalHorizontalCharacterClear_zero,
        Bool.false_eq_true,if_false,if_true,Pi.zero_comp]
  | vertical r c =>
    have hEdge := he.trans (congrArg some ht)
    rw [mbqcOriginalCopyCoherentAdvance_vertical hEdge,mbqcOriginalCopyPlainAdvance_vertical hEdge]
    rfl

end

end QSampVerif
