import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearRows

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9100

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev W := Fin 1 → ZMod 2

private theorem openingRaw_iff {m : ℕ}
    (a : Qubits m) (cap : ℕ) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (survivor : Key) (p : W × W) (d : W) :
    let openKey := mbqcOriginalHorizontalOpening mode δ survivor p d
    ((fun _ : Fin 1 => (openKey.raw.toNat : ZMod 2)) = nativeMBQCDirectClippedWord cap a) ↔
      d = nativeMBQCDirectClippedWord cap a+p.1 := by
  intro openKey
  have hRaw : (fun _ : Fin 1 => (openKey.raw.toNat : ZMod 2)) = d+p.1 := by
    funext i
    rw [Fin.eq_zero i]
    exact (mbqcOriginalHorizontalOpening_data mode δ survivor p d).2.2.1
  rw [hRaw]
  have hSelf : p.1+p.1 = 0 := by
    funext i
    exact (by decide : ∀ z : ZMod 2, z+z = 0) (p.1 i)
  constructor
  · intro h
    have hc := congrArg (fun x : W => x+p.1) h
    rwa [add_assoc,hSelf,add_zero] at hc
  · intro h
    rw [h,add_assoc,hSelf,add_zero]

/-- The copied decoded read of the original horizontal instrument is
supported exactly on the word obtained from the actual clipped raw
reply and the original consumed mask. -/
theorem nativeMBQCOriginalDirectHorizontalBranch_raw {n : ℕ} {R : Type*} [Fintype R]
    (s : RoundStep n) (cap : ℕ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (survivor : Key) (p : W × W) (d : W)
    (rest : Matrix R R ℂ) (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) :
    let o := mbqcOriginalHorizontalOpening mode δ survivor p d
    let e := nativeMBQCMeasuredChart R
    let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix e e
    let msg := List.ofFn (phaseBits δ)
    nativeMBQCOriginalDirectHorizontalBranch s cap K a mode δ survivor p d rest =
      if d = nativeMBQCDirectClippedWord cap a+p.1 then answerOperator s msg a * K * old else 0 := by
  intro o e old msg
  let raw := fun _ : Fin 1 => (o.raw.toNat : ZMod 2)
  let Kraw := nativeMBQCDirectRound s cap msg K a
  change (Kraw * old).submatrix (fun y => (raw,y)) id = _
  rw [Matrix.submatrix_mul Kraw old (fun y => (raw,y)) id id Function.bijective_id,Matrix.submatrix_id_id]
  have h : Kraw.submatrix (fun y => (raw,y)) id =
      if d = nativeMBQCDirectClippedWord cap a+p.1 then answerOperator s msg a * K else 0 := by
    ext i j
    change Kraw (raw,i) j = _
    unfold Kraw
    rw [nativeMBQCDirectRound_apply]
    by_cases hd : d = nativeMBQCDirectClippedWord cap a+p.1
    · rw [if_pos hd,if_pos ((openingRaw_iff a cap mode δ survivor p d).2 hd)]
    · rw [if_neg hd,if_neg (fun h => hd ((openingRaw_iff a cap mode δ survivor p d).1 h))]
      rfl
  rw [h]
  by_cases hd : d = nativeMBQCDirectClippedWord cap a+p.1
  · simp only [if_pos hd]
  · simp only [if_neg hd,Matrix.zero_mul]

/-- The exact original one-cut plaintext/ciphertext twirl, with the
complete actual raw reply fixed and the next live pad carried unchanged.
The physically compatible private decoded row is determined by the old
measured mask and the actual clipped raw bit. -/
theorem nativeMBQCOriginalFixedRawHorizontal_rows {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (a : Qubits s.outW.length) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (survivor : Key) (rest : Matrix R R ℂ) (G H : Matrix (Qubits n) (W × (Bool × R)) ℂ)
    (ψ φ : W × (Bool × R) → ℂ) :
    let pass := nativeMBQCOriginalHorizontalPass mode
    let e := nativeMBQCMeasuredChart R
    let msg := List.ofFn (phaseBits δ)
    let new := padXT survivor.1 survivor.2 ⊗ₖ rest
    let decoded (p : W × W) := nativeMBQCDirectClippedWord cap a+p.1
    let old (p : W × W) :=
      let o := mbqcOriginalHorizontalOpening mode δ survivor p (decoded p)
      ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix e e
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, if pass (decoded p) then
      Matrix.vecMulVec ((answerOperator s msg a * G * old p) *ᵥ ψ)
        (star ((answerOperator s msg a * H * old p) *ᵥ φ)) else 0) =
      ∑ q : W × W, ∑ d : W, if pass d then
        Matrix.vecMulVec
          (nativeMBQCOriginalHorizontalOuter s cap δ G a q *ᵥ (new *ᵥ nativeMBQCOriginalHorizontalClearRow mode ψ q d))
          (star (nativeMBQCOriginalHorizontalOuter s cap δ H a q *ᵥ (new *ᵥ nativeMBQCOriginalHorizontalClearRow mode φ q d)))
        else 0 := by
  intro pass e msg new decoded old
  let branch (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (p : W × W) (d : W) :=
    nativeMBQCOriginalDirectHorizontalBranch s cap K a mode δ survivor p d rest
  have hPhysical (p : W × W) : (if pass (decoded p) then
      Matrix.vecMulVec ((answerOperator s msg a * G * old p) *ᵥ ψ)
        (star ((answerOperator s msg a * H * old p) *ᵥ φ)) else 0) =
    ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (branch G p d *ᵥ ψ) (star (branch H p d *ᵥ φ)) := by
    have hTerm (d : W) : Matrix.vecMulVec (branch G p d *ᵥ ψ) (star (branch H p d *ᵥ φ)) =
        if d = decoded p then Matrix.vecMulVec ((answerOperator s msg a * G * old p) *ᵥ ψ)
          (star ((answerOperator s msg a * H * old p) *ᵥ φ)) else 0 := by
      by_cases he : d = decoded p
      · subst d
        simp only [branch,nativeMBQCOriginalDirectHorizontalBranch_raw,decoded,if_pos rfl,msg,old,e,if_true]
      · simp only [branch,nativeMBQCOriginalDirectHorizontalBranch_raw,show ¬ d = nativeMBQCDirectClippedWord cap a+p.1 from he,
          if_false,Matrix.zero_mulVec,star_zero,Matrix.vecMulVec_zero,he]
    simp only [hTerm,Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [hPhysical]
  have h := nativeMBQCOriginalDirectHorizontal_twirl s cap G H a mode δ survivor rest ψ φ pass
  dsimp only at h
  refine Eq.trans h ?_
  apply Finset.sum_congr rfl
  intro q _
  let g := nativeMBQCOriginalHorizontalOuter s cap δ G a q
  let h := nativeMBQCOriginalHorizontalOuter s cap δ H a q
  let u := nativeMBQCOriginalHorizontalClearRow mode ψ q
  let v := nativeMBQCOriginalHorizontalClearRow mode φ q
  change (g * new) * traceExtracted (Matrix.vecMulVec (decodedCopyVector pass u) (star (decodedCopyVector pass v))) *
    (h * new)ᴴ = _
  rw [← traceExtracted_decodedCopyVector_apply_cross,traceExtracted_decodedCopyVector_cross]
  simp only [← Matrix.mulVec_mulVec,g,h,u,v]

end QSampVerif.NativeFixedTranscript
