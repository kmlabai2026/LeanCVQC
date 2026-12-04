import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawHorizontal
import Theorems.Lem_QSampVerif_NativeMBQCOriginalKeyCut

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev W := Fin 1 → ZMod 2
private abbrev At (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- The exact original graph cut, for an actual fixed raw reply and
every surviving original pad entry. This form feeds the chronological
physical recursion with the original live basis at each cut. -/
theorem nativeMBQCOriginalFixedRawHorizontal_placed {n rows cols k r c : ℕ}
    {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (s : RoundStep n) (cap : ℕ) (raw : Qubits s.outW.length) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (key : At rows cols (k+1) → Key) (aux : Matrix S S ℂ)
    (G H : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ψ φ : MBQCOriginalCopyBasis rows cols S k → ℂ) :
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let E := mbqcOriginalHorizontalInputChart h S
    let F := mbqcOriginalHorizontalOutputChart h S
    let msg := List.ofFn (phaseBits δ)
    let read (p : W × W) := nativeMBQCDirectClippedWord cap raw+p.1
    let original (p : W × W) := mbqcOriginalPadBank
      ((mbqcOriginalHorizontalKeyCut h mode).symm (key,δ,p,read p)).1 aux
    let pass := nativeMBQCOriginalHorizontalPass mode
    let pad := mbqcOriginalPadBank key aux
    let phys (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) (q : W × W) :=
      (nativeMBQCOriginalHorizontalOuter s cap δ (K.submatrix id E.symm) raw q).submatrix id F
    let plain (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (q : W × W) (d : W) :=
      nativeMBQCOriginalHorizontalClearRow mode (u ∘ E.symm) q d ∘ F
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, if pass (read p) then
      Matrix.vecMulVec ((answerOperator s msg raw * G * original p) *ᵥ ψ)
        (star ((answerOperator s msg raw * H * original p) *ᵥ φ)) else 0) =
      ∑ q : W × W, ∑ d : W, if pass d then
        Matrix.vecMulVec (phys G q *ᵥ (pad *ᵥ plain ψ q d))
          (star (phys H q *ᵥ (pad *ᵥ plain φ q d))) else 0 := by
  intro R _ E F msg read original pass pad phys plain
  let survivor := key (mbqcOriginalHorizontalRight h)
  let rest : Matrix R R ℂ := mbqcOriginalPadBank (fun i => key i.val) aux
  let nativePad := padXT survivor.1 survivor.2 ⊗ₖ rest
  let pos := nativeMBQCMeasuredChart R
  let oldPad (p : W × W) :=
    let o := mbqcOriginalHorizontalOpening mode δ survivor p (read p)
    ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix pos pos
  have hOld (p : W × W) : (original p).submatrix E.symm E.symm = oldPad p := by
    let q := ((mbqcOriginalHorizontalKeyCut h mode).symm (key,δ,p,read p)).1
    let o := mbqcOriginalHorizontalOpening mode δ survivor p (read p)
    obtain ⟨hLeft,hRight,_,hOther⟩ := mbqcOriginalHorizontalKeyCut_inverse h mode key δ p (read p)
    change q (mbqcOriginalHorizontalLeft h) = o.left at hLeft
    change mbqcOriginalHorizontalRightKey h q = o.right at hRight
    have hRest : (fun j : {v : At rows cols (k+1) // v ≠ mbqcOriginalHorizontalRight h} =>
        mbqcOriginalHorizontalSurvivorKeys h q j.val) = (fun i => key i.val) := funext hOther
    have he := mbqcOriginalPadBank_horizontalPair h q aux
    change original p = (((padXT (q (mbqcOriginalHorizontalLeft h)).1 (q (mbqcOriginalHorizontalLeft h)).2 ⊗ₖ
      padXT (mbqcOriginalHorizontalRightKey h q).1 (mbqcOriginalHorizontalRightKey h q).2) ⊗ₖ
      mbqcOriginalPadBank (fun j => mbqcOriginalHorizontalSurvivorKeys h q j.val) aux).submatrix
      (E.trans pos) (E.trans pos)) at he
    rw [hLeft,hRight,hRest] at he
    rw [he]
    ext x y
    simp only [Matrix.submatrix_apply,Equiv.trans_apply,Equiv.apply_symm_apply,oldPad,rest,o]
  have hNext : pad = nativePad.submatrix F F := mbqcOriginalPadBank_focus (mbqcOriginalHorizontalRight h) key aux
  let eval (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) :=
    (answerOperator s msg raw * K).submatrix id E.symm
  have hEval (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) :
      eval K = answerOperator s msg raw * K.submatrix id E.symm := by
    unfold eval
    rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.submatrix_id_id]
  have hInput (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (p : W × W) :
      (answerOperator s msg raw * K * original p) *ᵥ u = (eval K * oldPad p) *ᵥ (u ∘ E.symm) := by
    rw [← hOld]
    exact (mbqcPad_mulVec_pullback E (answerOperator s msg raw * K) (original p) u).symm
  have hRows := nativeMBQCOriginalFixedRawHorizontal_rows s cap raw mode δ survivor rest
    (G.submatrix id E.symm) (H.submatrix id E.symm) (ψ ∘ E.symm) (φ ∘ E.symm)
  have hOut (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) (q : W × W) (d : W) :
      phys K q *ᵥ (pad *ᵥ plain u q d) =
        nativeMBQCOriginalHorizontalOuter s cap δ (K.submatrix id E.symm) raw q *ᵥ
          (nativePad *ᵥ nativeMBQCOriginalHorizontalClearRow mode (u ∘ E.symm) q d) := by
    rw [hNext]
    simp only [phys,plain,Matrix.mulVec_mulVec]
    exact mbqcPad_mulVec_pullback F.symm _ _ _
  simp only [hInput,hEval,hOut]
  exact hRows

end QSampVerif
