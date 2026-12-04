import Theorems.Lem_QSampVerif_NativeMBQCOriginalVerticalKeyCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalPads

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

private abbrev At (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- The original vertical graph operation retains every native vertex
at its unchanged original public address. -/
noncomputable def mbqcOriginalVerticalRetain {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) : At rows cols (k+1) ≃ At rows cols k :=
  have he : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k++[.vertical r c] := by
    obtain ⟨hk,hAt⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,hAt]
  (Equiv.cast (congrArg (MBQCOriginalLiveVertex rows cols) he)).trans
    (mbqcOriginalLive_vertical rows cols ((brickworkEdges rows cols).take k) r c)

/-- A vertical native command leaves every retained vertex on its
original physical row and column. -/
theorem mbqcOriginalVerticalRetain_address {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (v : At rows cols (k+1)) :
    ((mbqcOriginalVerticalRetain h) v).val = v.val := by
  have he : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k++[.vertical r c] := by
    obtain ⟨hk,hAt⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,hAt]
  change ((Equiv.cast (congrArg (MBQCOriginalLiveVertex rows cols) he)) v).val = v.val
  exact mbqcOriginalLiveCast_address he v

private theorem padBank_reindex {V V' S : Type*} [Fintype V] [Fintype V'] (f : V' ≃ V)
    (key : V → MBQCPadWord.Key) (aux : Matrix S S ℂ) :
    let E := (Equiv.arrowCongr f (Equiv.refl Bool)).prodCongr (Equiv.refl S)
    mbqcOriginalPadBank (key ∘ f) aux = (mbqcOriginalPadBank key aux).submatrix E E := by
  intro E
  ext ⟨x,s⟩ ⟨y,t⟩
  let g (i : V) := padXT (key i).1 (key i).2 (x (f.symm i)) (y (f.symm i))
  have hProd := f.prod_comp g
  simp only [g,Equiv.symm_apply_apply] at hProd
  exact congrArg (fun z => z * aux s t) hProd

private theorem verticalEquiv_transport {rows cols row col : ℕ} {before after : List BrickworkEdge}
    (S : Type*) (he : after = before++[.vertical row col]) :
    let E : ((MBQCOriginalLiveVertex rows cols after → Bool) × S) ≃
        (MBQCOriginalLiveVertex rows cols before → Bool) × S := by
      rw [he]
      exact (Equiv.arrowCongr (mbqcOriginalLive_vertical rows cols before row col) (Equiv.refl Bool)).prodCongr
        (Equiv.refl S)
    let f := (Equiv.cast (congrArg (MBQCOriginalLiveVertex rows cols) he)).trans
      (mbqcOriginalLive_vertical rows cols before row col)
    E = (Equiv.arrowCongr f (Equiv.refl Bool)).prodCongr (Equiv.refl S) := by
  subst after
  rfl

/-- The physical vertical change of chart leaves its entire additional
reference unchanged. -/
theorem mbqcOriginalCopyVerticalEquiv_transport {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) :
    mbqcOriginalCopyVerticalEquiv S h =
      (Equiv.arrowCongr (mbqcOriginalVerticalRetain h) (Equiv.refl Bool)).prodCongr (Equiv.refl S) := by
  have ht : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k++[.vertical r c] := by
    obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,he]
  exact verticalEquiv_transport (rows := rows) (cols := cols) S ht

/-- The actual vertical key cut followed by the original coordinate
change transports exactly the physical updated pad bank. -/
theorem mbqcOriginalVerticalPadBank_next {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (key : At rows cols k → MBQCPadWord.Key)
    (aux : Matrix S S ℂ) :
    let E := mbqcOriginalCopyVerticalEquiv S h
    mbqcOriginalPadBank ((mbqcOriginalVerticalKeyCut h) key) aux =
      (mbqcOriginalPadBank (mbqcOriginalVerticalUpdatedKeys h key) aux).submatrix E E := by
  intro E
  let f := mbqcOriginalVerticalRetain h
  have hE : E = (Equiv.arrowCongr f (Equiv.refl Bool)).prodCongr (Equiv.refl S) := by
    exact mbqcOriginalCopyVerticalEquiv_transport h S
  have hKey : mbqcOriginalVerticalKeyCut h key = mbqcOriginalVerticalUpdatedKeys h key ∘ f := rfl
  rw [hE,hKey]
  exact padBank_reindex f _ aux

private theorem padReindex_apply {A B O : Type*} [Fintype A] [Fintype B] (E : B ≃ A)
    (G : Matrix O A ℂ) (D : Matrix A A ℂ) (ψ : A → ℂ) :
    (G.submatrix id E) *ᵥ ((D.submatrix E E) *ᵥ (ψ ∘ E)) = (G * D) *ᵥ ψ := by
  rw [Matrix.mulVec_mulVec,Matrix.submatrix_mul_equiv,Matrix.submatrix_mulVec_equiv]
  have h : (ψ ∘ E) ∘ E.symm = ψ := funext (fun i => congrArg ψ (E.apply_symm_apply i))
  rw [h,Function.comp_id]

/-- The literal vertical native raw response transports the original
live pads and plaintext on their exact successive charts, with the
public CZ absorbed into the carried outer coefficient. -/
theorem nativeMBQCOriginalFixedRawVertical {n rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (step : RoundStep n) (raw : Qubits step.outW.length)
    (key : At rows cols k → MBQCPadWord.Key) (aux : Matrix S S ℂ)
    (G H : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ψ φ : MBQCOriginalCopyBasis rows cols S k → ℂ) :
    let E := mbqcOriginalCopyVerticalEquiv S h
    let A := mbqcOriginalVerticalPlacedUndo h S
    let old := mbqcOriginalPadBank key aux
    let new := mbqcOriginalPadBank ((mbqcOriginalVerticalKeyCut h) key) aux
    let B := answerOperator step [] raw
    Matrix.vecMulVec ((B * G) *ᵥ (old *ᵥ ψ)) (star ((B * H) *ᵥ (old *ᵥ φ))) =
      Matrix.vecMulVec ((B * (G * A).submatrix id E) *ᵥ (new *ᵥ ((A *ᵥ ψ) ∘ E)))
        (star ((B * (H * A).submatrix id E) *ᵥ (new *ᵥ ((A *ᵥ φ) ∘ E)))) := by
  intro E A old new B
  let updated := mbqcOriginalPadBank (mbqcOriginalVerticalUpdatedKeys h key) aux
  have hNew : new = updated.submatrix E E := mbqcOriginalVerticalPadBank_next h key aux
  let ρ := Matrix.vecMulVec ψ (star φ)
  have hCross : (B*G*old) * ρ * (B*H*old)ᴴ = (B*G*A*updated*A) * ρ * (B*H*A*updated*A)ᴴ :=
    nativeMBQCOriginalVertical_replay_cross h key aux (B*G) (B*H) ρ
  unfold ρ at hCross
  simp only [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec] at hCross
  rw [hNew]
  have hEval (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) :
      (B * (K*A).submatrix id E) *ᵥ ((updated.submatrix E E) *ᵥ ((A *ᵥ u) ∘ E)) =
        (B*K*A*updated*A) *ᵥ u := by
    rw [← Matrix.mulVec_mulVec _ B, padReindex_apply E]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rw [hEval,hEval,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact hCross

end QSampVerif
