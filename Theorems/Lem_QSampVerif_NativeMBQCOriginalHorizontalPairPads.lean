import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalPads
import Theorems.Lem_QSampVerif_NativeMBQCDirectHorizontalAccepted

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 9400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev Key := MBQCPadWord.Key
private abbrev Before (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev After (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1))

/-- The old survivor pad on the original successor wire before the
horizontal read and the actual controller's feedback update. -/
noncomputable def mbqcOriginalHorizontalRightKey {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (key : Before rows cols k → Key) : Key :=
  mbqcOriginalHorizontalSurvivorKeys h key (mbqcOriginalHorizontalRight h)

/-- The exact two endpoint pads and unchanged joint spectator matrix in
the physical chart used by the original native horizontal proof. -/
theorem mbqcOriginalPadBank_horizontalPair {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (key : Before rows cols k → Key)
    (M : Matrix S S ℂ) :
    let e := (mbqcOriginalHorizontalInputChart h S).trans (nativeMBQCMeasuredChart (MBQCOriginalHorizontalRest h S))
    let l := key (mbqcOriginalHorizontalLeft h)
    let rKey := mbqcOriginalHorizontalRightKey h key
    let rest : Matrix (MBQCOriginalHorizontalRest h S) (MBQCOriginalHorizontalRest h S) ℂ :=
      mbqcOriginalPadBank (fun j => mbqcOriginalHorizontalSurvivorKeys h key j.val) M
    mbqcOriginalPadBank key M =
      ((padXT l.1 l.2 ⊗ₖ padXT rKey.1 rKey.2) ⊗ₖ rest).submatrix e e := by
  intro e l rKey rest
  have h0 := mbqcOriginalPadBank_horizontal h key M
  dsimp only at h0
  rw [h0]
  have h1 := mbqcOriginalPadBank_focus (mbqcOriginalHorizontalRight h) (mbqcOriginalHorizontalSurvivorKeys h key) M
  dsimp only at h1
  rw [h1]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  exact (mul_assoc ..).symm

/-- Pull an original ciphertext matrix and pad action through a live
basis equivalence without changing their state in the prover's basis. -/
theorem mbqcPad_mulVec_pullback {D E O : Type*} [Fintype D] [Fintype E]
    (e : D ≃ E) (G : Matrix O D ℂ) (M : Matrix D D ℂ) (ψ : D → ℂ) :
    (G.submatrix id e.symm * M.submatrix e.symm e.symm) *ᵥ (ψ ∘ e.symm) = (G * M) *ᵥ ψ := by
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mulVec_equiv]
  have h : (ψ ∘ e.symm) ∘ e = ψ := funext (fun i => congrArg ψ (e.symm_apply_apply i))
  simp only [Equiv.symm_symm,h,Function.comp_id]

/-- Change the two endpoint keys in a fixed original live key table. -/
noncomputable def mbqcOriginalHorizontalOpeningKeys {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (prior : Before rows cols k → Key)
    (left right : Key) : Before rows cols k → Key :=
  Function.update (Function.update prior (mbqcOriginalHorizontalLeft h) left)
    ((mbqcOriginalHorizontalSurvivors h) (mbqcOriginalHorizontalRight h)).val right

/-- All three coordinate projections for the original independent
horizontal opening, including every untouched live pad. -/
theorem mbqcOriginalHorizontalOpeningKeys_projections {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (prior : Before rows cols k → Key)
    (left right : Key) :
    let key := mbqcOriginalHorizontalOpeningKeys h prior left right
    key (mbqcOriginalHorizontalLeft h) = left ∧ mbqcOriginalHorizontalRightKey h key = right ∧
      ∀ i : {v : After rows cols k // v ≠ mbqcOriginalHorizontalRight h},
        mbqcOriginalHorizontalSurvivorKeys h key i.val = mbqcOriginalHorizontalSurvivorKeys h prior i.val := by
  intro key
  let A := mbqcOriginalHorizontalSurvivors h
  let r' := mbqcOriginalHorizontalRight h
  let l := mbqcOriginalHorizontalLeft h
  have hL : ∀ i, (A i).val ≠ l := fun i e => (A i).property (congrArg Subtype.val e)
  have hR (i : {v : After rows cols k // v ≠ r'}) : (A i.val).val ≠ (A r').val :=
    fun e => i.property (A.injective (Subtype.ext e))
  refine ⟨?_,?_,?_⟩
  · change Function.update (Function.update prior l left) (A r').val right l = _
    rw [Function.update_of_ne (hL r').symm,Function.update_self]
  · change Function.update (Function.update prior l left) (A r').val right (A r').val = _
    rw [Function.update_self]
  · intro i
    change Function.update (Function.update prior l left) (A r').val right (A i.val).val = prior (A i.val).val
    rw [Function.update_of_ne (hR i),Function.update_of_ne (hL i.val)]

/-- Averaging one literal original horizontal round on the actual live
graph chart gives its exact native fixed-command Pauli expansion. The
matrix handed to the arbitrary prover contains every original ciphertext
and reference coordinate. -/
theorem nativeMBQCOriginalHorizontal_placed_accepted {O S : Type*} [DecidableEq O] [Fintype S] [DecidableEq S]
    {rows cols k r c : ℕ} (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (P : Prover) (cap : ℕ) (mode : MBQCHorizontalMode)
    (key : Key → Key → Before rows cols k → Key)
    (hLeft : ∀ l rKey, key l rKey (mbqcOriginalHorizontalLeft h) = l)
    (hRight : ∀ l rKey, mbqcOriginalHorizontalRightKey h (key l rKey) = rKey)
    (spectator : {i : After rows cols k // i ≠ mbqcOriginalHorizontalRight h} → Key)
    (hSpectator : ∀ l rKey i, mbqcOriginalHorizontalSurvivorKeys h (key l rKey) i.val = spectator i)
    (M : Matrix S S ℂ) (G H : Matrix (Qubits P.n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ψ φ : MBQCOriginalCopyBasis rows cols S k → ℂ) (history : Transcript) (start rounds : ℕ)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let e := mbqcOriginalHorizontalInputChart h S
    let ξ (l rKey : Key) := mbqcOriginalPadBank (key l rKey) M
    let ρ (l rKey : Key) := Matrix.vecMulVec ((G * ξ l rKey) *ᵥ ψ) (star ((H * ξ l rKey) *ᵥ φ))
    let s := nativePacketProverStep P start
    let rest : Matrix R R ℂ := mbqcOriginalPadBank spectator M
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool,
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history (ρ left right)) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ surviving : Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ surviving (G.submatrix id e.symm) (H.submatrix id e.symm)
          rest (ψ ∘ e.symm) (φ ∘ e.symm) history (start+1) rounds next output := by
  intro R _ e ξ ρ s rest
  let chart := nativeMBQCMeasuredChart R
  let old (l rKey : Key) := ((padXT l.1 l.2 ⊗ₖ padXT rKey.1 rKey.2) ⊗ₖ rest).submatrix chart chart
  have hOld (l rKey : Key) : (ξ l rKey).submatrix e.symm e.symm = old l rKey := by
    have hPad := mbqcOriginalPadBank_horizontalPair h (key l rKey) M
    dsimp only at hPad
    have hSpect : (fun j => mbqcOriginalHorizontalSurvivorKeys h (key l rKey) j.val) = spectator :=
      funext (hSpectator l rKey)
    change ξ l rKey =
      (((padXT (key l rKey (mbqcOriginalHorizontalLeft h)).1 (key l rKey (mbqcOriginalHorizontalLeft h)).2 ⊗ₖ
        padXT (mbqcOriginalHorizontalRightKey h (key l rKey)).1 (mbqcOriginalHorizontalRightKey h (key l rKey)).2) ⊗ₖ
        mbqcOriginalPadBank (fun j => mbqcOriginalHorizontalSurvivorKeys h (key l rKey) j.val) M).submatrix
          (e.trans chart) (e.trans chart)) at hPad
    rw [hLeft,hRight,hSpect] at hPad
    rw [hPad]
    ext x y
    simp only [old,rest,Matrix.submatrix_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  have hρ (l rKey : Key) : ρ l rKey =
      Matrix.vecMulVec (((G.submatrix id e.symm) * old l rKey) *ᵥ (ψ ∘ e.symm))
        (star (((H.submatrix id e.symm) * old l rKey) *ᵥ (φ ∘ e.symm))) := by
    rw [← hOld,mbqcPad_mulVec_pullback,mbqcPad_mulVec_pullback]
  simp only [hρ]
  exact nativeMBQCWholeDirectHorizontal_accepted_originalProverStep P cap mode (G.submatrix id e.symm)
    (H.submatrix id e.symm) rest (ψ ∘ e.symm) (φ ∘ e.symm) history start rounds next output

end QSampVerif
