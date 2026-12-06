import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawCharacters
import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalOuter

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

universe u

private theorem spectatorIdentity_reindex {A B C : Type*} [DecidableEq B] [DecidableEq C]
    (E : B ≃ C) (U : Matrix A A ℂ) :
    (U ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Prod.map id E) (Prod.map id E) = U ⊗ₖ (1 : Matrix B B ℂ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Prod.map_apply, id_eq, Matrix.one_apply,
    E.injective.eq_iff]

private theorem measuredGeometry_reindex {S T : Type u} [DecidableEq S] [DecidableEq T]
    (E : S ≃ T) (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    let K (R : Type u) [DecidableEq R] :=
      (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix (nativeMBQCMeasuredChart R) (nativeMBQCMeasuredChart R)
    let f := Prod.map (id : W → W) (Prod.map (id : Bool → Bool) E)
    (K T).submatrix f f = K S := by
  intro K f
  let e := Prod.map (id : Bool × Bool → Bool × Bool) E
  have hApply (i : W × (Bool × S)) : nativeMBQCMeasuredChart T (f i) = e (nativeMBQCMeasuredChart S i) := rfl
  have he := spectatorIdentity_reindex E U
  ext i j
  change (U ⊗ₖ (1 : Matrix T T ℂ)) (nativeMBQCMeasuredChart T (f i)) (nativeMBQCMeasuredChart T (f j)) =
    (U ⊗ₖ (1 : Matrix S S ℂ)) (nativeMBQCMeasuredChart S i) (nativeMBQCMeasuredChart S j)
  rw [hApply i,hApply j]
  exact congrFun (congrFun he (nativeMBQCMeasuredChart S i)) (nativeMBQCMeasuredChart S j)

/-- The exact original horizontal ciphertext coefficient transports
under an arbitrary relabeling of its untouched spectator register. -/
theorem mbqcOriginalHorizontalCharacterOuter_reindex {n : ℕ} {S T : Type u}
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (E : S ≃ T) (s : RoundStep n) (cap : ℕ) (δ : ZMod 8) (G : Matrix (Qubits n) (W × (Bool × T)) ℂ)
    (raw : Qubits s.outW.length) (χ τ : MBQCOriginalKeyCharacter) (b : Bool) (q : W × W) :
    let e := (Equiv.refl Bool).prodCongr E
    let f := (Equiv.refl W).prodCongr e
    (mbqcOriginalHorizontalCharacterOuter s cap δ G raw χ τ b q).submatrix id e =
      mbqcOriginalHorizontalCharacterOuter s cap δ (G.submatrix id f) raw χ τ b q := by
  intro e f
  let U := mbqcHorizontalKnownUndo δ
  let layer (R : Type u) [DecidableEq R] :=
    (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix (nativeMBQCMeasuredChart R) (nativeMBQCMeasuredChart R)
  let charge := mbqcOriginalHorizontalCharacterGaugeIndex χ τ b
  let gauge (A : Type u) [DecidableEq A] := mbqcMeasuredCharacterGauge (A := A) charge
  let msg := List.ofFn (phaseBits δ)
  let select := nativeMBQCDirectClippedWord (m := s.outW.length) cap
  have hU : (layer T).submatrix f f = layer S := measuredGeometry_reindex E U
  have hQ : (gauge (Bool × T)).submatrix f f = gauge (Bool × S) := spectatorIdentity_reindex e _
  have hMat : (G * layer T * gauge (Bool × T)).submatrix id f =
      G.submatrix id f * layer S * gauge (Bool × S) := by
    rw [← hU,← hQ,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  have hOuter (R : Type u) [Fintype R] [DecidableEq R] (M : Matrix (Qubits n) (W × (Bool × R)) ℂ) :
      mbqcOriginalHorizontalCharacterOuter s cap δ M raw χ τ b q =
        equatorCharacter χ.1 (-δ) • nativePacketResponsePauli s select msg (M * layer R * gauge (Bool × R)) raw q := by
    change equatorCharacter χ.1 (-δ) •
      measuredPauliCoeff (nativeMBQCDirectRound s cap msg (M * layer R) raw * gauge (Bool × R)) q = _
    rw [← nativeMBQCDirectRound_comp s cap msg (M * layer R) (gauge (Bool × R)) raw,
      nativeMBQCDirectRound_measuredPauliCoeff]
  rw [hOuter T G,hOuter S (G.submatrix id f)]
  change equatorCharacter χ.1 (-δ) •
    (nativePacketResponsePauli s select msg (G * layer T * gauge (Bool × T)) raw q).submatrix id e = _
  rw [nativePacketResponsePauli_reindex_column]
  exact congrArg (fun H => equatorCharacter χ.1 (-δ) • nativePacketResponsePauli s select msg H raw q) hMat

end

end QSampVerif
