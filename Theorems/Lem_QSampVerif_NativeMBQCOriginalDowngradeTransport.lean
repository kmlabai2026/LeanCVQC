import Theorems.Lem_QSampVerif_NativeMBQCOriginalVerticalTransport
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyBudget

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev Key := MBQCPadWord.Key
private abbrev At (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- The output Pauli key is represented in the original X/T scheme by
an exponent of zero or four on the converted row. -/
def mbqcOriginalDowngradePad (p : Key) : Key :=
  (p.1,4*((downgradePhase p.1 p.2).val : ZMod 8))

theorem mbqcOriginalDowngradePad_matrix (p : Key) :
    padXT (mbqcOriginalDowngradePad p).1 (mbqcOriginalDowngradePad p).2 =
      pauliX ^ p.1.val * pauliZ ^ (downgradePhase p.1 p.2).val := by
  let z := downgradePhase p.1 p.2
  have hz : z.val < 2 := z.isLt
  have h01 : z.val = 0 ∨ z.val = 1 := by omega
  change pauliX ^ p.1.val * gateT ^ ((4*(z.val : ZMod 8)).val) =
    pauliX ^ p.1.val * pauliZ ^ z.val
  rcases h01 with h | h
  · simp only [h,Nat.cast_zero,mul_zero,ZMod.val_zero,pow_zero]
  · have h4 : ((4*(1 : ZMod 8)) : ZMod 8).val = 4 := by decide
    rw [h,Nat.cast_one,h4,gateT_pow_four_eq_pauliZ,pow_one]

/-- Replace exactly one original terminal pad by its actual downgraded
binary key. Other original graph and reference registers are untouched. -/
noncomputable def mbqcOriginalTerminalUpdatedKeys {rows cols : ℕ}
    (k : ℕ) (hCols : 0 < cols) (row : Fin rows) (key : At rows cols k → Key) :
    At rows cols k → Key :=
  let j := mbqcOriginalTerminalEndpoint k hCols row
  Function.update key j (mbqcOriginalDowngradePad (key j))

private theorem terminalReplay_of_chart {D R O : Type*} [Fintype D] [Fintype R]
    (e : D ≃ Bool × R) (p : Key) (rest : Matrix R R ℂ) (G H : Matrix O D ℂ) (ρ : Matrix D D ℂ) :
    let τ := downgradeCommand p.1 p.2
    let U := (gateT ^ (-(τ.val : ZMod 8)).val) ⊗ₖ (1 : Matrix R R ℂ)
    let A := U.submatrix e e
    let old := (padXT p.1 p.2 ⊗ₖ rest).submatrix e e
    let new := ((pauliX ^ p.1.val * pauliZ ^ (downgradePhase p.1 p.2).val) ⊗ₖ rest).submatrix e e
    (G * old) * ρ * (H * old)ᴴ = (G * A * new) * ρ * (H * A * new)ᴴ := by
  intro τ U A old new
  rw [← mbqcCross_reindex e (G * old),← mbqcCross_reindex e (G * A * new)]
  simp only [U,A,old,new,mbqcPad_mul_reindex]
  exact nativeMBQCDowngrade_replay_cross (G.submatrix id e.symm) (H.submatrix id e.symm)
    (ρ.submatrix e.symm e.symm) p rest

/-- The exact original terminal command can be absorbed into an
arbitrary physical cross term. Its pad update gives the native binary
key on the original surviving row and leaves the plaintext unchanged. -/
theorem nativeMBQCOriginalTerminal_replay_cross {rows cols : ℕ} {S O : Type*} [Fintype S] [DecidableEq S]
    (k : ℕ) (hCols : 0 < cols) (row : Fin rows) (key : At rows cols k → Key) (aux : Matrix S S ℂ)
    (G H : Matrix O (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ρ : Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ) :
    let j := mbqcOriginalTerminalEndpoint k hCols row
    let τ := downgradeCommand (key j).1 (key j).2
    let A := mbqcOriginalTerminalPlacedUndo k hCols row S τ
    let old := mbqcOriginalPadBank key aux
    let new := mbqcOriginalPadBank (mbqcOriginalTerminalUpdatedKeys k hCols row key) aux
    (G * old) * ρ * (H * old)ᴴ = (G * A * new) * ρ * (H * A * new)ᴴ := by
  intro j τ A old new
  let R := ({v : At rows cols k // v ≠ j} → Bool) × S
  let _ : Fintype R := Fintype.ofFinite _
  let _ : DecidableEq R := Classical.decEq R
  let E := ((Equiv.funSplitAt j Bool).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)
  let p := key j
  let q := mbqcOriginalTerminalUpdatedKeys k hCols row key
  let rest : Matrix R R ℂ := mbqcOriginalPadBank (fun v => key v.val) aux
  let U := (gateT ^ (-(τ.val : ZMod 8)).val) ⊗ₖ (1 : Matrix R R ℂ)
  let oldLocal := padXT p.1 p.2 ⊗ₖ rest
  let newLocal := (pauliX ^ p.1.val * pauliZ ^ (downgradePhase p.1 p.2).val) ⊗ₖ rest
  have hOld : old = oldLocal.submatrix E E := mbqcOriginalPadBank_focus j key aux
  have hNew : new = newLocal.submatrix E E := by
    have hAt : q j = mbqcOriginalDowngradePad p := by
      change Function.update key j (mbqcOriginalDowngradePad p) j = mbqcOriginalDowngradePad p
      rw [Function.update_self]
    have hRest : (fun v : {x : At rows cols k // x ≠ j} => q v.val) = fun v => key v.val := by
      funext v
      change Function.update key j (mbqcOriginalDowngradePad p) v.val = key v.val
      rw [Function.update_of_ne v.property]
    have h := mbqcOriginalPadBank_focus j q aux
    dsimp only at h
    change new = (padXT (q j).1 (q j).2 ⊗ₖ mbqcOriginalPadBank (fun v => q v.val) aux).submatrix E E at h
    rw [hAt,hRest,mbqcOriginalDowngradePad_matrix] at h
    exact h
  have hU : A = U.submatrix E E := by
    ext i j'
    by_cases he : (E i).2 = (E j').2 <;> simp only [A,mbqcOriginalTerminalPlacedUndo,U,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,Matrix.one_apply,he,if_true,if_false,E,j]
  rw [hOld,hNew,hU]
  exact terminalReplay_of_chart E p rest G H ρ

end QSampVerif
