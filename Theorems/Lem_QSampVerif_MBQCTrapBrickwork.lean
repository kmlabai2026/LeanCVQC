import Theorems.Lem_QSampVerif_MBQCTrapProduct
import Theorems.Lem_QSampVerif_MBQCCopyReplay

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

noncomputable section

namespace TrapCopy

def checkedVertex {rows cols : ℕ} (color : Bool) (vertex : Fin rows × Fin cols) : Bool :=
  brickColor vertex == color

private theorem checkedNeighbor {rows cols : ℕ} (color : Bool) (a b : Fin rows × Fin cols)
    (h : (a.1 = b.1 ∧ a.2.val + 1 = b.2.val) ∨ (a.2 = b.2 ∧ a.1.val + 1 = b.1.val)) :
    checkedVertex color b = !checkedVertex color a := by
  have hd := brickColor_neighbor a b h
  unfold checkedVertex
  cases color <;> cases ha : brickColor a <;> cases hb : brickColor b <;> simp_all

/-- The checked raw branch of the literal grid horizontal round carries
the next-column entering key computed by the verifier's complete replay. -/
theorem brickworkHorizontalProduct {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (B : MBQCCopyReplay) (color : Bool) (hChoice : B.choice = .trap color)
    {row column : ℕ} (hr : row < rows) (hc : column + 1 < cols)
    (ket : Fin n → Bool → ℂ)
    (hLeft : ket (L.data (⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩)) =
      encryptedVertex (B.horizontalKey row column) (checkedVertex color (⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩)))
    (hRight : ket (L.data (⟨row,hr⟩,⟨column+1,hc⟩)) =
      encryptedVertex (B.initial row (column+1)) (checkedVertex color (⟨row,hr⟩,⟨column+1,hc⟩)))
    (hWork : ∀ j : Fin 7, ket (L.work ((⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩),j)) = Pi.single false (1 : ℂ)) :
    let a : Fin rows × Fin cols := (⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩)
    let b : Fin rows × Fin cols := (⟨row,hr⟩,⟨column+1,hc⟩)
    let hFit : (BrickworkEdge.horizontal row column).inGrid rows cols := ⟨hr,Nat.lt_of_succ_lt hc,hr,hc⟩
    let round := L.edgeStep (.horizontal row column) hFit
    let message := List.ofFn (phaseBits (B.horizontalMessage row column))
    let report := B.report row column
    let next := Function.update
      (Function.update (loadKets round.inW message ket) (L.data b)
        (encryptedVertex (B.enteringKey row (column+1)) (checkedVertex color b)))
      (L.data a) (Pi.single report (1 : ℂ))
    let passed := (mbqcHorizontalResult (B.choice.mode row column) (B.horizontalKey row column)
      (B.initial row (column+1)) (B.mask row column) report).2
    ∃ c : ℂ, (passed = false → c = 0) ∧
      project round.outW (fun _ => report) (runLayered round.circ (loadX round.inW (padEnc message) (wireProduct ket))) =
        c • wireProduct next := by
  let a : Fin rows × Fin cols := (⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩)
  let b : Fin rows × Fin cols := (⟨row,hr⟩,⟨column+1,hc⟩)
  let P := L.horizontalPorts a.1 a.2 b.2 (by
    intro he
    have h := congrArg Fin.val he
    change column = column+1 at h
    omega)
  have hNeighbor : checkedVertex color b = !checkedVertex color a := checkedNeighbor color a b (Or.inl ⟨rfl,rfl⟩)
  have hMode : B.choice.mode row column = .trap (checkedVertex color a) := by
    rw [hChoice]
    rfl
  have hKey : B.enteringKey row (column+1) =
      (mbqcHorizontalResult (.trap (checkedVertex color a)) (B.horizontalKey row column)
        (B.initial row (column+1)) (B.mask row column) (B.report row column)).1 := by
    rw [B.enteringKey_horizontal, hMode]
  have hKets : ket P.right = encryptedVertex (B.initial row (column+1)) (!checkedVertex color a) := by
    change ket (L.data b) = _
    exact hRight.trans (congrArg (encryptedVertex (B.initial row (column+1))) hNeighbor)
  have hLeftKet : ket P.left = encryptedVertex (B.horizontalKey row column) (checkedVertex color a) := hLeft
  have h := horizontalProduct P (checkedVertex color a) (B.horizontalKey row column) (B.initial row (column+1))
    (B.mask row column) (B.report row column) ket hLeftKet hKets (hWork 6)
    (fun j => hWork (Fin.castLE (by decide : 6 ≤ 7) j))
  dsimp only at h
  rw [← hKey, ← hMode, ← hNeighbor] at h
  exact h

/-- A physical matched vertical round applies the same two key changes as
the verifier's per-column replay, preserving the trap and dummy factors. -/
theorem brickworkVerticalProduct {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (color : Bool)
    {row column : ℕ} (hr : row+1 < rows) (hc : column < cols)
    (hEdge : brickworkVertical row column = true) (ket : Fin n → Bool → ℂ)
    (hLeft : ket (L.data (⟨row,Nat.lt_of_succ_lt hr⟩,⟨column,hc⟩)) =
      encryptedVertex (B.enteringKey row column) (checkedVertex color (⟨row,Nat.lt_of_succ_lt hr⟩,⟨column,hc⟩)))
    (hRight : ket (L.data (⟨row+1,hr⟩,⟨column,hc⟩)) =
      encryptedVertex (B.enteringKey (row+1) column) (checkedVertex color (⟨row+1,hr⟩,⟨column,hc⟩))) :
    let a : Fin rows × Fin cols := (⟨row,Nat.lt_of_succ_lt hr⟩,⟨column,hc⟩)
    let b : Fin rows × Fin cols := (⟨row+1,hr⟩,⟨column,hc⟩)
    let hFit : (BrickworkEdge.vertical row column).inGrid rows cols := ⟨Nat.lt_of_succ_lt hr,hc,hr,hc⟩
    let round := L.edgeStep (.vertical row column) hFit
    let next := Function.update
      (Function.update ket (L.data b) (encryptedVertex (B.horizontalKey (row+1) column) (checkedVertex color b)))
      (L.data a) (encryptedVertex (B.horizontalKey row column) (checkedVertex color a))
    ∃ z : ℂ, ‖z‖ = 1 ∧ runLayered round.circ (wireProduct ket) = z • wireProduct next := by
  let a : Fin rows × Fin cols := (⟨row,Nat.lt_of_succ_lt hr⟩,⟨column,hc⟩)
  let b : Fin rows × Fin cols := (⟨row+1,hr⟩,⟨column,hc⟩)
  have hAB : L.data a ≠ L.data b := by
    intro he
    have h := congrArg (fun p => p.1.val) (L.data.injective he)
    change row = row+1 at h
    omega
  have hNeighbor : checkedVertex color b = !checkedVertex color a := checkedNeighbor color a b (Or.inr ⟨rfl,rfl⟩)
  have hKey := B.horizontalKey_pair (hRows ▸ hr) hEdge
  have h := verticalProduct (L.data a) (L.data b) hAB (checkedVertex color a)
    (B.enteringKey row column) (B.enteringKey (row+1) column) ket hLeft
    (hRight.trans (congrArg (encryptedVertex (B.enteringKey (row+1) column)) hNeighbor))
  have hLeftKey : B.horizontalKey row column = (mbqcCZKeys (B.enteringKey row column)
      (B.enteringKey (row+1) column)).1 := congrArg Prod.fst hKey
  have hRightKey : B.horizontalKey (row+1) column = (mbqcCZKeys (B.enteringKey row column)
      (B.enteringKey (row+1) column)).2 := congrArg Prod.snd hKey
  dsimp only at h
  rw [← hNeighbor, ← hLeftKey, ← hRightKey] at h
  exact h

end TrapCopy

end

end QSampVerif
