import Theorems.Lem_QSampVerif_MBQCNativeTerminalBank
import Theorems.Lem_QSampVerif_MBQCRealHorizontalSweep
import Theorems.Lem_QSampVerif_MBQCTrapColumn
import Theorems.Lem_QSampVerif_RealCopyBrickworkHorizontal

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

noncomputable section

namespace MBQCRealColumn

open TrapCopy
open MBQCNativeTerminal (address)

variable {rows cols n : ℕ}

private theorem address_empty (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols) :
    MBQCRealHorizontal.address L column h ∅ = address L column := by
  apply Function.Embedding.ext
  intro r
  change L.data (r,if r ∈ (∅ : Finset (Fin rows)) then HorizontalSweep.successor column h else column) = _
  rw [if_neg (Finset.notMem_empty r)]
  rfl

private theorem all_rows (rows : ℕ) : (List.finRange rows).toFinset = Finset.univ := by ext r; simp

private theorem address_full (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols) :
    MBQCRealHorizontal.address L column h Finset.univ = address L (HorizontalSweep.successor column h) := by
  apply Function.Embedding.ext
  intro r
  change L.data (r,if r ∈ (Finset.univ : Finset (Fin rows)) then HorizontalSweep.successor column h else column) = _
  rw [if_pos (Finset.mem_univ r)]
  rfl

private theorem adjacent_ne {c : ℕ} (p : VerticalSweep.Pair rows c) : VerticalSweep.upper p ≠ VerticalSweep.lower p := by
  intro h
  have hv : p.val = p.val+1 := congrArg Fin.val h
  omega

def verticalRow (column : Fin cols) (u : QState rows) (p : VerticalSweep.Pair rows column.val) : QState rows :=
  runLayered (mbqcVerticalRound (VerticalSweep.upper p) (VerticalSweep.lower p) (adjacent_ne p)).circ u

def vertical (column : Fin cols) (u : QState rows) : QState rows :=
  (Column.pairs rows column.val).foldl (verticalRow column) u

private theorem vertical_state (L : MBQCQuantumGrid rows cols n) (column : Fin cols)
    (ps : List (VerticalSweep.Pair rows column.val)) (ket : Fin n → Bool → ℂ) (u : QState rows) :
    ps.foldl (VerticalSweep.response L column) (MBQCRegister.state (address L column) u ket) =
      MBQCRegister.state (address L column) (ps.foldl (verticalRow column) u) ket := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have h := MBQCRegister.vertical_state (address L column) (VerticalSweep.upper p) (VerticalSweep.lower p)
      (adjacent_ne p) u ket
    change VerticalSweep.response L column (MBQCRegister.state (address L column) u ket) p =
      MBQCRegister.state (address L column) (verticalRow column u p) ket at h
    rw [h, ih]

/-- A physical vertical matching acts only on the current live block. -/
theorem run_vertical (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (ket : Fin n → Bool → ℂ) (u : QState rows) :
    Column.verticalState L column (MBQCRegister.state (address L column) u ket) =
      MBQCRegister.state (address L column) (vertical column u) ket :=
  vertical_state L column _ ket u

def horizontalKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  (List.finRange rows).foldl (MBQCRealHorizontal.updateKets L B column h) ket

theorem horizontalKets_untouched (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (h : column.val+1 < cols) (q : Fin n) (ket : Fin n → Bool → ℂ)
    (hData : ∀ r, q ≠ L.data (r,column)) (hWork : ∀ (r : Fin rows) j, q ≠ L.work ((r,column),j)) :
    horizontalKets L B column h ket q = ket q := by
  have hFold (rs : List (Fin rows)) (ket : Fin n → Bool → ℂ) :
      rs.foldl (MBQCRealHorizontal.updateKets L B column h) ket q = ket q := by
    induction rs generalizing ket with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons, ih]
      refine MBQCRealHorizontal.updateKets_untouched L B column h ket r q (hData r) ?_
      change q ∉ List.ofFn _
      rw [List.mem_ofFn]
      exact fun ⟨j,he⟩ => hWork r (Fin.castLE (by decide : 6 ≤ 7) j) he.symm
  exact hFold _ _

/-- The literal native horizontal sweep is the existing exact ciphertext
column matrix applied to the whole current live register. -/
theorem run_horizontal (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (hChoice : B.choice = .real angle) (column : Fin cols) (h : column.val+1 < cols)
    (ket : Fin n → Bool → ℂ) (u : QState rows)
    (hReady : ∀ r, MBQCRealHorizontal.Ready L B angle column h ket r) :
    (List.finRange rows).foldl (HorizontalSweep.response L B column h) (MBQCRegister.state (address L column) u ket) =
      MBQCRegister.state (address L (HorizontalSweep.successor column h))
        (realCopyColumnCiphertext (MBQCRealHorizontal.site B angle column) *ᵥ u)
        (horizontalKets L B column h ket) := by
  have hMove := MBQCRealHorizontal.run L B angle hChoice column h (List.finRange rows) (List.nodup_finRange _)
    ∅ (fun _ _ => Finset.notMem_empty _) u ket (fun r _ => hReady r)
  rw [address_empty, all_rows, Finset.empty_union, address_full, allRows_eq_rowTensor] at hMove
  simpa only [realCopyColumnCiphertext, rowTensor_mul, RealTeleportSite.ciphertextBranch, horizontalKets] using hMove

private theorem successor_key (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (column : Fin cols) (r : Fin rows) :
    (MBQCRealHorizontal.site B angle column r).outgoingPad =
      realCopyWirePad (B.enteringKey r.val (column.val+1)) := by
  rw [B.enteringKey_horizontal,hChoice]
  rfl

/-- The native horizontal stage transports the incoming row pad to the
literal verifier keys of the next live column, with the fixed report
probability and logical angle operation. -/
theorem run_horizontal_transport (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle) (column : Fin cols) (h : column.val+1 < cols)
    (ket : Fin n → Bool → ℂ) (u : QState rows)
    (hReady : ∀ r, MBQCRealHorizontal.Ready L B angle column h ket r) :
    let current (r : Fin rows) := B.horizontalKey r.val column.val
    let upcoming (r : Fin rows) := B.enteringKey r.val (column.val+1)
    ∃ z : ℂ, ‖z‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ∧
    (List.finRange rows).foldl (HorizontalSweep.response L B column h)
        (MBQCRegister.state (address L column) (realCopyRowPad current *ᵥ u) ket) =
      MBQCRegister.state (address L (HorizontalSweep.successor column h))
        (z • ((realCopyRowPad upcoming * realCopyLogicalHorizontal (fun r => angle r.val column.val)) *ᵥ u))
        (horizontalKets L B column h ket) := by
  let site : Fin rows → RealTeleportSite := MBQCRealHorizontal.site B angle column
  obtain ⟨z,hz,hM⟩ := realCopyColumnCiphertext_transport site
  refine ⟨z,by simpa only [Fintype.card_fin] using hz,?_⟩
  rw [run_horizontal L B angle hChoice column h ket _ hReady, Matrix.mulVec_mulVec]
  have hi : rowTensor (fun r => (site r).incomingPad) = realCopyRowPad (fun r => B.horizontalKey r.val column.val) := rfl
  have hOp : realCopyColumn_logical site =
      realCopyRowPad (fun r => B.enteringKey r.val (column.val+1)) *
        realCopyLogicalHorizontal (fun r => angle r.val column.val) := by
    simp only [realCopyColumn_logical, realCopyRowPad, realCopyLogicalHorizontal, rowTensor_mul]
    congr 1
    funext r
    exact congrArg (fun M => M * (site r).logicalGate) (successor_key B angle hChoice column r)
  rw [hi, rowTensor_mul] at hM
  change _ = z • realCopyColumn_logical site at hM
  rw [hOp] at hM
  rw [hM,Matrix.smul_mulVec]

end MBQCRealColumn

end

end QSampVerif
