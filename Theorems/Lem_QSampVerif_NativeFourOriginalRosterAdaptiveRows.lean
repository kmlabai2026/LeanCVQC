import Theorems.Lem_QSampVerif_NativeFourOriginalRosterAdaptiveReference
import Theorems.Lem_QSampVerif_NativeFourOriginalRosterCleanDensity

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9600
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d
private abbrev W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ}

/-- On a fixed full physical reply tape, the outer operator of the
original Four expansion is exactly the adaptive history operator. -/
theorem nativeFourOriginalRosterAdaptiveHistory_fromRows {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word (W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0)
    (raw : ∀ j, Qubits (step j).outW.length) (q : ∀ j, Key (W d width j)) (k : ℕ) (hk : k ≤ jobs*(Order d).length) :
    let tr := nativePacketTranscriptFromRows step next initial raw
    nativeFourOriginalRosterAdaptiveHistory step next initial select G F k hk
      (nativePacketPauliHistoryFromRows (W d width) step raw q k) =
      fourOriginalRosterFramedHistory step (fun j => next (tr j)) raw (fun j => select j (tr j)) G F q k (fun _ => 0) := by
  intro tr
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nativePacketPauliHistoryFromRows,nativeFourOriginalRosterAdaptiveHistory,
      nativePacketPauliTranscript_fromRows,ih (Nat.le_of_succ_le hk)]
    simp only [fourOriginalRosterFramedHistory,fourVariableChronologicalPath,fourOriginalRosterResidualAt,
      dif_pos (Nat.lt_of_succ_le hk)]
    rfl

/-- The exact finite native replies, with empty binary values beyond
the observed original clock. -/
def fourOriginalRosterRawRow {step : ℕ → RoundStep ambient} {k : ℕ}
    (raw : ∀ i : Fin k, Qubits (step i.val).outW.length) (j : ℕ) : Qubits (step j).outW.length :=
  if hj : j < k then raw ⟨j,hj⟩ else fun _ => false

/-- The exact finite native Pauli labels, neutral beyond the observed
original clock. -/
def fourOriginalRosterPauliRow {k : ℕ} (q : ∀ i : Fin k, Key (W d width i.val)) (j : ℕ) : Key (W d width j) :=
  if hj : j < k then q ⟨j,hj⟩ else 0

/-- Summing exactly the fixed raw and Pauli tables of the original
Four roster spends the same reference as the adaptive history sum. -/
theorem nativeFourOriginalRosterFramedRows_reference {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word (W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ jobs*(Order d).length) :
    let Rows := ∀ i : Fin k, Qubits (step i.val).outW.length
    let Pauli := ∀ i : Fin k, Key (W d width i.val)
    (∑ raw : Rows, ∑ q : Pauli,
      let tr := nativePacketTranscriptFromRows step next initial (fourOriginalRosterRawRow raw)
      refMass (liveReference (FourOriginalRosterWords d width k) Ω)
        (fourOriginalRosterFramedHistory step (fun j => next (tr j)) (fourOriginalRosterRawRow raw)
          (fun j => select j (tr j)) G F (fourOriginalRosterPauliRow q) k (fun _ => 0)).1) =
    refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G := by
  intro Rows Pauli
  let e : Rows × Pauli ≃ ∀ i : Fin k, Qubits (step i.val).outW.length × Key (W d width i.val) :=
    { toFun := fun p i => (p.1 i,p.2 i)
      invFun := fun t => (fun i => (t i).1,fun i => (t i).2)
      left_inv := fun _ => rfl
      right_inv := fun t => funext (fun i => Prod.eta (t i)) }
  let E := e.trans (nativePacketPauliHistoryTapeEquiv (W d width) step k).symm
  let mass p := refMass (liveReference (FourOriginalRosterWords d width k) Ω)
    (nativeFourOriginalRosterAdaptiveHistory step next initial select G F k hk p).1
  have hRow (raw : Rows) (q : Pauli) : E (raw,q) = nativePacketPauliHistoryFromRows (W d width) step
      (fourOriginalRosterRawRow raw) (fourOriginalRosterPauliRow q) k := by
    apply (nativePacketPauliHistoryTapeEquiv (W d width) step k).injective
    funext i
    simp only [E, Equiv.trans_apply, Equiv.apply_symm_apply, nativePacketPauliHistoryTapeEquiv_fromRows,
      e, Equiv.coe_fn_mk, fourOriginalRosterRawRow, fourOriginalRosterPauliRow, dif_pos i.isLt, Fin.eta]
  calc
    _ = ∑ raw : Rows, ∑ q : Pauli, mass (E (raw,q)) := by
      refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hRow]
      exact congrArg (refMass (liveReference (FourOriginalRosterWords d width k) Ω) ·)
        (congrArg Prod.fst (nativeFourOriginalRosterAdaptiveHistory_fromRows step next initial select G F
          (fourOriginalRosterRawRow raw) (fourOriginalRosterPauliRow q) k hk)).symm
    _ = ∑ a : Rows × Pauli, mass (E a) := (Fintype.sum_prod_type (fun a : Rows × Pauli => mass (E a))).symm
    _ = ∑ p : NativePacketPauliHistory (W d width) step k, mass p := E.sum_comp mass
    _ = _ := nativeFourOriginalRosterAdaptiveHistory_reference step next initial select G F Ω k hk

end QSampVerif.Distillation
