import Theorems.Lem_QSampVerif_NativeFourFramedHistories
import Theorems.Lem_QSampVerif_NativeFourOriginalClearMass

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 9500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev End (d : ℕ) := (fourTreeNodeOrder d).length
private abbrev Clear {d n : ℕ} (pattern : Fin n → Bool) (V : AddSubgroup (Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((fourTreeNodeOrder d).take k)

private abbrev R (d n : ℕ) (S : Type*) (k : ℕ) := FourOriginalTreeWords d n k × S

/-- The original padded ideal root occupies the original surviving physical
slot, beside the complete carried quantum reference. -/
noncomputable def fourOriginalIdealRootColumn {d n : ℕ} {S : Type*} (ideal : Word n → ℂ)
    (key : Key n) (aux : S → ℂ) : R d n S (End d) → ℂ :=
  fun x => (wordPadMatrix key *ᵥ ideal) (x.1 ((fourOriginalClearTerminalRoot d).symm ())) * aux x.2

/-- A proportional clear root lifts through its physical pad and the entire spectator. -/
theorem fourOriginalPaddedTerminal_eq {d n : ℕ} {S : Type*} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} (F : Clear (d := d) pattern V s (End d))
    (ideal : Word n → ℂ) (c : ℂ) (key : Key n) (aux : S → ℂ)
    (h : F.columns ((fourOriginalClearTerminalRoot d).symm ()) = c • ideal) :
    F.padded (fun _ => key) aux = c • fourOriginalIdealRootColumn (d := d) ideal key aux := by
  funext x
  unfold padded
  rw [← (fourOriginalClearTerminalRoot d).symm.prod_comp,Fintype.prod_unique]
  rw [h,Matrix.mulVec_smul]
  exact mul_assoc _ _ _

/-- At each cut, a complete framed history records the exact original
ciphertext operator and the live plaintext columns after the same raw round. -/
noncomputable def fourOriginalFramedHistory {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V : AddSubgroup (Word n)} {s : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (3*n))
    (G : Matrix (Qubits ambient) (R d n S 0) ℂ) (F : Clear (d := d) pattern V s 0)
    (k : ℕ) (q : ℕ → Key (3*n)) (y : Fin k → Word (3*n)) :
    Matrix (Qubits ambient) (R d n S k) ℂ × Clear (d := d) pattern V s k :=
  let next (j : ℕ) (X : Matrix (Qubits ambient) (R d n S j) ℂ × Clear (d := d) pattern V s j)
      (p : Key (3*n) × Word (3*n)) :=
    (fourOriginalFixedRawResidual pattern step msg raw select j X.1 X.2 p.1,
      fourOriginalClearAdvance pattern V s j X.2 p.1 p.2)
  fourChronologicalPath next (G,F) k (fun i => (q i.val,y i))

/-- The clear component of the framed history is exactly the live
chronological frontier used in the below-threshold support calculation. -/
theorem fourOriginalFramedHistory_clear {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V : AddSubgroup (Word n)} {s : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (3*n))
    (G : Matrix (Qubits ambient) (R d n S 0) ℂ) (F : Clear (d := d) pattern V s 0)
    (k : ℕ) (q : ℕ → Key (3*n)) (y : Fin k → Word (3*n)) :
    (fourOriginalFramedHistory pattern step msg raw select G F k q y).2 = fourOriginalClearPath F q k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change fourOriginalClearAdvance pattern V s k
      (fourOriginalFramedHistory pattern step msg raw select G F k q (Fin.init y)).2 (q k) (y (Fin.last k)) = _
    rw [ih]
    rfl

/-- Both the underlying fault support and the entire final ciphertext
operator are independent of the private code and clear report histories.
The raw prover replies and physical Pauli labels stay fixed throughout. -/
theorem fourOriginalFramedHistory_common {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V V' : AddSubgroup (Word n)} {s s' : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (3*n))
    (G : Matrix (Qubits ambient) (R d n S 0) ℂ)
    (F : Clear (d := d) pattern V s 0) (F' : Clear (d := d) pattern V' s' 0) (hF : F.bad = F'.bad)
    (k : ℕ) (q : ℕ → Key (3*n)) (y y' : Fin k → Word (3*n)) :
    let X := fourOriginalFramedHistory pattern step msg raw select G F k q y
    let X' := fourOriginalFramedHistory pattern step msg raw select G F' k q y'
    X.1 = X'.1 ∧ X.2.bad = X'.2.bad := by
  induction k with
  | zero => exact ⟨rfl,hF⟩
  | succ k ih =>
    let X := fourOriginalFramedHistory pattern step msg raw select G F k q (Fin.init y)
    let X' := fourOriginalFramedHistory pattern step msg raw select G F' k q (Fin.init y')
    obtain ⟨hG,hBad⟩ := ih (Fin.init y) (Fin.init y')
    change fourOriginalFixedRawResidual pattern step msg raw select k X.1 X.2 (q k) =
      fourOriginalFixedRawResidual pattern step msg raw select k X'.1 X'.2 (q k) ∧
      (fourOriginalClearAdvance pattern V s k X.2 (q k) (y (Fin.last k))).bad =
        (fourOriginalClearAdvance pattern V' s' k X'.2 (q k) (y' (Fin.last k))).bad
    change X.1 = X'.1 at hG
    change X.2.bad = X'.2.bad at hBad
    exact ⟨(congrArg (fun M => fourOriginalFixedRawResidual pattern step msg raw select k M X.2 (q k)) hG).trans
      (fourOriginalFixedRawResidual_eq_of_bad pattern step msg raw select k X'.1 X.2 X'.2 (q k) hBad),
      fourOriginalClearAdvance_bad_eq pattern k X.2 X'.2 (q k) (q k) _ _ hBad⟩

/-- A complete finite Pauli record extended outside the original clock. -/
def fourOriginalLabelAt {d n : ℕ} (q : Fin (End d) → Key (3*n)) (k : ℕ) : Key (3*n) :=
  if h : k < End d then q ⟨k,h⟩ else 0

end QSampVerif.Distillation
