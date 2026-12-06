import Theorems.Lem_QSampVerif_NativeFourOriginalRosterRawPath
import Theorems.Lem_QSampVerif_NativePacketPauliHistory

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9700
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

/-- Carry the original adaptive replies and their private Pauli labels
through the mixed-width Four roster. Any fixed clear refinement gives
the same ciphertext continuation at this support. -/
noncomputable def nativeFourOriginalRosterAdaptiveHistory {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word (W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) :
    (k : ℕ) → k ≤ jobs*(Order d).length → NativePacketPauliHistory (W d width) step k →
      Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ × FourOriginalRosterClear d width pattern V s k
  | 0,_,_ => (G,F)
  | k+1,hk,(prev,raw,q) =>
    let cut := Nat.lt_of_succ_le hk
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob cut) := by
      simp only [fourOriginalRosterWidth, dif_pos cut]
    let tr := nativePacketPauliTranscript (W d width) step next initial k prev
    let ψ := nativeFourOriginalRosterAdaptiveHistory step next initial select G F k (Nat.le_of_succ_le hk) prev
    let localSelect v := cast (congrArg (fun n => Word (3*n)) hWidth) (select k tr v)
    let localQ := cast (congrArg (fun n => Key (3*n)) hWidth) q
    (fourOriginalRosterRawResidual ψ.2 cut (step k) (next tr) raw localSelect ψ.1 localQ, ψ.2.advanceAt q 0)

/-- The actual adaptive raw reply and Pauli sum preserves the joint
reference on every prefix of the complete original Four roster. -/
theorem nativeFourOriginalRosterAdaptiveHistory_reference {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word (W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ jobs*(Order d).length) :
    (∑ path : NativePacketPauliHistory (W d width) step k, refMass (liveReference (FourOriginalRosterWords d width k) Ω)
      (nativeFourOriginalRosterAdaptiveHistory step next initial select G F k hk path).1) =
    refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G := by
  induction k with
  | zero =>
    change (∑ _ : Unit, refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G) = _
    simp
  | succ k ih =>
    let cut := Nat.lt_of_succ_le hk
    let H := nativeFourOriginalRosterAdaptiveHistory step next initial select G F
    let hPrev := Nat.le_of_succ_le hk
    rw [← ih hPrev]
    change (∑ path : NativePacketPauliHistory (W d width) step k × (Qubits (step k).outW.length × Key (W d width k)),
      refMass (liveReference (FourOriginalRosterWords d width (k+1)) Ω) (H (k+1) hk path).1) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro prev _
    rw [Fintype.sum_prod_type]
    let tr := nativePacketPauliTranscript (W d width) step next initial k prev
    let ψ := H k hPrev prev
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob cut) := by
      simp only [fourOriginalRosterWidth, dif_pos cut]
    let E := Equiv.cast (congrArg (fun n => Key (3*n)) hWidth)
    let localSelect v := cast (congrArg (fun n => Word (3*n)) hWidth) (select k tr v)
    let mass raw q := refMass (liveReference (FourOriginalRosterWords d width (k+1)) Ω)
      (fourOriginalRosterRawResidual ψ.2 cut (step k) (next tr) raw localSelect ψ.1 q)
    change (∑ raw : Qubits (step k).outW.length, ∑ q : Key (W d width k), mass raw (E q)) = _
    calc
      _ = ∑ raw : Qubits (step k).outW.length, ∑ q : Key (3*width (fourOriginalRosterJob cut)), mass raw q :=
        Finset.sum_congr rfl fun raw _ => E.sum_comp (mass raw)
      _ = _ := fourOriginalRosterRawResidual_reference ψ.2 cut Ω (step k) (next tr) localSelect ψ.1

end QSampVerif.Distillation
