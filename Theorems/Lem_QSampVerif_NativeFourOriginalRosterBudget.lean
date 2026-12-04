import Theorems.Lem_QSampVerif_NativeFourOriginalRosterChart

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9100

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Rounds (d jobs : ℕ) := jobs*(fourTreeNodeOrder d).length

/-- The public physical measured width in each original Four roster round. -/
def fourOriginalRosterWidth {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) : ℕ :=
  if h : k < Rounds d jobs then width (fourOriginalRosterJob h) else 0

private abbrev RosterRest {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :=
  if h : k < Rounds d jobs then FourOriginalRosterSpectators width h else Unit

private noncomputable instance {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :
    Fintype (RosterRest d width k) := by
  unfold RosterRest
  split <;> exact Fintype.ofFinite _

private noncomputable instance {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :
    DecidableEq (RosterRest d width k) := Classical.decEq _

private noncomputable def rosterBefore {jobs d : ℕ} (width : Fin jobs → ℕ) (k : ℕ) (h : k < Rounds d jobs) :
    FourOriginalRosterWords d width k ≃ (Fin 4 → Word (fourOriginalRosterWidth d width k)) × RosterRest d width k := by
  simp only [fourOriginalRosterWidth,RosterRest,dif_pos h]
  exact fourOriginalRosterBefore width h

private noncomputable def rosterAfter {jobs d : ℕ} (width : Fin jobs → ℕ) (k : ℕ) (h : k < Rounds d jobs) :
    FourOriginalRosterWords d width (k+1) ≃ Word (fourOriginalRosterWidth d width k) × RosterRest d width k := by
  simp only [fourOriginalRosterWidth,RosterRest,dif_pos h]
  exact fourOriginalRosterAfter width h

/-- The exact original variable-width roster preserves the joint native
outer reference mass on every prefix, with arbitrary correlated earlier
ciphertexts carried in the single physical operator. -/
theorem nativeFourOriginalRoster_reference {jobs ambient : ℕ} (d : ℕ) (width : Fin jobs → ℕ)
    {S : Type*} [Fintype S] [DecidableEq S] (step : ℕ → RoundStep ambient)
    (pattern : ∀ k, Fin (fourOriginalRosterWidth d width k) → Bool)
    (bad : ℕ → Transcript → Fin 4 → Bool)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word (3*fourOriginalRosterWidth d width k))
    (next : Transcript → Str) (initial : Transcript) (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ Rounds d jobs) :
    (∑ h : NativePacketPauliHistory (fun j => 3*fourOriginalRosterWidth d width j) step k,
      refMass (liveReference (FourOriginalRosterWords d width k) Ω)
        (nativeFourLiveHistoryOperator (fourOriginalRosterWidth d width) step (rosterBefore width)
          (rosterAfter width) pattern bad select next initial G k hk h)) =
      refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G :=
  nativeFourLiveHistory_reference (fourOriginalRosterWidth d width) step (rosterBefore width)
    (rosterAfter width) pattern bad select next initial G Ω k hk

/-- All original leaf-pad tables are exactly the independent residual
root keys and the chronological measured key of each original job. -/
noncomputable def fourOriginalRosterKeyEquiv {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ)
    (pattern : ∀ j, Fin (width j) → Bool) :
    (∀ j : Fin jobs, Fin (4^d) → Key (width j)) ≃
      (∀ j : Fin jobs, Key (width j)) × (∀ j : Fin jobs, Fin (fourTreeNodeOrder d).length → Key (3*width j)) :=
  (Equiv.piCongrRight (fun j => fourOriginalFullKeyTape (pattern j))).trans
    { toFun := fun p => (fun j => (p j).1,fun j => (p j).2)
      invFun := fun p j => (p.1 j,p.2 j)
      left_inv := fun p => funext (fun j => Prod.eta (p j))
      right_inv := fun _ => rfl }

end QSampVerif.Distillation
