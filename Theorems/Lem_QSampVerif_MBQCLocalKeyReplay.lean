import Theorems.Lem_QSampVerif_MBQCCopyReplay

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord

def MBQCCopyChoice.isReal : MBQCCopyChoice → Bool
  | .real _ => true
  | .trap _ => false

/-- A live key is determined by the two local predecessor reports. The
earlier report contributes the previous vertex's X bit. -/
def mbqcEnteringKey (real hasPrevious hasEarlier : Bool) (current previous : Key)
    (mask report earlierMask earlierReport : Bool) : Key :=
  if hasPrevious then
    let carry := if real && hasEarlier then decodedTeleportBit earlierReport (earlierMask.toNat : ZMod 2) else 0
    let mode := if real then MBQCHorizontalMode.real 0 else .trap false
    (mbqcHorizontalResult mode (previous.1 + carry,0) current mask report).1
  else current

theorem MBQCCopyReplay.enteringKey_local (B : MBQCCopyReplay) (row column : ℕ) :
    B.enteringKey row column = mbqcEnteringKey B.choice.isReal (decide (0 < column)) (decide (1 < column))
      (B.initial row column) (B.initial row (column-1))
      (B.mask row (column-1)) (B.report row (column-1)) (B.mask row (column-2)) (B.report row (column-2)) := by
  cases column with
  | zero => rfl
  | succ prev =>
    cases prev <;> cases hChoice : B.choice <;>
      simp [enteringKey,updatedBit,mbqcEnteringKey,MBQCCopyChoice.isReal,MBQCCopyChoice.mode,mbqcHorizontalResult,
        hChoice,mbqcCZKeys,updateCZ]

def mbqcEnteringKeyBits (real hasPrevious hasEarlier : Bool) (current previous : Key)
    (mask report earlierMask earlierReport : Bool) : Qubits 15 :=
  @Fin.addCases 3 12 (fun _ => Bool) ![real,hasPrevious,hasEarlier]
    (@Fin.addCases 4 8 (fun _ => Bool) (keyBits current)
      (@Fin.addCases 4 4 (fun _ => Bool) (keyBits previous) ![mask,report,earlierMask,earlierReport]))

private def readEnteringKey (w : Qubits 15) : Str :=
  let keys (x : Fin 12) := w (Fin.natAdd 3 x)
  let previous (x : Fin 8) := keys (Fin.natAdd 4 x)
  let flags (x : Fin 4) := previous (Fin.natAdd 4 x)
  word (mbqcEnteringKey (w 0) (w 1) (w 2)
    (readKey fun j => keys (Fin.castAdd 8 j)) (readKey fun j => previous (Fin.castAdd 4 j))
    (flags 0) (flags 1) (flags 2) (flags 3))

/-- The local verifier replay has a polynomial-time finite program with the
same key representation as the initial source key table. -/
theorem mbqcEnteringKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (real hasPrevious hasEarlier : Bool) (current previous : Key) (mask report earlierMask earlierReport : Bool),
      f (List.ofFn (mbqcEnteringKeyBits real hasPrevious hasEarlier current previous mask report earlierMask earlierReport)) =
        word (mbqcEnteringKey real hasPrevious hasEarlier current previous mask report earlierMask earlierReport) := by
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime readEnteringKey
  refine ⟨f,hf,fun real hasPrevious hasEarlier current previous mask report earlierMask earlierReport => (h _).trans ?_⟩
  simp only [readEnteringKey,mbqcEnteringKeyBits,Fin.addCases_left,Fin.addCases_right,readKey_bits]
  rfl

end QSampVerif
