import Theorems.Lem_QSampVerif_PadDowngrade

set_option autoImplicit false

namespace QSampVerif.MBQCPadWord

open QAlgorithms

abbrev Key := ZMod 2 × ZMod 8

def phaseBits (t : ZMod 8) : Qubits 3 := (bitsEquivFin 3).symm ((ZMod.finEquiv 8).symm t)

def readPhase (b : Qubits 3) : ZMod 8 := ZMod.finEquiv 8 (bitsEquivFin 3 b)

@[simp] theorem readPhase_bits (t : ZMod 8) : readPhase (phaseBits t) = t := by
  simp [readPhase,phaseBits]

def keyBits (k : Key) : Qubits 4 := Fin.cons (decide (k.1 = 1)) (phaseBits k.2)

def readKey (b : Qubits 4) : Key := ((b 0).toNat,readPhase (Fin.tail b))

@[simp] theorem readKey_bits (k : Key) : readKey (keyBits k) = k := by
  obtain ⟨x,t⟩ := k
  have hx : ∀ a : ZMod 2, ((decide (a = 1)).toNat : ZMod 2) = a := by decide
  change (((decide (x = 1)).toNat : ZMod 2), readPhase (Fin.tail (keyBits (x,t)))) = (x,t)
  rw [hx]
  simp [keyBits]

def word (k : Key) : List Bool := List.ofFn (keyBits k)

@[simp] theorem length_word (k : Key) : (word k).length = 4 := List.length_ofFn

end QSampVerif.MBQCPadWord
