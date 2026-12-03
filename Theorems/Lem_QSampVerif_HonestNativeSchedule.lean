import Theorems.Lem_QSampVerif_HonestNativeCCZStep
import Theorems.Lem_QSampVerif_HonestAuthenticatedTrial

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms CCZInjection

/-- The selected fresh resources and their exact masks at one location in
the target gate list. A CCZ use records the Bell-packet and track layouts. -/
inductive HonestGateResources (v n : ℕ) : RealInstr n → Type
  | hadamard (i : Fin n) (first second : Pad (Positions v)) : HonestGateResources v n (.h i)
  | ccz (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
      (aux : UseAuxiliaryPads (Pad (Positions v))) (keys : NativeUseKeys v) :
      HonestGateResources v n (.ccz a b c)

/-- The three original physical addresses of a native CCZ instruction. -/
def cczAddresses {n : ℕ} (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Fin 3 ↪ Fin n where
  toFun := ![a,b,c]
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ab h).elim
    · exact (ac h).elim
    · exact (ab h.symm).elim
    · rfl
    · exact (bc h).elim
    · exact (ac h.symm).elim
    · exact (bc h.symm).elim
    · rfl

/-- Instantiate the honest physical gadget with the supplied initializer
and known keys, on the exact gate addresses from the specification. -/
noncomputable def HonestGateResources.step {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    {g : RealInstr n} → HonestGateResources v n g → HonestAuthenticatedStep v n Ref π g
  | _, .hadamard i first second => honestHadamardStep v n π i first second
  | _, .ccz a b c ab ac bc split tracks aux keys =>
    honestNativeCCZAt (cczAddresses a b c ab ac bc) split tracks π aux keys

/-- Separate resource specifications in chronological instruction order. -/
inductive HonestCircuitResources (v n : ℕ) : List (RealInstr n) → Type
  | nil : HonestCircuitResources v n []
  | cons {g : RealInstr n} {gs : List (RealInstr n)}
      (now : HonestGateResources v n g) (rest : HonestCircuitResources v n gs) :
      HonestCircuitResources v n (g :: gs)

noncomputable def HonestCircuitResources.schedule {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    {gs : List (RealInstr n)} → HonestCircuitResources v n gs → HonestAuthenticatedSchedule v n Ref π gs
  | _, .nil => .nil
  | _, .cons first rest => .cons (first.step π) (rest.schedule π)

end QSampVerif.TrapCode

namespace QSampVerif

open QAlgorithms TrapCode

/-- The concrete supplied-resource instrument evaluates every compilable
H/CCZ instruction chronologically, starting with the selected zero bank
and keeping the exact decoder's Born law for each final basis output. -/
theorem Section11ResourceBank.honest_native_decoded_target {v zeros gadgets rows : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros)
    {gs : List (RealInstr rows)} (supply : HonestCircuitResources v rows gs) (b : Qubits rows) :
    (supply.schedule (splitTrapPermutation B.π)).decodedMass (B.initialRegisterKeys assign)
      (fun x (_ : Unit) => zeroState rows x) b () =
      (RealInstr.run gs (fun _ => false) b) ^ 2 :=
  QSampVerif.Section11ResourceBank.honest_decoded_target B assign
    (supply.schedule (splitTrapPermutation B.π)) b

end QSampVerif
