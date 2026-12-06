import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFreshPlacement
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAuxCipherProduct
import Theorems.Lem_QSampVerif_CCZNativeOriginalPreparedPacketProduct

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection PauliBinary
open scoped Classical Matrix

/-- The target supply factors into its original zero packets, H pairs
and complete CCZ auxiliary resources. -/
abbrev OriginalTargetFreshGroup (lam : ℕ) (C : TargetCircuit) :=
  (Fin (ambientWidth C.n (targetTicketBits lam C)) ⊕ TargetHadamardIndex lam C) ⊕ TargetCCZIndex lam C

abbrev originalTargetFreshRole {lam : ℕ} {C : TargetCircuit} : OriginalTargetFreshGroup lam C → Type
  | .inl (.inl _) => Unit
  | .inl (.inr _) => Bool
  | .inr _ => TargetCCZAuxPacket

instance {lam : ℕ} {C : TargetCircuit} :
    (g : OriginalTargetFreshGroup lam C) → Fintype (originalTargetFreshRole g)
  | .inl (.inl _) => inferInstanceAs (Fintype Unit)
  | .inl (.inr _) => inferInstanceAs (Fintype Bool)
  | .inr _ => inferInstanceAs (Fintype TargetCCZAuxPacket)

noncomputable instance {lam : ℕ} {C : TargetCircuit} :
    (g : OriginalTargetFreshGroup lam C) → DecidableEq (originalTargetFreshRole g)
  | .inl (.inl _) => inferInstanceAs (DecidableEq Unit)
  | .inl (.inr _) => inferInstanceAs (DecidableEq Bool)
  | .inr _ => inferInstanceAs (DecidableEq TargetCCZAuxPacket)

/-- Index every original target fresh pad by its prepared factor and
the endpoint in that factor, with both CNOT members kept in place. -/
def originalTargetFreshGroupEquiv (lam : ℕ) (C : TargetCircuit) :
    (Σ g : OriginalTargetFreshGroup lam C, originalTargetFreshRole g) ≃ TargetOriginalFreshPacket lam C where
  toFun
    | ⟨.inl (.inl q),_⟩ => .inl (.inl q)
    | ⟨.inl (.inr i),a⟩ => .inl (.inr (i,a))
    | ⟨.inr i,a⟩ => .inr (i,a)
  invFun
    | .inl (.inl q) => ⟨.inl (.inl q),()⟩
    | .inl (.inr (i,a)) => ⟨.inl (.inr i),a⟩
    | .inr (i,a) => ⟨.inr i,a⟩
  left_inv := by
    rintro ⟨((q|i)|i),a⟩
    · cases a
      rfl
    · rfl
    · rfl
  right_inv := by rintro ((q|⟨i,a⟩)|⟨i,a⟩) <;> rfl

noncomputable def originalTargetFreshClear {v lam : ℕ} {C : TargetCircuit}
    (order : TargetCCZIndex lam C → Fin 3 → Bool) :
    (g : OriginalTargetFreshGroup lam C) → (originalTargetFreshRole g → Report v) → ℂ
  | .inl (.inl _),a => cipherBasis v (Equiv.refl _) ⟨0,0⟩ false (a ())
  | .inl (.inr _),a => encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (a false) (a true)
  | .inr i,a => targetClearCCZAux (order i) a

theorem originalTargetFreshClear_weight {v lam : ℕ} {C : TargetCircuit}
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (g : OriginalTargetFreshGroup lam C) :
    nativePlainMass (originalTargetFreshClear (v := v) order g) = 1 := by
  rcases g with (q|i)|i
  · let E : (Unit → Report v) ≃ Report v := Equiv.funUnique Unit (Report v)
    change (∑ x : Unit → Report v, ‖cipherBasis v (Equiv.refl _) ⟨0,0⟩ false (x ())‖^2) = 1
    exact (E.sum_comp (fun a => ‖cipherBasis v (Equiv.refl _) ⟨0,0⟩ false a‖^2)).trans
      (targetZeroCipher_weight (Equiv.refl _) ⟨0,0⟩)
  · let E : (Bool → Report v) ≃ BellRecord v :=
      ⟨fun x => (x false,x true),fun x b => if b then x.2 else x.1,
        (fun x => funext fun b => by cases b <;> rfl),fun _ => rfl⟩
    change (∑ x : Bool → Report v, ‖encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩
      (x false) (x true)‖^2) = 1
    exact (E.sum_comp (fun a => ‖encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2‖^2)).trans
      (targetHadamardPair_weight (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩)
  · exact targetClearCCZAux_mass v (order i)

/-- The fresh group's physical pad produces the same original
authenticated zero, H or complete target CCZ supply column. -/
noncomputable def originalTargetFreshCipher {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (order : TargetCCZIndex lam C → Fin 3 → Bool) :
    (g : OriginalTargetFreshGroup lam C) → (originalTargetFreshRole g → Pad (Positions v)) →
      (originalTargetFreshRole g → Report v) → ℂ
  | .inl (.inl _),k,a => cipherBasis v π (k ()) false (a ())
  | .inl (.inr _),k,a => encryptedHadamardResource v π (k false) (k true) (a false) (a true)
  | .inr i,k,a => targetCipherCCZAux π (k ∘ targetCCZFreshAuxRole (order i)) (a ∘ targetCCZFreshAuxRole (order i))

theorem originalTargetFreshClear_pad {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (g : OriginalTargetFreshGroup lam C) :
    ∀ (k : originalTargetFreshRole g → Pad (Positions v)) (x : originalTargetFreshRole g → Report v),
      (packetBankPadMatrix π k *ᵥ originalTargetFreshClear order g) x =
        originalTargetFreshCipher π order g k x := by
  rcases g with (q|i)|i
  · intro k x
    rw [packetBankPadMatrix_mulVec]
    change (∏ r : Unit, sign ((k r).z ⬝ᵥ (x r + (k r).x))) *
      cipherBasis v (Equiv.refl _) ⟨0,0⟩ false (rawZIndex π (k ()) (x ())) = _
    rw [Fintype.prod_unique]
    exact (targetCipherBasis_factor π (k ()) false (x ())).symm
  · intro k x
    rw [packetBankPadMatrix_mulVec]
    change (∏ r : Bool, sign ((k r).z ⬝ᵥ (x r + (k r).x))) *
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩
        (rawZIndex π (k false) (x false)) (rawZIndex π (k true) (x true)) = _
    rw [Fintype.prod_bool,mul_comm (sign ((k true).z ⬝ᵥ (x true+(k true).x)))]
    exact (targetHadamardCipher_factor π (k false) (k true) (x false) (x true)).symm
  · exact targetClearCCZAux_padProduct π (order i)

end QSampVerif
