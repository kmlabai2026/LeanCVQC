import Theorems.Lem_QSampVerif_AuthenticatedRegisterReadout
import Theorems.Lem_QSampVerif_AuthenticatedPhysicalRows
import Theorems.Lem_QSampVerif_Section11HonestResources

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms TrapCode
open scoped Matrix

private abbrev BlockSize (v : ℕ) := 3 * 7 ^ v

/-- The trap permutation read in exactly the original split block indices. -/
def splitTrapPermutation {v : ℕ} (π : Equiv.Perm (Fin (BlockSize v))) : Equiv.Perm (Positions v) :=
  let e : Positions v ≃ Fin (BlockSize v) := finProdFinEquiv
  (e.trans π).trans e.symm

@[simp] theorem flatTrapPermutation_split {v : ℕ} (π : Equiv.Perm (Fin (BlockSize v))) :
    flatTrapPermutation (splitTrapPermutation π) = π := by
  apply Equiv.ext
  intro i
  let e : Positions v ≃ Fin (BlockSize v) := finProdFinEquiv
  change e (e.symm (π (e (e.symm i)))) = π i
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Use the exact surviving physical masks of each assigned zero root. -/
def Section11ResourceBank.initialRegisterKeys {v zeros gadgets rows : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros) : RegisterKeys v rows :=
  fun i =>
    let p := B.zeroRootKeys (assign i)
    let e : Positions v ≃ Fin (BlockSize v) := finProdFinEquiv
    ⟨p.1 ∘ e, p.2 ∘ e⟩

private theorem flatTrapReport_compunflat {v : ℕ} (x : Fin (BlockSize v) → ZMod 2) :
    flatTrapReport (x ∘ (finProdFinEquiv : Positions v ≃ Fin (BlockSize v))) = x := by
  funext i
  let e : Positions v ≃ Fin (BlockSize v) := finProdFinEquiv
  change x (e (e.symm i)) = x i
  rw [e.apply_symm_apply]

theorem Section11ResourceBank.initialRegisterKeys_physical {v zeros gadgets rows physical : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros)
    (locate : Fin rows × Fin (BlockSize v) ≃ Fin physical) :
    physicalRegisterKey locate (B.initialRegisterKeys assign) = selectedTrapRowKey locate assign B.zeroRootKeys := by
  funext j
  unfold physicalRegisterKey Section11ResourceBank.initialRegisterKeys selectedTrapRowKey
  simp only [Function.Embedding.refl_apply, flatTrapReport_compunflat]

private theorem physicalRegisterEncoding_zero {v rows physical : ℕ}
    (locate : Fin rows × Fin (BlockSize v) ≃ Fin physical) (π : Equiv.Perm (Positions v)) :
    physicalRegisterEncoding locate π *ᵥ zeroState rows = selectedTrapZeroInput locate (flatTrapPermutation π) := by
  funext x
  rw [selectedTrapZeroInput_encoded]
  rfl

/-- The actual selected output of the honest resource bank initializes the
logical protocol under exactly its own surviving authentication keys. -/
theorem Section11ResourceBank.initialized_authenticated_input {v zeros gadgets rows physical : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros)
    (locate : Fin rows × Fin (BlockSize v) ≃ Fin physical) (x : Qubits physical) :
    encodeRegister v rows (splitTrapPermutation B.π) (B.initialRegisterKeys assign)
      (fun b (_ : Unit) => zeroState rows b) (physicalRowReport locate x) () =
      ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i) := by
  have h := congrFun (encodeRegister_physical_rows locate (splitTrapPermutation B.π) (B.initialRegisterKeys assign)
    (fun b (_ : Unit) => zeroState rows b) ()) x
  rw [B.initialRegisterKeys_physical assign locate, physicalRegisterEncoding_zero, flatTrapPermutation_split] at h
  exact h.trans (B.initialized_input locate assign x)

private theorem logicalFold_real {rows : ℕ} (gs : List (RealInstr rows)) (ψ : Qubits rows → ℝ) :
    gs.foldl (fun f g => logicalInstruction g f) (fun b (_ : Unit) => (ψ b : ℂ)) =
      fun b (_ : Unit) => (gs.foldl (fun f g => g.apply f) ψ b : ℂ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have h : logicalInstruction g (fun b (_ : Unit) => (ψ b : ℂ)) =
        fun b (_ : Unit) => (g.apply ψ b : ℂ) :=
      funext fun b => funext fun r => logicalInstruction_real g (fun y (_ : Unit) => ψ y) b r
    rw [h, ih]

/-- Once the actual witnesses for the scheduled H and CCZ uses are installed,
the jointly initialized trial has the exact real target Born law for every
decoded output. In particular this instantiates H with its actual instrument
and derives the common chronological law independently of the choice of
original leaf keys, private layout and output restriction. -/
theorem Section11ResourceBank.honest_decoded_target {v zeros gadgets rows : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros)
    {gs : List (RealInstr rows)}
    (P : HonestAuthenticatedSchedule v rows Unit (splitTrapPermutation B.π) gs)
    (b : Qubits rows) :
    P.decodedMass (B.initialRegisterKeys assign) (fun x (_ : Unit) => zeroState rows x) b () =
      (RealInstr.run gs (fun _ => false) b) ^ 2 := by
  rw [P.decodedMass_eq]
  have hInput : (fun x (_ : Unit) => zeroState rows x) =
      (fun x (_ : Unit) => ((if x = (fun _ => false) then 1 else 0 : ℝ) : ℂ)) := by
    funext x r
    by_cases h : x = (fun _ => false) <;> simp [zeroState, h]
  rw [hInput, logicalFold_real]
  simp [RealInstr.run, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end QSampVerif
