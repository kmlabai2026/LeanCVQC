import Theorems.Lem_QSampVerif_HonestNativeSchedule
import Theorems.Lem_QSampVerif_TriorthogonalCoordinateMarginal

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Matrix

/-- Index the fourteen distinct triples across the three outer-code blocks. -/
def transversalAddress (i : Fin 14) (r : Fin 3) : Fin 42 :=
  finProdFinEquiv (r,i)

private theorem transversalAddress_injective (i : Fin 14) : Function.Injective (transversalAddress i) := by
  intro a b e
  exact congrArg Prod.fst (finProdFinEquiv.injective e)

/-- The native CCZ call at outer-code coordinate `i`. -/
def transversalCCZInstruction (i : Fin 14) : RealInstr 42 :=
  .ccz (transversalAddress i 0) (transversalAddress i 1) (transversalAddress i 2)

/-- Native injection once at each of the fourteen physical coordinates, in
the order given by the Section 10 verifier. -/
def transversalCCZInstructions : List (RealInstr 42) :=
  (List.finRange 14).map transversalCCZInstruction

/-- Interpret a literal 42-bit basis word as three binary block words in
the outer code's coordinate convention. -/
def transversalBasis (a : Qubits 42) : Blocks Physical :=
  let f r i := (PauliBinary.bitsEquiv 42).symm a (transversalAddress i r)
  (f 0, f 1, f 2)

private def coordinatePhase (p : Blocks Physical) (i : Fin 14) : ZMod 2 :=
  p.1 i * p.2.1 i * p.2.2 i

private theorem coordinate_apply {Ref : Type*} (i : Fin 14) (ψ : Qubits 42 → Ref → ℂ)
    (a : Qubits 42) (r : Ref) :
    logicalInstruction (transversalCCZInstruction i) ψ a r =
      PauliBinary.sign (coordinatePhase (transversalBasis a) i) * ψ a r := by
  change (if a (transversalAddress i 0) && a (transversalAddress i 1) && a (transversalAddress i 2)
    then -ψ a r else ψ a r) = _
  change _ = PauliBinary.sign ((if a (transversalAddress i 0) then 1 else 0) *
    (if a (transversalAddress i 1) then 1 else 0) *
    (if a (transversalAddress i 2) then 1 else 0)) * ψ a r
  cases h₀ : a (transversalAddress i 0) <;> cases h₁ : a (transversalAddress i 1) <;>
    cases h₂ : a (transversalAddress i 2) <;> simp [PauliBinary.sign,h₀,h₁,h₂]

private theorem run_coordinates {Ref : Type*} (is : List (Fin 14)) (ψ : Qubits 42 → Ref → ℂ)
    (a : Qubits 42) (r : Ref) :
    (is.map transversalCCZInstruction).foldl (fun q op => logicalInstruction op q) ψ a r =
      PauliBinary.sign ((is.map (coordinatePhase (transversalBasis a))).sum) * ψ a r := by
  induction is generalizing ψ with
  | nil => simp [PauliBinary.sign]
  | cons i is ih =>
    simp only [List.map_cons, List.foldl_cons, ih, coordinate_apply, List.sum_cons, PauliBinary.sign_add]
    ac_rfl

theorem transversalCCZInstructions_run {Ref : Type*} (ψ : Qubits 42 → Ref → ℂ)
    (a : Qubits 42) (r : Ref) :
    transversalCCZInstructions.foldl (fun q op => logicalInstruction op q) ψ a r =
      PauliBinary.sign (parity (transversalBasis a).1 (transversalBasis a).2.1 (transversalBasis a).2.2) *
        ψ a r := by
  rw [transversalCCZInstructions, run_coordinates, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

/-- The exact key and auxiliary assignment of the fourteen distinct
consumptions, with one fresh child's magic state per coordinate. -/
structure TransversalResources (v : ℕ) where
  split : Fin 14 → Fin 8 ≃ Fin 4 ⊕ Fin 4
  tracks : Fin 14 → Fin 4 ≃ Bool × Fin 2
  aux : Fin 14 → UseAuxiliaryPads (Pad (Positions v))
  pads : Fin 14 → NativeUseKeys v

private noncomputable def coordinateResources {v : ℕ} (S : TransversalResources v) (i : Fin 14) :
    HonestGateResources v 42 (transversalCCZInstruction i) :=
  .ccz _ _ _
    ((transversalAddress_injective i).ne (by decide : (0 : Fin 3) ≠ 1))
    ((transversalAddress_injective i).ne (by decide : (0 : Fin 3) ≠ 2))
    ((transversalAddress_injective i).ne (by decide : (1 : Fin 3) ≠ 2))
    (S.split i) (S.tracks i) (S.aux i) (S.pads i)

/-- Instantiate the resource assignment in the given coordinate order. -/
noncomputable def transversalResourceWord {v : ℕ} (S : TransversalResources v) :
    (is : List (Fin 14)) → HonestCircuitResources v 42 (is.map transversalCCZInstruction)
  | [] => .nil
  | i :: is => .cons (coordinateResources S i) (transversalResourceWord S is)

/-- Literal schedule of the fourteen authenticated injections. -/
noncomputable def TransversalResources.schedule {Ref : Type*} {v : ℕ} (S : TransversalResources v)
    (π : Equiv.Perm (Positions v)) : HonestAuthenticatedSchedule v 42 Ref π transversalCCZInstructions :=
  (transversalResourceWord S (List.finRange 14)).schedule π

/-- The fourteen literal physical injections on honest encoded outer
blocks perform precisely their two logical CCZ actions, preserving all
chronological records and the verifier's resulting block keys. -/
theorem authenticatedTransversalCCZ_encodeThree {Ref : Type*} {v : ℕ} (S : TransversalResources v)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42)
    (raw : InstructionRecords v transversalCCZInstructions)
    (ψ : Blocks Logical → Ref → ℂ) (α : ℂ) :
    let P : HonestAuthenticatedSchedule v 42 Ref π transversalCCZInstructions := S.schedule π
    P.runPhysical raw k (α • encodeRegister v 42 π k
      (fun a r => encodeThree ψ (transversalBasis a) r)) =
      (P.frameTrace raw k).map (fun out =>
        (out.1, (α * out.2) • encodeRegister v 42 π out.1 (fun a r =>
          encodeThree (fun l s => PauliBinary.sign (parity l.1 l.2.1 l.2.2) * ψ l s)
            (transversalBasis a) r))) := by
  dsimp only
  rw [HonestAuthenticatedSchedule.runPhysical_factor]
  have h :
      transversalCCZInstructions.foldl (fun q op => logicalInstruction op q)
        (fun a r => encodeThree ψ (transversalBasis a) r) =
        fun a r => encodeThree (fun l s => PauliBinary.sign (parity l.1 l.2.1 l.2.2) * ψ l s)
          (transversalBasis a) r := by
    funext a r
    rw [transversalCCZInstructions_run, transversal_ccz_encodeThree]
  rw [h]

end QSampVerif.TriorthogonalCCZ
