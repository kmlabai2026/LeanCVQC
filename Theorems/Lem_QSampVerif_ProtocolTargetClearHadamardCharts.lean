import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedHadamard
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalHadamardRows

set_option autoImplicit false
set_option maxHeartbeats 3050000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Open the original Hadamard pair with the arbitrary live column
and all unchanged future and retired registers. -/
theorem targetClearLoadedHadamard_open {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (orders : ℕ → Fin 3 → Bool) (i : Fin (Last lam C)) (wire : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ψ : TargetGateLivePast v lam C R i → ℂ) (x : TargetGateBoundaryBasis v lam C R i) :
    let s := targetGateHadamardInput R i wire hGate x
    targetClearLoadedGate orders i ψ x =
      (targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) s.2.2.1 * ψ (s.2.1,s.2.2.2)) *
        encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ s.1.1 s.1.2 := by
  intro s
  let z := targetGateBoundaryOpen R i x
  let H := cast (targetGateFresh_hadamard v i wire hGate) z.2.1
  have h := targetClearLoadedGate_open R orders i ψ x
  change _ = (targetClearGateFresh v lam C orders i z.2.1 *
    targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) z.2.2.1) * ψ (z.1,z.2.2.2) at h
  rw [targetClearGateFresh_hadamard orders i wire hGate] at h
  change targetClearLoadedGate orders i ψ x =
    (targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) z.2.2.1 * ψ (z.1,z.2.2.2)) *
      encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ H.1 H.2
  rw [h]
  ac_rfl

/-- The decoded H row closes the original whole-gate chart while
leaving its future-bank amplitude unchanged. -/
theorem targetClearLoadedHadamard_close {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (π : Equiv.Perm (Positions v)) (orders : ℕ → Fin 3 → Bool) (i : Fin (Last lam C))
    (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (b : BellLabel) (w : HWord v)
    (ψ : TargetGateLivePast v lam C R i → ℂ) (x : TargetGateBoundaryBasis v lam C R (i.val+1)) :
    let Ref := TargetGateOutside v lam C R i
    let future := targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1))
    let input (r : RegisterBasis v (Width lam C) × Ref) := future r.2.1 * ψ (r.1,r.2.2)
    targetClearLoadedHadamardRow v (Width lam C) π wire b w input
      ((targetGateHadamardOutput R i wire hGate).symm x) =
      targetClearLoadedGate orders (i.val+1) (targetClearLoadedHadamardGateBranch π i wire hGate b w ψ) x := by
  intro Ref future input
  change targetClearLoadedHadamardRow v (Width lam C) π wire b w input (x.1,x.2.1,x.2.2.2) =
    future x.2.1 * targetClearLoadedHadamardRow v (Width lam C) π wire b w ψ (x.1,x.2.2.2)
  exact targetClearLoadedHadamardRow_mulRef (R := TargetGateOutside v lam C R i)
    (S := targetGatePastBasis v lam C R i) v (Width lam C) π wire b w Prod.snd (future ∘ Prod.fst) ψ
      x.1 (x.2.1,x.2.2.2)

/-- The absolute native H matrix gives the same decoded row on any
physical input amplitude with its untouched original reference. -/
theorem targetChronologicalHadamard_arbitraryRow {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (selected : Fin (Last lam C) → Fin 3 → Bool)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ψ : RegisterBasis v (Width lam C) × TargetGateOutside v lam C R i → ℂ) (w : HWord v) :
    let k := targetReadGateStart lam C i.val
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let beginChart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let endChart : B (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
      Equiv.cast ((congrArg B (targetChronologicalHadamardSucc i wire hGate).symm).trans
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt))
    let input := beginChart.trans (targetGateHadamardInput R i wire hGate)
    let result := endChart.trans (targetGateHadamardOutput R i wire hGate).symm
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let loaded (s : LoadedHadamardBasis v (Width lam C) (TargetGateOutside v lam C R i)) :=
      ψ s.2 * encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ s.1.1 s.1.2
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b)) k
    (fun z => (U *ᵥ (loaded ∘ input)) (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,z)) =
      targetClearLoadedHadamardRow v (Width lam C) π wire (b.hadamard i) w ψ ∘ result := by
  intro k B beginChart endChart input result width loaded U
  let r := TargetChronologicalRead.hadamard i wire hGate
  rw [show U = r.prepare R hOut split tracks selected (some (π,b)) from
    targetChronologicalPrepare_on R hOut split tracks selected (some (π,b)) r]
  let Ref := TargetGateOutside v lam C R i
  let P := preparePhysicalBellRead v 1 π (loadedHadamardPreparation v (Width lam C) wire Ref)
  let F := targetClearHadamardFrame v (Width lam C) wire (b.hadamard i) ⊗ₖ (1 : Matrix Ref Ref ℂ)
  let M := ((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ Fᴴ) * P
  change (fun z => (targetWindowMatrixMove width input result M *ᵥ (loaded ∘ input))
      (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,z)) = _
  rw [targetWindowMatrixMove_row]
  have hInput : (loaded ∘ input) ∘ input.symm = loaded := by
    funext x
    exact congrArg loaded (input.apply_symm_apply x)
  rw [hInput]
  have hRow : (fun z => (M *ᵥ loaded) (w,z)) =
      targetClearLoadedHadamardRow v (Width lam C) π wire (b.hadamard i) w ψ := by
    unfold M
    rw [← Matrix.mulVec_mulVec,nativePacket_row_tensor]
    simp only [F,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
    rfl
  exact congrArg (· ∘ result) hRow

end QSampVerif
