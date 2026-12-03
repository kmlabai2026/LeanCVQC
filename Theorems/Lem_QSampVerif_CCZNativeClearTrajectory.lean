import Theorems.Lem_QSampVerif_CCZNativeClearSteps

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

private abbrev CutWord (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- A fixed local Fourier history, in the actual ten grouped cut types. -/
abbrev NativeUseClearHistory (v : ℕ) := ∀ s : Fin 10, CutWord v s × CutWord v s

/-- A fixed refinement of every compatible hidden measurement word. -/
abbrev NativeUseClearWords (v : ℕ) := ∀ s : Fin 10, CutWord v s

/-- The actual decoded under-pad amplitude along the original grouped
chronology at fixed outer and inner histories. -/
noncomputable def nativeUseClearHistoryState {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : NativeUseClearHistory v) (w : NativeUseClearWords v)
    (ψ : NativeUseRegister v split tr 0 Ref → ℂ) :
    (s : Fin 11) → NativeUseRegister v split tr s Ref → ℂ :=
  Fin.induction (motive := fun s => NativeUseRegister v split tr s Ref → ℂ) ψ
    (fun s x => measuredWordSlice (w s + (q s).1) *ᵥ
      (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ x))

/-- The scalar product in chronological order for a complete fixed
decoded refinement. -/
noncomputable def nativeUseClearHistoryFactor (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : NativeUseClearHistory v) (w : NativeUseClearWords v) : Fin 11 → ℂ :=
  Fin.induction (motive := fun _ => ℂ) 1
    (fun s x => x * nativeUseGroupGain v split tr π b (nativeUseLayerGroup s) (q s) (w s))

/-- The whole placed native read chronology on the initialized canonical
resource state follows the ideal working program at every boundary. The
same scalar applies to all remaining coordinates of the private register. -/
theorem nativeUseClearHistoryState_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : NativeUseClearHistory v) (w : NativeUseClearWords v)
    (φ : Qubits 6 → Ref → ℂ)
    (hW : ∀ s : Fin 10, w s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s))
    (s : Fin 11) :
    nativeUseClearHistoryState v split tr π b q w (nativeUseClearBoundary v split tr b 0 φ) s =
      nativeUseClearHistoryFactor v split tr π b q w s •
        nativeUseClearBoundary v split tr b s (nativeUseGroupedLogicalTrajectory b φ s) := by
  induction s using Fin.induction with
  | zero =>
    change nativeUseClearBoundary v split tr b 0 φ = (1 : ℂ) • nativeUseClearBoundary v split tr b 0 φ
    rw [one_smul]
  | succ s ih =>
    have hstep := nativeUseClearStep v split tr π b s (nativeUseGroupedLogicalTrajectory b φ s.castSucc)
      (q s) (w s) (hW s) (hLow s)
    change measuredWordSlice (w s+(q s).1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ
        nativeUseClearHistoryState v split tr π b q w (nativeUseClearBoundary v split tr b 0 φ) s.castSucc) =
      (nativeUseClearHistoryFactor v split tr π b q w s.castSucc *
        nativeUseGroupGain v split tr π b (nativeUseLayerGroup s) (q s) (w s)) •
        nativeUseClearBoundary v split tr b s.succ
          (nativeUseGroupedLogicalStep b s (nativeUseGroupedLogicalTrajectory b φ s.castSucc))
    rw [ih, Matrix.mulVec_smul, Matrix.mulVec_smul, hstep, smul_smul]

/-- The organized canonical replay ends with the original Figure 10
logical program and three independent clear normalized lower tracks. -/
theorem nativeUseClearHistoryState_final {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (aux : UseAuxiliaryPads (Pad (Positions v)))
    (q : NativeUseClearHistory v) (w : NativeUseClearWords v)
    (φ : Qubits 6 → Ref → ℂ)
    (hW : ∀ s : Fin 10, w s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s))
    (a : RegisterBasis v 3) (lower : RegisterBasis v 6) (r : Ref) :
    nativeUseClearHistoryState v split tr π b q w (nativeUseClearBoundary v split tr b 0 φ) 10
      (a,(),lower,r) =
      nativeUseClearHistoryFactor v split tr π b q w 10 * (nativeUseClearLower v tr 3 lower *
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          ((nativeHonestUseProgram split tr π aux b.2.2).logical φ) a r) := by
  rw [nativeUseClearHistoryState_eq v split tr π b q w φ hW hLow 10, Pi.smul_apply, smul_eq_mul,
    nativeUseClearBoundary_finished, nativeUseGroupedLogicalTrajectory_final split tr π aux]

/-- The fixed low-weight physical history implements the intended CCZ on
arbitrary complex data and reference amplitudes after loading the clear
magic state. The retired tracks and the exact scalar remain explicit. -/
theorem nativeUseClearHistoryState_ccz {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (q : NativeUseClearHistory v) (w : NativeUseClearWords v)
    (φ : Qubits 3 → Ref → ℂ)
    (hW : ∀ s : Fin 10, w s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s))
    (a : RegisterBasis v 3) (lower : RegisterBasis v 6) (r : Ref) :
    let tensorMagic (y : Qubits 6) (t : Ref) := (magicState (y 0,y 1,y 2) : ℂ) * φ ![y 3,y 4,y 5] t
    nativeUseClearHistoryState v split tr π b q w (nativeUseClearBoundary v split tr b 0 tensorMagic) 10
      (a,(),lower,r) =
      (nativeUseClearHistoryFactor v split tr π b q w 10 * (branchScale : ℂ)) *
        (nativeUseClearLower v tr 3 lower * encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (logicalInstruction (.ccz 0 1 2) φ) a r) := by
  dsimp only
  rw [nativeUseClearHistoryState_final v split tr π b aux q w _ hW hLow,
    nativeHonestUseProgram_logical_ccz]
  have h := encodeRegister_mulRef v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (logicalInstruction (.ccz 0 1 2) φ) id (fun _ => (branchScale : ℂ)) a r
  change encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    ((branchScale : ℂ) • logicalInstruction (.ccz 0 1 2) φ) a r = _ at h
  simp only [id_eq] at h
  rw [h]
  ring

end QSampVerif.CCZInjection
