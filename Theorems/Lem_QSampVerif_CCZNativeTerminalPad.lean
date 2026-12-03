import Theorems.Lem_QSampVerif_CCZNativeClearFrames
import Theorems.Lem_QSampVerif_CCZLoadedPadIdentification
import Theorems.Lem_QSampVerif_CCZNativeLayerReplay

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev RetainedPads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev RetiredPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev RetainedBank (v : ℕ) := Fin 14 × Fin 3 → Report v
private abbrev RetiredBank (v : ℕ) := Fin 14 × Fin 6 → Report v

/-- The final fourteen invocation registers, flattened into separate
retained and retired ciphertext packet banks. -/
def nativeUseLayerTerminalBankEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    NativeUseLayerRegister v split tr (14*10) Ref ≃ RetainedBank v × (RetiredBank v × Ref) :=
  (nativeUseLayerTerminalEquiv v split tr Ref).trans
    ((((Equiv.curry (Fin 14) (Fin 3) (Report v)).symm.prodCongr
      (Equiv.curry (Fin 14) (Fin 6) (Report v)).symm).prodCongr (Equiv.refl Ref)).trans
      (Equiv.prodAssoc _ _ _))

/-- Use the literal retired packet order, with the two lower endpoints of
one controlled CNOT occupying adjacent indices. -/
def nativeUseRetiredPacketPad (v : ℕ) (d : RetiredPads v) (i : Fin 14 × Fin 6) :
    Pad (Positions v) :=
  let track : Fin 3 × Fin 2 := finProdFinEquiv.symm i.2
  padComponents (Positions v) (d i.1 track.1 track.2)

/-- The terminal physical pad acts independently on the retained and retired
packet banks. Each may remain entangled with every other packet and workspace. -/
noncomputable def nativeUseLayerTerminalPadMatrix {Ref : Type*} [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (l : RetainedPads v) (d : RetiredPads v) :
    Matrix (NativeUseLayerRegister v split tr (14*10) Ref)
      (NativeUseLayerRegister v split tr (14*10) Ref) ℂ :=
  let A := packetBankPadMatrix π (fun i : Fin 14 × Fin 3 => padComponents (Positions v) (l i.1 i.2))
  let B := packetBankPadMatrix π (nativeUseRetiredPacketPad v d)
  let E := nativeUseLayerTerminalBankEquiv v split tr Ref
  (A ⊗ₖ (B ⊗ₖ (1 : Matrix Ref Ref ℂ))).submatrix E E

/-- The independently sampled terminal retained pads are exactly the
physical pads on the three final data packets at each invocation. -/
theorem originalUseSuffixPadEquiv_retained_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) (i : Fin 14) (j : Fin 3) :
    padComponents (Positions v) ((originalUseSuffixPadEquiv split tr π b p).1 i j) =
      useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
        (useWire (j.castAdd 3)) :=
  useKeyTables_live split tr π (b i).1 (b i).2.1 (b i).2.2 (p i).1 j

/-- The independently sampled terminal discarded pads are exactly the
physical pads attached to the two lower outputs of each controlled group. -/
theorem originalUseSuffixPadEquiv_retired_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) (i : Fin 14) (g : Fin 3) (j : Fin 2) :
    padComponents (Positions v) ((originalUseSuffixPadEquiv split tr π b p).2.2 i g j) =
      useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
        (useControlledEndpoint g (tr.symm (true,j))) := by
  let K := padComponents (Positions v)
  let Q := useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
  change K (K.symm (Q (useControlledEndpoint g (tr.symm (true,j))))) = _
  exact K.apply_symm_apply _

private abbrev WordAt (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- Natural-indexed form of the actual decoded clear circuit. Only its
first 140 entries occur in the complete native replay. -/
noncomputable def nativeUseLayerDecodedPrepareAt {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : ℕ) :
    Matrix (WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ :=
  if hk : k < 14*10 then nativeUseLayerDecodedPrepare v split tr π ⟨k,hk⟩ b else 0

/-- Extend the terminal operator to the underlying path type. Only the
terminal boundary is used in the physically executed path. -/
noncomputable def nativeUseLayerTerminalPadAt {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (l : RetainedPads v) (d : RetiredPads v) (k : ℕ) :
    Matrix (NativeUseLayerRegister v split tr k Ref) (NativeUseLayerRegister v split tr k Ref) ℂ :=
  if hk : k = 14*10 then hk.symm ▸ nativeUseLayerTerminalPadMatrix v split tr π l d else 0

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Identify the original loaded ciphertext after the actual local pad
transports are supplied, using the original jointly reindexed mask tape and
the exact final retained and retired packet keys. -/
theorem nativeUseLayer_initialPad_identify {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (P : ∀ k, Matrix (NativeUseLayerRegister v split tr k Ref) (NativeUseLayerRegister v split tr k Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (h : let q := originalUseSuffixPadEquiv split tr π b p
      loadedPadTransportAlong (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
        (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
        P (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1) :
    let q := originalUseSuffixPadEquiv split tr π b p
    ∃ phase : ZMod 2, P 0 *ᵥ ψ = PauliBinary.sign phase •
      (backwardLoadedPads (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
        (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
        (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 *ᵥ ψ) := by
  let q := originalUseSuffixPadEquiv split tr π b p
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π q.1 q.2.2
  obtain ⟨phase, he⟩ := backwardLoadedPads_identify (V := V) (nativeUseLayerGroupWidth v)
    W U P terminal 0 (14*10) q.2.1
    (fun i _ hi => (nativeUseLayerPrepareAt_unitary (Ref := Ref) v split tr i (by omega)).1) h
  exact ⟨phase, by rw [he, Matrix.smul_mulVec]⟩

end QSampVerif.CCZInjection
