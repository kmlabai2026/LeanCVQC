import Theorems.Lem_QSampVerif_CCZNativeBoundaryKeys

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose

private theorem useCNOT_at_fresh_H {v : ℕ} (a d : Fin 6) (h : a ≠ d)
    (key : NativeUseKeys v) (g : Fin 4) :
    useCNOTKeys a d h key (useHadamardEndpoint g) = key (useHadamardEndpoint g) :=
  useCNOTKeys_away a d h key _ (by simp [useWire,useHadamardEndpoint]) (by simp [useWire,useHadamardEndpoint])

private theorem useH_at_fresh_H {v : ℕ} (π : Equiv.Perm (Positions v)) (a : Fin 6)
    (g h : Fin 4) (hne : h ≠ g) (b : BellLabel) (key : NativeUseKeys v) :
    useHKeys π a g b key (useHadamardEndpoint h) = key (useHadamardEndpoint h) :=
  useHKeys_away π a g b key _ (by simp [useWire,useHadamardEndpoint]) (by simp [useHadamardEndpoint,hne])

private theorem useControlled_at_fresh_H {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (c : Fin 3) (a d : Fin 6) (b : Bool) (lab : Fin 8 → BellLabel)
    (key : NativeUseKeys v) (g : Fin 4) :
    useControlledCNOTKeys split tr π c a d b lab key (useHadamardEndpoint g) =
      key (useHadamardEndpoint g) :=
  useControlledCNOTKeys_away split tr π c a d b lab key _
    (by simp [useWire,useHadamardEndpoint]) (by simp [useWire,useHadamardEndpoint])
    (fun _ => by simp [useControlledEndpoint,useHadamardEndpoint])

private theorem usePauli_at_fresh_H {v : ℕ} (π : Equiv.Perm (Positions v)) (a : Fin 6)
    (x z : Bool) (key : NativeUseKeys v) (g : Fin 4) :
    usePauliKeys π a x z key (useHadamardEndpoint g) = key (useHadamardEndpoint g) :=
  usePauliKeys_away π a x z key _ (by simp [useWire,useHadamardEndpoint])

/-- The right endpoint for each Hadamard is still carrying its original pad
immediately before the invocation consuming its left partner. -/
theorem nativeUsePreGroupKeys_freshHadamard {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v) (g : Fin 4) :
    nativeUsePreGroupKeys split tr π b key (.hadamard g) (useHadamardEndpoint g) =
      key (useHadamardEndpoint g) := by
  fin_cases g <;>
    simp (config := {decide := true}) [nativeUsePreGroupKeys, NativeUseGroup.keyStage, useKeyStages,
      useCNOT_at_fresh_H, useH_at_fresh_H, useControlled_at_fresh_H, usePauli_at_fresh_H]

private theorem useCNOT_at_fresh_controlled {v : ℕ} (a d : Fin 6) (h : a ≠ d)
    (key : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    useCNOTKeys a d h key (useControlledEndpoint c j) = key (useControlledEndpoint c j) :=
  useCNOTKeys_away a d h key _ (by simp [useWire,useControlledEndpoint]) (by simp [useWire,useControlledEndpoint])

private theorem useH_at_fresh_controlled {v : ℕ} (π : Equiv.Perm (Positions v)) (a : Fin 6)
    (g : Fin 4) (b : BellLabel) (key : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    useHKeys π a g b key (useControlledEndpoint c j) = key (useControlledEndpoint c j) :=
  useHKeys_away π a g b key _ (by simp [useWire,useControlledEndpoint])
    (by simp [useHadamardEndpoint,useControlledEndpoint])

private theorem useControlled_at_fresh_controlled {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (c d : Fin 3) (hne : d ≠ c) (a e : Fin 6) (b : Bool) (lab : Fin 8 → BellLabel)
    (key : NativeUseKeys v) (j : Fin 4) :
    useControlledCNOTKeys split tr π c a e b lab key (useControlledEndpoint d j) =
      key (useControlledEndpoint d j) :=
  useControlledCNOTKeys_away split tr π c a e b lab key _
    (by simp [useWire,useControlledEndpoint]) (by simp [useWire,useControlledEndpoint])
    (fun _ => by simp [useControlledEndpoint,hne])

private theorem usePauli_at_fresh_controlled {v : ℕ} (π : Equiv.Perm (Positions v)) (a : Fin 6)
    (x z : Bool) (key : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    usePauliKeys π a x z key (useControlledEndpoint c j) = key (useControlledEndpoint c j) :=
  usePauliKeys_away π a x z key _ (by simp [useWire,useControlledEndpoint])

/-- All four outputs of each unopened controlled gadget retain their
original endpoint pads until the group's measured inputs are processed. -/
theorem nativeUsePreGroupKeys_freshControlled {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    nativeUsePreGroupKeys split tr π b key (.controlled c) (useControlledEndpoint c j) =
      key (useControlledEndpoint c j) := by
  fin_cases c <;>
    simp (config := {decide := true}) [nativeUsePreGroupKeys, NativeUseGroup.keyStage, useKeyStages,
      useCNOT_at_fresh_controlled, useH_at_fresh_controlled, useControlled_at_fresh_controlled,
      usePauli_at_fresh_controlled]

end QSampVerif.CCZInjection
