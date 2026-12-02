import Theorems.Lem_QSampVerif_CCZUseHonestChronology
import Theorems.Lem_QSampVerif_CCZUseOriginalPads
import Theorems.Lem_QSampVerif_CCZUseRecordProfile

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode

abbrev NativeUseKeys (v : ℕ) := UsePadSlot → Pad (Positions v)

/-- The first and second packets in each of the two physical Bell layers.
The active upper input keys come from the current verifier state. The lower
input and the unused halves of the Bell pairs come from the selected resource. -/
def nativeControlledReadKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : ControlledUseAuxiliaryPads (Pad (Positions v))) (k : NativeUseKeys v) (a b : Fin 6) :
    (Fin 8 → Pad (Positions v)) × (Fin 8 → Pad (Positions v)) :=
  ((fun i => match split i with
    | .inl j => if (tr j).1 then aux.lowerInput (tr j).2 else k (useWire (![a,b] (tr j).2))
    | .inr j => aux.firstRight j),
  (fun i => match split i with
    | .inl j => aux.firstLeft j
    | .inr j => aux.secondLeft j))

/-- Decode an original controlled-CNOT report using all sixteen actual packets
in measurement order. The internally discarded lower words do not enter. -/
noncomputable def decodeNativeControlledCNOT {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : ControlledUseAuxiliaryPads (Pad (Positions v))) (k : NativeUseKeys v) (a b : Fin 6)
    (raw : Fin 8 → BellRecord v) : Option (Fin 8 → BellLabel) :=
  let p := nativeControlledReadKeys split tr aux k a b
  decodeBellPairs v 8 π p.1 p.2 raw

/-- Follow the actual Figure 10 report order with fixed original input keys and
selected resource-key tables. Each read removes the pad it encounters, applies
both strict trap and code checks, then updates the keys used by later rounds. -/
noncomputable def decodeNativeUse {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) (raw : UseRawRecord v) :
    Option UseDecodedRecord := do
  let k2 := useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) initial)
  let h0 ← decodeBell v π (k2 (useWire 5)) (aux.1 0) (raw.1 0)
  let k3 := useHKeys π 5 0 h0 k2
  let k4 := useCNOTKeys 5 2 (by decide) k3
  let u ← decodeRawX (strictDecX (Steane.checks v)) π (k4 (useWire 5)) (raw.2.2 0)
  let h1 ← decodeBell v π (k4 (useWire 1)) (aux.1 1) (raw.1 1)
  let k5 := useHKeys π 1 1 h1 k4
  let c0 ← decodeNativeControlledCNOT split tr π (aux.2 0) k5 0 1 (raw.2.1 0)
  let k6 := useControlledCNOTKeys split tr π 0 0 1 u c0 k5
  let h2 ← decodeBell v π (k6 (useWire 1)) (aux.1 2) (raw.1 2)
  let k7 := useHKeys π 1 2 h2 k6
  let k8 := usePauliKeys π 2 false u k7
  let wB ← decodeRawZ (strictDecZ (Steane.checks v)) π (k8 (useWire 4)) (raw.2.2 1)
  let c1 ← decodeNativeControlledCNOT split tr π (aux.2 1) k8 0 2 (raw.2.1 1)
  let k9 := useControlledCNOTKeys split tr π 1 0 2 wB c1 k8
  let k10 := usePauliKeys π 1 wB false k9
  let wA ← decodeRawZ (strictDecZ (Steane.checks v)) π (k10 (useWire 3)) (raw.2.2 2)
  let c2 ← decodeNativeControlledCNOT split tr π (aux.2 2) k10 1 2 (raw.2.1 2)
  let k11 := useControlledCNOTKeys split tr π 2 1 2 wA c2 k10
  let k12 := usePauliKeys π 0 wA false k11
  let h3 ← decodeBell v π (k12 (useWire 2)) (aux.1 3) (raw.1 3)
  return (![h0,h1,h2,h3], ![c0,c1,c2], (u,wB,wA))

/-- The exact survivor-key update after all original reads, in the original
logical data order. The returned three keys index only genuine output wires. -/
noncomputable def updateNativeUseKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (initial : NativeUseKeys v) (raw : UseRawRecord v) :
    Option (Fin 3 → Pad (Positions v)) :=
  (decodeNativeUse split tr π aux initial raw).map (fun b i =>
    useKeyTrajectory split tr π b.1 b.2.1 b.2.2 initial (useWire (Fin.castLE (by decide) i)))

end QSampVerif.CCZInjection
