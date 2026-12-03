import Theorems.Lem_QSampVerif_TriorthogonalMagicSubstitution

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif.TrapCode

open QAlgorithms CCZInjection TriorthogonalCCZ

/-- A supplied three-block physical resource at each native CCZ location.
The actual H resources are supplied by the keyed gate specification. -/
abbrev GateMagicColumn (v : ℕ) {n : ℕ} : RealInstr n → Type
  | .h _ => Unit
  | .ccz _ _ _ => RegisterBasis v 3 → ℂ

abbrev NativeMagicColumns (v : ℕ) {n : ℕ} : List (RealInstr n) → Type
  | [] => Unit
  | g :: gs => GateMagicColumn v g × NativeMagicColumns v gs

private abbrev GateMagicWeight {n : ℕ} : RealInstr n → Type
  | .h _ => Unit
  | .ccz _ _ _ => ℂ

abbrev NativeMagicWeights {n : ℕ} : List (RealInstr n) → Type
  | [] => Unit
  | g :: gs => GateMagicWeight g × NativeMagicWeights gs

private def gateMagicWeight {n : ℕ} : (g : RealInstr n) → GateMagicWeight g → ℂ
  | .h _, _ => 1
  | .ccz _ _ _, z => z

/-- The product of all supplied CCZ resource amplitudes in instruction order. -/
def nativeMagicWeight {n : ℕ} : (gs : List (RealInstr n)) → NativeMagicWeights gs → ℂ
  | [], _ => 1
  | g :: gs, zs => gateMagicWeight g zs.1 * nativeMagicWeight gs zs.2

/-- The original magic input key slots of a native CCZ gate are untouched
when it loads the three live data keys. -/
theorem loadNativeUseKeys_magic {v : ℕ} (resource : NativeUseKeys v) (key : RegisterKeys v 3) :
    activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource key) ∘ Fin.castAdd 3 =
      resource ∘ useWire ∘ Fin.castAdd 3 := by
  funext i
  fin_cases i <;> rfl

noncomputable def HonestGateResources.idealMagic {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    {g : RealInstr n} → HonestGateResources v n g → GateMagicColumn v g
  | _, .hadamard _ _ _ => ()
  | _, .ccz _ _ _ _ _ _ _ _ _ pads => authenticatedMagicColumn π (pads ∘ useWire ∘ Fin.castAdd 3)

private noncomputable def HonestGateResources.scaledMagic {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    {g : RealInstr n} → HonestGateResources v n g → GateMagicWeight g → GateMagicColumn v g
  | _, .hadamard _ _ _, _ => ()
  | _, S@(.ccz _ _ _ _ _ _ _ _ _ _), w => w • S.idealMagic π

/-- Put the rescaled supplied resources at the corresponding native CCZ sites. -/
noncomputable def HonestCircuitResources.scaledMagic {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    {gs : List (RealInstr n)} → HonestCircuitResources v n gs → NativeMagicWeights gs → NativeMagicColumns v gs
  | _, .nil, _ => ()
  | _, .cons S Ss, zs => (S.scaledMagic π zs.1,Ss.scaledMagic π zs.2)

private abbrev Cipher (v n : ℕ) (Ref : Type*) := RegisterBasis v n → Ref → ℂ

private noncomputable def placedSuppliedMagic {Ref : Type*} {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (resource : NativeUseKeys v) (k : RegisterKeys v n)
    (raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v)) (magic : RegisterBasis v 3 → ℂ)
    (f : Cipher v n Ref) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  physicalNativeCCZWithMagic split tr π aux resource (k ∘ select) raw magic
    (fun b (ar : (OutsideSelection select → Report v) × Ref) =>
      f ((selectedRegister select (Report v)).symm (b,ar.1)) ar.2)
    (a ∘ select) ((fun j : OutsideSelection select => a j.1),r)

/-- The actual gate operation with a supplied ciphertext column replacing
the standard source at CCZ's three resource addresses. -/
noncomputable def HonestGateResources.suppliedPhysical {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    {g : RealInstr n} → HonestGateResources v n g → GateMagicColumn v g → RegisterKeys v n →
      InstructionReport v g → Cipher v n Ref → Cipher v n Ref
  | _, S@(.hadamard _ _ _), _, k, raw, f => (S.step π).physical k raw f
  | _, .ccz a b c ab ac bc split tr aux pads, magic, k, raw, f =>
    placedSuppliedMagic (cczAddresses a b c ab ac bc) π split tr aux pads k raw magic f

private theorem placedSuppliedMagic_scale {Ref : Type*} {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (pads : NativeUseKeys v) (k : RegisterKeys v n)
    (raw : UseRawRecord v × (Fin 3 → Fin 2 → Report v)) (w t : ℂ) (f : Cipher v n Ref) :
    placedSuppliedMagic select π split tr aux pads k raw
      (w • authenticatedMagicColumn π (pads ∘ useWire ∘ Fin.castAdd 3)) (t • f) =
      (t * w) • (honestNativeCCZAt select split tr π aux pads).physical k raw f := by
  let L := physicalNativeCCZWithMagic (Ref := (OutsideSelection select → Report v) × Ref)
    split tr π aux pads (k ∘ select) raw
  let data (b : RegisterBasis v 3) (ar : (OutsideSelection select → Report v) × Ref) :=
    f ((selectedRegister select (Report v)).symm (b,ar.1)) ar.2
  let V := physicalNativeCCZ_fromMagic split tr π aux pads (k ∘ select) raw data
  let magic := authenticatedMagicColumn π (pads ∘ useWire ∘ Fin.castAdd 3)
  have hs : L (w • magic) data = w • L magic data := V.map_smul w magic
  have hM := physicalNativeCCZWithMagic_ideal (Ref := (OutsideSelection select → Report v) × Ref)
    split tr π aux pads (k ∘ select) raw
  rw [loadNativeUseKeys_magic] at hM
  change L magic = _ at hM
  funext a r
  let atRef := ((fun j : OutsideSelection select => a j.1),r)
  change L (w • magic) (t • data) (a ∘ select) atRef =
    (t * w) * ((honestNativeCCZStep split tr π aux pads).physical (k ∘ select) raw data) (a ∘ select) atRef
  rw [map_smul, hs, hM, smul_smul]
  rfl

private theorem suppliedPhysical_scale {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    {g : RealInstr n} (S : HonestGateResources v n g) (w : GateMagicWeight g)
    (k : RegisterKeys v n) (raw : InstructionReport v g) (t : ℂ) (f : Cipher v n Ref) :
    S.suppliedPhysical π (S.scaledMagic π w) k raw (t • f) =
      (t * gateMagicWeight g w) • (S.step π).physical k raw f := by
  cases S with
  | hadamard i p q => simp only [HonestGateResources.suppliedPhysical, map_smul, gateMagicWeight, mul_one]
  | ccz a b c ab ac bc split tr aux pads =>
    exact placedSuppliedMagic_scale (cczAddresses a b c ab ac bc) π split tr aux pads k raw w t f

/-- Literal execution with physical resource columns loaded individually.
The exact original reports still determine all checks and key updates. -/
noncomputable def HonestCircuitResources.runSupplied {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    {gs : List (RealInstr n)} → HonestCircuitResources v n gs → NativeMagicColumns v gs →
      InstructionRecords v gs → RegisterKeys v n → Cipher v n Ref → Option (RegisterKeys v n × Cipher v n Ref)
  | _, .nil, _, _, k, f => some (k,f)
  | _, .cons S Ss, magic, raw, k, f =>
    match (S.step (Ref := Ref) π).update k raw.1 with
    | none => none
    | some next => Ss.runSupplied π magic.2 raw.2 next (S.suppliedPhysical π magic.1 k raw.1 f)

/-- When each supplied resource is a scalar multiple of the expected
physical ciphertext, its branch weight follows through every native gate
with that exact coefficient. -/
theorem HonestCircuitResources.runSupplied_scale {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    {gs : List (RealInstr n)} (P : HonestCircuitResources v n gs) (w : NativeMagicWeights gs)
    (raw : InstructionRecords v gs) (k : RegisterKeys v n) (c : ℂ) (f : Cipher v n Ref) :
    P.runSupplied π (P.scaledMagic π w) raw k (c • f) =
      ((P.schedule π).runPhysical raw k f).map (fun out => (out.1, (c * nativeMagicWeight gs w) • out.2)) := by
  induction P generalizing k c f with
  | nil => simp [HonestCircuitResources.runSupplied, HonestCircuitResources.schedule,
      HonestAuthenticatedSchedule.runPhysical, nativeMagicWeight]
  | @cons g gs S Ss ih =>
    simp only [HonestCircuitResources.schedule, HonestCircuitResources.scaledMagic,
      HonestCircuitResources.runSupplied, HonestAuthenticatedSchedule.runPhysical, nativeMagicWeight]
    cases he : (S.step (Ref := Ref) π).update k raw.1 with
    | none => rfl
    | some next =>
      dsimp only
      rw [suppliedPhysical_scale, ih, mul_assoc]

end QSampVerif.TrapCode
