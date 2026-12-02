import Theorems.Lem_QSampVerif_CCZUseActiveKeys
import Theorems.Lem_QSampVerif_HonestAuthenticatedSchedule

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose PauliBinary
open scoped Matrix

abbrev UseCipher (v n : ℕ) (Ref : Type*) := RegisterBasis v n → Ref → ℂ
abbrev UsePlain (n : ℕ) (Ref : Type*) := Qubits n → Ref → ℂ

/-- One physical step with exact current-prefix encoding and verifier update.
The state dimension decreases only on literal trailing-block readout. -/
structure HonestUseStage (v : ℕ) (Ref : Type*) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    {n m : ℕ} (hn : n ≤ 6) (hm : m ≤ 6) (op : NativeUseInstruction) where
  logical : UsePlain n Ref → UsePlain m Ref
  physical : NativeUseKeys v → UseInstructionBranch v op → UseCipher v n Ref →ₗ[ℂ] UseCipher v m Ref
  factor : ∀ key raw next coeff, op.branchFactor split tr π aux reports key raw = some (next,coeff) →
    ∀ f, physical key raw (encodeRegister v n π (activeUseKeys hn key) f) =
      coeff • encodeRegister v m π (activeUseKeys hm next) (logical f)

noncomputable def cnotUseStage {Ref : Type*} {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (a b : Fin n) (hab : a ≠ b) :
    HonestUseStage v Ref split tr π aux reports hn hn (.cnot (Fin.castLE hn a) (Fin.castLE hn b)
      (fun e => hab (Fin.ext (congrArg (fun j : Fin 6 => j.val) e)))) where
  logical := logicalCNOTAt (useAddressPair a b hab)
  physical _ _ :=
    { toFun := physicalCNOTAt (useAddressPair a b hab)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  factor key raw next coeff h f := by
    change some (_, (1 : ℂ)) = some (next,coeff) at h
    cases h
    funext x r
    change physicalCNOTAt (useAddressPair a b hab) (encodeRegister v n π (activeUseKeys hn key) f) x r =
      (1 : ℂ) * _
    rw [physicalCNOTAt_factor, one_mul, activeUseKeys_cnot]

noncomputable def hadamardUseStage {Ref : Type*} {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) (i : Fin n) (g : Fin 4) :
    HonestUseStage v Ref split tr π aux reports hn hn (.hadamard (Fin.castLE hn i) g) where
  logical := logicalHadamardAt i
  physical key raw := (honestHadamardStep v n π i (aux.1 g) (key (useHadamardEndpoint g))).physical (activeUseKeys hn key) raw
  factor key raw next coeff h f := by
    let k := activeUseKeys hn key
    let a := aux.1 g
    let b := key (useHadamardEndpoint g)
    let d := decodeBell v π (k i) a raw
    change d.map (fun t => (_,authenticatedHadamardCoeff v π (k i) a b raw t)) = some (next,coeff) at h
    cases hd : d with
    | none => rw [hd] at h; cases h
    | some label =>
      rw [hd] at h
      cases h
      have hf := (honestHadamardStep (Ref := Ref) v n π i a b).factor k raw f
      unfold honestHadamardStep at hf
      simp only [← show d = decodeBell v π (k i) a raw by rfl, authenticatedHadamardScale, hd, Option.map_some] at hf
      rw [activeUseKeys_hadamard]
      exact hf

private noncomputable def readUseLinear {Ref : Type*} {v n : ℕ} (basis : MeasurementBasis)
    (raw : Report v) : UseCipher v (n+1) Ref →ₗ[ℂ] UseCipher v n Ref where
  toFun := physicalReadLast basis raw
  map_add' f g := by
    funext a r
    cases basis <;> simp [physicalReadLast,readAuthenticatedBlock,TrapCode.fourier,Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext a r
    cases basis with
    | z => rfl
    | x =>
      simp only [physicalReadLast,readAuthenticatedBlock,TrapCode.fourier,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      simp only [mul_left_comm _ c, ← Finset.mul_sum]

noncomputable def measureUseStage {Ref : Type*} {v n : ℕ} (hn : n+1 ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) (basis : MeasurementBasis) (j : Fin 3) :
    HonestUseStage v Ref split tr π aux reports hn (by omega : n ≤ 6)
      (.measure (Fin.castLE hn (Fin.last n)) basis j) where
  logical := logicalReadLast basis (useDecodedBit reports j)
  physical _ raw := readUseLinear basis raw
  factor key raw next coeff h f := by
    let k := activeUseKeys hn key
    let b := useDecodedBit reports j
    cases basis with
    | x =>
      let d := decodeRawX (strictDecX (Steane.checks v)) π (k (Fin.last n)) raw
      change (if d = some b then some (key,xBranchScale v (k (Fin.last n)) raw) else none) = some (next,coeff) at h
      by_cases hD : d = some b
      · rw [if_pos hD] at h
        cases h
        funext a r
        change physicalReadLast .x raw (encodeRegister v (n+1) π k f) a r = _
        rw [physicalReadLast_x]
        change (match d with | none => _ | some _ => _) = _
        rw [hD]
        rfl
      · rw [if_neg hD] at h
        cases h
    | z =>
      let d := decodeRawZ (strictDecZ (Steane.checks v)) π (k (Fin.last n)) raw
      change (if d = some b then some (key,zBranchScale v (k (Fin.last n)) raw) else none) = some (next,coeff) at h
      by_cases hD : d = some b
      · rw [if_pos hD] at h
        cases h
        funext a r
        change physicalReadLast .z raw (encodeRegister v (n+1) π k f) a r = _
        rw [physicalReadLast_z]
        change (match d with | none => _ | some _ => _) = _
        rw [hD]
        rfl
      · rw [if_neg hD] at h
        cases h

private noncomputable def controlledUseLinear {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (raw : Fin 8 → BellRecord v) (down : Fin 2 → Report v) : UseCipher v n Ref →ₗ[ℂ] UseCipher v n Ref where
  toFun f a r := physicalControlledCNOTAt select split tr π p q output c f raw down a r
  map_add' f g := by
    funext a r
    simp [physicalControlledCNOTAt,measureRawPairs,Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext a r
    simp only [physicalControlledCNOTAt,measureRawPairs,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl

noncomputable def controlledUseStage {Ref : Type*} {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (a b : Fin n) (hab : a ≠ b) (g j : Fin 3) :
    HonestUseStage v Ref split tr π aux reports hn hn (.controlledCNOT g (Fin.castLE hn a) (Fin.castLE hn b)
      (fun e => hab (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))) j) where
  logical f := if useDecodedBit reports j then logicalCNOTAt (useAddressPair a b hab) f else f
  physical key raw :=
    let pq := nativeControlledReadKeys split tr (aux.2 g) key (Fin.castLE hn a) (Fin.castLE hn b)
    let out := fun i => key (useControlledEndpoint g i)
    controlledUseLinear (useAddressPair a b hab) split tr π pq.1 pq.2 out (useDecodedBit reports j) raw.1 raw.2
  factor key raw next coeff h f := by
    let k := activeUseKeys hn key
    let p := nativeControlledReadKeys split tr (aux.2 g) key (Fin.castLE hn a) (Fin.castLE hn b)
    let out := fun i => key (useControlledEndpoint g i)
    let c := useDecodedBit reports j
    let d := decodeBellPairs v 8 π p.1 p.2 raw.1
    change d.map (fun lab => (_,controlledCNOTRawScalar split tr π p.1 p.2 out c raw.1 lab raw.2)) =
      some (next,coeff) at h
    cases hD : d with
    | none => rw [hD] at h; cases h
    | some lab =>
      rw [hD] at h
      cases h
      funext x r
      change physicalControlledCNOTAt (useAddressPair a b hab) split tr π p.1 p.2 out c
        (encodeRegister v n π k f) raw.1 raw.2 x r = _
      have hc := physicalControlledCNOTAt_factor (useAddressPair a b hab) split tr π k p.1 p.2 out c
        (activeUseKeys_controlled_live hn split tr (aux.2 g) key a b hab) f raw.1 lab hD x raw.2 r
      rw [hc, activeUseKeys_controlled hn split tr π g key a b hab c lab]
      rfl

noncomputable def pauliUseStage {Ref : Type*} {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (i : Fin n) (x z : Bool) (hAxis : (x && z) = false) (j : Fin 3) :
    HonestUseStage v Ref split tr π aux reports hn hn (.pauli (Fin.castLE hn i) x z j) where
  logical := logicalFrameAt i (x && useDecodedBit reports j) (z && useDecodedBit reports j)
  physical _ _ := LinearMap.id
  factor key raw next coeff h f := by
    change some (_,PauliBinary.sign _) = some (next,coeff) at h
    cases h
    funext a r
    simp only [LinearMap.id_apply, activeUseKeys_pauli]
    exact encodeRegister_frameUpdate π (activeUseKeys hn key) i _ _ (by
      rw [Bool.and_assoc, Bool.and_left_comm (useDecodedBit reports j), ← Bool.and_assoc, hAxis]
      rfl) f a r

end QSampVerif.CCZInjection
