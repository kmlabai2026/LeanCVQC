import Theorems.Lem_QSampVerif_CCZUseLogicalProgram
import Theorems.Lem_QSampVerif_CCZUseHonestInput

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode

/-- Keep the magic-state and gadget resource pads fixed and install the
three incoming data pads at their actual wires 3, 4, and 5. -/
def loadNativeUseKeys {v : ℕ} (resource : NativeUseKeys v) (data : RegisterKeys v 3) : NativeUseKeys v
  | .inl i => match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm i with
    | .inl _ => resource (useWire i)
    | .inr j => data j
  | .inr j => resource (.inr j)

private theorem loadNativeUseKeys_data {v : ℕ} (resource : NativeUseKeys v) (data : RegisterKeys v 3) :
    activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource data) ∘ Fin.natAdd 3 = data := by
  funext j
  fin_cases j <;> rfl

/-- Tensor the fresh fixed-key resource into the three live input blocks. -/
private noncomputable def appendMagicCipher {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (initial : RegisterKeys v 6) :
    UseCipher v 3 Ref →ₗ[ℂ] UseCipher v 6 Ref where
  toFun f a r := encodeRegister v 3 π (initial ∘ Fin.castAdd 3)
    (fun b (_ : Unit) => (magicState (b 0,b 1,b 2) : ℂ)) (a ∘ Fin.castAdd 3) () *
    f (a ∘ Fin.natAdd 3) r
  map_add' f g := by funext a r; exact mul_add _ _ _
  map_smul' c f := by funext a r; exact mul_left_comm _ _ _

private theorem appendMagicCipher_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (resource : NativeUseKeys v) (data : RegisterKeys v 3) (ψ : UsePlain 3 Ref) :
    appendMagicCipher π (activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource data))
      (encodeRegister v 3 π data ψ) =
      encodeRegister v 6 π (activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource data))
        (fun y q => (magicState (y 0,y 1,y 2) : ℂ) * ψ ![y 3,y 4,y 5] q) := by
  funext a r
  let key := activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource data)
  let φ : Bits → Ref → ℂ := fun b q => ψ ![b.1,b.2.1,b.2.2] q
  have h := encodeNativeUseInput π key φ a r
  rw [loadNativeUseKeys_data] at h
  have hEta (b : Qubits 3) : ![b 0,b 1,b 2] = b := by
    funext j
    fin_cases j <;> rfl
  simp only [φ, hEta] at h
  exact h.symm

private theorem encodeRegister_smul {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (key : RegisterKeys v n) (z : ℂ) (ψ : UsePlain n Ref) :
    encodeRegister v n π key (z • ψ) = z • encodeRegister v n π key ψ := by
  funext a r
  simp only [encodeRegister, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ z]

/-- The honest local CCZ instrument, using the actual encrypted resource
injection and accepted physical branch on arbitrary coherent live data. -/
noncomputable def honestNativeCCZStep {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (resource : NativeUseKeys v) :
    HonestAuthenticatedStep v 3 Ref π (.ccz (0 : Fin 3) 1 2) where
  physical key raw :=
    let k := loadNativeUseKeys resource key
    match decodeNativeUse split tr π aux k raw.1 with
    | none => 0
    | some lab =>
      let program := nativeHonestUseProgram split tr π aux lab.2.2
      (program.physical k (nativeUseBranchEquiv v raw)).comp
        (appendMagicCipher π (activeUseKeys (by decide : 6 ≤ 6) k))
  update key raw := updateNativeUseKeys split tr π aux (loadNativeUseKeys resource key) raw.1
  scale key raw := nativeAcceptedCoeff split tr π aux (loadNativeUseKeys resource key) raw.1 raw.2
  factor key raw ψ := by
    dsimp only
    set k := loadNativeUseKeys resource key
    set d := decodeNativeUse split tr π aux k raw.1
    have hupdate : updateNativeUseKeys split tr π aux k raw.1 =
        d.map (fun lab => activeUseKeys (by decide : 3 ≤ 6)
          (useKeyTrajectory split tr π lab.1 lab.2.1 lab.2.2 k)) := rfl
    rw [hupdate]
    cases hD : d with
    | none => rfl
    | some lab =>
      simp only [LinearMap.comp_apply, Option.map_some]
      rw [appendMagicCipher_factor, HonestUseProgram.physical_factor, nativeHonestUseProgram_logical_ccz]
      set trace := nativeUseFactors split tr π aux lab.2.2 nativeUseInstructions (nativeUseBranchEquiv v raw) k
      set final := useKeyTrajectory split tr π lab.1 lab.2.1 lab.2.2 k
      have hKey := nativeUseFactors_finalKey split tr π aux k raw.1 raw.2 lab.2.2
      change trace.map Prod.fst = d.bind _ at hKey
      rw [hD] at hKey
      simp only [Option.bind_some] at hKey
      change trace.map Prod.fst = some final at hKey
      have hs : nativeAcceptedCoeff split tr π aux k raw.1 raw.2 = (branchScale : ℂ) * trace.elim 0 Prod.snd := by
        unfold nativeAcceptedCoeff
        change d.elim _ _ = _
        rw [hD]
        exact congrArg (fun b => (branchScale : ℂ) *
          (nativeUseFactors split tr π aux lab.2.2 nativeUseInstructions (nativeUseBranchEquiv v b) k).elim 0 Prod.snd)
          (Prod.eta raw)
      rw [hs]
      cases hT : trace with
      | none => rw [hT] at hKey; cases hKey
      | some p =>
        rcases p with ⟨next,z⟩
        rw [hT] at hKey
        have hNext : next = final := Option.some.inj hKey
        rw [hNext]
        dsimp only [Option.elim_some]
        rw [encodeRegister_smul, smul_smul, mul_comm z (branchScale : ℂ)]
  rejectScale key raw h := by
    let d := decodeNativeUse split tr π aux (loadNativeUseKeys resource key) raw.1
    change d.map _ = none at h
    change d.elim 0 _ = 0
    cases hd : d with
    | none => rfl
    | some lab => rw [hd] at h; cases h
  totalScale key := nativeAcceptedCoeff_total split tr π aux (loadNativeUseKeys resource key)

/-- Place the fully checked local CCZ action at any distinct data addresses
in a larger authenticated register, preserving all coherent spectators. -/
noncomputable def honestNativeCCZAt {Ref : Type*} {v n : ℕ}
    (select : Fin 3 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (resource : NativeUseKeys v) :
    HonestAuthenticatedStep v n Ref π (.ccz (select 0) (select 1) (select 2)) :=
  placeHonestCCZStep select π (honestNativeCCZStep split tr π aux resource)

end QSampVerif.CCZInjection
