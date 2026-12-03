import Theorems.Lem_QSampVerif_CCZNativeHonestKeyRestriction
import Theorems.Lem_QSampVerif_CCZNativeHonestFrameBoundary

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Matrix

/-- The address of each retained working key in the original six-slot
table, at an arbitrary physical cut. -/
def nativeUseKeyAddress (s : Fin 11) : Fin (nativeUseWorkingCount s) ↪ Fin 6 where
  toFun j := j.castLE (by fin_cases s <;> decide)
  inj' _ _ h := Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)

theorem nativeUseBoundaryWorkingKeys_eq_restrict {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 11) :
    nativeUseBoundaryWorkingKeys split tr π p b s =
      nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s ∘ useWire ∘ nativeUseKeyAddress s := by
  funext j
  have h : nativeUseWorkingCount s ≤ 6 := by fin_cases s <;> decide
  change nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s (useWire (Fin.ofNat 6 j.val)) = _
  rw [show Fin.ofNat 6 j.val = nativeUseKeyAddress s j from Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt h))]
  rfl

private theorem keyAddress_laterH (g : Fin 3) :
    nativeUseKeyAddress (nativeUseLaterHCut g).castSucc ∘ (nativeUseLaterHNext g).symm =
      nativeUseKeyAddress (nativeUseLaterHCut g).succ := by
  fin_cases g <;> rfl

private theorem keyAddress_controlled (g : Fin 3) :
    nativeUseKeyAddress (cczUseControlCut g).castSucc ∘ (nativeUseControlledNext g).symm =
      nativeUseKeyAddress (cczUseControlCut g).succ := by
  fin_cases g <;> rfl

private theorem keyAddress_HSite (g : Fin 3) :
    nativeUseKeyAddress (nativeUseLaterHCut g).castSucc (nativeUseLaterHSite g) = (![5,1,1,2] : Fin 4 → Fin 6) g.succ := by
  fin_cases g <;> rfl

private theorem keyAddress_CSite0 (g : Fin 3) :
    nativeUseKeyAddress (cczUseControlCut g).castSucc (nativeUseControlledWorkingSite g 0) = (![0,0,1] : Fin 3 → Fin 6) g := by
  fin_cases g <;> rfl

private theorem keyAddress_CSite1 (g : Fin 3) :
    nativeUseKeyAddress (cczUseControlCut g).castSucc (nativeUseControlledWorkingSite g 1) = (![1,2,2] : Fin 3 → Fin 6) g := by
  fin_cases g <;> rfl

/-- The original verifier frame just after a later H read, with the next
virtual Z update still explicit in the boundary proof. -/
theorem literalUseReplay_postH {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b : UseDecodedRecord) (g : Fin 3) :
    let s := nativeUseLaterHCut g
    let wire := (![5,1,1,2] : Fin 4 → Fin 6) g.succ
    let pre := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard g.succ)
    let aux := literalUseReplayAux split tr π p b
    let old := nativeUseBoundaryWorkingKeys split tr π p b s.castSucc
    (Function.update old (nativeUseLaterHSite g)
      (absorbLogicalFrame π (aux.hadamard g.succ 1) (b.1 g.succ).1 (b.1 g.succ).2)) ∘ (nativeUseLaterHNext g).symm =
      useHKeys π wire g.succ (b.1 g.succ) pre ∘ useWire ∘ nativeUseKeyAddress s.succ := by
  intro s wire pre aux old
  have hPre : nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc = pre := by
    fin_cases g <;> rfl
  have hAux : aux.hadamard g.succ 1 = pre (useHadamardEndpoint g.succ) := by
    exact (nativeUseFreshHadamard_key split tr π (originalNativeUseKeys p) b g.succ).symm
  unfold old
  rw [nativeUseBoundaryWorkingKeys_eq_restrict,hPre,hAux,registerHadamardKeys_useWire,keyAddress_HSite]
  change (_ ∘ useWire ∘ nativeUseKeyAddress s.castSucc) ∘ (nativeUseLaterHNext g).symm = _
  rw [Function.comp_assoc,Function.comp_assoc,keyAddress_laterH]

/-- The original verifier frame just after a controlled read, before the
following virtual frame update on an off-site wire if it is prescribed. -/
theorem literalUseReplay_postControlled {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b : UseDecodedRecord) (g : Fin 3) :
    let s := cczUseControlCut g
    let pre := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.controlled g)
    let aux := literalUseReplayAux split tr π p b
    let old := nativeUseBoundaryWorkingKeys split tr π p b s.castSucc
    let c := useDecodedBit b.2.2 g
    controlledRegisterKeys (nativeUseControlledWorkingSite g) split tr π old (aux.output g) c (b.2.1 g)
        ∘ (nativeUseControlledNext g).symm =
      useControlledCNOTKeys split tr π g (![0,0,1] g) (![1,2,2] g) c (b.2.1 g) pre ∘ useWire ∘ nativeUseKeyAddress s.succ := by
  intro s pre aux old c
  have hPre : nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc = pre := by
    fin_cases g <;> rfl
  have hAux : aux.output g = fun j => pre (useControlledEndpoint g j) :=
    funext fun j => (nativeUseFreshControlled_keys split tr π (originalNativeUseKeys p) b g j).symm
  unfold old
  rw [nativeUseBoundaryWorkingKeys_eq_restrict,hPre,hAux,registerControlledKeys_useWire,keyAddress_CSite0,keyAddress_CSite1]
  change (_ ∘ useWire ∘ nativeUseKeyAddress s.castSucc) ∘ (nativeUseControlledNext g).symm = _
  rw [Function.comp_assoc,Function.comp_assoc,keyAddress_controlled]

end QSampVerif.TriorthogonalCCZ
