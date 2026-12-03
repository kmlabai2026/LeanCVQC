import Theorems.Lem_QSampVerif_CCZNativeUseKeyRestriction
import Theorems.Lem_QSampVerif_CCZLoadedPacketRouting
import Theorems.Lem_QSampVerif_CCZPhysicalOuterBudget
import Theorems.Lem_QSampVerif_CCZNativeLoadedBudget

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Matrix Classical

/-- The actual auxiliary ciphertext basis loaded by the next native read. -/
def NativeUseGroup.resources (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) : NativeUseGroup → Type
  | .hadamard _ => BellRecord v
  | .controlled _ => (BellResourceSite (controlledInputSites split tr) → Report v) × (Fin 4 → Report v)
  | .direct _ => Unit

/-- The unopened physical auxiliary resources, indexed in the actual remaining
cut order. A direct measurement has no fresh resource. -/
def NativeUseResourceTail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => (nativeUseLayerGroup s).resources v split tr × NativeUseResourceTail v split tr (s+1) k

/-- Physical working-block width at each of the eleven cut boundaries. -/
def nativeUseWorkingCount (s : Fin 11) : ℕ := ![6,6,5,5,5,5,4,4,3,3,3] s

/-- Both lower outputs of each completed controlled operation stay in a
separate, ordered register until their key is deleted. -/
def nativeUseLowerCount (s : Fin 11) : ℕ := ![0,0,0,0,2,2,2,4,4,6,6] s

/-- A complete physical configuration during a single native use. The
arbitrary reference may contain every other injection and the prover memory. -/
abbrev NativeUseRegister (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) (Ref : Type*) :=
  RegisterBasis v (nativeUseWorkingCount s) ×
    (NativeUseResourceTail v split tr s (10-s) × (RegisterBasis v (nativeUseLowerCount s) × Ref))

/-- The exact remaining spectators while a native cut processes its own
working and resource coordinates. -/
abbrev NativeUseCutSpectators (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :=
  NativeUseResourceTail v split tr (s+1) (9-s) × (RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref)

private def loadResourceEquiv {D A T R : Type*} :
    (D × ((A × T) × R)) ≃ A × (D × (T × R)) where
  toFun x := (x.2.1.1,x.1,x.2.1.2,x.2.2)
  invFun x := (x.2.1,(x.1,x.2.2.1),x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def directLoadResourceEquiv {D T R : Type*} :
    (D × ((Unit × T) × R)) ≃ D × (T × R) where
  toFun x := (x.1,x.2.1.2,x.2.2)
  invFun x := (x.1,((),x.2.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def finTenCases {P : Fin 10 → Sort*}
    (a₀ : P 0) (a₁ : P 1) (a₂ : P 2) (a₃ : P 3) (a₄ : P 4)
    (a₅ : P 5) (a₆ : P 6) (a₇ : P 7) (a₈ : P 8) (a₉ : P 9) (s : Fin 10) : P s := by
  refine Fin.cases a₀ (fun j => ?_) s
  refine Fin.cases a₁ (fun j => ?_) j
  refine Fin.cases a₂ (fun j => ?_) j
  refine Fin.cases a₃ (fun j => ?_) j
  refine Fin.cases a₄ (fun j => ?_) j
  refine Fin.cases a₅ (fun j => ?_) j
  refine Fin.cases a₆ (fun j => ?_) j
  refine Fin.cases a₇ (fun j => ?_) j
  refine Fin.cases a₈ (fun j => ?_) j
  exact Fin.cases a₉ (fun j => j.elim0) j

/-- At every literal cut, loading the next gadget is just the specified
coordinate permutation on its working register and the complete resource bank. -/
noncomputable def nativeUseCutLoadEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :
    NativeUseRegister v split tr s.castSucc Ref ≃
      (nativeUseLayerGroup s).loadedBasis v split tr (NativeUseCutSpectators v split tr s Ref) := by
  exact finTenCases (P := fun j =>
    NativeUseRegister v split tr j.castSucc Ref ≃
      (nativeUseLayerGroup j).loadedBasis v split tr (NativeUseCutSpectators v split tr j Ref))
    loadResourceEquiv directLoadResourceEquiv loadResourceEquiv loadResourceEquiv
    loadResourceEquiv directLoadResourceEquiv loadResourceEquiv directLoadResourceEquiv loadResourceEquiv
    loadResourceEquiv s

private def appendLowerPackets (v n : ℕ) :
    (RegisterBasis v n × RegisterBasis v 2) ≃ RegisterBasis v (n+2) :=
  (Equiv.sumArrowEquivProdArrow _ _ (Report v)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Report v)))

private def retireLowerTrackEquiv (v n : ℕ) {W T R : Type*} :
    (RegisterBasis v 2 × (W × (T × (RegisterBasis v n × R)))) ≃
      W × (T × (RegisterBasis v (n+2) × R)) where
  toFun x := (x.2.1,x.2.2.1,appendLowerPackets v n (x.2.2.2.1,x.1),x.2.2.2.2)
  invFun x := ((appendLowerPackets v n).symm x.2.2.1 |>.2,
    x.1,x.2.1,((appendLowerPackets v n).symm x.2.2.1 |>.1),x.2.2.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Restore each surviving data wire to its actual logical address. The
controlled lower tracks are appended in original output order and are never
used as a working packet again. -/
noncomputable def nativeUseCutSurvivorEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :
    (nativeUseLayerGroup s).survivingBasis v (NativeUseCutSpectators v split tr s Ref) ≃
      NativeUseRegister v split tr s.succ Ref := by
  exact finTenCases (P := fun j =>
    (nativeUseLayerGroup j).survivingBasis v (NativeUseCutSpectators v split tr j Ref) ≃
      NativeUseRegister v split tr j.succ Ref)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    ((loadedControlledOutputEquiv v _ tr _).trans (retireLowerTrackEquiv v 0))
    (Equiv.refl _) (Equiv.refl _)
    ((loadedControlledOutputEquiv v _ tr _).trans (retireLowerTrackEquiv v 2))
    (Equiv.refl _) ((loadedControlledOutputEquiv v _ tr _).trans (retireLowerTrackEquiv v 4)) (Equiv.refl _) s


private noncomputable instance (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.resources v split tr) := by
  cases g <;> dsimp only [NativeUseGroup.resources] <;> infer_instance

noncomputable instance nativeUseResourceTailFintype (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s h : ℕ) : Fintype (NativeUseResourceTail v split tr s h) := by
  induction h generalizing s with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI : Fintype (NativeUseResourceTail v split tr (s+1) h) := ih (s+1)
    exact inferInstanceAs
      (Fintype ((nativeUseLayerGroup s).resources v split tr × NativeUseResourceTail v split tr (s+1) h))

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v split tr Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private def beforeUseHadamardCNOT (v : ℕ) :
    Equiv.Perm (RegisterBasis v 6) :=
  (nativeCNOTAtEquiv (useAddressPair 1 4 (by decide))).trans
    (nativeCNOTAtEquiv (useAddressPair 0 3 (by decide)))

/-- The three literal transversal CNOTs preceding measurement groups. This
is the backwards basis map, so the earlier gates are applied last to labels. -/
def nativeUseCutPrelude (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :
    Equiv.Perm (NativeUseRegister v split tr s.castSucc Ref) := by
  exact finTenCases (P := fun j => Equiv.Perm (NativeUseRegister v split tr j.castSucc Ref))
    ((beforeUseHadamardCNOT v).prodCongr (Equiv.refl _))
    ((nativeCNOTAtEquiv (v := v) (n := 6) (useAddressPair 5 2 (by decide))).prodCongr (Equiv.refl _))
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) s

private abbrev CutWord (v : ℕ) (s : Fin 10) := Fin (nativeUseLayerGroupWidth v s) → ZMod 2

/-- A native read matrix whose source and target bases now line up exactly
with the preceding and next grouped cuts. Its preparation has no secret inputs. -/
noncomputable def nativeUsePlacedPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    Matrix (CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  let g := nativeUseLayerGroup s
  let r := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr (Equiv.refl _) g default default 0
  let row := (Equiv.refl (CutWord v s)).prodCongr (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let col := (nativeUseCutPrelude v split tr s Ref).symm.trans (nativeUseCutLoadEquiv v split tr s Ref)
  r.prepare.submatrix row col

/-- The literal placed raw cut on the whole physical use register, with a
complete arbitrary adversarial matrix acting after the honest transport. -/
noncomputable def nativeUsePlacedRound {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (CutWord v s × NativeUseRegister v split tr s.succ Ref) ℂ) :
    UseFreshRound (NativeUseRegister v split tr s.castSucc Ref)
      (NativeUseRegister v split tr s.succ Ref) (NativeUseRegister v split tr s.succ Ref)
      (CutWord v s) (nativeUseLayerGroupWidth v s) :=
  let r := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr π (nativeUseLayerGroup s) raw b 0
  { prepare := nativeUsePlacedPrepare v split tr s
    attack := keepMeasuredWord M
    raw := r.raw
    accept := r.accept }

/-- Placing the cut changes only its live ciphertext coordinates. The
accepted shifted word is still exactly the real verifier check. -/
theorem nativeUsePlacedRound_accept {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (CutWord v s × NativeUseRegister v split tr s.succ Ref) ℂ)
    (p : (nativeUseLayerGroup s).measuredPads v) :
    let r := nativeUsePlacedRound v split tr π s raw b M
    let g := nativeUseLayerGroup s
    let key : CutWord v s × CutWord v s := g.physicalWordPad v p
    r.raw + key.1 ∈ r.accept r.raw ↔ g.verifierAccepts v π raw b p :=
  loadedNativeUseRound_accept (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr π (nativeUseLayerGroup s) raw b 0 p


/-- The placed matrix acts by the literal loaded cut, including the initial
three transversal CNOTs and exact output routing to the live register. -/
theorem nativeUsePlacedPrepare_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (w : CutWord v s) (x : NativeUseRegister v split tr s.succ Ref) :
    let g := nativeUseLayerGroup s
    let r := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
      v split tr (Equiv.refl _) g default default 0
    let load := nativeUseCutLoadEquiv v split tr s Ref
    let prelude := nativeUseCutPrelude v split tr s Ref
    (nativeUsePlacedPrepare v split tr s *ᵥ ψ) (w,x) =
      (r.prepare *ᵥ (fun y => ψ (prelude (load.symm y))))
        (w,(nativeUseCutSurvivorEquiv v split tr s Ref).symm x) := by
  dsimp only
  unfold nativeUsePlacedPrepare
  exact congrFun (Matrix.submatrix_mulVec_equiv _ ψ _ _) (w,x)

/-- Acceptance at every placed cut is exactly acceptance of the native
verifier on its unmodified original raw record. -/
theorem nativeUsePlacedRounds_eq_decode {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : UseRawRecord v) (b : UseDecodedRecord)
    (key : NativeUseKeys v) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (M : ∀ s : Fin 10, Matrix (CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (CutWord v s × NativeUseRegister v split tr s.succ Ref) ℂ) :
    decodeNativeUse split tr π aux key raw = some b ↔
      ∀ s : Fin 10,
        let g := nativeUseLayerGroup s
        let r := nativeUsePlacedRound v split tr π s raw b (M s)
        let p : CutWord v s × CutWord v s := g.physicalWordPad v
          (nativeUseGroupMeasuredPads split tr π b key aux g)
        r.raw + p.1 ∈ r.accept r.raw := by
  rw [decodeNativeUse_eq_some_iff_groups split tr π aux key raw b]
  have groupEquiv (s : Fin 10) : nativeUseLayerGroup s = nativeUseGroupEquiv s := by
    apply congrArg nativeUseGroupEquiv
    apply Fin.ext
    simp [Nat.mod_eq_of_lt s.isLt]
  constructor
  · intro h s
    exact (nativeUsePlacedRound_accept v split tr π s raw b (M s) _).2 (h _)
  · intro h g
    let s := nativeUseGroupEquiv.symm g
    have accepted := (nativeUsePlacedRound_accept v split tr π s raw b (M s) _).1 (h s)
    have hg : nativeUseLayerGroup s = g :=
      (groupEquiv s).trans (nativeUseGroupEquiv.apply_symm_apply g)
    let check (j : NativeUseGroup) :=
      j.verifierAccepts v π raw b (nativeUseGroupMeasuredPads split tr π b key aux j)
    exact Eq.mp (congrArg check hg) accepted

end QSampVerif.CCZInjection
