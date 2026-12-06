import Theorems.Lem_QSampVerif_NativeSourcePristineTagTickets
import Theorems.Lem_QSampVerif_NativeMBQCOriginalInitialPadTable

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 11400

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev SourceKeepTest (bits : ℕ) := Qubits bits × Qubits (bits+120)

/-- Independently split the original first-axis coins on the specified
actual retained attempt clocks from all other original source setup
coins. No test, ciphertext, or kept index is rerandomized. -/
def nativeSourceComputationTicketSplit {I : Type*} {N : ℕ} (e : I ↪ Fin N) :
    (Fin N → Qubits 2) ≃ (I → Qubits 2) × ({j : Fin N // j ∉ Set.range e} → Qubits 2) :=
  let split := Equiv.piEquivPiSubtypeProd (fun j : Fin N => j ∈ Set.range e) (fun _ => Qubits 2)
  let onto := Equiv.ofInjective e e.injective
  split.trans ((Equiv.piCongrLeft (fun _ => Qubits 2) onto.symm).prodCongr (Equiv.refl _))

theorem nativeSourceComputationTicketSplit_at {I : Type*} {N : ℕ} (e : I ↪ Fin N)
    (tape : Fin N → Qubits 2) (i : I) : (nativeSourceComputationTicketSplit e tape).1 i = tape (e i) := by
  simp only [nativeSourceComputationTicketSplit,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.piEquivPiSubtypeProd_apply,Prod.map_fst]
  simp [Equiv.piCongrLeft_apply_eq_cast]

theorem nativeSourceComputationTicketSplit_outside {I : Type*} {N : ℕ} (e : I ↪ Fin N)
    (tape : Fin N → Qubits 2) (j : {j : Fin N // j ∉ Set.range e}) :
    (nativeSourceComputationTicketSplit e tape).2 j = tape j.val := rfl

/-- Reindex the exact original setup distribution into keep/test coins,
the original first-axis coins at chosen retained sites, and all other
original first-axis coins. -/
def nativeSourceSetupComputationSplit (bits : ℕ) {I : Type*} {N : ℕ} (e : I ↪ Fin N) :
    (Fin N → NativeSourceSetupWithoutTags bits) ≃
      (Fin N → SourceKeepTest bits) × ((I → Qubits 2) × ({j : Fin N // j ∉ Set.range e} → Qubits 2)) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).trans
    ((Equiv.refl _).prodCongr (nativeSourceComputationTicketSplit e))

theorem nativeSourceSetupComputationSplit_axis (bits : ℕ) {I : Type*} {N : ℕ} (e : I ↪ Fin N)
    (base : Fin N → NativeSourceSetupWithoutTags bits) (i : I) :
    (nativeSourceSetupComputationSplit bits e base).2.1 i = (base (e i)).2 :=
  nativeSourceComputationTicketSplit_at e (fun j => (base j).2) i

/-- The selected retained attempt ordinals can depend on the other
original keep/test coins. Their separately sampled first-axis coins
may still be pulled out over each actual chosen clock, jointly with
all complementary first-axis coordinates. -/
theorem nativeSourceSetupComputation_sum {Y : Type*} [AddCommMonoid Y]
    {bits N : ℕ} {I : (Fin N → SourceKeepTest bits) → Type*} [∀ bg, Fintype (I bg)]
    (e : ∀ bg, I bg ↪ Fin N) (f : (Fin N → NativeSourceSetupWithoutTags bits) → Y) :
    (∑ tape, f tape) = ∑ bg : Fin N → SourceKeepTest bits, ∑ a : I bg → Qubits 2,
      ∑ b : {j : Fin N // j ∉ Set.range (e bg)} → Qubits 2,
        f (fun i => (bg i,(nativeSourceComputationTicketSplit (e bg)).symm (a,b) i)) := by
  let E := Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => SourceKeepTest bits) (fun _ => Qubits 2)
  rw [← E.symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro bg _
  let F := nativeSourceComputationTicketSplit (e bg)
  let g (axis : Fin N → Qubits 2) := f (fun i => (bg i,axis i))
  exact (F.symm.sum_comp g).symm.trans (Fintype.sum_prod_type (g ∘ F.symm))

/-- Substituting the fresh first-axis tape leaves the original keep
choices and every original test request fixed. The retained request
continues to use the same original mode and tag coordinates. -/
theorem nativeSourceOriginalComputationSetup_controls
    {S : QFHEScheme} {κ L bits N : ℕ}
    (bg : Fin N → SourceKeepTest bits) (left right : Fin N → Qubits 2)
    (tags : Fin N → Fin 8 → Axis) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) :
    let coins (q : Fin N → Qubits 2) :=
      rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N (fun i => (bg i,q i)) tags) cipher
    let pick := rspIndexedChoice C₀ modes.length d (coins left)
    let request (q : Fin N → Qubits 2) := rspIndexedRequest C₀ d modes (coins q)
    pick = rspIndexedChoice C₀ modes.length d (coins right) ∧
      (∀ i, pick i = false → request left i = request right i) ∧
      ∀ i : Fin N, left i = right i → request left i.val = request right i.val := by
  intro coins pick request
  have hKeepTest (i : ℕ) :
      ((coins left i).keep,(coins left i).test) = ((coins right i).keep,(coins right i).test) := by
    unfold coins rspSourceSectionCoins
    split <;> rfl
  have hKeep (i : ℕ) : (coins left i).keep = (coins right i).keep := congrArg Prod.fst (hKeepTest i)
  have hTest (i : ℕ) : (coins left i).test = (coins right i).test := congrArg Prod.snd (hKeepTest i)
  have hPick : pick = rspIndexedChoice C₀ modes.length d (coins right) :=
    funext (fun i => congrArg (rspChoosePreparation C₀ modes.length d) (hKeep i))
  refine ⟨hPick,?_,?_⟩
  · intro i h
    have hL : rspChoosePreparation C₀ modes.length d (coins left i).keep = false := h
    have hR : rspChoosePreparation C₀ modes.length d (coins right i).keep = false := (congrFun hPick i).symm.trans h
    unfold request rspIndexedRequest rspAttemptRequestAtCount
    simp only [hL,hR,Bool.false_eq_true,if_false,hTest]
  · intro i h
    have hLocal : coins left i.val = coins right i.val := by
      unfold coins
      rw [rspSourceSectionCoins_fin,rspSourceSectionCoins_fin]
      simp only [nativeSourceSetupFromTagAxes,h]

    unfold request rspIndexedRequest
    have hChoice : rspIndexedChoice C₀ modes.length d (coins left) = rspIndexedChoice C₀ modes.length d (coins right) := hPick
    rw [hChoice,hLocal]

/-- The original retained tag coordinates stay fixed when fresh
first computation axes are supplied from the same keep/test tape. -/
theorem nativeSourceOriginalComputationSetup_tagAxes
    {S : QFHEScheme} {κ L bits N : ℕ}
    (bg : Fin N → SourceKeepTest bits) (left right : Fin N → Qubits 2)
    (tags : Fin N → Fin 8 → Axis) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) :
    let coins (q : Fin N → Qubits 2) :=
      rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N (fun i => (bg i,q i)) tags) cipher
    let request (q : Fin N → Qubits 2) := rspIndexedRequest C₀ d modes (coins q)
    ∀ i (j : Fin 8), sourceRequestAxes (request left i) j.succ = sourceRequestAxes (request right i) j.succ := by
  intro coins request i j
  have hData : ((coins left i).keep,(coins left i).test,(coins left i).tags) =
      ((coins right i).keep,(coins right i).test,(coins right i).tags) := by
    unfold coins rspSourceSectionCoins
    split <;> rfl
  obtain ⟨hKeep,hTest,hTag⟩ := by simpa only [Prod.mk.injEq] using hData
  unfold request rspIndexedRequest rspAttemptRequestAtCount
  rw [hKeep,hTest,hTag]
  split <;> rfl

/-- Give the actual kept first-axis seed together with its proposed
first answer and the original post-source four-bit seed the uniform
long-key coordinates used by the original preparation. In the
computational case both original unused axis bits remain recorded. -/
def nativeSourceComputationPadCoinEquiv (computational : Bool) :
    (Qubits 2 × Bool) × Qubits 4 ≃
      OriginalIdealPreparationPadCoin computational × (if computational then Qubits 2 else Unit) := by
  cases computational
  · exact (((bitsEquivFin 2).prodCongr (Equiv.refl Bool)).prodCongr (Equiv.refl (Qubits 4))).trans
      (Equiv.prodUnique _ Unit).symm
  · exact (Equiv.prodAssoc _ _ _).trans (Equiv.prodComm _ _)

end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
