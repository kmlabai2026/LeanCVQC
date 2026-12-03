import Theorems.Lem_QSampVerif_CCZPhysicalBellRound
import Theorems.Lem_QSampVerif_CCZUseChronologicalPads

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

/-- A native injection cut that actually consumes one or more wire packets. -/
inductive NativeUseGroup
  | hadamard (call : Fin 4)
  | controlled (call : Fin 3)
  | direct (call : Fin 3)
  deriving DecidableEq, Fintype

private def NativeUseInstruction.readGroup : NativeUseInstruction → Option NativeUseGroup
  | .hadamard _ h => some (.hadamard h)
  | .controlledCNOT c .. => some (.controlled c)
  | .measure _ _ r => some (.direct r)
  | .cnot .. | .pauli .. => none

/-- The order of the ten measured groups in the literal native instruction list. -/
def nativeUseGroupOrder : List NativeUseGroup := nativeUseInstructions.filterMap NativeUseInstruction.readGroup

theorem nativeUseGroupOrder_length : nativeUseGroupOrder.length = 10 := by decide

private theorem nativeUseGroupOrder_nodup : nativeUseGroupOrder.Nodup := by decide

private theorem card_nativeUseGroup : Fintype.card NativeUseGroup = 10 := by decide

/-- Indices of complete Bell and direct round matrices, in gate order. -/
noncomputable def nativeUseGroupEquiv : Fin 10 ≃ NativeUseGroup := by
  let sameCard : Fin nativeUseGroupOrder.length ≃ NativeUseGroup := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, nativeUseGroupOrder_length, card_nativeUseGroup])
  have hInj := nativeUseGroupOrder_nodup.injective_get
  exact (finCongr nativeUseGroupOrder_length.symm).trans (Equiv.ofBijective nativeUseGroupOrder.get
    ⟨hInj,(Finite.injective_iff_surjective_of_equiv sameCard).1 hInj⟩)

private abbrev WordPad (m : ℕ) := (Fin m → ZMod 2) × (Fin m → ZMod 2)
private abbrev PacketPad (v : ℕ) := Report v × Report v
private abbrev PacketWidth (v : ℕ) := 3 * 7 ^ v

/-- The compiled width of the actual H, controlled, or direct read matrix. -/
def NativeUseGroup.width (v : ℕ) : NativeUseGroup → ℕ
  | .hadamard _ => 1 * (PacketWidth v + PacketWidth v)
  | .controlled _ => 8 * (PacketWidth v + PacketWidth v)
  | .direct _ => PacketWidth v

/-- Group the already basis-oriented flip and phase coordinates into the
word used by the complete Bell matrix. -/
def packBellPadCoordinates (v n : ℕ) :
    (Fin n → PacketPad v × PacketPad v) ≃ WordPad (n * (PacketWidth v + PacketWidth v)) where
  toFun p := (packBellWords v n (fun i => ((p i).1.1,(p i).2.1)),
    packBellWords v n (fun i => ((p i).1.2,(p i).2.2)))
  invFun p i :=
    let x := (packBellWords v n).symm p.1 i
    let z := (packBellWords v n).symm p.2 i
    ((x.1,z.1),(x.2,z.2))
  left_inv p := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv p := by
    apply Prod.ext <;> simp only [Prod.eta, Equiv.apply_symm_apply]

private def oneBellPadEquiv (v : ℕ) :
    (PacketPad v × PacketPad v) ≃ WordPad (1 * (PacketWidth v + PacketWidth v)) :=
  (Equiv.funUnique (Fin 1) (PacketPad v × PacketPad v)).symm.trans (packBellPadCoordinates v 1)

/-- The measured-pad table on one invocation, grouped exactly by the native
Hadamard, controlled-CNOT, and atomic X/Z matrix cuts. -/
def packNativeUseGroupPads (v : ℕ) :
    UseConsumedPads (PacketPad v) ≃ (∀ g : NativeUseGroup, WordPad (g.width v)) where
  toFun p g := match g with
    | .hadamard h => oneBellPadEquiv v (p.1 h)
    | .controlled c => packBellPadCoordinates v 8 (p.2.1 c)
    | .direct x => ((useReportWord v).prodCongr (useReportWord v)) (p.2.2 x)
  invFun k := (fun h => (oneBellPadEquiv v).symm (k (.hadamard h)),
    fun c => (packBellPadCoordinates v 8).symm (k (.controlled c)),
    fun x => ((useReportWord v).prodCongr (useReportWord v)).symm (k (.direct x)))
  left_inv p := by
    simp only [Equiv.symm_apply_apply, Prod.eta]
  right_inv k := by
    funext g
    cases g with
    | hadamard h => exact (oneBellPadEquiv v).apply_symm_apply (k (.hadamard h))
    | controlled c => exact (packBellPadCoordinates v 8).apply_symm_apply (k (.controlled c))
    | direct x => exact ((useReportWord v).prodCongr (useReportWord v)).apply_symm_apply (k (.direct x))

/-- Direct comparison to the native physical Bell matrix's pad coordinates. -/
theorem packBellPadCoordinates_native (v n : ℕ) (p q : Fin n → Pad (Positions v)) :
    packBellPadCoordinates v n (fun i => useBellMeasuredPad v
      ((padComponents (Positions v)).symm (p i),(padComponents (Positions v)).symm (q i))) =
        physicalBellWordPad v n p q := rfl

/-- One layer has fourteen consecutively executed native ten-cut invocations. -/
noncomputable def nativeUseLayerGroup (i : ℕ) : NativeUseGroup :=
  nativeUseGroupEquiv ⟨i % 10, Nat.mod_lt _ (by decide)⟩

noncomputable def nativeUseLayerGroupWidth (v i : ℕ) : ℕ := (nativeUseLayerGroup i).width v

private noncomputable def flattenNativeUseGroups (v : ℕ) :
    (Fin 14 → ∀ g : NativeUseGroup, WordPad (g.width v)) ≃
      (∀ i : Fin (14 * 10), WordPad (nativeUseLayerGroupWidth v i)) := by
  let T := Equiv.piCongrLeft' (fun g : NativeUseGroup => WordPad (g.width v)) nativeUseGroupEquiv.symm
  let E : (Fin 14 → ∀ j : Fin 10, WordPad ((nativeUseGroupEquiv j).width v)) ≃
      (∀ i : Fin 14 × Fin 10, WordPad ((nativeUseGroupEquiv i.2).width v)) :=
    { toFun := fun p i => p i.1 i.2
      invFun := fun p i j => p (i,j)
      left_inv := fun _ => rfl
      right_inv := fun p => funext fun ⟨i,j⟩ => rfl }
  exact ((Equiv.piCongrRight fun _ : Fin 14 => T).trans E).trans
    (Equiv.piCongrLeft' (fun i : Fin 14 × Fin 10 =>
      WordPad ((nativeUseGroupEquiv i.2).width v)) finProdFinEquiv)

/-- The actual original key coordinates may be regrouped into 140 literal
matrix cuts while leaving the live and discarded keys separate. -/
noncomputable def originalUseGroupedPadEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → PacketPad v) ×
        (∀ i : Fin (14*10), WordPad (nativeUseLayerGroupWidth v i)) ×
        (Fin 14 → UseDiscardedPads (PacketPad v)) :=
  (originalUseLayerPadEquiv split tr π h c t).trans ((Equiv.refl _).prodCongr
    (((Equiv.piCongrRight fun _ : Fin 14 => (useConsumedMeasurementBasis v).trans (packNativeUseGroupPads v)).trans
      (flattenNativeUseGroups v)).prodCongr (Equiv.refl _)))

end QSampVerif.CCZInjection
