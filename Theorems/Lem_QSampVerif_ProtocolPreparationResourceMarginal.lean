import Theorems.Lem_QSampVerif_ProtocolPreparationTerminalBank
import Theorems.Lem_QSampVerif_RSPIdealRoutedComputation
import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

def resourceEmbedding (k : PreparationTreeKind) (v : ℕ) : Fin (k.resourceRows v) ↪ Fin (k.physicalWires v+2) :=
  Fin.castLEEmb (by unfold resourceRows physicalWires; omega)

def flattenedResource (k : PreparationTreeKind) (v : ℕ) : Fin k.logicalWires × Positions v ≃ Fin (k.resourceRows v) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem resourceRow_flat (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (p : Positions v) :
    k.resourceRow v j p = k.resourceEmbedding v (k.flattenedResource v (j,p)) := rfl

private theorem controlRow_off (k : PreparationTreeKind) (v : ℕ) : k.controlRow v ∉ Set.range (k.resourceEmbedding v) := by
  rintro ⟨r,hr⟩
  have h := congrArg (fun i : Fin (k.physicalWires v+2) => i.val) hr
  change r.val = k.resourceRows v at h
  exact (Nat.ne_of_lt r.isLt) h

private theorem spareRows_off (k : PreparationTreeKind) (v : ℕ) (i : Fin 2) :
    k.spareRows v i ∉ Set.range (k.resourceEmbedding v) := by
  rintro ⟨r,hr⟩
  have h := congrArg (fun i : Fin (k.physicalWires v+2) => i.val) hr
  change r.val = k.physicalWires v+i.val at h
  have hLt := r.isLt
  have hSize : k.physicalWires v = k.resourceRows v+1 := rfl
  omega

/-- Binary computational labels and the verifier's nested packet reports
use the same physical row order. -/
def resourceReportEquiv (k : PreparationTreeKind) (v : ℕ) : Qubits (k.resourceRows v) ≃ RegisterBasis v k.logicalWires where
  toFun x j p := if x (k.flattenedResource v (j,p)) then 1 else 0
  invFun report r := let idx := (k.flattenedResource v).symm r; decide (report idx.1 idx.2 = 1)
  left_inv x := by
    funext r
    change decide ((if x (k.flattenedResource v ((k.flattenedResource v).symm r)) then (1 : ZMod 2) else 0) = 1) = x r
    rw [Equiv.apply_symm_apply]
    cases x r <;> decide
  right_inv a := by
    funext j p
    change (if decide (a ((k.flattenedResource v).symm (k.flattenedResource v (j,p))).1
      ((k.flattenedResource v).symm (k.flattenedResource v (j,p))).2 = 1) then (1 : ZMod 2) else 0) = a j p
    rw [Equiv.symm_apply_apply]
    have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases h (a j p) with h | h <;> simp [h]

def terminalResourceState (k : PreparationTreeKind) (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) : QState (k.resourceRows v) :=
  fun x => encodeRegister v k.logicalWires (reportPerm v π) (k.terminalRegisterPads v keys)
    (fun b (_ : Unit) => runLayer (k.logicalWord order) (zeroState k.logicalWires) b) (k.resourceReportEquiv v x) ()

theorem terminalResourceState_normalized (k : PreparationTreeKind) (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) : bornWeight (k.terminalResourceState v order π keys) = 1 := by
  let ψ := runLayer (k.logicalWord order) (zeroState k.logicalWires)
  let f (a : RegisterBasis v k.logicalWires) :=
    ‖encodeRegister v k.logicalWires (reportPerm v π) (k.terminalRegisterPads v keys) (fun b (_ : Unit) => ψ b) a ()‖^2
  change (∑ x, f (k.resourceReportEquiv v x)) = 1
  rw [(k.resourceReportEquiv v).sum_comp f]
  unfold f
  rw [encodeRegister_total_weight]
  exact (runLayered_preserves_born_weight [k.logicalWord order] (zeroState k.logicalWires)).trans (bornWeight_zeroState _)

def terminalSpareState (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) :
    QState (k.physicalWires v+2) :=
  fun x => sign (k.sparePadPhase v keys ((bitsEquiv _).symm x + terminalFrameX keys)) * ((Real.sqrt 2 : ℂ)⁻¹)^3

theorem terminalSpareState_dependsOff (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey)
    (x y : Qubits (k.physicalWires v+2)) (h : ∀ r, r ∉ Set.range (k.resourceEmbedding v) → x r = y r) :
    k.terminalSpareState v keys x = k.terminalSpareState v keys y := by
  have hWord (r : Fin (k.physicalWires v+2)) (hr : r ∉ Set.range (k.resourceEmbedding v)) :
      ((bitsEquiv _).symm x + terminalFrameX keys) r = ((bitsEquiv _).symm y + terminalFrameX keys) r := by
    change (if x r then (1 : ZMod 2) else 0) + _ = (if y r then 1 else 0) + _
    rw [h r hr]
  unfold terminalSpareState sparePadPhase
  rw [hWord (k.controlRow v) (k.controlRow_off v)]
  have hSum : (∑ i : Fin 2, terminalFrameZ keys (k.spareRows v i) * ((bitsEquiv _).symm x + terminalFrameX keys) (k.spareRows v i)) =
      ∑ i : Fin 2, terminalFrameZ keys (k.spareRows v i) * ((bitsEquiv _).symm y + terminalFrameX keys) (k.spareRows v i) :=
    Finset.sum_congr rfl (fun i _ => by rw [hWord (k.spareRows v i) (k.spareRows_off v i)])
  rw [hSum]

/-- A real leaf's keyed state factors over the verifier's exact resource
rows and the three spare rows, for every record of the MBQC rounds. -/
theorem fixedTarget_resourceFactor (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (order : Bool)
    (π : Equiv.Perm (Fin (3*7^v))) (d : MBQCDimensions) (hRows : k.physicalWires v+2 = d.1) (B : MBQCCopyReplay)
    (x : Qubits d.1) :
    let keys := fun r : Fin (k.physicalWires v+2) => B.outputKey d.2 r.val
    let e := k.resourceEmbedding v |>.trans (finCongr hRows).toEmbedding
    MBQCRecordedCopy.fixedTarget d hRows B (k.preparationSlots v π order) x =
      k.terminalResourceState v order π keys (x ∘ e) * k.terminalSpareState v keys (x ∘ finCongr hRows) := by
  intro keys e
  let y : Qubits (k.physicalWires v+2) := x ∘ finCongr hRows
  let a := (bitsEquiv _).symm y
  have hY : (bitsEquiv (k.physicalWires v+2)) a = y := (bitsEquiv _).apply_symm_apply y
  have hX : bitsOfZMod a ∘ (finCongr hRows).symm = x := by
    funext i
    rw [← bitsEquiv_apply,Function.comp_apply,hY]
    change x (finCongr hRows ((finCongr hRows).symm i)) = _
    rw [Equiv.apply_symm_apply]
  have hReport : k.terminalRegisterReport v a = k.resourceReportEquiv v (x ∘ e) := by
    funext j p
    unfold terminalRegisterReport
    rw [Function.comp_apply,resourceRow_flat]
    rfl
  have hFactor := k.fixedTarget_terminalBank v hv order π d hRows B a
  rw [hX,hReport] at hFactor
  exact hFactor

theorem fixedTarget_spares_dependOff (k : PreparationTreeKind) (v : ℕ) (d : MBQCDimensions)
    (hRows : k.physicalWires v+2 = d.1) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey)
    (x y : Qubits d.1) (h : ∀ r, r ∉ Set.range ((k.resourceEmbedding v).trans (finCongr hRows).toEmbedding) → x r = y r) :
    k.terminalSpareState v keys (x ∘ finCongr hRows) = k.terminalSpareState v keys (y ∘ finCongr hRows) := by
  apply k.terminalSpareState_dependsOff v keys
  intro r hr
  exact h (finCongr hRows r) (fun ⟨i,hi⟩ => hr ⟨i,(finCongr hRows).injective hi⟩)

theorem fixedTarget_normalized (k : PreparationTreeKind) (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (d : MBQCDimensions) (hRows : k.physicalWires v+2 = d.1) (B : MBQCCopyReplay) :
    bornWeight (MBQCRecordedCopy.fixedTarget d hRows B (k.preparationSlots v π order)) = 1 := by
  let e := Equiv.arrowCongr (finCongr hRows).symm (Equiv.refl Bool)
  let ψ := terminalPauli (fun r : Fin (k.physicalWires v+2) => B.outputKey d.2 r.val) *ᵥ
    runLayered (brickworkPaddedCircuit ((k.preparationSlots v π order).map Option.toList))
      (MBQCRecordedCopy.plusRows (k.physicalWires v+2))
  let f (x : Qubits (k.physicalWires v+2)) := ‖ψ x‖^2
  change (∑ x, f (e x)) = 1
  rw [e.sum_comp f]
  change bornWeight ψ = _
  unfold ψ
  rw [MBQCNativeTerminal.terminalPauli_bornWeight]
  exact (runLayered_preserves_born_weight _ _).trans (MBQCRecordedCopy.plusRows_normalized _)

theorem fixedTarget_resourceMarginal (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (order : Bool)
    (π : Equiv.Perm (Fin (3*7^v))) (d : MBQCDimensions) (hRows : k.physicalWires v+2 = d.1) (B : MBQCCopyReplay) :
    let keys := fun r : Fin (k.physicalWires v+2) => B.outputKey d.2 r.val
    let e := (k.resourceEmbedding v).trans (finCongr hRows).toEmbedding
    let ψ := MBQCRecordedCopy.fixedTarget d hRows B (k.preparationSlots v π order)
    let result := k.terminalResourceState v order π keys
    HNTest.NativeMeasurement.referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) = Matrix.vecMulVec result (star result) := by
  intro keys e ψ result
  let rest (x : Qubits d.1) := k.terminalSpareState v keys (x ∘ finCongr hRows)
  have hSpare (x : Qubits d.1) (i : Fin (k.resourceRows v)) (b : Bool) : rest (Function.update x (e i) b) = rest x := by
    apply k.fixedTarget_spares_dependOff v d hRows keys
    intro r hr
    exact Function.update_of_ne (fun he => hr ⟨i,he.symm⟩) _ _
  rw [referenceMarginal_of_product e result rest ψ (k.fixedTarget_resourceFactor v hv order π d hRows B) hSpare
    (k.terminalResourceState_normalized v order π keys),k.fixedTarget_normalized v order π d hRows B]
  simp

end

end QSampVerif.PreparationTreeKind
