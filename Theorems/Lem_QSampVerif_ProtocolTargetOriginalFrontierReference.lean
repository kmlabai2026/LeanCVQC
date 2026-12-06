import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCleanPlacement
import Theorems.Lem_QSampVerif_DistillationLiveReference

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12400
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

noncomputable section

private theorem packetBit_inj : Function.Injective packetBit := by
  intro x y h
  cases x <;> cases y <;> simp [packetBit] at h ⊢

private theorem placedLive_eq_iff {v roles ambient : ℕ} (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (x y : Qubits ambient) :
    (ambientPacketBasis p x).1 = (ambientPacketBasis p y).1 ↔ ∀ w ∈ Set.range p, x w = y w := by
  constructor
  · intro h w hw
    obtain ⟨⟨a,u⟩,rfl⟩ := hw
    have he := congrFun (congrFun h a) (finProdFinEquiv.symm u)
    rw [ambientPacketBasis_used,ambientPacketBasis_used,finProdFinEquiv.apply_symm_apply] at he
    exact packetBit_inj he
  · intro h
    funext a u
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    exact congrArg packetBit (h _ ⟨_,rfl⟩)

/-- Keep the same outside amplitude when the retained forest is indexed in the original target packet chart. -/
def targetPlacedFrontierOutside {v lam ambient roles : ℕ} {C : TargetCircuit}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (hRange : Set.range p = chart.initialWires) (ξ : AmbientPacketReference p → ℂ) :
    TargetInitialOutside chart → ℂ :=
  fun r => ξ (fun w => r ⟨w.val,fun hw => w.2 ((Set.ext_iff.mp hRange w.val).mpr hw)⟩)

/-- The target's normalized chronological reference is exactly the completed forest reference on the same original ambient density. -/
theorem targetOriginalInitialPlacement_frontierReference {v lam ambient roles : ℕ} {C : TargetCircuit}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (hRange : Set.range p = chart.initialWires) (hSurj : Function.Surjective (targetPhysicalInitialRead chart))
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (ξ : AmbientPacketReference p → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let η := targetPlacedFrontierOutside chart p hRange ξ
    let E := targetOriginalInitialPlacement chart hOut split tracks η
    let A := ambientPacketBasis p
    E * nativePacketUniformReference B * Eᴴ = (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix A A := by
  intro B η E A
  let d : B ≃ TargetGateBoundaryBasis v lam C Unit 0 :=
    Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
  let read (x : Qubits ambient) : B := d.symm (targetPhysicalInitialRead chart x)
  let outside (x : Qubits ambient) : TargetInitialOutside chart := fun w => x w.val
  have hOutCoord (x : Qubits ambient) : η (outside x) = ξ (A x).2 := by
    apply congrArg ξ
    funext w
    exact (ambientPacketBasis_unused p x w).symm
  have hSame (x y : Qubits ambient) : read x = read y ↔ (A x).1 = (A y).1 := by
    have hCore {a b : Qubits ambient} (h : (A a).1 = (A b).1) : targetPhysicalInitialRead chart a = targetPhysicalInitialRead chart b :=
      targetPhysicalInitialRead_eq_on_wires chart a b (fun w hw => (placedLive_eq_iff p a b).1 h w (hRange.symm ▸ hw))
    constructor
    · intro h
      let z := A.symm ((A y).1,(A x).2)
      have hz : A z = ((A y).1,(A x).2) := A.apply_symm_apply _
      have hzCore := congrArg Prod.fst hz
      have hRead : targetPhysicalInitialRead chart x = targetPhysicalInitialRead chart z :=
        (d.symm.injective h).trans (hCore hzCore).symm
      have hOutside : outside x = outside z := by
        funext w
        let u : {w : Fin ambient // w ∉ Set.range p} := ⟨w.val,fun h => w.2 ((Set.ext_iff.mp hRange w.val).mp h)⟩
        exact (ambientPacketBasis_unused p x u).symm.trans
          ((congrFun (congrArg Prod.snd hz).symm u).trans (ambientPacketBasis_unused p z u))
      have hxz := targetPhysicalInitialRead_joint_injective chart (Prod.ext hRead hOutside)
      exact (congrArg (fun u => (A u).1) hxz).trans hzCore
    · exact fun h => congrArg d.symm (hCore h)
  let defaultOutside : AmbientPacketReference p := fun _ => false
  let toTarget (a : RegisterBasis v roles) := read (A.symm (a,defaultOutside))
  have hTo : Function.Bijective toTarget := by
    constructor
    · intro a b h
      have he := (hSame (A.symm (a,defaultOutside)) (A.symm (b,defaultOutside))).mp h
      simpa only [A.apply_symm_apply] using he
    · intro q
      obtain ⟨x,hx⟩ := hSurj (d q)
      refine ⟨(A x).1,?_⟩
      have hxCore := congrArg Prod.fst (A.apply_symm_apply ((A x).1,defaultOutside))
      have he : read (A.symm ((A x).1,defaultOutside)) = read x :=
        (hSame (A.symm ((A x).1,defaultOutside)) x).2 hxCore
      exact he.trans ((congrArg d.symm hx).trans (d.symm_apply_apply q))
  have hCard := Fintype.card_congr (Equiv.ofBijective toTarget hTo)
  have hMatrix := targetPlacedReference_uniformDensity read outside η
  refine hMatrix.trans ?_
  ext x y
  simp only [liveReference,nativePacketUniformReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,Matrix.vecMulVec_apply,amplitudeDensity,Pi.star_apply,hOutCoord,hCard,hSame]

/-- The final target budget is exactly the last physical ambient reference charge for the same earlier operator. -/
theorem targetOriginalInitialPlacement_frontierMass {v lam n ambient roles : ℕ} {C : TargetCircuit}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (hRange : Set.range p = chart.initialWires) (hSurj : Function.Surjective (targetPhysicalInitialRead chart))
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (ξ : AmbientPacketReference p → ℂ) (K : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let η := targetPlacedFrontierOutside chart p hRange ξ
    let Ω := nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)
    let E := targetOriginalInitialPlacement chart hOut split tracks η
    let A := ambientPacketBasis p
    refMass Ω (K * E) = refMass ((liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix A A) K := by
  intro η Ω E A
  have hRef := targetOriginalInitialPlacement_frontierReference chart p hRange hSurj hOut split tracks ξ
  change E * Ω * Eᴴ = _ at hRef
  rw [← hRef]
  unfold refMass
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

end

end QSampVerif
