import Theorems.Lem_QSampVerif_NativeSourceMarkedSideDensity

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

/-- A selected question's contribution can be summed over its original
private records and measured labels. Its public support may also contain
packets from other questions, whose corresponding fibers are empty. -/
theorem nativeSourceQuestionSupport_sum_selected {n : ℕ} {T : Type*} [AddCommMonoid T]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (reference : Question 9) (q : Option SourceAxisRequest)
    (F : NativeSourcePublicRecord → SourceRecord S κ L first → T) :
    let question := q.elim reference (preparationQuestion 9)
    let asPublic (r : SourceRecord S κ L first) (label : Qubits 9) : NativeSourcePublicRecord :=
      let packet := nativeSourceOriginalPacket S κ L first question r
      (packet.1,packet.2,label)
    (∑ p ∈ nativeSourceQuestionSupport S κ L first reference,
      ∑ r ∈ nativeSourcePublicSelection S κ L first (p.1,p.2.1) question, F p r) =
      ∑ r : SourceRecord S κ L first, ∑ label : Qubits 9, F (asPublic r label) r := by
  intro question asPublic
  let Raw := SourceRecord S κ L first × Qubits 9
  let read (r : Raw) := asPublic r.1 r.2
  let support := nativeSourceQuestionSupport S κ L first reference
  have hRead (r : Raw) : read r ∈ support :=
    Finset.mem_image.mpr ⟨((q,r.1),r.2),Finset.mem_univ _,rfl⟩
  have hFiber (p : NativeSourcePublicRecord) (r : Raw) : read r = p ↔
      r.1 ∈ nativeSourcePublicSelection S κ L first (p.1,p.2.1) question ∧ r.2 = p.2.2 := by
    unfold read asPublic nativeSourcePublicSelection
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.ext_iff]
    tauto
  change (∑ p ∈ support, ∑ r ∈ nativeSourcePublicSelection S κ L first (p.1,p.2.1) question, F p r) = _
  calc
    _ = ∑ p ∈ support, ∑ r ∈ (Finset.univ : Finset Raw).filter (fun r => read r = p), F (read r) r.1 := by
      apply Finset.sum_congr rfl
      intro p _
      refine Finset.sum_nbij' (fun r => (r,p.2.2)) Prod.fst ?_ ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hFiber p (r,p.2.2)).mpr ⟨hr,rfl⟩⟩
      · intro r hr
        exact ((hFiber p r).mp (Finset.mem_filter.mp hr).2).1
      · intro r hr
        rfl
      · intro r hr
        exact Prod.ext rfl ((hFiber p r).mp (Finset.mem_filter.mp hr).2).2.symm
      · intro r hr
        exact congrArg (fun a => F a r) ((hFiber p (r,p.2.2)).mpr ⟨hr,rfl⟩).symm
    _ = ∑ r : Raw, F (read r) r.1 := Finset.sum_fiberwise_of_maps_to (fun r _ => hRead r) _
    _ = _ := Fintype.sum_prod_type _

/-- Marginalizing the public packet after a marked call leaves exactly
the direct sum over the inherited or forced diagnosis and original raw
records. The continuation still sees the entire original public packet. -/
theorem nativeSourceMarkedRecordFold_sum_public {n : ℕ} {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (reference : Question 9)
    (force : Option (Fin 19)) (axes : SourceAxisRequest)
    (F : NativeSourcePublicRecord → SourceAxisRequest → SourceRecord S κ L first → Qubits 19 → T) :
    let support := nativeSourceQuestionSupport S κ L first reference
    let read (a : SourceAxisRequest) (r : SourceRecord S κ L first) (label : Qubits 9) : NativeSourcePublicRecord :=
      let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
      (packet.1,packet.2,label)
    (∑ p ∈ support, nativeSourceMarkedRecordFold force axes
      (fun a => nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 a)) (F p)) =
      nativeSourceMarkedRecordFold force axes (fun _ => Finset.univ)
        (fun a r w => ∑ label : Qubits 9, F (read a r label) a r w) := by
  intro support read
  cases force with
  | none =>
    simp only [nativeSourceMarkedRecordFold]
    exact nativeSourceQuestionSupport_sum_selected S κ L first reference (some axes) (fun p r => F p axes r (fun _ => false))
  | some i =>
    let α : ℝ := ((5 : ℝ)^8)⁻¹
    let β : ℝ := (1/2 : ℝ)^19
    simp only [nativeSourceMarkedRecordFold]
    rw [← Finset.smul_sum]
    apply congrArg (α • ·)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro fresh _
    let a := independentForcedAxes i fresh
    let selector (p : NativeSourcePublicRecord) := nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 a)
    let inner (p : NativeSourcePublicRecord) (r : SourceRecord S κ L first) := β • ∑ w : Qubits 19, F p a r w
    have hPacket : (∑ p ∈ support, ∑ r ∈ selector p, inner p r) =
        ∑ r : SourceRecord S κ L first, ∑ label : Qubits 9, inner (read a r label) r :=
      nativeSourceQuestionSupport_sum_selected S κ L first reference (some a) inner
    change (∑ p ∈ support, ∑ r ∈ selector p, inner p r) = _
    rw [hPacket]
    apply Finset.sum_congr rfl
    intro r _
    simp only [inner,← Finset.smul_sum]
    exact congrArg (β • ·) (Finset.sum_comm (s := Finset.univ) (t := Finset.univ))

/-- The local positive marked density before the reserved response sums
the exact record operator with its private diagnosis and twirl weights. -/
theorem nativeSourceMarkedSidePacketDensity_recordFold {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (right : Bool)
    (p : NativeSourcePublicRecord) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let D (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (twirl : Qubits 19) :=
      let op (label : Qubits 9) := nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label
      if markedReconstructsLabel (.paired f) then op p.2.2 * ρ * (op p.2.2)ᴴ
      else if p.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode r) then
        op (fun _ => false) * ρ * (op (fun _ => false))ᴴ
      else 0
    nativeSourceMarkedSidePacketDensity S κ L first next c f right p ρ =
      nativeSourceMarkedRecordFold f.1.1 c.axes
        (fun axes => nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 axes)) D := by
  intro D
  let A := Matrix (Qubits n) (Qubits n) ℂ
  let B := Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ
  let op (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (label : Qubits 9) :=
    nativeSourceMarkedSideRecordOp S κ L first next c f right a r w label
  let sandwich (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (label : Qubits 9) :
      Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
    { toFun := fun X => op a r w label * X * (op a r w label)ᴴ
      map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
      map_smul' z X := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  let branch (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) : A →ₗ[ℝ] B :=
    if markedReconstructsLabel (.paired f) then sandwich a r w p.2.2
    else if p.2.2 = preparationBits (oldSourceLabel S κ L first a c.decode r) then sandwich a r w (fun _ => false)
    else 0
  let select (a : SourceAxisRequest) := nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 a)
  let eval : (A →ₗ[ℝ] B) →ₗ[ℝ] B := LinearMap.applyₗ ρ
  change eval (nativeSourceMarkedRecordFold f.1.1 c.axes select branch) = nativeSourceMarkedRecordFold f.1.1 c.axes select D
  rw [nativeSourceMarkedRecordFold_map]
  have hBranch : (fun a r w => eval (branch a r w)) = D := by
    funext a r w
    by_cases hRec : markedReconstructsLabel (.paired f) = true
    · simp only [branch,D,if_pos hRec]
      rfl
    · by_cases hLab : p.2.2 = preparationBits (oldSourceLabel S κ L first a c.decode r)
      · simp only [branch,D,if_neg hRec,if_pos hLab]
        rfl
      · simp only [branch,D,if_neg hRec,if_neg hLab]
        rfl
  rw [hBranch]

end QSampVerif.HNTest.NativeLabel
