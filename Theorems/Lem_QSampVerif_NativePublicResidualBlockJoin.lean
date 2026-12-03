import Theorems.Lem_QSampVerif_NativePublicResidualRecordReplay
import Theorems.Lem_QSampVerif_NativeSourcePublicFamilies

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable def nativePublicSourcePacketSupport {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Question 9) : Finset (Str × Str) :=
  Finset.univ.image (fun p : Option SourceAxisRequest × SourceRecord S κ L first =>
    nativeSourceOriginalPacket S κ L first (p.1.elim ref (preparationQuestion 9)) p.2)

private theorem nativePublicSourcePacketSupport_mem {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref q : Question 9) (r : SourceRecord S κ L first)
    (hq : q = ref ∨ ∃ W, q = preparationQuestion 9 W) :
    nativeSourceOriginalPacket S κ L first q r ∈ nativePublicSourcePacketSupport S κ L first ref := by
  rcases hq with rfl | ⟨W,rfl⟩
  · exact Finset.mem_image.mpr ⟨(none,r),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨(some W,r),Finset.mem_univ _,rfl⟩

/-- The record-conditioned question density for a pure physical input
is the original preparation ket on exactly those raw records. -/
theorem nativeSourceFilteredQuestion_pure {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (q : Question 9) (select : Finset (SourceRecord S κ L first)) (ψ : QState n) :
    nativeSourceFilteredQuestion S κ L first B anchor q select (Matrix.vecMulVec ψ (star ψ)) =
      ∑ r ∈ select,
        let φ := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ
          compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r)
        Matrix.vecMulVec φ (star φ) := by
  unfold nativeSourceFilteredQuestion
  apply Finset.sum_congr rfl
  intro r _
  let K := retainedRecordOperator S κ L first B anchor q r
  change (K * Matrix.vecMulVec ψ (star ψ) * Kᴴ).submatrix (retainedLayoutBasis n) (retainedLayoutBasis n) = _
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,retainedRecordOperator_mulVec]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,retainedLayoutState,LinearMap.coe_mk,
    AddHom.coe_mk,Equiv.symm_apply_apply]

/-- The relative readout of a fixed public native continuation on each
reconstructed-answer branch, including the original challenge packet
and raw reply copied to the physical record banks. -/
def PublicResidualSuffixMatches {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (w : PublicSourceResidualWord) (q : Question 9)
    (finish : NativeSourcePublicRecord → Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ) : Prop :=
  ∀ r : SourceRecord S κ L first,
      let keys := S.gen κ L (List.ofFn r.1)
      let ct := S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn r.2.1)
      let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
        (runLayered prep (zeroState n)) r
      let state := runLayered (w.circuit n axes) (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ))
      let packed := publicResidualRecordKet first prep K C keys.2 ct r.2.2 state
      nativeWordReadout body answer (Matrix.vecMulVec packed (star packed)) =
        ∑ v : Qubits 9, finish (tup [keys.2,ct],List.ofFn r.2.2,v)
          (markedAnswerRead v (Matrix.vecMulVec state (star state)))

/-- A physical suffix that reads the reconstructed answer through its
exact report instrument has the same public-record evaluation as the
selected-block readout. The premise specifies its literal record action
on the chart returned by the physical challenge and residual word. -/
theorem nativePublicResidualWordValue_eq_filteredRecords {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (w : PublicSourceResidualWord) (ref q : Question 9) (hq : q = ref ∨ ∃ W, q = preparationQuestion 9 W)
    (finish : NativeSourcePublicRecord → Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ)
    (hSuffix : PublicResidualSuffixMatches S κ L K C first B prep anchor axes body answer w q finish) :
    let ψ := runLayered prep (zeroState n)
    nativePublicResidualWordValue S κ L K C first B prep anchor axes body answer w q =
      ∑ packet ∈ nativePublicSourcePacketSupport S κ L first ref,
        ∑ v : Qubits 9, finish (packet.1,packet.2,v)
          (markedAnswerRead v (nativeWordChannel (w.circuit n axes)
            (nativeSourceFilteredQuestion S κ L first B anchor q (nativeSourcePublicSelection S κ L first packet q)
              (Matrix.vecMulVec ψ (star ψ))))) := by
  intro ψ
  rw [nativePublicResidualWordValue_eq_records]
  unfold PublicResidualSuffixMatches at hSuffix
  simp only [hSuffix,nativeSourceFilteredQuestion_pure,map_sum,nativeWordChannel_dyad]
  let project := nativeSourceOriginalPacket S κ L first q
  let Z (r : SourceRecord S κ L first) :=
    let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r
    let state := runLayered (w.circuit n axes) (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ))
    Matrix.vecMulVec state (star state)
  let F (packet : Str × Str) (r : SourceRecord S κ L first) :=
    ∑ v : Qubits 9, finish (packet.1,packet.2,v) (markedAnswerRead v (Z r))
  change (∑ r, F (project r) r) = ∑ packet ∈ nativePublicSourcePacketSupport S κ L first ref,
    ∑ v : Qubits 9, ∑ r ∈ (Finset.univ.filter fun r => project r = packet),
      finish (packet.1,packet.2,v) (markedAnswerRead v (Z r))
  have hm (r : SourceRecord S κ L first) (_ : r ∈ Finset.univ) :
      project r ∈ nativePublicSourcePacketSupport S κ L first ref :=
    nativePublicSourcePacketSupport_mem S κ L first ref q r hq
  calc
    _ = ∑ packet ∈ nativePublicSourcePacketSupport S κ L first ref,
        ∑ r ∈ Finset.univ.filter (fun r => project r = packet), F (project r) r :=
      (Finset.sum_fiberwise_of_maps_to hm (fun r => F (project r) r)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro packet _
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun r => project r = packet)]
      apply Finset.sum_congr rfl
      intro r hr
      have hp : project r = packet := (Finset.mem_filter.mp hr).2
      rw [hp]

/-- The actual public challenge score is exactly the sum of all signed
blocks retained by the continuation. The finite public support includes
every counterfactual packet the selected residual can send. -/
theorem nativePublicSourceResidual_eq_filteredSum {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (ref : Question 9)
    (finish : NativeSourcePublicRecord → Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ)
    (hSuffix : ∀ w q, q = ref ∨ (∃ W, q = preparationQuestion 9 W) →
      PublicResidualSuffixMatches S κ L K C first B prep anchor axes body answer w q finish) :
    let ψ := runLayered prep (zeroState n)
    publicSourceResidualScore (nativePublicResidualWordValue S κ L K C first B prep anchor axes body answer) axes ref =
      ∑ packet ∈ nativePublicSourcePacketSupport S κ L first ref, ∑ v : Qubits 9, finish (packet.1,packet.2,v)
        (nativeSourceFilteredResidualMap S κ L first B anchor axes ref (nativeSourcePublicSelection S κ L first packet)
          (Matrix.vecMulVec ψ (star ψ)) v) := by
  intro ψ
  let ρ := Matrix.vecMulVec ψ (star ψ)
  let value (packet : Str × Str) (v : Qubits 9) (w : PublicSourceResidualWord) (q : Question 9) :=
    finish (packet.1,packet.2,v) (markedAnswerRead v (nativeWordChannel (w.circuit n axes)
      (nativeSourceFilteredQuestion S κ L first B anchor q (nativeSourcePublicSelection S κ L first packet q) ρ)))
  let support := nativePublicSourcePacketSupport S κ L first ref
  calc
    _ = publicSourceResidualScore (fun w q => ∑ packet ∈ support, ∑ v, value packet v w q) axes ref :=
      publicSourceResidualScore_congr axes ref _ _ (fun w q hq =>
        nativePublicResidualWordValue_eq_filteredRecords S κ L K C first B prep anchor axes body answer w ref q hq finish
          (hSuffix w q hq))
    _ = _ := by
      rw [publicSourceResidualScore_sum]
      apply Finset.sum_congr rfl
      intro packet _
      rw [publicSourceResidualScore_sum]
      apply Finset.sum_congr rfl
      intro v _
      exact publicSourceResidualScore_eq_filtered S κ L first B anchor axes ref
        (nativeSourcePublicSelection S κ L first packet) ρ v (finish (packet.1,packet.2,v))

end QSampVerif.HNTest.NativeLabel
