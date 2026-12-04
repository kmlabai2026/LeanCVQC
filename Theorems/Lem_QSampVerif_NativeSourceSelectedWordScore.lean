import Theorems.Lem_QSampVerif_NativeSourcePhaseCutReality
import Theorems.Lem_QSampVerif_NativePublicSourceResidual

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The selected source word is scored across the entire original
recorded history. The same continuation reads the actual packet, raw
reply and reconstructed label for either question. -/
noncomputable def nativeSourceCutWordValue {n k : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (x : NativeSourcePublicState n k) (finish : NativeSourcePublicState n (k+1) →ₗ[ℝ] ℝ)
    (word : PublicSourceResidualWord) (question : Question 9) : ℝ :=
  let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
  ∑ history ∈ x.support, ∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
    let select := nativeSourcePublicSelection S κ L first packet
    let ρ := nativeSourceFilteredQuestion S κ L first next anchor question (select question) (x history)
    let σ := markedAnswerRead v (nativeWordChannel (word.circuit (nativeSourceWidth n k) axes) ρ)
    finish (Finsupp.single (history++[(packet.1,packet.2,v)]) (Matrix.reindex e e σ))

/-- Each tested question keeps its literal key seed, encryption seed,
and original measured reply until the continuation. This also holds
when the earlier protected history has an unnormalized incoming block. -/
theorem nativeSourceCutWordValue_eq_records {n k : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (x : NativeSourcePublicState n k) (finish : NativeSourcePublicState n (k+1) →ₗ[ℝ] ℝ)
    (word : PublicSourceResidualWord) (question : Question 9)
    (hq : question = reference ∨ ∃ W, question = preparationQuestion 9 W) :
    let w := nativeSourceWidth n k
    let e := (retainedLayoutBasis w).symm
    nativeSourceCutWordValue S κ L first next anchor axes reference x finish word question =
      ∑ history ∈ x.support, ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9,
        let packet := nativeSourceOriginalPacket S κ L first question r
        let K := (retainedRecordOperator S κ L first next anchor question r).submatrix (retainedLayoutBasis w) id
        let σ := markedAnswerRead v (nativeWordChannel (word.circuit w axes) (K * x history * Kᴴ))
        finish (Finsupp.single (history++[(packet.1,packet.2,v)]) (Matrix.reindex e e σ)) := by
  intro w e
  unfold nativeSourceCutWordValue
  apply Finset.sum_congr rfl
  intro h _
  let packet := nativeSourceOriginalPacket S κ L first question
  let K (r : SourceRecord S κ L first) :=
    (retainedRecordOperator S κ L first next anchor question r).submatrix (retainedLayoutBasis w) id
  let F (p : Str × Str) (v : Qubits 9) : RetainedDensity w →ₗ[ℝ] ℝ :=
    finish.comp ((Finsupp.lsingle (h++[(p.1,p.2,v)])).comp
      ((Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap.comp
        ((markedAnswerRead v).comp (nativeWordChannel (word.circuit w axes)))))
  change (∑ p ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
    F p v (∑ r ∈ Finset.univ.filter (fun r => packet r = p), K r * x h * (K r)ᴴ)) =
    ∑ r, ∑ v : Qubits 9, F (packet r) v (K r * x h * (K r)ᴴ)
  have hMem (r : SourceRecord S κ L first) (_ : r ∈ Finset.univ) :
      packet r ∈ nativePublicSourcePacketSupport S κ L first reference :=
    nativePublicSourcePacketSupport_mem S κ L first reference question r hq
  rw [← Finset.sum_fiberwise_of_maps_to hMem (fun r => ∑ v : Qubits 9, F (packet r) v (K r * x h * (K r)ᴴ))]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [(Finset.mem_filter.mp hr).2]

/-- Cutting the original chronology at the selected ciphertext and
expanding its signed residual gives one score over the complete
previous and future raw histories. The coefficient bound can be applied
after summing those histories in each physical comparison. -/
theorem nativeSourceOriginalWindows_selected_residual_wordScore
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (retained : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (axes : ℕ → SourceAxisRequest) (reference : Question 9) (j : Fin windows.before.length)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] ℝ) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let R := nativeSourceResidualTransform S κ L first next choose j.val
    ∃ x : NativeSourcePublicState P.n j.val,
      ∃ tail : NativeSourcePublicState P.n (j.val+1) →ₗ[ℝ] NativeSourcePublicState P.n windows.before.length,
        (∀ op : NativeSourcePublicState P.n j.val →ₗ[ℝ] NativeSourcePublicState P.n (j.val+1),
          nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (Function.update retained j op) = tail (op x)) ∧
        finish (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (Function.update retained j R)) =
          publicSourceResidualScore
            (nativeSourceCutWordValue (n := P.n) S κ L (first j.val) (next j.val) (anchor j.val)
              (axes j.val) reference x (finish.comp tail)) (axes j.val) reference := by
  intro first next choose R
  obtain ⟨x,tail,hCut⟩ := nativeSourceOriginalWindows_selected_cut P S κ L ρ windows anchor decode request retained j
  refine ⟨x,tail,hCut,?_⟩
  let C := finish.comp tail
  let e := (retainedLayoutBasis (nativeSourceWidth P.n j.val)).symm
  rw [hCut R]
  change C (R x) = _
  have hSelected := nativeSourceResidualTransform_observable S κ L first next choose j.val x C
  change C (R x) = _ at hSelected
  rw [hSelected]
  unfold nativeSourceCutWordValue
  rw [publicSourceResidualScore_sum]
  apply Finset.sum_congr rfl
  intro history _
  change (∑ r ∈ nativeSourceQuestionSupport S κ L (first j.val) reference,
      let select := nativeSourcePublicSelection S κ L (first j.val) (r.1,r.2.1)
      let σ := nativeSourceFilteredResidualMap S κ L (first j.val) (next j.val)
        (anchor j.val) (axes j.val) reference select (x history) r.2.2
      C (Finsupp.single (history++[r]) (Matrix.reindex e e σ))) = _
  rw [nativeSourceQuestionSupport_sum_packets,publicSourceResidualScore_sum]
  apply Finset.sum_congr rfl
  intro packet _
  rw [publicSourceResidualScore_sum]
  apply Finset.sum_congr rfl
  intro v _
  let F : Matrix (RetainedBasis (nativeSourceWidth P.n j.val)) (RetainedBasis (nativeSourceWidth P.n j.val)) ℂ →ₗ[ℝ] ℝ :=
    C.comp ((Finsupp.lsingle (history++[(packet.1,packet.2,v)])).comp
      (Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap)
  exact (publicSourceResidualScore_eq_filtered S κ L (first j.val) (next j.val) (anchor j.val)
    (axes j.val) reference (nativeSourcePublicSelection S κ L (first j.val) packet) (x history) v F).symm

end QSampVerif.HNTest.NativeLabel
