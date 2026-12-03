import Theorems.Lem_QSampVerif_NativeSourceWindowCut
import Theorems.Lem_QSampVerif_NativePublicResidualBlockJoin

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private def sourcePacketWithLabel : NativeSourcePublicRecord ≃ (Str × Str) × Qubits 9 :=
  (Equiv.prodAssoc Str Str (Qubits 9)).symm

private theorem sourcePacketWithLabel_mem {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (reference : Question 9) (r : NativeSourcePublicRecord) :
    r ∈ nativeSourceQuestionSupport S κ L first reference ↔
      sourcePacketWithLabel r ∈ (nativePublicSourcePacketSupport S κ L first reference).product Finset.univ := by
  rw [Finset.product_eq_sprod,Finset.mem_product]
  constructor
  · intro h
    obtain ⟨⟨⟨q,raw⟩,v⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Finset.mem_image.mpr ⟨(q,raw),Finset.mem_univ _,rfl⟩,Finset.mem_univ _⟩
  · intro h
    obtain ⟨⟨q,raw⟩,_,hp⟩ := Finset.mem_image.mp h.1
    refine Finset.mem_image.mpr ⟨((q,raw),r.2.2),Finset.mem_univ _,?_⟩
    exact sourcePacketWithLabel.injective (Prod.ext hp rfl)

/-- Reindex the literal public selected-record support by the original
packet and raw first reply, followed by its reconstructed label. -/
theorem nativeSourceQuestionSupport_sum_packets {n : ℕ} {A : Type*} [AddCommMonoid A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (reference : Question 9)
    (f : NativeSourcePublicRecord → A) :
    (∑ r ∈ nativeSourceQuestionSupport S κ L first reference, f r) =
    ∑ p ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9, f (p.1,p.2,v) := by
  let d := (nativePublicSourcePacketSupport S κ L first reference).product (Finset.univ : Finset (Qubits 9))
  have hSum : (∑ r ∈ nativeSourceQuestionSupport S κ L first reference, f r) =
      ∑ t ∈ d, f (sourcePacketWithLabel.symm t) := by
    apply Finset.sum_bij (fun r _ => sourcePacketWithLabel r)
    · intro r hr
      exact (sourcePacketWithLabel_mem S κ L first reference r).mp hr
    · intro a _ b _ hab
      exact sourcePacketWithLabel.injective hab
    · intro t ht
      refine ⟨sourcePacketWithLabel.symm t,?_,sourcePacketWithLabel.apply_symm_apply t⟩
      apply (sourcePacketWithLabel_mem S κ L first reference (sourcePacketWithLabel.symm t)).mpr
      simpa only [sourcePacketWithLabel.apply_symm_apply] using ht
    · intro r _
      rw [sourcePacketWithLabel.symm_apply_apply]
  rw [hSum]
  unfold d
  rw [Finset.product_eq_sprod,Finset.sum_product]
  rfl

/-- At one selected source position, the complete original chronological
experiment reduces exactly to its earlier recorded operator, the
ciphertext-resolved replacement map, and the later original
continuation. Both the prefix and the finish keep the common reports. -/
theorem nativeSourceOriginalWindows_selected_residual_records
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (retained : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (j : Fin windows.before.length)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] ℝ) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let R := nativeSourceResidualTransform S κ L first next choose j.val
    ∃ x : NativeSourcePublicState P.n j.val,
      ∃ C : NativeSourcePublicState P.n (j.val+1) →ₗ[ℝ] ℝ,
        finish (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (Function.update retained j R)) =
          ∑ history ∈ x.support,
            let c := choose j.val history
            let e := (retainedLayoutBasis (nativeSourceWidth P.n j.val)).symm
            ∑ packet ∈ nativePublicSourcePacketSupport S κ L (first j.val) c.reference, ∑ v : Qubits 9,
              let select := nativeSourcePublicSelection S κ L (first j.val) packet
              let σ := nativeSourceFilteredResidualMap S κ L (first j.val) (next j.val) c.anchor c.axes c.reference select (x history) v
              C (Finsupp.single (history++[(packet.1,packet.2,v)]) (Matrix.reindex e e σ)) := by
  intro first next R
  obtain ⟨x,tail,hCut⟩ := nativeSourceOriginalWindows_selected_cut P S κ L ρ windows anchor decode request retained j
  let C := finish.comp tail
  refine ⟨x,C,?_⟩
  have h := nativeSourceResidualTransform_observable S κ L first next choose j.val x C
  change C (R x) = _ at h
  calc
    _ = C (R x) := congrArg finish (hCut R)
    _ = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro history _
      exact nativeSourceQuestionSupport_sum_packets S κ L (first j.val) (choose j.val history).reference _

end QSampVerif.HNTest.NativeLabel
