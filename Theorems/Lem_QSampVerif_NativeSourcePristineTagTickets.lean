import Theorems.Lem_QSampVerif_NativeSourceOriginalTagSetup
import Theorems.Lem_QSampVerif_NativeSourcePristineLabelSum

set_option autoImplicit false
set_option maxRecDepth 9200
set_option maxHeartbeats 3300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical BigOperators

/-- The physical pristine sites select their true original attempt
ticket. Surplus preparations and test tickets stay in the complement. -/
def nativeSourcePristineAttemptEmbedding {r : ℕ} [NeZero r] (marks : Finset (RSPTagVertex r))
    (pick : ℕ → Bool) (N : ℕ) (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r) :
    NativeSourcePristineSite r marks ↪ Fin N :=
  ((Function.Embedding.subtype fun v => v ∉ marks).trans (rspTagVertexOrder r).toEmbedding).trans
    ((finCongr hFull.symm).toEmbedding.trans (nativeSourceRetainedAttemptEmbedding pick (r*r) N))

/-- Restrict the independent exact tag assignments to a selected
physical set of original attempt clocks and its disjoint complement. -/
noncomputable def nativeSourceExactTagTicketSplit {I : Type*} {N : ℕ} (e : I ↪ Fin N) :
    (Fin N → Fin 8 → Axis) ≃ (I → Fin 8 → Axis) × ({j : Fin N // j ∉ Set.range e} → Fin 8 → Axis) :=
  let split := Equiv.piEquivPiSubtypeProd (fun j : Fin N => j ∈ Set.range e) (fun _ => Fin 8 → Axis)
  let eqRange := Equiv.ofInjective e e.injective
  split.trans ((Equiv.piCongrLeft (fun _ => Fin 8 → Axis) eqRange.symm).prodCongr (Equiv.refl _))

theorem nativeSourceExactTagTicketSplit_source {I : Type*} {N : ℕ} (e : I ↪ Fin N)
    (a : Fin N → Fin 8 → Axis) (i : I) :
    (nativeSourceExactTagTicketSplit e a).1 i = a (e i) := by
  simp only [nativeSourceExactTagTicketSplit,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.piEquivPiSubtypeProd_apply,Prod.map_fst]
  simp [Equiv.piCongrLeft_apply_eq_cast]

theorem nativeSourceExactTagTicketSplit_other {I : Type*} {N : ℕ} (e : I ↪ Fin N)
    (a : Fin N → Fin 8 → Axis) (j : {j : Fin N // j ∉ Set.range e}) :
    (nativeSourceExactTagTicketSplit e a).2 j = a j.val := rfl

/-- In each exact-axis low-order branch, the fresh tag tickets and the
retained reported bits at pristine sites admit the independent original
checked coordinates, with all complementary fields carried along. -/
theorem nativeSourcePristineTagTicket_sum {r N : ℕ} [NeZero r] (marks : Finset (RSPTagVertex r))
    (e : NativeSourcePristineSite r marks ↪ Fin N)
    (f : (Fin N → Fin 8 → Axis) → (NativeSourcePristineSite r marks → Qubits 9) → ℝ) :
    let I := NativeSourcePristineSite r marks
    let Rest := {j : Fin N // j ∉ Set.range e}
    let tag := nativeSourceExactTagTicketSplit e
    let labels := nativeSourcePristineLabelEquiv r marks
    (∑ a : Fin N → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (a i)) * ∑ v : I → Qubits 9, f a v) =
      ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N *
        ∑ other : Rest → Fin 8 → Axis, ∑ comp : I → Bool,
          ∑ unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool,
          ∑ checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel,
            let z := labels.symm ((checked,unchecked),comp)
            f (tag.symm ((fun i => (z i).1),other)) (fun i => (z i).2) := by
  intro I Rest tag labels
  let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
  have hUniform (a : Fin N → Fin 8 → Axis) : (∏ i, sourceDiagnosticExactLaw (a i)) = w := by
    simp only [sourceDiagnosticExactLaw,w,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp only [hUniform,← Finset.mul_sum]
  apply congrArg (fun z : ℝ => w*z)
  let g (a : Fin N → Fin 8 → Axis) := ∑ v : I → Qubits 9, f a v
  change (∑ a, g a) = _
  rw [← Equiv.sum_comp tag.symm g,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro other _
  let phase (z : NativeSourcePristineChoice r marks) := f (tag.symm ((fun i => (z i).1),other)) (fun i => (z i).2)
  let both := Equiv.arrowProdEquivProdArrow I (fun _ => Fin 8 → Axis) (fun _ => Qubits 9)
  have hSum : (∑ a : I → Fin 8 → Axis, ∑ v : I → Qubits 9, f (tag.symm (a,other)) v) = ∑ z, phase z := by
    rw [← Equiv.sum_comp both.symm phase,Fintype.sum_prod_type]
    rfl
  exact hSum.trans (nativeSourcePristineLabel_sum r marks phase)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
