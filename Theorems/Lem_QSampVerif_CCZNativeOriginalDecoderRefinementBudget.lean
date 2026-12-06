import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderClearRetireBudget

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)

/-- The compatible clear outcomes under the original decoder's strict
width and decoded-label guard. -/
abbrev OriginalDecoderLabelOutcomes {v ambient : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel) :=
  let path := originalDecoderLiteralReadPath cap F π decoded
  FutureUseOutcomes (fun _ => Width v) (fun i => path.select i (path.raw i))
    (fun i _ => path.accept i) 0 11

private theorem decoderLabel_eq_of_word {v ambient : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (i : Fin 11)
    (b b' : Fin 11 → BellLabel) (w : Word v)
    (h : w ∈ (originalDecoderLiteralReadPath cap F π b).accept i)
    (h' : w ∈ (originalDecoderLiteralReadPath cap F π b').accept i) : b i = b' i := by
  have strict (d : Fin 11 → BellLabel) (hd : w ∈ (originalDecoderLiteralReadPath cap F π d).accept i) :
      w ∈ strictBellWords v 1 π (fun _ => d i) := by
    change w ∈ (if hi : i.val < 11 then
      if 2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length then
        strictBellWords v 1 π (fun _ => d ⟨i.val,hi⟩) else ∅ else ∅) at hd
    rw [dif_pos i.isLt] at hd
    split at hd
    · exact hd
    · exact (Finset.notMem_empty _ hd).elim
  have h₁ := (Finset.mem_filter.mp (strict b h)).2 0
  have h₂ := (Finset.mem_filter.mp (strict b' h')).2 0
  exact Prod.ext (Option.some.inj (h₁.1.symm.trans h₂.1)) (Option.some.inj (h₁.2.symm.trans h₂.2))

private theorem decoderRow_trace {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [nativePlainMass,amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The complete original strict decoder outcome family, including the
decoded labels, consumes at most the incoming coherent clear mass. -/
theorem originalDecoderLiteralClearRows_totalMass_le {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (q : ℕ → Word v × Word v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ) :
    (∑ b : Fin 11 → BellLabel, ∑ y : OriginalDecoderLabelOutcomes π cap F b,
      nativePlainMass (originalDecoderLiteralClearRow π cap F b q φ y)) ≤
      ∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R, ‖φ x.1 x.2‖ ^ 2 := by
  let D := Fin 11 → BellLabel
  let Y (b : D) := OriginalDecoderLabelOutcomes π cap F b
  let path (b : D) := originalDecoderLiteralReadPath cap F π b
  let raw (b : D) (j : ℕ) := (path b).select j ((path b).raw j)
  let test (b : D) (j : ℕ) (_ : Word v) := (path b).accept j
  let word (t : Σ b : D, Y b) (j : ℕ) := nativePacketAbsoluteOutcomes (raw t.1) (test t.1) 11 t.2 j
  let report (t : Σ b : D, Y b) (j : Fin 11) := originalDecoderClearBell π (word t j+(q j).1)
  have hMem (t : Σ b : D, Y b) (j : Fin 11) : word t j ∈ (path t.1).accept j :=
    nativePacketAbsoluteOutcomes_mem (raw t.1) (test t.1) 11 t.2 j j.isLt
  have hInjective : Function.Injective report := by
    intro a b h
    have hWord (j : Fin 11) : word a j = word b j :=
      add_right_cancel (originalDecoderClearBell_injective π (congrFun h j))
    obtain ⟨u,y⟩ := a
    obtain ⟨u',y'⟩ := b
    have hu : u = u' := by
      funext j
      exact decoderLabel_eq_of_word π cap F j u u' (word ⟨u,y⟩ j) (hMem ⟨u,y⟩ j)
        ((hWord j).symm ▸ hMem ⟨u',y'⟩ j)
    subst u'
    have hy : y = y' := by
      apply (terminalReadOutcomesEquiv (raw u) (test u) 0 11).symm.injective
      funext j
      apply Subtype.ext
      have e : word ⟨u,y⟩ (0+j.val) = word ⟨u,y'⟩ (0+j.val) := (Nat.zero_add j.val).symm ▸ hWord j
      change nativePacketAbsoluteOutcomes (raw u) (test u) 11 y (0+j.val) =
        nativePacketAbsoluteOutcomes (raw u) (test u) 11 y' (0+j.val) at e
      rwa [nativePacketAbsoluteOutcomes_fin,nativePacketAbsoluteOutcomes_fin] at e
    rw [hy]
  let e : (Σ b : D, Y b) ↪ (Fin 11 → BellRecord v) := ⟨report,hInjective⟩
  let mass (w : Fin 11 → BellRecord v) := nativePlainMass (measureRawPairs v 11 φ w)
  let ξ (x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R) := φ x.1 x.2
  have hMass : ∑ w, mass w = nativePlainMass ξ := by
    calc
      _ = (∑ w, amplitudeDensity (measureRawPairs v 11 φ w)).trace.re := by
        simp only [Matrix.trace_sum,Complex.re_sum,decoderRow_trace,mass]
      _ = _ := by
        rw [originalDecoderBell_marginal,traceExtracted_trace]
        exact decoderRow_trace ξ
  change (∑ b : D, ∑ y : Y b, mass (e ⟨b,y⟩)) ≤ nativePlainMass ξ
  rw [← Fintype.sum_sigma (fun t : Σ b : D, Y b => mass (e t)),← Finset.sum_map _ e mass,← hMass]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end QSampVerif.TriorthogonalCCZ
