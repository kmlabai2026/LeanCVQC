import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedLeafProduct

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

/-- Fixing the discarded clear word leaves exactly the supplied ideal
column on the retained coordinates of a clean original copy. -/
theorem mbqcOriginalSelectedLeafColumn_of_restriction {J I : Type*}
    (U : J → Type*) (W : I → Type*) (copy : J ↪ I) (rows : (Σ j, U j) ↪ (Σ i, W i))
    (factor : ∀ i, (W i → Bool) → ℂ) (d : {i : Σ i, W i // i ∉ Set.range rows} → Bool)
    (j : J) (t : U j → W (copy j)) (ideal : (U j → Bool) → ℂ) (c : ℂ)
    (hRow : ∀ r, rows ⟨j,r⟩ = ⟨copy j,t r⟩)
    (hFactor : ∀ b, factor (copy j) b = c * ideal (b ∘ t)) :
    mbqcOriginalSelectedLeafColumn U W copy rows factor d j = c • ideal := by
  funext u
  let E := mbqcOriginalTerminalSelectionBasis rows Unit
  let bits (a : Σ j, U j) := if h : a.1 = j then u (h ▸ a.2) else false
  let b := E.symm (d,bits,())
  have hb (r : U j) : b.1 ⟨copy j,t r⟩ = u r := by
    have h := mbqcOriginalTerminalSelectionBasis_selected rows b ⟨j,r⟩
    change (E b).2.1 ⟨j,r⟩ = b.1 (rows ⟨j,r⟩) at h
    rw [show E b = (d,bits,()) from E.apply_symm_apply _,hRow r] at h
    exact h.symm.trans (dif_pos rfl)
  change factor (copy j) (fun r => b.1 ⟨copy j,r⟩) = c * ideal u
  rw [hFactor]
  exact congrArg (fun x => c * ideal x) (funext hb)

end

end QSampVerif
