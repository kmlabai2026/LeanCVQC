import Theorems.Lem_QSampVerif_NativeSourceFormatterInputBounds
import Theorems.Lem_QSampVerif_NativeBoundedStackBudget

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open Turing BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- One polynomial bounds the actual native workspace and formatter
gates for each original local vote or diagnosis machine. -/
theorem nativeSourceFormatterResources_polynomial {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] :
    ∃ work gates : Polynomial ℕ, ∀ N : ℕ,
      let cap := nativeSourceFormatterCapacity M N
      let time := M.time.eval N
      Padded.width M.toTM2ComputableAux cap time ≤ work.eval N ∧
      4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time) ≤ gates.eval N := by
  obtain ⟨cap,hCap⟩ := nativeSourceFormatterCapacity_polynomial M
  obtain ⟨work,gates,hBound⟩ := Padded.boundedCircuit_polynomials M
  let total := cap+M.time
  refine ⟨work.comp total,4*cap+gates.comp total,?_⟩
  intro N capacity time
  have hTotal : total.eval N = capacity+time := by
    simp only [total,Polynomial.eval_add,← hCap,capacity,time]
  obtain ⟨hW,hG⟩ := hBound (total.eval N) capacity time (by rw [hTotal]; omega) (by rw [hTotal]; omega)
  constructor
  · simpa only [Polynomial.eval_comp] using hW
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_ofNat,← hCap]
    exact Nat.add_le_add_left hG _

end QSampVerif.HNTest.NativeLabel
