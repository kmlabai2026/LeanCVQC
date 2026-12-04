import Theorems.Lem_QSampVerif_NativeSourceHistoryInputs
import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit
import Theorems.Lem_QSampVerif_RSPVerifierPrefix

set_option autoImplicit false
set_option maxRecDepth 7400
set_option maxHeartbeats 1550000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped BigOperators Classical

abbrev sourceAuxBlockWidth (bits : ℕ) := tagSampleBits bits + (19+1)

/-- Split the original private tape and the independent auxiliary
fields at their exact physical protected addresses. -/
def sourceProtectedCoinBlocks (original rounds bits : ℕ) :
    Qubits (protectedWidth original rounds bits) ≃ (Qubits original × (Fin rounds → Qubits (sourceAuxBlockWidth bits))) :=
  let rest := rounds * sourceAuxBlockWidth bits
  let split : Qubits (original+rest) ≃ (Qubits original × Qubits rest) :=
    { toFun := fun x => (x ∘ coreWire original rest,x ∘ packetWire original rest)
      invFun := fun p => Fin.addCases (motive := fun _ => Bool) p.1 p.2
      left_inv := fun x => funext (Fin.addCases (fun u => Fin.addCases_left (motive := fun _ => Bool) u)
        (fun u => Fin.addCases_right (motive := fun _ => Bool) u))
      right_inv := by
        intro p
        apply Prod.ext
        · funext u
          exact Fin.addCases_left (motive := fun _ => Bool) (left := p.1) (right := p.2) u
        · funext u
          exact Fin.addCases_right (motive := fun _ => Bool) (left := p.1) (right := p.2) u }
  split.trans ((Equiv.refl _).prodCongr (rspCoinTapeBlocks rounds (sourceAuxBlockWidth bits)))

def NativeSourceHistoryInputs.ofBlocks {rounds K bits : ℕ} (original : Str) (tape : RSPMarkedTape K)
    (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) : NativeSourceHistoryInputs rounds K bits where
  original := original
  tape := tape
  diagnostic i := aux i ∘ coreWire (tagSampleBits bits) (19+1)
  twirl i := aux i ∘ packetWire (tagSampleBits bits) (19+1) ∘ coreWire 19 1
  phase i := aux i (packetWire (tagSampleBits bits) (19+1) (packetWire 19 1 0))

/-- No computed ticket scratch or message workspace enters the logical
source history after reading its fair inputs and sampled marks. -/
theorem nativeSourceHistoryInputs_eq_protected {original rounds K bits : ℕ}
    (seed : Qubits (width original rounds K bits)) :
    let a := sourceProtectedCoinBlocks original rounds bits (seed ∘ protectedCoins original rounds K bits)
    nativeSourceHistoryInputs (original := original) seed =
      NativeSourceHistoryInputs.ofBlocks (List.ofFn a.1) ((tapeLayout original rounds K bits).read seed) a.2 := rfl

/-- The original tape and every auxiliary attempt block have their
independent uniform product law under the protected fair word. -/
theorem sourceProtectedCoinBlocks_average (original rounds bits : ℕ)
    (f : Qubits original → (Fin rounds → Qubits (sourceAuxBlockWidth bits)) → ℝ) :
    rspFairAverage (fun s => f (sourceProtectedCoinBlocks original rounds bits s).1 (sourceProtectedCoinBlocks original rounds bits s).2) =
      rspFairAverage (fun s => ∑ aux : Fin rounds → Qubits (sourceAuxBlockWidth bits),
        (∏ _ : Fin rounds, ((2 : ℝ)^(sourceAuxBlockWidth bits))⁻¹) * f s aux) := by
  unfold rspFairAverage
  rw [(sourceProtectedCoinBlocks original rounds bits).sum_comp (fun p => f p.1 p.2),Fintype.sum_prod_type]
  have hSplit : ((2 : ℝ)^protectedWidth original rounds bits)⁻¹ =
      ((2 : ℝ)^original)⁻¹ * ∏ _ : Fin rounds, ((2 : ℝ)^(sourceAuxBlockWidth bits))⁻¹ := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← inv_pow]
    change ((2 : ℝ)⁻¹)^(original+rounds*sourceAuxBlockWidth bits) = _
    rw [pow_add,Nat.mul_comm rounds,pow_mul]
  rw [hSplit,mul_assoc]
  simp only [Finset.mul_sum]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
