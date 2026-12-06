import Theorems.Lem_QSampVerif_NativeFourOriginalRosterAdaptiveRows
import Theorems.Lem_QSampVerif_NativeFourOriginalRosterRootReference

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10500
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev N (d jobs : ℕ) := jobs*(fourTreeNodeOrder d).length
private abbrev W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
    {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ}

/-- All original complete Four histories together spend at most the
entering clear weight times the one shared ciphertext reference. The
count includes the complete raw path and every hidden Pauli label. -/
theorem nativeFourOriginalRosterCleanMass_le {S : Type*} [Fintype S] [DecidableEq S]
    (aux : S → ℂ) (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word (W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let R := ∀ i : Fin (N d jobs), Qubits (step i.val).outW.length
    let Q := ∀ i : Fin (N d jobs), Key (W d width i.val)
    let Roots := ∀ j, Key (width j)
    let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let outer (raw : R) (q : Q) :=
      let tr := nativePacketTranscriptFromRows step next initial (fourOriginalRosterRawRow raw)
      (fourOriginalRosterFramedHistory step (fun j => next (tr j)) (fourOriginalRosterRawRow raw)
        (fun j => select j (tr j)) G F (fourOriginalRosterPauliRow q) (N d jobs) (fun _ => 0)).1
    ∀ gain : R → Q → ℝ, (∀ r q, gain r q ≤ F.weight) →
      (∑ r : R, ∑ q : Q, gain r q *
        ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (outer r q *ᵥ clearRoot root))) ≤
      F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)) G := by
  intro R Q Roots clearRoot outer gain hGain
  let Ω := amplitudeDensity aux
  let ref (r : R) (q : Q) := refMass (liveReference (FourOriginalRosterWords d width (N d jobs)) Ω) (outer r q)
  have hMean (r : R) (q : Q) :
      (Fintype.card Roots : ℝ)⁻¹ * (∑ root : Roots, bornWeight (outer r q *ᵥ clearRoot root)) = ref r q :=
    fourOriginalRosterIdealRoots_meanMass width pattern V s aux hUnit (outer r q)
  have hNonneg (r : R) (q : Q) : 0 ≤ ref r q := by
    rw [← hMean]
    unfold bornWeight
    positivity
  simp only [hMean]
  calc
    _ ≤ ∑ r : R, ∑ q : Q, F.weight * ref r q :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (hGain r q) (hNonneg r q)))
    _ = F.weight * (∑ r : R, ∑ q : Q, ref r q) := by simp only [Finset.mul_sum]
    _ = _ := congrArg (F.weight * ·)
      (nativeFourOriginalRosterFramedRows_reference step next initial select G F Ω (N d jobs) le_rfl)

end QSampVerif.Distillation
