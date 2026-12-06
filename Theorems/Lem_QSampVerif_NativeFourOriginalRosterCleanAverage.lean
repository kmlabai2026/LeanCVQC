import Theorems.Lem_QSampVerif_NativeFourOriginalRosterKeyReplay
import Theorems.Lem_QSampVerif_NativeFourOriginalRosterCleanDensity

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 10400
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d
private abbrev W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
    {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ}

/-- An entering product of clear graph leaves with assigned physical
faults forms the original live Four frontier. -/
noncomputable def fourOriginalRosterEnteringClear
    (columns : ∀ j : Fin jobs, Fin (4^d) → Word (width j) → ℂ)
    (fault : Fin jobs → Fin (4^d) → Bool)
    (hClean : ∀ j l, fault j l = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit (pattern j)) (columns j l) = fun x => cssAmplitudes (V j) (s j) x * c) :
    FourOriginalRosterClear d width pattern V s 0 :=
  fun j => ⟨fun l => columns j l.val,fun l => fault j l.val,fun l => hClean j l.val⟩

theorem fourOriginalRosterEnteringClear_support
    (columns : ∀ j : Fin jobs, Fin (4^d) → Word (width j) → ℂ)
    (fault : Fin jobs → Fin (4^d) → Bool)
    (hClean : ∀ j l, fault j l = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit (pattern j)) (columns j l) = fun x => cssAmplitudes (V j) (s j) x * c)
    (j : Fin jobs) :
    (fourOriginalRosterEnteringClear columns fault hClean j).SupportBound (fault j) := by
  intro l hl
  let i : Fin (4^d) := l.val
  have hTime : (fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 j) = [] := by
    simp [fourOriginalRosterProgress]
  change 2^fourOriginalLeafHeight ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 j)) i ≤
    (originalFourIntervalFaults (fault j) i.val
      (fourOriginalLeafHeight ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 j)) i)).card
  rw [hTime]
  change 1 ≤ (originalFourIntervalFaults (fault j) l.val.val 0).card
  exact Finset.card_pos.mpr ⟨l.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,le_rfl,by simp⟩⟩

private def extendPauli {N : ℕ} (q : ∀ i : Fin N, Key (W d width i.val)) (k : ℕ) : Key (W d width k) :=
  if hk : k < N then q ⟨k,hk⟩ else 0

/-- The uniform original leaf-pad average through a fixed full raw
Four path is an average over the original kept root pads. The same
bounded clear coefficient works for all kept keys and linear later
readouts once the ciphertext continuation is fixed. -/
theorem nativeFourOriginalRosterLeafAverage_cleanDensity {S A : Type*}
    [Fintype S] [DecidableEq S] [AddCommMonoid A] [Module ℂ A]
    (aux : S → ℂ) (hs : ∀ j, s j ≠ 0)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (W d width k)) (ready : ℕ → Bool)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1)
    (readout : (∀ j, Key (width j)) → Matrix (Qubits ambient) (Qubits ambient) ℂ →ₗ[ℂ] A) :
    let N := jobs*(Order d).length
    let m := W d width
    let accept := fourOriginalRosterAccept (d := d) V ready
    let Leaves := ∀ j, Fin (4^d) → Key (width j)
    let Roots := ∀ j, Key (width j)
    let book := fourOriginalRosterKeyEquiv d width pattern
    let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let Q := ∀ i : Fin N, Key (m i.val)
    let outer (q : Q) := (fourOriginalRosterFramedHistory step msg raw select G F (extendPauli q) N (fun _ => 0)).1
    let κ (q : Q) := fourOriginalRosterAcceptedClearWeight ready F q
    (∀ q, 0 ≤ κ q ∧ κ q ≤ F.weight) ∧
      (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves,
        readout (book p).1 (nativePacketPhysicalSuffix m step msg raw select accept 0 N
          (fourOriginalRosterMeasuredEquiv width (book p).2) (amplitudeDensity (G *ᵥ F.padded (fun j l => p j l.val) aux)))) =
      (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q,
        (κ q : ℂ) • readout root (amplitudeDensity (outer q *ᵥ clearRoot root))) := by
  intro N m accept Leaves Roots book clearRoot Q outer κ
  obtain ⟨hWeight,hDensity⟩ := nativeFourOriginalRosterFixedRawPath_cleanDensity_allRoots aux hs step msg raw select
    ready G F fault hF hLow hUnit
  let Tape := FutureUseMasks m 0 N
  let value (root : Roots) (key : Tape) := nativePacketPhysicalSuffix m step msg raw select accept 0 N key
    (amplitudeDensity (G *ᵥ F.padded (fourOriginalRosterKeySuffix pattern (fun _ j _ => root j) 0 N key) aux))
  refine ⟨hWeight,?_⟩
  calc
    _ = (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, readout (book p).1
        (value (book p).1 (fourOriginalRosterMeasuredEquiv width (book p).2))) := by
      apply congrArg ((Fintype.card Leaves : ℂ)⁻¹ • ·)
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hKey :
          fourOriginalRosterKeySuffix pattern (fun _ j _ => (book p).1 j) 0 N
            (fourOriginalRosterMeasuredEquiv width (book p).2) = fun j l => p j l.val := by
        rw [fourOriginalRosterMeasuredEquiv_apply]
        exact (fourOriginalRosterKeySuffix_replay width pattern p 0 N (Nat.zero_add N)).trans
          (fourOriginalRosterReplayKeys_zero width pattern p)
      unfold value
      rw [hKey]
    _ = (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots,
        (Fintype.card Tape : ℂ)⁻¹ • (∑ tape : Tape, readout root (value root tape))) :=
      fourOriginalRosterLeafPads_average width pattern (fun root tape => readout root (value root tape))
    _ = _ := by
      apply congrArg ((Fintype.card Roots : ℂ)⁻¹ • ·)
      refine Finset.sum_congr rfl (fun root _ => ?_)
      rw [← map_sum,← map_smul]
      have hTerm : (Fintype.card Tape : ℂ)⁻¹ • (∑ tape : Tape, value root tape) =
          ∑ q : Q, (κ q : ℂ) • amplitudeDensity (outer q *ᵥ clearRoot root) := hDensity root
      rw [hTerm,map_sum]
      simp only [map_smul]

end QSampVerif.Distillation
