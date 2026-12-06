import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCopyRecords
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCipherFrame

set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- At the actual cut a change to the copied secret decoded letter or
the clear factor preserves the full original ciphertext and charges. -/
theorem mbqcOriginalRosterCoherentAdvance_cipherFrame {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (u v : MBQCOriginalRosterCoherentSide n plans S k)
    (hCipher : u.cipher = v.cipher) (hCharge : u.charge = v.charge)
    (q : W (mbqcOriginalRosterCuts plans S cap mode step k) × W (mbqcOriginalRosterCuts plans S cap mode step k))
    (d d' : W (mbqcOriginalRosterCuts plans S cap mode step k)) (b : Bool) :
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle k
    (advance u q d b).cipher = (advance v q d' b).cipher ∧ (advance u q d b).charge = (advance v q d' b).charge := by
  intro advance
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hCut : D = C := by unfold D C; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let L : C.CoherentLaw (raw k) := ⟨mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) (raw k),
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) (raw k)⟩
  have hTransport (X : MBQCOriginalRosterCut plans S k (step k)) (he : X = C)
      (a : X.Angle) (q₀ : W X × W X) (d₀ d₁ : W X) :
      let advance := (he.symm ▸ L : X.CoherentLaw (raw k)).nextSide a
      (advance u q₀ d₀ b).cipher = (advance v q₀ d₁ b).cipher ∧
        (advance u q₀ d₀ b).charge = (advance v q₀ d₁ b).charge := by
    subst X
    exact mbqcOriginalRosterCutAt_coherentCipherFrame plans hk cap mode (step k) (raw k)
      a u v hCipher hCharge q₀ d₀ d₁ b
  unfold advance mbqcOriginalRosterCoherentAdvance
  simp only [dif_pos hk]
  exact hTransport D hCut (angle k) q d d'

/-- Over the entire actual original graph raw history, the paired
ciphertext and source charge depend only on the public angle, Pauli
and Fourier tapes. All secret decoded tapes yield the same coefficient. -/
theorem mbqcOriginalRosterDecodedWords_cipherFrame {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (u v : MBQCOriginalRosterCoherentSide n plans S k)
    (hCipher : u.cipher = v.cipher) (hCharge : u.charge = v.charge) :
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    ∀ (q : FutureUseMasks m k h) (d d' : MBQCOriginalDecodedWords m k h)
      (b : MBQCOriginalCopyChoices (fun _ => Bool) k h),
        let left := mbqcOriginalDecodedWordsRun m advance k h q d b u
        let right := mbqcOriginalDecodedWordsRun m advance k h q d' b v
        left.cipher = right.cipher ∧ left.charge = right.charge := by
  induction h generalizing k with
  | zero => intro m advance q d d' b; exact ⟨hCipher,hCharge⟩
  | succ h ih =>
    intro m advance q d d' b
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,ds⟩ := d
    obtain ⟨d',ds'⟩ := d'
    obtain ⟨b,bs⟩ := b
    let L := advance k u q d b
    let R := advance k v q d' b
    have hk : k < mbqcPlanEdgeRounds plans := by omega
    obtain ⟨hFrame,hTable⟩ := mbqcOriginalRosterCoherentAdvance_cipherFrame plans hk cap mode step raw angle
      u v hCipher hCharge q d d' b
    exact ih (k+1) (by omega) L R hFrame hTable qs ds ds' bs

end

end QSampVerif
