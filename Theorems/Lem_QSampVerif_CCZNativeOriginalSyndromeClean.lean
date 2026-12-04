import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeBorn
import Theorems.Lem_QSampVerif_TriorthogonalSyndromeLiteralOperator

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Wires (v n : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin n

/-- A clean incoming node contributes the unmodified live data and the
actual accepted syndrome amplitude. A measured-register fault can
change only the original syndrome trap tests and a scalar phase. -/
theorem nativeOriginalSyndromeClean_density {v ambient : ℕ} {Out : Type*}
    (place : Wires v ambient) (π : Equiv.Perm (Positions v)) (p : RegisterKeys v 78)
    (φ : Blocks Logical → AmbientPacketReference place → ℂ)
    (K : (Word v × Word v) → Matrix Out (RegisterBasis v 42 × AmbientPacketReference place) ℂ)
    (y : Word v) (q : Keys v) (hAccept : y ∈ nativeOriginalSyndromeAccept v π) :
    let d := sourceClearSyndromeData v φ
    let prep := syndromeReadProduct d (clearSyndromeAncillas v)
    let post := runSyndromeKeys p
    let m := nativeOriginalSyndromeMaskEquiv v
    let raw := nativeOriginalSyndromeWord v (y+(m (syndromeReportKeys post)).1)
    let ψ := nativeOriginalSyndromeRetainedInput place π (syndromeDataKeys post) prep
    let Q := unpermuteSyndromeFlips π q
    let η (u : RegisterBasis v 42 × AmbientPacketReference place) :=
      referenceSyndromeAmplitude v π (syndromeReportKeys post) q raw *
        applyRegisterPads π (syndromeDataKeys post) d u.1 u.2
    amplitudeDensity (retainedDecodedPauliBranch K y (m q) *ᵥ ψ) =
      if compatibleSyndromes 0 ((0,0) : CoordinateFrame v) Q then amplitudeDensity (K (m q) *ᵥ η) else 0 := by
  intro d prep post m raw ψ Q η
  let t := syndromeReportKeys post
  let w := y+(m t).1
  let Z : CoordinateFrame v := (0,0)
  have hRawAccept : zeroSyndromeAccepted v π t raw := by
    apply (nativeOriginalSyndromeAccept_iff π t w).2
    have hCancel : w+(m t).1 = y := by
      funext i
      exact (by decide : ∀ x b : ZMod 2, (x+b)+b = x) (y i) ((m t).1 i)
    rwa [hCancel]
  have hAnc : clearSyndromePauliAncillas v 0 Z = clearSyndromeAncillas v := by
    have hZero (H : Fin 14 → ZMod 2) : gatherMasks H (0 : Fin 14 → Report v) = 0 := by
      funext u
      simp [gatherMasks]
    apply Prod.ext <;> funext j c a u <;>
      simp [clearSyndromePauliAncillas,clearSyndromeAncillas,Z,xCheckFlip,zCheckFlip,hZero,GardenHose.frame] <;> rfl
  have hPrep : runSyndromeCipher prep = prep := clearSyndromeReadProduct_honest v φ
  rw [nativeOriginalSyndromePauliBranch_density place π p prep K y q]
  let actual (u : RegisterBasis v 42 × AmbientPacketReference place) :=
    physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π p prep))) raw u.1 u.2
  have hActual (u : RegisterBasis v 42 × AmbientPacketReference place) :
      actual u = if compatibleSyndromes 0 Z Q then η u else 0 := by
    unfold actual
    rw [runSyndromeCipher_applyRegisterPads,hPrep]
    have h := physicalSyndromeRead_paddedPauli π 0 Z post q d raw u.1 u.2
    rw [hAnc,extractedSyndromeAmplitude_accepted v π 0 Z (syndromeReportKeys post) q raw hRawAccept] at h
    rw [show prep = syndromeReadProduct d (clearSyndromeAncillas v) from rfl,h]
    split_ifs
    · rfl
    · rw [zero_mul]
  change amplitudeDensity (K (m q) *ᵥ actual) =
    if compatibleSyndromes 0 Z Q then amplitudeDensity (K (m q) *ᵥ η) else 0
  by_cases h : compatibleSyndromes 0 Z Q
  · rw [if_pos h,show actual = η from funext fun u => (hActual u).trans (if_pos h)]
  · rw [if_neg h,show actual = 0 from funext fun u => (hActual u).trans (if_neg h),Matrix.mulVec_zero]
    ext a b
    simp [amplitudeDensity,Matrix.vecMulVec_apply]

end QSampVerif.TriorthogonalCCZ
