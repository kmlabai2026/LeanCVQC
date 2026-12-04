import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeBorn
import Theorems.Lem_QSampVerif_TriorthogonalSyndromeLiteralOperator

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Wires (v n : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin n

private theorem syndromePad_interleave {v : ℕ} (p : RegisterKeys v 78) :
    interleaveSyndromeKeys (syndromeDataKeys p) (syndromeReportKeys p) = p := by
  let E := syndromeRegisterBasis (Pad (Positions v))
  change E.symm ((E p).1,(E p).2.1,(E p).2.2) = p
  rw [Prod.eta,Equiv.symm_apply_apply]

private theorem syndromeAmplitudeDensity_smul {A : Type*} (c : ℂ) (x : A → ℂ) :
    amplitudeDensity (c • x) = (↑(‖c‖^2) : ℂ) • amplitudeDensity x := by
  ext a b
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,Matrix.smul_apply,
    star_mul,smul_eq_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def]
  ring

/-- On a native original accepted syndrome row with one arbitrary
input triple, the common ciphertext continuation receives exactly
the reconstructed clear Pauli with the original coefficient and pads. -/
theorem nativeOriginalSyndromeOneBad_density {v ambient : ℕ} {Out : Type*}
    (place : Wires v ambient) (π : Equiv.Perm (Positions v)) (bad : Fin 14)
    (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (p : RegisterKeys v 78)
    (φ : Blocks Logical → AmbientPacketReference place → ℂ)
    (K : (Word v × Word v) → Matrix Out (RegisterBasis v 42 × AmbientPacketReference place) ℂ)
    (y : Word v) (q : Keys v) (hAccept : y ∈ nativeOriginalSyndromeAccept v π) :
    let d := sourceClearSyndromeData v φ
    let prep := syndromeReadProduct (syndromeLiveOperator bad M d) (clearSyndromeAncillas v)
    let post := runSyndromeKeys p
    let m := nativeOriginalSyndromeMaskEquiv v
    let raw := nativeOriginalSyndromeWord v (y+(m (syndromeReportKeys post)).1)
    let ψ := nativeOriginalSyndromeRetainedInput place π (syndromeDataKeys post) prep
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple bad Q
    let η (u : RegisterBasis v 42 × AmbientPacketReference place) :=
      referenceSyndromeAmplitude v π (syndromeReportKeys post) q raw *
        applyRegisterPads π (syndromeDataKeys post) (syndromeLivePauli bad R d) u.1 u.2
    amplitudeDensity (retainedDecodedPauliBranch K y (m q) *ᵥ ψ) =
      (↑(‖oneBadCoefficient v bad M Q‖^2) : ℂ) • amplitudeDensity (K (m q) *ᵥ η) := by
  intro d prep post m raw ψ Q R η
  let t := syndromeReportKeys post
  let w := y+(m t).1
  let a := syndromeDataKeys p
  let aux := syndromeReportKeys p
  have hRawAccept : zeroSyndromeAccepted v π t raw := by
    apply (nativeOriginalSyndromeAccept_iff π t w).2
    have hCancel : w+(m t).1 = y := by
      funext i
      exact (by decide : ∀ x b : ZMod 2, (x+b)+b = x) (y i) ((m t).1 i)
    rwa [hCancel]
  have hInitial : appendSyndromeCipher π aux (applyRegisterPads π a (syndromeLiveOperator bad M d)) =
      applyRegisterPads π p prep := by
    rw [appendSyndromeCipher_applyRegisterPads,show interleaveSyndromeKeys a aux = p from syndromePad_interleave p]
    rfl
  rw [nativeOriginalSyndromePauliBranch_density place π p prep K y q]
  let actual (u : RegisterBasis v 42 × AmbientPacketReference place) :=
    physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π p prep))) raw u.1 u.2
  have hActual : actual = oneBadCoefficient v bad M Q • η := by
    funext u
    have h := literalSyndromeOperator_reconstructed π bad M a aux q φ raw
      (by rwa [show interleaveSyndromeKeys a aux = p from syndromePad_interleave p]) u.1 u.2
    dsimp only at h
    rw [show interleaveSyndromeKeys a aux = p from syndromePad_interleave p] at h
    unfold literalSyndromeOperator at h
    change physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher
      (appendSyndromeCipher π aux (applyRegisterPads π a (syndromeLiveOperator bad M d))))) raw u.1 u.2 = _ at h
    rw [hInitial] at h
    exact h
  change amplitudeDensity (K (m q) *ᵥ actual) = _
  rw [hActual,Matrix.mulVec_smul,syndromeAmplitudeDensity_smul]

end QSampVerif.TriorthogonalCCZ
