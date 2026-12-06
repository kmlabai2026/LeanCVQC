import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadSyndrome

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Wires (v n : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin n

private theorem syndromeRegisterPad_refCongr {v n : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (p : RegisterKeys v n) (φ χ : RegisterBasis v n → Ref → ℂ) (r : Ref)
    (h : ∀ a, φ a r = χ a r) (a : RegisterBasis v n) :
    applyRegisterPads π p φ a r = applyRegisterPads π p χ a r := by
  rw [registerPads_explicit,registerPads_explicit,h]

/-- The original syndrome CNOT word is pointwise in the carried
reference. -/
theorem syndromeCnotWord_refCongr {v n : ℕ} {Ref : Type*}
    (L : List (Fin 2 ↪ Fin n)) (φ χ : RegisterBasis v n → Ref → ℂ) (r : Ref)
    (h : ∀ a, φ a r = χ a r) (a : RegisterBasis v n) :
    runAddressedCnotCipher id L φ a r = runAddressedCnotCipher id L χ a r := by
  induction L generalizing φ χ with
  | nil => exact h a
  | cons j L ih =>
    change runAddressedCnotCipher id L (physicalCNOTAt j φ) a r =
      runAddressedCnotCipher id L (physicalCNOTAt j χ) a r
    exact ih (physicalCNOTAt j φ) (physicalCNOTAt j χ) (fun _ => h _)

private theorem syndromeRead_refCongr {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (p : RegisterKeys v 78) (q : Keys v)
    (φ χ : RegisterBasis v 78 → Ref → ℂ) (r : Ref) (h : ∀ a, φ a r = χ a r)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) :
    physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π p φ))) raw a r =
      physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π p χ))) raw a r := by
  let Ξ := runSyndromeCipher (applyRegisterPads π p φ)
  let X := runSyndromeCipher (applyRegisterPads π p χ)
  have hPad : ∀ z, applyRegisterPads π p φ z r = applyRegisterPads π p χ z r := syndromeRegisterPad_refCongr π p φ χ r h
  have hCnot : ∀ z, Ξ z r = X z r := by
    unfold Ξ X
    rw [runSyndromeCipher_eq_word,runSyndromeCipher_eq_word]
    exact syndromeCnotWord_refCongr syndromeCNOTWord _ _ r hPad
  have hFault : ∀ z, syndromeMeasuredFault q Ξ z r = syndromeMeasuredFault q X z r :=
    syndromeRegisterPad_refCongr (Equiv.refl _) _ Ξ X r hCnot
  change physicalSyndromeRead (syndromeMeasuredFault q Ξ) raw a r =
    physicalSyndromeRead (syndromeMeasuredFault q X) raw a r
  unfold physicalSyndromeRead
  apply Finset.sum_congr rfl
  intro x _
  rw [hFault]

/-- A one-bad invocation can act differently at each retained lower
packet coordinate. The true original syndrome contraction keeps the
corresponding coefficient coherently in that same reference register. -/
theorem nativeOriginalSyndromeOneBad_reference_density {v ambient : ℕ} {Out : Type*}
    (place : Wires v ambient) (π : Equiv.Perm (Positions v)) (bad : Fin 14)
    (M : AmbientPacketReference place → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (p : RegisterKeys v 78) (φ : Blocks Logical → AmbientPacketReference place → ℂ)
    (K : (Word v × Word v) → Matrix Out (RegisterBasis v 42 × AmbientPacketReference place) ℂ)
    (y : Word v) (q : Keys v) (hAccept : y ∈ nativeOriginalSyndromeAccept v π) :
    let d := sourceClearSyndromeData v φ
    let prep := syndromeReadProduct (fun a r => syndromeLiveOperator bad (M r) d a r) (clearSyndromeAncillas v)
    let post := runSyndromeKeys p
    let m := nativeOriginalSyndromeMaskEquiv v
    let raw := nativeOriginalSyndromeWord v (y+(m (syndromeReportKeys post)).1)
    let ψ := nativeOriginalSyndromeRetainedInput place π (syndromeDataKeys post) prep
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple bad Q
    let η (u : RegisterBasis v 42 × AmbientPacketReference place) :=
      oneBadCoefficient v bad (M u.2) Q *
        (referenceSyndromeAmplitude v π (syndromeReportKeys post) q raw *
          applyRegisterPads π (syndromeDataKeys post) (syndromeLivePauli bad R d) u.1 u.2)
    amplitudeDensity (retainedDecodedPauliBranch K y (m q) *ᵥ ψ) = amplitudeDensity (K (m q) *ᵥ η) := by
  intro d prep post m raw ψ Q R η
  let t := syndromeReportKeys post
  let w := y+(m t).1
  let k := syndromeDataKeys p
  let aux := syndromeReportKeys p
  have hKeys : interleaveSyndromeKeys k aux = p := by
    let E := syndromeRegisterBasis (Pad (Positions v))
    change E.symm ((E p).1,(E p).2.1,(E p).2.2) = p
    rw [Prod.eta,Equiv.symm_apply_apply]
  have hRawAccept : zeroSyndromeAccepted v π t raw := by
    apply (nativeOriginalSyndromeAccept_iff π t w).2
    have hCancel : w+(m t).1 = y := by
      funext i
      exact (by decide : ∀ x b : ZMod 2, (x+b)+b = x) (y i) ((m t).1 i)
    rwa [hCancel]
  rw [nativeOriginalSyndromePauliBranch_density place π p prep K y q]
  have hRead (u : RegisterBasis v 42 × AmbientPacketReference place) :
      physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π p prep))) raw u.1 u.2 =
        η u := by
    let localPrep := syndromeReadProduct (syndromeLiveOperator bad (M u.2) d) (clearSyndromeAncillas v)
    have hFiber : ∀ z, prep z u.2 = localPrep z u.2 := fun _ => rfl
    rw [syndromeRead_refCongr π p q prep localPrep u.2 hFiber]
    have hInitial : appendSyndromeCipher π aux (applyRegisterPads π k (syndromeLiveOperator bad (M u.2) d)) =
        applyRegisterPads π p localPrep := by
      rw [appendSyndromeCipher_applyRegisterPads,hKeys]
      rfl
    have h := literalSyndromeOperator_reconstructed π bad (M u.2) k aux q φ raw
      (by rwa [hKeys]) u.1 u.2
    dsimp only at h
    rw [hKeys] at h
    unfold literalSyndromeOperator at h
    rw [hInitial] at h
    exact h
  rw [funext hRead]

end QSampVerif.TriorthogonalCCZ
