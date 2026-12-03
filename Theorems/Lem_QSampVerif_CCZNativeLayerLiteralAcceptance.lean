import Theorems.Lem_QSampVerif_CCZNativeLayerOuterReindex
import Theorems.Lem_QSampVerif_CCZNativeLayerAcceptedEffect

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev LP (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DP (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N

private theorem terminalPadAt_eq {Ref : Type*} [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (l : LP v) (d : DP v) :
    nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π l d N =
      nativeUseLayerTerminalPadMatrix v split tr π l d := by
  unfold nativeUseLayerTerminalPadAt
  exact dif_pos rfl

/-- Literal received ciphertext and strict accepted group measurements
for a single original raw/decoded record, averaged over the original
private physical pads. Each malicious matrix uses that record's actual
public prefix, through the ordinary raw-register view. -/
noncomputable def nativeUseLayerLiteralAcceptedAt {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ) :
    Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ :=
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let ψ := nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic (fun a r => aux r * η a))
  (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
    (∑ p : Fin 14 → OriginalUsePads v, let q := originalUseSuffixPadEquiv split tr π b p
      physicalLoadedSuffix m V P (fun k => M k (fun i => R i)) R A 0 N q.2.1
        (amplitudeDensity (initial *ᵥ (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ψ))))

/-- The collective physical outer operator indexed by literal original records. -/
noncomputable def nativeUseLayerOuterByRecord {Ref : Type*} [Fintype Ref] [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (raw : Fin 14 → UseRawRecord v) (q : Masks v) :
    Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ :=
  physicalRawOuterOperator (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
    (nativeUseLayerPrepareAt v split tr) M initial N ((nativeUseLayerOuterHistoryEquiv v).symm (raw,q))

/-- The operator indexed by literal records is their chronological physical suffix. -/
theorem nativeUseLayerOuterByRecord_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (q : Masks v) :
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    loadedSuffixOuter (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerPrepareAt v split tr) (fun k => M k (fun i => R i)) R 0 N q initial =
        nativeUseLayerOuterByRecord v split tr M initial raw q := by
  dsimp only
  let E := nativeUseLayerOuterHistoryEquiv v
  let h := E.symm (raw,q)
  have hEq := E.apply_symm_apply (raw,q)
  have hRaw : nativeUseLayerCompleteOuterRaw v h = raw := congrArg Prod.fst hEq
  have hMask : nativeUseLayerCompleteOuterMasks v h = q := congrArg Prod.snd hEq
  have hOuter := nativeUseLayerCompleteOuter_eq_suffix v split tr π b M initial h
  dsimp only at hOuter
  rw [hRaw,hMask] at hOuter
  exact hOuter

/-- The literal original physical pad average is exactly the complete
outer-history sum, retaining every accepted hidden word and the original
retained and retired terminal pads. -/
theorem nativeUseLayerLiteralAcceptedAt_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ) :
    nativeUseLayerLiteralAcceptedAt v split tr π raw b η aux M initial =
      ((Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹) •
        ∑ l : LP v, ∑ d : DP v, ∑ q : Masks v,
          nativeUseLayerCanonicalHistoryDensity v split tr π raw b (fun a r => aux r * η a) q
            (nativeUseLayerOuterByRecord v split tr M initial raw q * nativeUseLayerTerminalPadMatrix v split tr π l d) := by
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let ψ := nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic (fun a r => aux r * η a))
  have h := nativeUseLayer_originalPads_complete_histories v split tr π raw b
    (fun k => M k (fun i => R i)) initial ψ
  dsimp only at h
  unfold nativeUseLayerLiteralAcceptedAt
  dsimp only
  rw [h]
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro q _
  unfold nativeUseLayerCanonicalHistoryDensity
  dsimp only
  simp only [Matrix.mulVec_mulVec]
  apply Finset.sum_congr rfl
  intro y _
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let τ : V N → ℂ := loadedSuffixPlain m V U R A 0 N q y ψ
  let H : Matrix (V N) (V N) ℂ := loadedSuffixOuter m V (nativeUseLayerPrepareAt v split tr) (fun k => M k (fun i => R i))
    R 0 N q initial
  let T : Matrix (V N) (V N) ℂ := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π l d N
  have hH : H = nativeUseLayerOuterByRecord v split tr M initial raw q := nativeUseLayerOuterByRecord_eq v split tr π M initial raw b q
  have hT : T = nativeUseLayerTerminalPadMatrix v split tr π l d := terminalPadAt_eq v split tr π l d
  change amplitudeDensity ((H * T) *ᵥ τ) = _
  exact congrArg (fun P => amplitudeDensity (P *ᵥ τ)) (congrArg₂ (· * ·) hH hT)

private theorem move_last_sum {B L D Q X : Type*} [Fintype B] [Fintype L] [Fintype D] [Fintype Q]
    [AddCommMonoid X] [DistribSMul ℂ X] (c : ℂ) (f : B → L → D → Q → X) :
    (∑ b, c • ∑ l, ∑ d, ∑ q, f b l d q) = ∑ q, ∑ b, c • ∑ l, ∑ d, f b l d q := by
  simp only [Finset.smul_sum]
  calc
    _ = ∑ b, ∑ l, ∑ q, ∑ d, c • f b l d q :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ b, ∑ q, ∑ l, ∑ d, c • f b l d q := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- Summing the literal interactive physical acceptance over the original
raw reports and strict decoded refinements is exactly the complete
positive native density over the raw-and-Fourier history space. -/
theorem nativeUseLayerLiteralAccepted_sum_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ) :
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    (∑ raw : Fin 14 → UseRawRecord v, ∑ b : Fin 14 → UseDecodedRecord,
      nativeUseLayerLiteralAcceptedAt v split tr π raw b η aux M initial) =
      ∑ h : NativeUseLayerCompleteOuter v,
        nativeUseLayerCompleteAcceptedDensity v split tr π (nativeUseLayerCompleteOuterRaw v h)
          (nativeUseLayerCompleteOuterMasks v h) η aux
          (physicalRawOuterOperator (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
            P M initial N h) := by
  dsimp only
  let c := (Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹
  let F (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (l : LP v) (d : DP v) (q : Masks v) :=
    nativeUseLayerCanonicalHistoryDensity v split tr π raw b (fun a r => aux r * η a) q
      (nativeUseLayerOuterByRecord v split tr M initial raw q * nativeUseLayerTerminalPadMatrix v split tr π l d)
  let D (raw : Fin 14 → UseRawRecord v) (q : Masks v) :=
    nativeUseLayerCompleteAcceptedDensity v split tr π raw q η aux (nativeUseLayerOuterByRecord v split tr M initial raw q)
  calc
    _ = ∑ raw : Fin 14 → UseRawRecord v, ∑ b : Fin 14 → UseDecodedRecord,
        c • ∑ l : LP v, ∑ d : DP v, ∑ q : Masks v, F raw b l d q := by
      apply Finset.sum_congr rfl
      intro raw _
      apply Finset.sum_congr rfl
      intro b _
      exact nativeUseLayerLiteralAcceptedAt_eq v split tr π raw b η aux M initial
    _ = ∑ raw : Fin 14 → UseRawRecord v, ∑ q : Masks v, D raw q := by
      apply Finset.sum_congr rfl
      intro raw _
      exact move_last_sum c (F raw)
    _ = ∑ p : (Fin 14 → UseRawRecord v) × Masks v, D p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : (Fin 14 → UseRawRecord v) × Masks v => D p.1 p.2)).symm
    _ = _ := by
      let E := nativeUseLayerOuterHistoryEquiv v
      rw [← E.sum_comp (fun p => D p.1 p.2)]
      apply Finset.sum_congr rfl
      intro h _
      have hPair := E.symm_apply_apply h
      unfold D nativeUseLayerOuterByRecord
      change nativeUseLayerCompleteAcceptedDensity v split tr π _ _ η aux
        (physicalRawOuterOperator (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
          (nativeUseLayerPrepareAt v split tr) M initial N (E.symm (E h))) = _
      rw [hPair]
      rfl

end QSampVerif.CCZInjection
