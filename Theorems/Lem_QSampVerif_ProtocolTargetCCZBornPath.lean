import Theorems.Lem_QSampVerif_ProtocolTargetCCZPauliChronology
import Theorems.Lem_QSampVerif_ProtocolTargetPadAcceptance
import Theorems.Lem_QSampVerif_NativePacketCompletePaths

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev ReadWord (v k : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v k)

/-- Read exactly the original arbitrary prover reports in this selected
target CCZ block, with the actual strict fibre attached to each group. -/
noncomputable def targetCCZNativeReadPath {v ambient : ℕ} (cap : ℕ)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (fields : NativePacketPathFields ambient) :
    NativePacketReadPath ambient (nativeUseLayerGroupWidth v) :=
  fields.readPath
    (fun k => targetCCZGroupNativeSelector v (nativeUseLayerGroup k) cap)
    (fun k => nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k))

/-- The CCZ path preserves the literal messages and complete original
responses of all ten arbitrary prover steps. -/
theorem targetCCZNativeReadPath_adaptive_records {v : ℕ} (cap : ℕ)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (P : Prover) (next : Transcript → Str)
    (start : ℕ) (a : Path P start 10) (tr : Transcript) (hLen : start+10 ≤ P.steps.length) :
    (targetCCZNativeReadPath cap π b (NativePacketPathFields.adaptive P next start 10 a tr)).records 0 10 =
      adaptiveRecords P next start 10 a tr :=
  NativePacketPathFields.adaptive_readPath_records P next start 10 a tr hLen
    (fun k => targetCCZGroupNativeSelector v (nativeUseLayerGroup k) cap)
    (fun k => nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k))

private abbrev CCZMask (v k : ℕ) := ReadWord v k × ReadWord v k

theorem targetCCZNativeReadPath_passes {v ambient : ℕ} (cap : ℕ)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (fields : NativePacketPathFields ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (p : OriginalUsePads v) :
    let path := targetCCZNativeReadPath cap π b fields
    let E := targetCCZPauliPadTapeEquiv split tracks π b
    let width (s : Fin 10) := (fields.step s).outW.length
    let raw (s : Fin 10) : Qubits (width s) := fields.raw s
    path.passes 0 10 (E p).2.1 ↔
      decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p)
        (targetCCZNativeRawTape v cap width raw) = some b := by
  intro path E width raw
  let table := (targetCCZLocalPadTableEquiv split tracks π b p).2.1
  let masks (s : Fin 10) := Equiv.cast (congrArg (CCZMask v) (Nat.zero_add s.val).symm) (table s)
  change path.passes 0 10 (futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 10 masks) ↔ _
  rw [path.passes_table]
  let select : Fin 3 ↪ Fin 3 := Function.Embedding.refl _
  let keys := fun j => p.1 (targetCCZIncomingPadSlots j)
  have hData : ∀ j, p.1 (targetCCZIncomingPadSlots j) = keys (select j) := fun _ => rfl
  refine Iff.trans (forall_congr' (fun s => ?_))
    (targetCCZPadCut_accept select split tracks π b keys p hData cap width raw).symm
  have hPad : ((targetCCZPadCut select split tracks π b).reindex (keys,(fun j => p.1 j.val),p.2)).2.1 s =
      table s := by
    change targetCCZMeasuredPadTableEquiv v
      (targetCCZOriginalPadEquiv v select split tracks π b (keys,(fun j => p.1 j.val),p.2)).2.1 s = _
    rw [targetCCZOriginalPadEquiv_spent v select split tracks π b keys p hData]
    rfl
  rw [hPad]
  have hCast {a d : ℕ} (e : a = d) (mask : CCZMask v a) :
      path.select d (path.raw d) + ((Equiv.cast (congrArg (CCZMask v) e)) mask).1 ∈ path.accept d ↔
        path.select a (path.raw a) + mask.1 ∈ path.accept a := by cases e; rfl
  exact hCast (Nat.zero_add s.val).symm (table s)

/-- The ten complete original physical replies preserve precisely the
Born weight of their chronological Pauli diagonals after averaging the
actual reindexed CCZ mask tape. The original kept and retired pads and
the arbitrary outside state remain available in all response operators. -/
theorem targetCCZNativeOriginalPad_bornPath {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] {A : ℕ → Type*} [∀ k, Fintype (A k)]
    (cap : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (fields : NativePacketPathFields ambient) (physical : ∀ k, ReadWord v k × A k ≃ Qubits ambient)
    (live : Fin 3 → Report v × Report v) (retired : UseDiscardedPads (Report v × Report v))
    (T : Matrix R R ℂ)
    (G : Matrix (Qubits ambient) (TargetCCZPauliRegister v split tracks R 0) ℂ)
    (ψ : TargetCCZPauliRegister v split tracks R 0 → ℂ) :
    let path := targetCCZNativeReadPath cap π b fields
    let E := targetCCZPauliPadTapeEquiv split tracks π b
    let W := targetCCZPauliPrepareAt (R := R) v split tracks
    let U := targetCCZPauliClearAt (R := R) v split tracks π b
    let terminal := targetCCZPauliFinalPadAt split tracks π live retired T
    let raw := targetCCZNativeRawTape v cap (fun s => (fields.step s).outW.length) (fun s => fields.raw s)
    let fits := ∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ ((List.ofFn (fields.raw s)).take cap).length
    (Fintype.card (FutureUseMasks (nativeUseLayerGroupWidth v) 0 10) : ℝ)⁻¹ *
      (∑ masks : FutureUseMasks (nativeUseLayerGroupWidth v) 0 10,
        let original := E.symm (live,masks,retired)
        if fits ∧ decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original) raw = some b then
          bornWeight ((path.records 0 10).foldl replayRecord
            (G *ᵥ (targetCCZPauliPadAt split tracks π b original T 0 *ᵥ ψ))) else 0) =
    if fits then (nativePacketTwirledSuffix (nativeUseLayerGroupWidth v) path.step path.msg path.raw path.select physical path.accept
      U (fun k => (W k)ᴴ) terminal 0 10 G ψ).trace.re else 0 := by
  intro path E W U terminal raw fits
  by_cases hFit : fits <;>
    simp only [hFit,true_and,false_and,if_true,if_false,Finset.sum_const_zero,mul_zero]
  let original (masks : FutureUseMasks (nativeUseLayerGroupWidth v) 0 10) := E.symm (live,masks,retired)
  have hAccept (masks : FutureUseMasks (nativeUseLayerGroupWidth v) 0 10) :
      path.passes 0 10 masks ↔ decodeNativeUse split tracks π (originalNativeUseAux (original masks))
          (originalNativeUseKeys (original masks)) raw = some b := by
    have h := targetCCZNativeReadPath_passes cap π b fields split tracks (original masks)
    dsimp only at h
    rw [show targetCCZPauliPadTapeEquiv split tracks π b (original masks) = (live,masks,retired)
      from E.apply_symm_apply _] at h
    exact h
  refine Eq.trans ?_ (path.bornReplay_originalPads physical W U terminal 0 10
    (fun masks => targetCCZPauliPadAt split tracks π b (original masks) T)
    (fun k _ hk => targetCCZPauliPrepareAt_unitary v split tracks k hk)
    (fun masks => by
      have h := targetCCZPauliPadTransportAlong split tracks π b (original masks) T
      change let q := E (original masks); _ at h
      rw [show E (original masks) = (live,masks,retired) from E.apply_symm_apply _] at h
      exact h)
    G ψ)
  apply congrArg ((Fintype.card (FutureUseMasks (nativeUseLayerGroupWidth v) 0 10) : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro masks _
  exact if_congr (hAccept masks).symm rfl rfl

end QSampVerif
