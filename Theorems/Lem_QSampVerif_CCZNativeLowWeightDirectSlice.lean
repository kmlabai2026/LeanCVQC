import Theorems.Lem_QSampVerif_CCZNativeLastReadTwirl
import Theorems.Lem_QSampVerif_CCZNativeFaultHistory

set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation PauliBinary
open scoped Matrix Classical

private theorem word_add_self {I : Type*} (x : I → ZMod 2) : x + x = 0 := by
  funext i
  exact (by decide : ∀ z : ZMod 2, z + z = 0) (x i)

/-- For an accepted strict unpadded word, the shifted native read either
keeps exactly the recorded logical bit or fails the trap/inner check. -/
theorem decodeUnpaddedWord_lowWeight (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (raw : Report v) (b : Bool)
    (hLow : (basis.flipSupport e).card < 3 ^ v)
    (hAccept : basis.decode v π ⟨0,0⟩ raw = some b) :
    basis.decode v π ⟨0,0⟩ (raw + basis.flipMask e) =
      if basis.undetectedFlip v π e then some b else none := by
  let p : Pad (Positions v) := ⟨0,0⟩
  have hp : basis.flipMask p = 0 := by cases basis <;> rfl
  have he : basis.flipMask (basis.translateKey e p) = basis.flipMask e := by
    cases basis <;> simp [p, MeasurementBasis.flipMask, MeasurementBasis.translateKey]
  have hRaw : useReportWord v raw ∈ strictUseMeasurementWords basis v π b := by
    have h := (strictUseMeasurementWords_iff basis v π p raw b).2 hAccept
    rwa [hp, show useReportWord v 0 = 0 from rfl, add_zero] at h
  have ht : useReportWord v (raw + basis.flipMask e) +
      useReportWord v (basis.flipMask (basis.translateKey e p)) = useReportWord v raw := by
    rw [he]
    change useReportWord v (raw + basis.flipMask e + basis.flipMask e) = _
    rw [add_assoc, word_add_self, add_zero]
  have hTr := (strictUseMeasurementWords_iff basis v π (basis.translateKey e p) (raw + basis.flipMask e) b).1
    (ht.symm ▸ hRaw)
  exact basis.decode_lowWeight π e p (raw + basis.flipMask e) b hLow hTr

/-- The loaded direct-read circuit's actual accepted word is shifted by the
native Fourier Pauli, with decoded bit and trap decision exactly tracked. -/
theorem strictUseMeasurementWords_shifted_lowWeight (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (w : Fin (3 * 7 ^ v) → ZMod 2) (b : Bool)
    (hLow : (basis.flipSupport e).card < 3 ^ v)
    (hAccept : w ∈ strictUseMeasurementWords basis v π b) :
    basis.decode v π ⟨0,0⟩ ((useReportWord v).symm (w + (directWordPad v basis e).1)) =
      if basis.undetectedFlip v π e then some b else none := by
  let raw := (useReportWord v).symm w
  have hAccept' : basis.decode v π ⟨0,0⟩ raw = some b := by
    simpa only [strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and, raw] using hAccept
  have hPad : (directWordPad v basis e).1 = useReportWord v (basis.flipMask e) := by cases basis <;> rfl
  have hWord : ((useReportWord v).symm (w + (directWordPad v basis e).1)) = raw + basis.flipMask e := by
    rw [hPad]
    have h : w + useReportWord v (basis.flipMask e) = useReportWord v (raw + basis.flipMask e) := by
      change w + useReportWord v (basis.flipMask e) =
        useReportWord v raw + useReportWord v (basis.flipMask e)
      rw [show useReportWord v raw = w from (useReportWord v).apply_symm_apply w]
    rw [h, Equiv.symm_apply_apply]
  rw [hWord]
  exact decodeUnpaddedWord_lowWeight v basis π e raw b hLow hAccept'

/-- The remaining scalar from an original zero-pad physical measurement.
It may depend on its raw word and basis but not on the logical input. -/
noncomputable def directUnpaddedScale (basis : MeasurementBasis) (v : ℕ) (raw : Report v) : ℂ :=
  match basis with
  | .x => xBranchScale v ⟨0,0⟩ raw
  | .z => zBranchScale v ⟨0,0⟩ raw

/-- The clear physical read from an encoded packet is a scalar times the
decoded logical projection, with zero amplitude on invalid codewords. -/
theorem unpaddedAmplitude_eq {A : Type*} (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (φ : Bool → A → ℂ) (raw : Report v) (a : A) :
    basis.amplitude (encodeWithTraps v φ) (raw ∘ π) a =
      (basis.decode v π ⟨0,0⟩ raw).elim 0 (fun b => directUnpaddedScale basis v raw * basis.logicalRead φ b a) := by
  have h := useBasisPad_amplitude v basis π (0,0) (encodeWithTraps v φ) raw a
  have hZero : padComponents (Positions v) (0,0) = (⟨0, 0⟩ : Pad (Positions v)) := rfl
  have hOrient : useBasisPad v basis (0,0) = (0,0) := by cases basis <;> rfl
  rw [hOrient, hZero] at h
  have hPhase : PauliBinary.sign (if basis = .x then (0 : Report v) ⬝ᵥ 0 else 0) = 1 := by
    split <;> simp
  rw [hPhase, one_mul] at h
  have hAux (ψ : Report v → A → ℂ) : encrypt π ⟨0,0⟩ ψ raw a = ψ (raw ∘ π) a := by
    simp [encrypt, rawZIndex]
  rw [hAux] at h
  rw [← h]
  cases basis with
  | x =>
    change fourier (encrypt π ⟨0,0⟩ (encodeWithTraps v φ)) raw a = _
    rw [decodeRawX_branch]
    simp only [MeasurementBasis.decode, directUnpaddedScale, MeasurementBasis.logicalRead]
    cases decodeRawX (strictDecX (Steane.checks v)) π ⟨0,0⟩ raw <;> rfl
  | z =>
    change encrypt π ⟨0,0⟩ (encodeWithTraps v φ) raw a = _
    rw [decodeRawZ_branch]
    simp only [MeasurementBasis.decode, directUnpaddedScale, MeasurementBasis.logicalRead, zBranchScale]
    cases decodeRawZ (strictDecZ (Steane.checks v)) π ⟨0,0⟩ raw <;> rfl

private theorem decodeUnpadded_clearTrap (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (r : Report v) (h : basis.decode v π ⟨0,0⟩ r ≠ none) :
    ∀ i, r (π (basis.trapSlot,i)) = 0 := by
  cases basis with
  | z =>
    have hz : zeroTraps (rawZIndex π ⟨0,0⟩ r) := by
      by_contra hn
      exact h (by simp [MeasurementBasis.decode, decodeRawZ, hn])
    intro i
    simpa only [zeroTraps, rawZIndex, add_zero, Function.comp_apply, MeasurementBasis.trapSlot] using hz i
  | x =>
    have hx : plusPart (rawXIndex π ⟨0,0⟩ r) = 0 := by
      by_contra hn
      exact h (by simp [MeasurementBasis.decode, decodeRawX, hn])
    intro i
    simpa only [rawXIndex, add_zero, Function.comp_apply, plusPart, Pi.zero_apply, MeasurementBasis.trapSlot] using
      congrFun hx i

/-- Any two nonzero strict decoded words related by a fixed Pauli flip
expose a support contained in the unchecked slots. The weight is arbitrary. -/
theorem shiftedUnpaddedWord_support_of_decode (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (r : Report v)
    (h : basis.decode v π ⟨0,0⟩ r ≠ none)
    (hs : basis.decode v π ⟨0,0⟩ (r + basis.flipMask e) ≠ none) :
    (basis.flipSupport e).map π.symm.toEmbedding ⊆ basis.unchecked := by
  have h₁ := decodeUnpadded_clearTrap v basis π r h
  have h₂ := decodeUnpadded_clearTrap v basis π (r + basis.flipMask e) hs
  intro j hj
  obtain ⟨k,hk,hjk⟩ := Finset.mem_map.mp hj
  have hNonzero := (Finset.mem_filter.mp hk).2
  have hP : π j = k := by rw [← hjk]; exact π.apply_symm_apply k
  have hAvoid : j.1 ≠ basis.trapSlot := by
    intro ht
    have he : j = (basis.trapSlot,j.2) := Prod.ext ht rfl
    have hFlip := h₂ j.2
    rw [Pi.add_apply, h₁, zero_add, ← he, hP] at hFlip
    exact hNonzero hFlip
  simp [MeasurementBasis.unchecked, hAvoid]

/-- For the literal direct read of an encoded packet, a fault touching a
checked trap has zero amplitude on every compatible original raw word. -/
theorem physicalDirectRead_acceptedSlice_trap_zero {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (ψ : C → ℂ) (φ : Bool → A → ℂ)
    (hEncode : ∀ raw a, (P *ᵥ ψ) (raw,a) = encodeWithTraps v φ raw a)
    (w : Fin (3 * 7 ^ v) → ZMod 2) (b : Bool) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords basis v π b)
    (hTrap : ¬ (basis.flipSupport e).map π.symm.toEmbedding ⊆ basis.unchecked) (a : A) :
    (preparePhysicalDirectRead v basis π P *ᵥ ψ) (w + (directWordPad v basis e).1,a) = 0 := by
  let raw := (useReportWord v).symm w
  have hAccept : basis.decode v π ⟨0,0⟩ raw = some b := by
    simpa only [strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and, raw] using hW
  have hWord : (useReportWord v).symm (w + (directWordPad v basis e).1) = raw + basis.flipMask e := by
    apply (useReportWord v).injective
    rw [Equiv.apply_symm_apply]
    change w + (directWordPad v basis e).1 = useReportWord v raw + useReportWord v (basis.flipMask e)
    rw [(useReportWord v).apply_symm_apply w]
    cases basis <;> rfl
  have hReject : basis.decode v π ⟨0,0⟩ (raw + basis.flipMask e) = none := by
    by_contra h
    exact hTrap (shiftedUnpaddedWord_support_of_decode v basis π e raw
      (hAccept ▸ Option.some_ne_none b) h)
  rw [preparePhysicalDirectRead_apply]
  have hInput : (fun raw a => (P *ᵥ ψ) (raw,a)) = encodeWithTraps v φ :=
    funext fun raw => funext (hEncode raw)
  rw [hInput, hWord, unpaddedAmplitude_eq, hReject]
  rfl

/-- For the actual loaded X/Z matrix and its actual strict compatible word,
this native low-weight slice is exactly a scalar times the intended logical
projection or zero, with arbitrary residual quantum registers retained. -/
theorem physicalDirectRead_acceptedSlice_lowWeight {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (ψ : C → ℂ) (φ : Bool → A → ℂ)
    (hEncode : ∀ raw a, (P *ᵥ ψ) (raw,a) = encodeWithTraps v φ raw a)
    (w : Fin (3 * 7 ^ v) → ZMod 2) (b : Bool) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords basis v π b) (hLow : (basis.flipSupport e).card < 3 ^ v) (a : A) :
    let y := w + (directWordPad v basis e).1
    (preparePhysicalDirectRead v basis π P *ᵥ ψ) (y,a) =
      if basis.undetectedFlip v π e then
        directUnpaddedScale basis v ((useReportWord v).symm y) * basis.logicalRead φ b a
      else 0 := by
  dsimp only
  rw [preparePhysicalDirectRead_apply]
  have hInput : (fun raw a => (P *ᵥ ψ) (raw,a)) = encodeWithTraps v φ := funext fun raw => funext (hEncode raw)
  rw [hInput, unpaddedAmplitude_eq, strictUseMeasurementWords_shifted_lowWeight v basis π e w b hLow hW]
  split <;> rfl

private abbrev DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

/-- The X/Z orientation of the recovered packet is exactly the original
native Fourier label selected by the loaded suffix. -/
theorem nativeUseDirectFaultWord_eq (v : ℕ) (d : Fin 3)
    (q : (Fin ((NativeUseGroup.direct d).width v) → ZMod 2) ×
      (Fin ((NativeUseGroup.direct d).width v) → ZMod 2)) :
    (directWordPad v (nativeUseFaultBasis (.direct d) ()) (nativeUseFaultPacket v (.direct d) q ())).1 = q.1 := by
  let B := nativeUseFaultBasis (.direct d) ()
  let e := nativeUseFaultPacket v (.direct d) q ()
  have h : (directWordPad v B e).1 = useReportWord v (B.flipMask e) := by cases B <;> rfl
  rw [h]
  exact (congrArg (useReportWord v) (nativeUseDirectFault_flipMask v d q)).trans
    ((useReportWord v).apply_symm_apply q.1)

/-- The literal loaded trailing read preserves a clear encoded register
and implements the logical projector on its last wire, keeping every
remaining packet and reference coordinate. -/
theorem nativeLastRead_loadedSlice_lowWeight {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (φ : Qubits (n+1) → Ref → ℂ) (w : DirectWord v) (b : Bool) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords basis v π b) (hLow : (basis.flipSupport e).card < 3 ^ v)
    (a : RegisterBasis v n) (r : Ref) :
    let P := lastPacketPreparation v n Ref
    let y := w + (directWordPad v basis e).1
    let zero {k : ℕ} : RegisterKeys v k := fun _ => ⟨0,0⟩
    let ψ := fun x : RegisterBasis v (n+1) × Ref => encodeRegister v (n+1) (Equiv.refl _) zero φ x.1 x.2
    (preparePhysicalDirectRead v basis π P *ᵥ ψ) (y,(a,r)) =
      if basis.undetectedFlip v π e then
        directUnpaddedScale basis v ((useReportWord v).symm y) *
          encodeRegister v n (Equiv.refl _) zero (logicalReadLast basis b φ) a r
      else 0 := by
  dsimp only
  let P := lastPacketPreparation v n Ref
  let zero := fun _ : Fin (n+1) => (⟨0,0⟩ : Pad (Positions v))
  let ψ := fun x : RegisterBasis v (n+1) × Ref => encodeRegister v (n+1) (Equiv.refl _) zero φ x.1 x.2
  let τ (d : Bool) (s : RegisterBasis v n × Ref) :=
    encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun x t => φ (Fin.snoc x d) t) s.1 s.2
  have hInput (raw : Report v) (s : RegisterBasis v n × Ref) :
      (P *ᵥ ψ) (raw,s) = encodeWithTraps v τ raw s := by
    rw [show (P *ᵥ ψ) (raw,s) = encodeRegister v (n+1) (Equiv.refl _) zero φ (Fin.snoc s.1 raw) s.2 from
      lastPacketPreparation_apply v n _ raw s, encodeRegister_last_as_packet]
    simp only [encrypt, zero, zero_dotProduct, PauliBinary.sign_zero, one_mul, rawZIndex, add_zero,
      Equiv.coe_refl, Function.comp_id, τ]
  have hOutput : basis.logicalRead τ b (a,r) =
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalReadLast basis b φ) a r := by
    cases basis with
    | z => rfl
    | x =>
      unfold MeasurementBasis.logicalRead τ encodeRegister logicalReadLast
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro b _
      ring
  exact (physicalDirectRead_acceptedSlice_lowWeight v basis π P ψ τ hInput w b e hW hLow (a,r)).trans
    (by rw [hOutput])

end QSampVerif.CCZInjection
