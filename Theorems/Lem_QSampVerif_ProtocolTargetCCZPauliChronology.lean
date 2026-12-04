import Theorems.Lem_QSampVerif_ProtocolTargetCCZLocalPadTransport
import Theorems.Lem_QSampVerif_CCZLoadedPadTape

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9200
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Matrix Kronecker Classical

private def cczClock (i : ℕ) : Fin 11 := ⟨min i 10,by have h := min_le_right i 10; omega⟩

/-- Actual physical CCZ bank, loaded original auxiliaries and retired
lower packets at this cut, with untouched state as a reference. -/
abbrev TargetCCZPauliRegister (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (R : Type*) (i : ℕ) :=
  NativeUseRegister v split tracks (cczClock i) R

/-- Inside the actual CCZ window the chronological carrier is the
native register at the corresponding finite cut. -/
def targetCCZPauliFiniteBasis (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (R : Type*) (s : Fin 11) :
    TargetCCZPauliRegister v split tracks R s.val ≃ NativeUseRegister v split tracks s R :=
  Equiv.cast (congrArg (fun j => NativeUseRegister v split tracks j R)
    (Fin.ext (min_eq_left (Nat.le_of_lt_succ s.isLt))))

private abbrev KeyAt (v i : ℕ) :=
  NativeFixedTranscript.NativeMeasuredWord (nativeUseLayerGroupWidth v i) ×
    NativeFixedTranscript.NativeMeasuredWord (nativeUseLayerGroupWidth v i)

private theorem cczClockBefore (i : Fin 10) : cczClock i.val = i.castSucc :=
  Fin.ext (min_eq_left i.isLt.le)

private theorem cczClockAfter (i : Fin 10) : cczClock (i.val+1) = i.succ :=
  Fin.ext (min_eq_left i.isLt)

private def cczChronologyBefore (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (R : Type*) (i : Fin 10) :
    TargetCCZPauliRegister v split tracks R i ≃ NativeUseRegister v split tracks i.castSucc R :=
  Equiv.cast (congrArg (fun j => NativeUseRegister v split tracks j R) (cczClockBefore i))

private def cczChronologyAfter (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (R : Type*) (i : Fin 10) :
    TargetCCZPauliRegister v split tracks R (i.val+1) ≃ NativeUseRegister v split tracks i.succ R :=
  Equiv.cast (congrArg (fun j => NativeUseRegister v split tracks j R) (cczClockAfter i))

/-- Literal original loaded CCZ read preparation at each of its ten
physical cuts, with the actual grouped word in the outgoing chart. -/
noncomputable def targetCCZPauliPrepareAt {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ) :
    Matrix (NativeFixedTranscript.NativeMeasuredWord (nativeUseLayerGroupWidth v k) ×
      TargetCCZPauliRegister v split tracks R (k+1)) (TargetCCZPauliRegister v split tracks R k) ℂ :=
  if h : k < 10 then
    let i : Fin 10 := ⟨k,h⟩
    (nativeUsePlacedPrepare (Ref := R) v split tracks i).submatrix
      ((Equiv.refl _).prodCongr (cczChronologyAfter v split tracks R i)) (cczChronologyBefore v split tracks R i)
  else 0

theorem targetCCZPauliPrepareAt_unitary {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (k : ℕ) (hk : k < 10) :
    let W := targetCCZPauliPrepareAt (R := R) v split tracks k
    Wᴴ * W = 1 := by
  intro W
  let s : Fin 10 := ⟨k,hk⟩
  let rows := (Equiv.refl (NativeFixedTranscript.NativeMeasuredWord (nativeUseLayerGroupWidth v k))).prodCongr
    (cczChronologyAfter v split tracks R s)
  let cols := cczChronologyBefore v split tracks R s
  let P := nativeUsePlacedPrepare (Ref := R) v split tracks s
  have e : W = P.submatrix rows cols := dif_pos hk
  rw [e,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have h := (nativeUsePlacedPrepare_unitary (Ref := R) v split tracks s).1
  ext a c
  rw [Matrix.submatrix_apply]
  have hEntry := congrArg (fun M => M (cols a) (cols c)) h
  by_cases he : a = c
  · have hs := congrArg cols he
    simpa only [Matrix.one_apply,he,hs,if_true] using hEntry
  · have hs : cols a ≠ cols c := fun h => he (cols.injective h)
    simpa only [Matrix.one_apply,he,hs,if_false] using hEntry

/-- Clear grouped CCZ preparations in the same chronological coordinates.
The fixed complete decoder only supplies its original logical frames. -/
noncomputable def targetCCZPauliClearAt {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (k : ℕ) :
    Matrix (NativeFixedTranscript.NativeMeasuredWord (nativeUseLayerGroupWidth v k) ×
      TargetCCZPauliRegister v split tracks R (k+1)) (TargetCCZPauliRegister v split tracks R k) ℂ :=
  if h : k < 10 then
    let i : Fin 10 := ⟨k,h⟩
    (nativeUsePlacedDecodedPrepare (Ref := R) v split tracks π i b).submatrix
      ((Equiv.refl _).prodCongr (cczChronologyAfter v split tracks R i)) (cczChronologyBefore v split tracks R i)
  else 0

/-- Physical original pad matrix at each chronological CCZ boundary. -/
noncomputable def targetCCZPauliPadAt {R : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v)
    (T : Matrix R R ℂ) (k : ℕ) :
    Matrix (TargetCCZPauliRegister v split tracks R k) (TargetCCZPauliRegister v split tracks R k) ℂ :=
  nativeUseBoundaryPadMatrix v split tracks π p b (cczClock k) T

/-- The final CCZ pad depends only on the actual surviving and retired
original pads and on the untouched reference. -/
noncomputable def targetCCZPauliFinalPadAt {R : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (live : Fin 3 → Report v × Report v)
    (retired : UseDiscardedPads (Report v × Report v)) (T : Matrix R R ℂ) (k : ℕ) :
    Matrix (TargetCCZPauliRegister v split tracks R k) (TargetCCZPauliRegister v split tracks R k) ℂ :=
  if hk : k = 10 then
    let e : TargetCCZPauliRegister v split tracks R k ≃ NativeUseRegister v split tracks 10 R :=
      Equiv.cast (congrArg (TargetCCZPauliRegister v split tracks R) hk)
    (targetCCZLocalFinalPad split tracks π live retired T).submatrix e e
  else 0

private noncomputable def targetCCZPauliKeyAt {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (p : OriginalUsePads v) (k : ℕ) : KeyAt v k :=
  if h : k < 10 then (targetCCZLocalPadTableEquiv split tracks π b p).2.1 ⟨k,h⟩ else 0

/-- Bring one original CCZ bank into the same chronological mask tape
used by the arbitrary native response replay. -/
noncomputable def targetCCZPauliPadTapeEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    OriginalUsePads v ≃ ((Fin 3 → Report v × Report v) ×
      FutureUseMasks (nativeUseLayerGroupWidth v) 0 10 × UseDiscardedPads (Report v × Report v)) :=
  let e := Equiv.piCongrRight (fun s : Fin 10 =>
    Equiv.cast (congrArg (KeyAt v) (Nat.zero_add s.val).symm))
  (targetCCZLocalPadTableEquiv split tracks π b).trans ((Equiv.refl _).prodCongr
    ((e.trans (futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 10)).prodCongr (Equiv.refl _)))

private theorem targetCCZPauliKeyAt_tape {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (p : OriginalUsePads v) :
    (targetCCZPauliPadTapeEquiv split tracks π b p).2.1 =
      futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 10
        (fun s => targetCCZPauliKeyAt split tracks π b p (0+s.val)) := by
  let key := targetCCZPauliKeyAt split tracks π b p
  change futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 10
    (fun s : Fin 10 => (Equiv.cast (congrArg (KeyAt v) (Nat.zero_add s.val).symm))
      ((targetCCZLocalPadTableEquiv split tracks π b p).2.1 s)) = _
  apply congrArg (futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 10)
  funext s
  have hs : key s.val = (targetCCZLocalPadTableEquiv split tracks π b p).2.1 s := by
    exact dif_pos s.isLt
  rw [← hs]
  have h {a d : ℕ} (e : a = d) : Equiv.cast (congrArg (KeyAt v) e) (key a) = key d := by
    cases e
    rfl
  exact h (Nat.zero_add s.val).symm

private theorem cczChronologyPad_before {R : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v) (T : Matrix R R ℂ)
    (s : Fin 10) :
    let e := cczChronologyBefore v split tracks R s
    targetCCZPauliPadAt split tracks π b p T s =
      (nativeUseBoundaryPadMatrix v split tracks π p b s.castSucc T).submatrix e e := by
  intro e
  let P (j : Fin 11) := nativeUseBoundaryPadMatrix v split tracks π p b j T
  have h {a d : Fin 11} (eq : a = d) :
      let E := Equiv.cast (congrArg (fun j => NativeUseRegister v split tracks j R) eq)
      P a = (P d).submatrix E E := by cases eq; rfl
  exact h (cczClockBefore s)

private theorem cczChronologyPad_after {R : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v) (T : Matrix R R ℂ)
    (s : Fin 10) :
    let e := cczChronologyAfter v split tracks R s
    targetCCZPauliPadAt split tracks π b p T (s.val+1) =
      (nativeUseBoundaryPadMatrix v split tracks π p b s.succ T).submatrix e e := by
  intro e
  let P (j : Fin 11) := nativeUseBoundaryPadMatrix v split tracks π p b j T
  have h {a d : Fin 11} (eq : a = d) :
      let E := Equiv.cast (congrArg (fun j => NativeUseRegister v split tracks j R) eq)
      P a = (P d).submatrix E E := by cases eq; rfl
  exact h (cczClockAfter s)

/-- Exact pad transport at one original CCZ read in its chronological chart. -/
theorem targetCCZPauliPadTransport_at {R : Type*} [Fintype R] [DecidableEq R] {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v) (T : Matrix R R ℂ)
    (s : Fin 10) :
    let W := targetCCZPauliPrepareAt (R := R) v split tracks s.val
    let U := targetCCZPauliClearAt (R := R) v split tracks π b s.val
    let P := targetCCZPauliPadAt split tracks π b p T
    let g : KeyAt v s.val := (targetCCZLocalPadTableEquiv split tracks π b p).2.1 s
    ∃ phase : ZMod 2, W * P s.val = PauliBinary.sign phase • ((wordPadMatrix g ⊗ₖ P (s.val+1)) * U) := by
  dsimp only
  let k := s.val
  let rows := (Equiv.refl (NativeFixedTranscript.NativeMeasuredWord (nativeUseLayerGroupWidth v k))).prodCongr
    (cczChronologyAfter v split tracks R s)
  let cols := cczChronologyBefore v split tracks R s
  let X := NativeFixedTranscript.NativeMeasuredWord (nativeUseLayerGroupWidth v k) ×
    NativeUseRegister v split tracks s.succ R
  let W : Matrix X (NativeUseRegister v split tracks s.castSucc R) ℂ :=
    nativeUsePlacedPrepare (Ref := R) v split tracks s
  let U : Matrix X (NativeUseRegister v split tracks s.castSucc R) ℂ :=
    nativeUsePlacedDecodedPrepare (Ref := R) v split tracks π s b
  let P₀ := nativeUseBoundaryPadMatrix v split tracks π p b s.castSucc T
  let P₁ := nativeUseBoundaryPadMatrix v split tracks π p b s.succ T
  let g : KeyAt v k := (targetCCZLocalPadTableEquiv split tracks π b p).2.1 s
  obtain ⟨phase,hPhase⟩ := targetCCZLocalOriginalPad_transport split tracks π b p T s
  refine ⟨phase,?_⟩
  rw [targetCCZPauliPrepareAt,dif_pos s.isLt,targetCCZPauliClearAt,dif_pos s.isLt,
    cczChronologyPad_before split tracks π b p T s,cczChronologyPad_after split tracks π b p T s]
  change W.submatrix rows cols * P₀.submatrix cols cols =
    PauliBinary.sign phase • ((wordPadMatrix g ⊗ₖ P₁.submatrix (cczChronologyAfter v split tracks R s)
      (cczChronologyAfter v split tracks R s)) * U.submatrix rows cols)
  rw [Matrix.submatrix_mul_equiv]
  have hPhase' : W * P₀ = PauliBinary.sign phase • ((wordPadMatrix g ⊗ₖ P₁) * U) := hPhase
  rw [hPhase']
  change PauliBinary.sign phase • (((wordPadMatrix g ⊗ₖ P₁) * U).submatrix rows cols) = _
  rw [← Matrix.submatrix_mul_equiv (wordPadMatrix g ⊗ₖ P₁) U rows rows cols]
  rfl

/-- The placed literal pads supply exact original local transports
through the entire ten-reply CCZ block. -/
theorem targetCCZPauliPadTransportAlong {R : Type*} [Fintype R] [DecidableEq R] {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v) (T : Matrix R R ℂ) :
    let q := targetCCZPauliPadTapeEquiv split tracks π b p
    loadedPadTransportAlong (nativeUseLayerGroupWidth v) (TargetCCZPauliRegister v split tracks R)
      (targetCCZPauliPrepareAt (R := R) v split tracks) (targetCCZPauliClearAt v split tracks π b)
      (targetCCZPauliPadAt split tracks π b p T) (targetCCZPauliFinalPadAt split tracks π q.1 q.2.2 T)
      0 10 q.2.1 := by
  intro q
  rw [targetCCZPauliKeyAt_tape]
  apply loadedPadTransportAlong_of_table
  · change nativeUseBoundaryPadMatrix v split tracks π p b 10 T =
      targetCCZPauliFinalPadAt split tracks π q.1 q.2.2 T 10
    rw [targetCCZPauliFinalPadAt,dif_pos rfl]
    exact targetCCZLocalOriginalPad_final split tracks π b p T
  · intro k _ hk
    have ht : k < 10 := hk
    rw [targetCCZPauliKeyAt,dif_pos ht]
    exact targetCCZPauliPadTransport_at split tracks π b p T ⟨k,ht⟩

end QSampVerif
