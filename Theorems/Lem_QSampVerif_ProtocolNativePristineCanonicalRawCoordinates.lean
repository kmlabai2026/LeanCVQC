import Theorems.Lem_QSampVerif_ProtocolNativePristineSharedRawChart
import Theorems.Lem_QSampVerif_ProtocolNativePristineCanonicalRecordedCell

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 15000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

/-- Put the actual roster's original source reader on the shared raw
chart, keeping every raw field and the exact original clocks. -/
def nativeSourcePristineGraphChartOriginalBookEquiv {S : QFHEScheme} {Y : Type*}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    let q := {p with modes := modes}
    let marked := nativeSourceCastFamily hModes.symm T f
    NativeSourcePristineGraphRawReader (S := S) (Y := Y) P q N' q.modes.length m' (hModes.trans hK) (hm ▸ hSize)
        (cipher N') reference marked.1 marked.2 ≃
      NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize (cipher N) reference T f := by
  intro q marked
  subst N'
  subst m'
  cases hModes
  exact Equiv.refl _

/-- Installing a roster's actual mode book on the common original
chart preserves the complete raw reader and its physical data. The
mode, source-clock and active-vertex counts are the only index changes. -/
theorem nativeSourcePristineGraphModeCellReader_originalBook {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : ∀ n, Fin n → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    let q := {p with modes := modes}
    let marked := nativeSourceCastFamily hModes.symm T f
    ∀ (read : (n k : ℕ) → (Fin k → Qubits 4) → Qubits k → NativeSourceCanonicalBranchReader (S := S) P q n Y),
    (nativeSourcePristineGraphModeCellReader P p N K m hK hSize modes hModes (cipher N) reference (anchor N) T f (read N m)) =
      nativeSourcePristineGraphChartOriginalBookEquiv (S := S) (Y := Y) P p hN hm hK hSize modes hModes cipher reference T f
      (nativeSourcePristineGraphModeCellReader P q N' q.modes.length m' (hModes.trans hK) (hm ▸ hSize) q.modes rfl
        (cipher N') reference (anchor N') marked.1 marked.2 (read N' m')) := by
  intro q marked read
  subst N'
  subst m'
  cases hModes
  rfl

/-- The shared reader with the actual source mode book evaluates the
same uniform first-axis, pristine-reply, pad and mask cell that is used
by the authenticated recorded source theorem. -/
theorem nativeSourcePristineGraphModeCellReader_canonicalCell {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (reference : Question 9)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : (Fin m → Qubits 4) → Qubits m → NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let r := p.side
    let K := r*r
    ∀ (bg : NativeSourcePristineGraphBackground p.bits N),
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let windows := rspSourceKeepWindows pick K N
    ∀ (hFull : windows.before.length = K),
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let order := nativeSourcePristineRetainedOrder pick hFull
    let hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let hSlot : m ≤ windows.before.length := hSize.trans hFull.symm.le
    let hSource : m ≤ (rspSourceKeepWindows pick p.modes.length N).before.length := by rw [hK]; exact hSlot
    let clock := (finCongr (Nat.min_eq_left hSource).symm).toEmbedding.trans
      (nativeSourceOriginalGraphAxisClock pick p.modes.length N m)
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    ∀ (outside : {j : Fin N // j ∉ Set.range clock} → Qubits 2)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
        (first i.val) (next i.val) reference (windows.before.get i).1 (family i))
      (outsideTags : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true))
        windows.after)
      (copied : Fin K → Bool) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let setupForAxes (active : Fin m → Qubits 2) := nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axes active i))
    let request (active : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins (setupForAxes active tag) cipher)
    let hAxis (active : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) :
        sourceRequestPrepares (request active tag) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes
        (rspSourceSectionCoins (setupForAxes active tag) cipher)).trans
      ((nativeSourceOriginalComputationSetup_controls bg (axes active) (fun _ _ => false) tag cipher
        p.calibration p.defect p.modes).1.trans
        (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tag (fun _ _ => Z) cipher
          p.calibration p.defect p.modes).1)
    let path (active : Fin m → Qubits 2) :=
      nativeSourcePristineComputationCell (S := S) (κ := p.security) (L := p.depth) (N := N) (r := r)
        P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        (nativeSourceWindowKeptAnchor (N := N) windows (fun _ => 0)) (request active) family hMarked
          raw tail outsideTags unchecked initial
    let Comp := NativeSourcePristineSite r marks → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let pathKeep (axis : AxisBook) (comp : Comp) : K ≤ ((path axis comp).log K).retained.length := by
      let v := path axis comp
      have hPrep : sourceRequestPrepares v.request = pick := hAxis axis _
      have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares v.request) K N := by
        rw [hPrep]
        exact (rspSourceKeepWindows_spec pick K N).1
      exact ((v.retained_length K N (rspSourceKeepWindows_spec pick K N).2 hSchedule).trans hFull).ge
    nativeSourcePristineGraphModeCellReader P p N p.modes.length m hK hSize p.modes rfl cipher reference (fun _ => 0)
      T f read bg hFull outside raw outsideTags unchecked tail copied tags =
      (Fintype.card AxisBook : ℝ)⁻¹ • ∑ axis : AxisBook, ∑ comp : Comp,
        (Fintype.card Pad : ℝ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask,
          let v := path axis comp
          let keep := pathKeep axis comp
          let log := (v.log K).withCheckedTags r marks tags
          let density := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks copied tags
          read pad mask pick marks hFull family hMarked v keep copied tags log density := by
  intro r K bg pick windows hFull marks family order hMarked first next hSlot hSource clock e
    outside raw outsideTags unchecked tail copied tags initial axes setupForAxes request hAxis path Comp AxisBook Pad Mask pathKeep
  rfl

/-- A single original raw source cell on the shared rank chart, with
the complete retained-step, trailing-response and copied-tag data. -/
abbrev NativeSourcePristineGraphRawCell {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : Type :=
  Σ bg : NativeSourcePristineGraphBackground p.bits N,
  let r := p.side
  let pick := nativeSourcePristineGraphPick p N K cipher bg
  let windows := rspSourceKeepWindows pick (r*r) N
  PSigma fun full : windows.before.length = r*r =>
  let clock := nativeSourcePristineGraphClock p N K m pick hK hSize full
  let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
  let family (i : Fin windows.before.length) :=
    if h : Fin.cast (full.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (full.trans hK.symm) i,h⟩) else none
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let e := nativeSourcePristineAttemptEmbedding marks pick N full
  ({j : Fin N // j ∉ Set.range clock} → Qubits 2) ×
    (∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)) ×
    ({j : Fin N // j ∉ Set.range e} → Fin 8 → Axis) ×
    (NativeSourcePristineUncheckedPort r marks → Axis × Bool) ×
    NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true))
      windows.after ×
    (Fin (r*r) → Bool) × (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)

def NativeSourcePristineGraphRawCell.eval {S : QFHEScheme} {Y : Type*}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f) : Y :=
  match cell with
  | ⟨bg,full,outside,raw,outsideTags,unchecked,tail,s,tags⟩ => read bg full outside raw outsideTags unchecked tail s tags

theorem NativeSourcePristineGraphRawCell.eval_apply {S : QFHEScheme} {O Y : Type*}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := O → Y) P p N K m hK hSize cipher reference T f)
    (o : O) :
    cell.eval read o = cell.eval (fun bg full outside raw outTags unchecked tail s tags =>
      read bg full outside raw outTags unchecked tail s tags o) := by
  rcases cell with ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
  rfl

theorem NativeSourcePristineGraphRawCell.eval_guardedSum {S : QFHEScheme} {V Y : Type*} [Fintype V]
    [AddCommMonoid Y] [Module ℂ Y]
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (scale : ℂ) (keep : V → Prop)
    (read : V → NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f) :
    cell.eval (fun bg full outside raw outTags unchecked tail s tags =>
        scale • ∑ v : V, if keep v then read v bg full outside raw outTags unchecked tail s tags else 0) =
      scale • ∑ v : V, if keep v then cell.eval (read v) else 0 := by
  rcases cell with ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
  rfl

noncomputable def NativeSourcePristineGraphRawCell.minority {S : QFHEScheme}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) : ℕ :=
  let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
  match cell with
  | ⟨_,_,_,_,_,_,_,s,_⟩ => tagMinority marks (nativeSourceCopiedOrientation marks s)

/-- Transport the same physical cell to a roster's actual original
mode book, using the original counts and unchanged source replies. -/
def nativeSourcePristineGraphRawCell_originalBook {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    let q := {p with modes := modes}
    let marked := nativeSourceCastFamily hModes.symm T f
    NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f ≃
      NativeSourcePristineGraphRawCell P q N' q.modes.length m' (hModes.trans hK) (hm ▸ hSize)
        (cipher N') reference marked.1 marked.2 := by
  intro q marked
  subst N'
  subst m'
  cases hModes
  exact Equiv.refl _

/-- Reading on the shared chart is exactly original evaluation at the
transported cell. The literal minority test is the same on both charts. -/
theorem nativeSourcePristineGraphRawCell_originalBook_eval {S : QFHEScheme} {Y : Type*}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let q := {p with modes := modes}
    let marked := nativeSourceCastFamily hModes.symm T f
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    let transport := nativeSourcePristineGraphChartOriginalBookEquiv (S := S) (Y := Y)
      P p hN hm hK hSize modes hModes cipher reference T f
    actual.minority = cell.minority ∧
      ∀ (read : NativeSourcePristineGraphRawReader (S := S) (Y := Y) P q N' q.modes.length m'
        (hModes.trans hK) (hm ▸ hSize) (cipher N') reference marked.1 marked.2),
        cell.eval (transport read) = actual.eval read := by
  intro q marked actual transport
  subst N'
  subst m'
  cases hModes
  exact ⟨rfl,fun _ => rfl⟩

end QSampVerif.HNTest.NativeMeasurement
