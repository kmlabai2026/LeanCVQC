import Theorems.Lem_QSampVerif_NativeSourceLowWindowBranches

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- At a designated mark the original grouped packet is the active raw
choice. At a pristine position the original ideal record and fresh
label are the active choices. Both retain the literal reserved reply. -/
abbrev NativeSourceLowActiveKeptRaw {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (reference : Question 9) : Option SourceDefectFamily → Type
  | none => Qubits 9 × SourceRecord S κ L first × Qubits next.outW.length
  | some _ => ↥(nativeSourceQuestionSupport S κ L first reference) × Qubits next.outW.length

noncomputable instance nativeSourceLowActiveKeptRawFintype {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (reference : Question 9) :
    (family : Option SourceDefectFamily) → Fintype (NativeSourceLowActiveKeptRaw S κ L first next reference family)
  | none => inferInstanceAs (Fintype (Qubits 9 × SourceRecord S κ L first × Qubits next.outW.length))
  | some _ => inferInstanceAs (Fintype (↥(nativeSourceQuestionSupport S κ L first reference) × Qubits next.outW.length))

def nativeSourceLowActiveKeptRaw_toRaw {n : ℕ} {S : QFHEScheme} {κ L : ℕ}
    {first next : RoundStep n} {reference : Question 9} (family : Option SourceDefectFamily) :
    NativeSourceLowActiveKeptRaw S κ L first next reference family → NativeSourceLowKeptRaw S κ L first next reference :=
  match family with
  | none => Sum.inl
  | some _ => Sum.inr

abbrev NativeSourceLowActiveWindowRaw (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (reference : Question 9) (window : List ℕ)
    (family : Option SourceDefectFamily) :=
  NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
    (nativeOriginalSourceStep P k j false) (nativeOriginalSourceStep P k j true)) window ×
      NativeSourceLowActiveKeptRaw S κ L first next reference family

def nativeSourceLowActiveWindowRaw_toRaw {P : Prover} {S : QFHEScheme} {κ L k : ℕ}
    {first next : RoundStep (nativeSourceWidth P.n k)} {reference : Question 9} {window : List ℕ}
    {family : Option SourceDefectFamily} (p : NativeSourceLowActiveWindowRaw P S κ L k first next reference window family) :
    NativeSourceLowWindowRaw P S κ L k first next reference window :=
  (p.1,nativeSourceLowActiveKeptRaw_toRaw family p.2)

theorem nativeSourceLowActiveKeptBranch_active {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (anchor : Fin 9) (family : Option SourceDefectFamily) (right : Bool)
    (history : List NativeSourcePublicRecord) (before : Matrix (Qubits n) (Qubits n) ℂ)
    (raw : NativeSourceLowActiveKeptRaw S κ L first next c.reference family) :
    (nativeSourceLowKeptBranch S κ L first next c anchor family right history before
      (nativeSourceLowActiveKeptRaw_toRaw family raw)).active = true := by
  cases family with
  | none =>
    obtain ⟨v,r,second⟩ := raw
    rfl
  | some f =>
    obtain ⟨r,second⟩ := raw
    rfl

/-- The actual active raw word always selects the physical retained
response after the original preceding attempts. -/
theorem nativeSourceLowActiveWindowBranch_active (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (anchor : ℕ → Fin 9)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (family : Option SourceDefectFamily) (right : Bool) (window : List ℕ)
    (history : List NativeSourcePublicRecord) (raw : NativeSourceLowActiveWindowRaw P S κ L k first next reference window family) :
    (nativeSourceLowWindowBranch P S κ L k first next decode request anchor reference axes family right window history
      (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw)).active = true := by
  let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window history raw.1
  let c := nativeWindowChoice reference decode anchor axes k q.1
  exact nativeSourceLowActiveKeptBranch_active S κ L first next c (anchor k) family right q.1 q.2 raw.2

end QSampVerif.HNTest.NativeLabel
