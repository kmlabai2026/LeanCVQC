import Theorems.Lem_QSampVerif_NativeSourceLowWindowBranches

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- Every original intervening raw response contributes exactly one
attempt record in place, including surplus preparations. -/
theorem nativeSourceOriginalRawWindowPath_length (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (window : List ℕ) (h : List NativeSourcePublicRecord)
    (raw : NativeSourceRawWindow (fun i => NativeUnretainedAttemptRecord S κ L
      (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true)) window) :
    (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window h raw).1.length =
      h.length + window.length := by
  induction window generalizing h with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨r,t⟩ := raw
    let first := nativeSourceOriginalRawWindowStep P S κ L k decode request i h r
    have hFirst : first.1.length = h.length + 1 := by
      simp only [first,nativeSourceOriginalRawWindowStep,List.length_append,List.length_singleton]
    change (nativeSourceRawWindowPath _ tail first.1 t).1.length = h.length + (i :: tail).length
    rw [ih first.1 t,hFirst,List.length_cons]
    omega

private theorem nativeSourceLowKeptBranch_record (S : QFHEScheme) (κ L n : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (anchor : Fin 9)
    (family : Option SourceDefectFamily) (right : Bool) (h : List NativeSourcePublicRecord)
    (before : Matrix (Qubits n) (Qubits n) ℂ) (raw : NativeSourceLowKeptRaw S κ L first next choose.reference) :
    let q := nativeSourceLowKeptBranch S κ L first next choose anchor family right h before raw
    q.active = true → ∃ row : NativeSourcePublicRecord, q.record = h ++ [row] ∧
      (family = none → row.2.2 = q.ideal.label ∧ q.ideal.choice.axes = choose.axes) := by
  cases family with
  | none =>
    cases raw with
    | inl v =>
      obtain ⟨v,r,second⟩ := v
      intro q _
      exact ⟨_,rfl,fun _ => ⟨rfl,rfl⟩⟩
    | inr v =>
      intro q hActive
      change false = true at hActive
      exact Bool.noConfusion hActive
  | some f =>
    cases raw with
    | inl v =>
      intro q hActive
      change false = true at hActive
      exact Bool.noConfusion hActive
    | inr v =>
      obtain ⟨packet,second⟩ := v
      intro q _
      exact ⟨_,rfl,fun hNone => by cases hNone⟩

/-- At an active retained position the appended original record and
the supplied local bank read the same private labels. The original
attempt index is the length of the complete before-window history. -/
theorem nativeSourceLowWindowBranch_record (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (anchor : ℕ → Fin 9)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (family : Option SourceDefectFamily) (right : Bool) (window : List ℕ)
    (h : List NativeSourcePublicRecord) (raw : NativeSourceLowWindowRaw P S κ L k first next reference window) :
    let q := nativeSourceLowWindowBranch P S κ L k first next decode request anchor reference axes family right window h raw
    let pre := (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window h raw.1).1
    q.active = true → ∃ row : NativeSourcePublicRecord,
      q.record = pre ++ [row] ∧ pre.length = h.length + window.length ∧
      (family = none → row.2.2 = q.ideal.label ∧ q.ideal.choice.axes = axes k pre) := by
  intro q pre hActive
  let before := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window h raw.1
  let c := nativeWindowChoice reference decode anchor axes k pre
  obtain ⟨row,hRecord,hIdeal⟩ := nativeSourceLowKeptBranch_record S κ L _ first next c (anchor k)
    family right pre before.2 raw.2 hActive
  exact ⟨row,hRecord,nativeSourceOriginalRawWindowPath_length P S κ L k decode request window h raw.1,hIdeal⟩

end QSampVerif.HNTest.NativeLabel
