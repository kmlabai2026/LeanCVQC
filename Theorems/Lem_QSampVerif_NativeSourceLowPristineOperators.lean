import Theorems.Lem_QSampVerif_NativeSourceLowTagResampling

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 3600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The entire retained-window ideal call changes only its private
axes and fresh reported bits. Its preceding original response product,
ciphertext record, reserved reply, and extraction anchor are shared. -/
theorem nativeSourceLowWindowBranch_pristineLabels (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord)
    (raw : NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window none)
    (label₁ label₂ : Qubits 9) (hRequest : ∀ j ∈ window, request₁ j = request₂ j) :
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) none right window history₁ (raw.1,.inl (label₁,raw.2.1,raw.2.2))
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) none right window history₂ (raw.1,.inl (label₂,raw.2.1,raw.2.2))
    changed.ideal = left.ideal.withLabels (fun j => (axes₂ k j,label₂ j)) := by
  intro left changed
  let q₁ := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => request₁ j)) window history₁ raw.1
  let q₂ := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => request₂ j)) window history₂ raw.1
  let c := nativeWindowChoice reference decode anchor (fun j _ => axes₁ j) k q₁.1
  have hBefore : q₁.2 = q₂.2 :=
    nativeSourceOriginalRawWindowPath_matrix_of_tagResampling P S κ L k decode request₁ request₂ window history₁ history₂ raw.1 hRequest
  change (nativeSourceLowKeptBranch S κ L first next {c with axes := axes₂ k} (anchor k) none right q₂.1 q₂.2
    (.inl (label₂,raw.2.1,raw.2.2))).ideal =
      (nativeSourceLowKeptBranch S κ L first next c (anchor k) none right q₁.1 q₁.2
        (.inl (label₁,raw.2.1,raw.2.2))).ideal.withLabels (fun j => (axes₂ k j,label₂ j))
  rw [← hBefore]
  exact nativeSourceLowKeptBranch_ideal_tagResampling S κ L first next c (anchor k) q₁.1 q₂.1 q₁.2 raw.2.1 raw.2.2
    (axes₂ k) label₁ label₂ right

/-- A retained marked branch has the same physical operator when its
own private axes and raw packet are fixed throughout the resampling. -/
theorem nativeSourceLowWindowBranch_markedOperators (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (family : SourceDefectFamily) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord)
    (raw : NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window (some family))
    (hRequest : ∀ j ∈ window, request₁ j = request₂ j) (hAxes : axes₁ k = axes₂ k) :
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) (some family) right window history₁ (raw.1,.inr raw.2)
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) (some family) right window history₂ (raw.1,.inr raw.2)
    changed.marked = left.marked := by
  intro left changed
  let q₁ := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => request₁ j)) window history₁ raw.1
  let q₂ := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => request₂ j)) window history₂ raw.1
  let c (a : SourceAxisRequest) : NativeSourceChoice := ⟨false,anchor k,a,reference,decode⟩
  have hBefore : q₁.2 = q₂.2 :=
    nativeSourceOriginalRawWindowPath_matrix_of_tagResampling P S κ L k decode request₁ request₂ window history₁ history₂ raw.1 hRequest
  change (nativeSourceLowKeptBranch S κ L first next (c (axes₂ k)) (anchor k) (some family) right q₂.1 q₂.2 (.inr raw.2)).marked =
    (nativeSourceLowKeptBranch S κ L first next (c (axes₁ k)) (anchor k) (some family) right q₁.1 q₁.2 (.inr raw.2)).marked
  have hc := congrArg (fun a : SourceAxisRequest =>
    (nativeSourceLowKeptBranch S κ L first next (c a) (anchor k) (some family) right q₂.1 q₂.2 (.inr raw.2)).marked) hAxes.symm
  refine hc.trans ?_
  rw [← hBefore]
  exact nativeSourceLowKeptBranch_marked_sameOperators S κ L first next (c (axes₁ k)) (anchor k) q₁.1 q₂.1 q₁.2
    family raw.2.1 raw.2.2 right

theorem nativeSourceLowWindowBranch_fill_pristine (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord) (family : Option SourceDefectFamily)
    (fixed : NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window family)
    (u v : NativeSourceLowFreshLabel family) (hRequest : ∀ j ∈ window, request₁ j = request₂ j) (hNone : family = none) :
    let e := nativeSourceLowActiveWindowRaw_labelSplit P S κ L k first next reference window family
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) family right window history₁ (nativeSourceLowActiveWindowRaw_toRaw (P := P) (e.symm (fixed,u)))
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) family right window history₂ (nativeSourceLowActiveWindowRaw_toRaw (P := P) (e.symm (fixed,v)))
    let fresh := cast (congrArg NativeSourceLowFreshLabel hNone) v
    changed.ideal = left.ideal.withLabels (fun j => (axes₂ k j,fresh j)) := by
  subst family
  exact nativeSourceLowWindowBranch_pristineLabels P S κ L k first next decode request₁ request₂ anchor reference axes₁ axes₂
    right window history₁ history₂ fixed u v hRequest

theorem nativeSourceLowWindowBranch_fill_marked (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord) (family : Option SourceDefectFamily)
    (fixed : NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window family)
    (u v : NativeSourceLowFreshLabel family) (hRequest : ∀ j ∈ window, request₁ j = request₂ j)
    (hAxes : axes₁ k = axes₂ k) (hMark : family.isSome = true) :
    let e := nativeSourceLowActiveWindowRaw_labelSplit P S κ L k first next reference window family
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) family right window history₁ (nativeSourceLowActiveWindowRaw_toRaw (P := P) (e.symm (fixed,u)))
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) family right window history₂ (nativeSourceLowActiveWindowRaw_toRaw (P := P) (e.symm (fixed,v)))
    changed.marked = left.marked := by
  cases family with
  | none => contradiction
  | some f =>
    exact nativeSourceLowWindowBranch_markedOperators P S κ L k first next decode request₁ request₂ anchor reference axes₁ axes₂
      f right window history₁ history₂ fixed hRequest hAxes

theorem nativeSourceLowWindowBranch_sameActiveMarked (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord) (family : Option SourceDefectFamily)
    (raw₁ raw₂ : NativeSourceLowActiveWindowRaw P S κ L k first next reference window family)
    (hRequest : ∀ j ∈ window, request₁ j = request₂ j)
    (hAxes : axes₁ k = axes₂ k) (hMark : family.isSome = true) (hRaw : raw₂ = raw₁) :
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) family right window history₁ (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw₁)
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) family right window history₂ (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw₂)
    changed.marked = left.marked := by
  subst raw₂
  cases family with
  | none => contradiction
  | some f =>
    exact nativeSourceLowWindowBranch_markedOperators P S κ L k first next decode request₁ request₂ anchor reference axes₁ axes₂
      f right window history₁ history₂ raw₁ hRequest hAxes

theorem nativeSourceLowWindowBranch_sameActivePristine (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request₁ request₂ : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes₁ axes₂ : ℕ → SourceAxisRequest) (right : Bool) (window : List ℕ)
    (history₁ history₂ : List NativeSourcePublicRecord) (family : Option SourceDefectFamily)
    (raw₁ raw₂ : NativeSourceLowActiveWindowRaw P S κ L k first next reference window family)
    (hRequest : ∀ j ∈ window, request₁ j = request₂ j) (hNone : family = none) :
    let e := nativeSourceLowActiveWindowRaw_labelSplit P S κ L k first next reference window family
    let left := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₁ j) anchor reference
      (fun j _ => axes₁ j) family right window history₁ (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw₁)
    let changed := nativeSourceLowWindowBranch P S κ L k first next decode (fun j _ => request₂ j) anchor reference
      (fun j _ => axes₂ j) family right window history₂ (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw₂)
    let fresh := cast (congrArg NativeSourceLowFreshLabel hNone) (e raw₂).2
    (e raw₁).1 = (e raw₂).1 → changed.ideal = left.ideal.withLabels (fun j => (axes₂ k j,fresh j)) := by
  subst family
  intro e left changed fresh hRaw
  obtain ⟨b₁,v₁,r₁,s₁⟩ := raw₁
  obtain ⟨b₂,v₂,r₂,s₂⟩ := raw₂
  change (b₁,(r₁,s₁)) = (b₂,(r₂,s₂)) at hRaw
  obtain ⟨hb,hPacket⟩ := Prod.mk.inj hRaw
  obtain ⟨hr,hs⟩ := Prod.mk.inj hPacket
  subst b₂
  subst r₂
  subst s₂
  exact nativeSourceLowWindowBranch_pristineLabels P S κ L k first next decode request₁ request₂ anchor reference axes₁ axes₂
    right window history₁ history₂ (b₁,r₁,s₁) v₁ v₂ hRequest

end QSampVerif.HNTest.NativeLabel
