import Theorems.Lem_QSampVerif_NativeSourceIdealRawWindow
import Theorems.Lem_QSampVerif_NativeSourceMarkedRawWindow

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

attribute [local irreducible] nativeSourcePublicTransform nativeRetainedSecondTransform nativeCompleteSourceCall
  nativeSourceIdealFixedRawCall NativeSourceFixedIdealCall.original nativeSourceMarkedSidePacketKraus

/-- The original retained response has its complete raw first and
second record. A marked position keeps the actual grouped record
across its internal Kraus refinements. -/
abbrev NativeSourceLowKeptRaw {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (reference : Question 9) :=
  (Qubits 9 × SourceRecord S κ L first × Qubits next.outW.length) ⊕
    (↥(nativeSourceQuestionSupport S κ L first reference) × Qubits next.outW.length)

/-- One physical retained-window branch with the exact next record
and both typed choices of input map for the source comparison. -/
structure NativeSourceLowKeptBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) where
  record : List NativeSourcePublicRecord
  ideal : NativeSourceFixedIdealCall S κ L n
  marked : NativeSourceMarkedSideKrausIndex S κ L first → Matrix (Qubits (regularTagWidth n)) (Qubits n) ℂ
  active : Bool

/-- Select a physical low-order retained branch after the actual raw
before-matrix. The inactive side of the coproduct contributes no mass. -/
noncomputable def nativeSourceLowKeptBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (choose : NativeSourceChoice) (anchor : Fin 9) (family : Option SourceDefectFamily) (right : Bool)
    (history : List NativeSourcePublicRecord) (before : Matrix (Qubits n) (Qubits n) ℂ)
    (raw : NativeSourceLowKeptRaw S κ L first next choose.reference) :
    NativeSourceLowKeptBranch S κ L first :=
  let ideal : NativeSourceChoice := { choose with ideal := true }
  let blank := nativeSourceIdealFixedRawCall S κ L first next ideal rfl (fun _ => false)
    ((fun _ => false),(fun _ => false),(fun _ => false)) before (fun _ => false)
  match family, raw with
  | none, .inl (label,r,second) =>
    ⟨history ++ [nativeSourceIdealFixedRawRecord S κ L first ideal label r (List.ofFn second)],
      nativeSourceIdealFixedRawCall S κ L first next ideal rfl label r before second, fun _ => 0, true⟩
  | some f, .inr (packet,second) =>
    let r := packet.val
    let secondOp := (nativeMarkedSecondLinear next anchor [] second).toMatrix'
    ⟨history ++ [(r.1,tup [r.2.1,List.ofFn second],r.2.2)],blank,
      fun s => secondOp * nativeSourceMarkedSidePacketKraus S κ L first next choose f right r s * before, true⟩
  | _, _ => ⟨history,blank,fun _ => 0,false⟩

namespace NativeSourceLowKeptBranch

variable {n : ℕ} {S : QFHEScheme} {κ L : ℕ} {first : RoundStep n}

/-- The original operator is the actual ideal call or the fixed
physical marked Kraus family. Both preserve the input chart. -/
noncomputable def density (x : NativeSourceLowKeptBranch S κ L first) (family : Option SourceDefectFamily)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  if x.active then
    match family with
    | none => krausApply x.ideal.original ρ
    | some _ => krausApply x.marked ρ
  else 0

noncomputable def densityLinear (x : NativeSourceLowKeptBranch S κ L first) (family : Option SourceDefectFamily) :
    Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ where
  toFun := x.density family
  map_add' a b := by
    cases h : x.active <;> cases family <;> simp only [density,h,Bool.false_eq_true,if_true,if_false,zero_add,
      krausApply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' t a := by
    cases h : x.active <;> cases family <;> simp only [density,h,Bool.false_eq_true,if_true,if_false,smul_zero,
      krausApply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

end NativeSourceLowKeptBranch

/-- The unfiltered original attempts and selected retained response
make one finite raw choice at the actual source window's width. -/
abbrev NativeSourceLowWindowRaw (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (reference : Question 9) (window : List ℕ) :=
  NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
    (nativeOriginalSourceStep P k j false) (nativeOriginalSourceStep P k j true)) window ×
      NativeSourceLowKeptRaw S κ L first next reference

/-- Recover the incoming fixed raw window and the selected retained
branch of the actual low-source chronology. -/
noncomputable def nativeSourceLowWindowBranch (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (anchor : ℕ → Fin 9)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (family : Option SourceDefectFamily) (right : Bool) (window : List ℕ)
    (history : List NativeSourcePublicRecord) (raw : NativeSourceLowWindowRaw P S κ L k first next reference window) :
    NativeSourceLowKeptBranch S κ L first :=
  let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window history raw.1
  nativeSourceLowKeptBranch S κ L first next (nativeWindowChoice reference decode anchor axes k q.1)
    (anchor k) family right q.1 q.2 raw.2

/-- On the original setup schedule, a different earlier private label
record leaves all physical response matrices of the same raw window
unchanged. -/
theorem nativeSourceLowWindowBranch_sameOperators (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request : ℕ → RSPAttemptRequest) (anchor : ℕ → Fin 9) (reference : Question 9)
    (axes : ℕ → SourceAxisRequest) (family : Option SourceDefectFamily) (right : Bool)
    (window : List ℕ) (h₁ h₂ : List NativeSourcePublicRecord)
    (raw : NativeSourceLowWindowRaw P S κ L k first next reference window) :
    let L₁ := nativeSourceLowWindowBranch P S κ L k first next decode (fun i _ => request i) anchor reference
      (fun i _ => axes i) family right window h₁ raw
    let L₂ := nativeSourceLowWindowBranch P S κ L k first next decode (fun i _ => request i) anchor reference
      (fun i _ => axes i) family right window h₂ raw
    L₁.ideal = L₂.ideal ∧ L₁.marked = L₂.marked ∧ L₁.active = L₂.active := by
  intro L₁ L₂
  have h₁' := nativeSourceOriginalRawWindowPath_prefix P S κ L k decode request window h₁ raw.1
  have h₂' := nativeSourceOriginalRawWindowPath_prefix P S κ L k decode request window h₂ raw.1
  unfold L₁ L₂ nativeSourceLowWindowBranch
  rw [h₁',h₂']
  cases family <;> cases raw.2 <;> exact ⟨rfl,rfl,rfl⟩

/-- A raw choice for the inactive alternative has zero density in the
complete original chronological sum. -/
theorem nativeSourceLowKeptChronology_inactive {S : QFHEScheme} {κ L n N : ℕ}
    (first : ∀ i : Fin N, RoundStep (nativeSourceWidth n i.val))
    (branch : ∀ i : Fin N, NativeSourceLowKeptBranch S κ L (first i))
    (family : Fin N → Option SourceDefectFamily) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (j : Fin N) (h : (branch j).active = false) :
    dependentChronologicalApply (fun k => Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ)
      ρ N (fun i => (branch i).densityLinear (family i)) = 0 := by
  apply MultilinearMap.map_coord_zero _ j
  ext x : 1
  change (branch j).density (family j) x = 0
  simp only [NativeSourceLowKeptBranch.density,h,Bool.false_eq_true,if_false]

/-- An active low-source history supplies exactly the pristine original
calls and positive marked defect maps required to resolve copied
orientations. The designated defect set is determined by the original
family selection. -/
theorem nativeSourceLowKeptChronology_active {S : QFHEScheme} {κ L n N : ℕ}
    (first : ∀ i : Fin N, RoundStep (nativeSourceWidth n i.val))
    (branch : ∀ i : Fin N, NativeSourceLowKeptBranch S κ L (first i))
    (family : Fin N → Option SourceDefectFamily) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (h : ∀ i, (branch i).active = true) :
    let V (k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ
    let D := Finset.univ.filter (fun i => (family i).isSome)
    dependentChronologicalApply V ρ N (fun i => (branch i).densityLinear (family i)) =
      dependentChronologicalApply V ρ N (nativeSourceFixedHistoryOriginalStep
        (fun i => (branch i).ideal) D (fun i => NativeSourceMarkedSideKrausIndex S κ L (first i))
        (fun i => (branch i).marked)) := by
  intro V D
  congr 1
  funext i
  ext x : 1
  change (branch i).density (family i) x = _
  cases hMode : family i <;> simp only [NativeSourceLowKeptBranch.density,h,hMode,if_true,
    nativeSourceFixedHistoryOriginalStep,D,Finset.mem_filter,Finset.mem_univ,true_and,
    Option.isSome_none,Option.isSome_some,Bool.false_eq_true,if_false]
  all_goals rfl

end QSampVerif.HNTest.NativeLabel
