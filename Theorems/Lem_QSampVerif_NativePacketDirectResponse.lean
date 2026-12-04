import Theorems.Lem_QSampVerif_NativePreparedPacketPauliHistory
import Theorems.Lem_QSampVerif_NativePacketPauliTwirl

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation HNTest.NativeMeasurement
open scoped Classical Matrix Kronecker

/-- The native response with its retained complete raw report, on the
prover's actual workspace. The selected word is an output label. -/
noncomputable def nativePacketResponse {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str) :
    Matrix (NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) (Qubits n) ℂ :=
  Matrix.of fun p x =>
    if nativePacketReportCopy s select p.2.1 = p then s.responseMatrix msg p.2.1 x else 0

/-- The arbitrary prover's input space has no required measured-packet
factor. Relabeling its basis gives the original factored presentation. -/
theorem nativePacketResponse_submatrix {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) :
    (nativePacketResponse s select msg).submatrix id chart = nativePacketMeasuredRound s select msg chart := rfl

/-- Retaining the complete original report and its selected word is an
isometry for every prover workspace and reply list. -/
theorem nativePacketResponse_isometry {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str) :
    let M := nativePacketResponse s select msg
    Mᴴ * M = 1 := by
  intro M
  ext i j
  let e : Qubits n ↪ NativeMeasuredWord width × (Qubits n × Qubits s.outW.length) :=
    ⟨nativePacketReportCopy s select,fun _ _ h => congrArg (fun p => p.2.1) h⟩
  let U := s.responseMatrix msg
  let f (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) := star (M p i) * M p j
  change (∑ p, f p) = _
  have hOutside (p) (hp : p ∉ Finset.univ.map e) : f p = 0 := by
    have hne : nativePacketReportCopy s select p.2.1 ≠ p := fun h =>
      hp (Finset.mem_map.mpr ⟨p.2.1,Finset.mem_univ _,h⟩)
    simp only [f,M,nativePacketResponse,Matrix.of_apply,if_neg hne,star_zero,zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun p _ hp => hOutside p hp),Finset.sum_map]
  have hAt (x : Qubits n) : f (e x) = star (U x i) * U x j := by
    have hp : nativePacketReportCopy s select (e x).2.1 = e x := rfl
    simp only [f,M,nativePacketResponse,Matrix.of_apply,if_pos hp]
    rfl
  simp only [hAt]
  change (Uᴴ * U) i j = _
  rw [RoundStep.responseMatrix_unitary]

/-- The output condition on the selected word and the literal complete
raw-reply Kraus operator are distinct coordinates of the same row. -/
theorem nativePacketResponse_raw {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (raw : Qubits s.outW.length) (w : NativeMeasuredWord width) (x z : Qubits n) :
    nativePacketResponse s select msg (w,x,raw) z =
      if w = select raw then answerOperator s msg raw x z else 0 := by
  have hCopy : nativePacketReportCopy s select x = (w,x,raw) ↔
      w = select raw ∧ (fun i => x (s.outW.get i)) = raw := by
    constructor
    · intro h
      have hr : (fun i => x (s.outW.get i)) = raw := congrArg (fun p => p.2.2) h
      have hw : select (fun i => x (s.outW.get i)) = w := congrArg Prod.fst h
      exact ⟨hw.symm.trans (congrArg select hr),hr⟩
    · rintro ⟨hw,hr⟩
      change (select (fun i => x (s.outW.get i)),x,(fun i => x (s.outW.get i))) = _
      rw [hr,hw]
  simp only [nativePacketResponse,Matrix.of_apply,hCopy,answerOperator,reportRows,decide_eq_true_eq,ite_and]

/-- Compose the native response with the carried ciphertext in the
original prover basis and retain the exact selected output condition. -/
theorem nativePacketResponse_raw_mul {n width : ℕ} {C : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ) (raw : Qubits s.outW.length)
    (w : NativeMeasuredWord width) (x : Qubits n) (z : NativeMeasuredWord width × C) :
    (nativePacketResponse s select msg * K) (w,x,raw) z =
      if w = select raw then (answerOperator s msg raw * K) x z else 0 := by
  by_cases h : w = select raw <;>
    simp only [Matrix.mul_apply,nativePacketResponse_raw,h,if_true,if_false,zero_mul,Finset.sum_const_zero]

/-- For one literal complete raw report, put the native Pauli label on
the independent measured input of the carried ciphertext map. -/
noncomputable def nativePacketResponsePauli {n width : ℕ} {C : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    Matrix (Qubits n) C ℂ :=
  (measuredPauliCoeff (nativePacketResponse s select msg * K) q).submatrix (fun p => (p,raw)) id

theorem nativePacketResponsePauli_eq_factored {n width : ℕ} {A C : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    nativePacketResponsePauli s select msg K raw q =
      nativePacketPauliCarriedRawBranch s select msg chart (K.submatrix chart id) raw q := by
  let M := nativePacketResponse s select msg
  have hRaw : nativePacketRawRound s select msg chart raw = M.submatrix (fun p => (p.1,p.2,raw)) chart := rfl
  unfold nativePacketResponsePauli nativePacketPauliCarriedRawBranch
  rw [hRaw,← Matrix.submatrix_mul _ _ _ chart _ chart.bijective]
  rfl

/-- All exact raw and Pauli coefficients spend precisely the carried
reference, irrespective of the dimension of the native prover workspace. -/
theorem nativePacketResponsePauli_reference {n width : ℕ} {C : Type*} [Fintype C] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ) (Ω : Matrix C C ℂ) :
    let W := NativeMeasuredWord width
    let Ω₀ := (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ Ω
    (∑ raw : Qubits s.outW.length, ∑ q : W × W, refMass Ω (nativePacketResponsePauli s select msg K raw q)) =
      refMass Ω₀ K := by
  intro W Ω₀
  let U := nativePacketResponse s select msg
  let M := U * K
  have hRows (N : Matrix (Qubits n × Qubits s.outW.length) C ℂ) :
      ∑ raw : Qubits s.outW.length, refMass Ω (N.submatrix (fun x => (x,raw)) id) = refMass Ω N := by
    have hCongr (raw : Qubits s.outW.length) :
        N.submatrix (fun x => (x,raw)) id * Ω * (N.submatrix (fun x => (x,raw)) id)ᴴ =
          (N * Ω * Nᴴ).submatrix (fun x => (x,raw)) (fun x => (x,raw)) := by
      symm
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
    simp only [refMass,hCongr,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Complex.re_sum]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [Finset.sum_comm]
  simp only [nativePacketResponsePauli,hRows]
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  simp only [refMass,Complex.re_sum] at h ⊢
  change (∑ q : W × W, (measuredPauliCoeff M q * Ω * (measuredPauliCoeff M q)ᴴ).trace.re) = _
  rw [h]
  change (((U * K) * Ω₀ * (U * K)ᴴ).trace).re = _
  have hRotate : (U * K) * Ω₀ * (U * K)ᴴ = U * (K * Ω₀ * Kᴴ) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hRotate,Matrix.trace_mul_cycle,nativePacketResponse_isometry,Matrix.one_mul]

/-- The original measured pad average is exact on the unfactored
native workspace and leaves all raw report information in its Kraus map. -/
theorem nativePacketResponse_originalPad_twirl {n width : ℕ} {C : Type*} [Fintype C] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ) (raw : Qubits s.outW.length)
    (accept : Finset (NativeMeasuredWord width))
    (τ : Matrix (NativeMeasuredWord width × C) (NativeMeasuredWord width × C) ℂ) :
    let W := NativeMeasuredWord width
    let actual := answerOperator s msg raw * K
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if select raw+pad.1 ∈ accept then
        let V : Matrix (Qubits n) (W × C) ℂ := actual * nativePacketInputPad pad
        V * τ * Vᴴ
      else 0) =
    ∑ q : W × W, ∑ y ∈ accept,
      let R := retainedDecodedPauliBranch (nativePacketResponsePauli s select msg K raw) y q
      R * τ * Rᴴ := by
  intro W actual
  let M := (nativePacketResponse s select msg * K).submatrix
    (fun p : W × Qubits n => (p.1,p.2,raw)) id
  have hGuard (y : W) (pad : W × W) : y+pad.1 = select raw ↔ y = select raw+pad.1 := by
    have hAdd (a b : W) : (a+b)+b = a := by
      funext i
      exact (by decide : ∀ x z : ZMod 2, (x+z)+z = x) (a i) (b i)
    exact ⟨fun h => (hAdd y pad.1).symm.trans (congrArg (·+pad.1) h),fun h => by rw [h,hAdd]⟩
  let V (pad : W × W) : Matrix (Qubits n) (W × C) ℂ := actual * nativePacketInputPad pad
  have hRetained (pad : W × W) (y : W) :
      retainedPaddedBranch M y pad =
        if y = select raw+pad.1 then V pad else 0 := by
    apply Matrix.mulVec_injective
    funext u x
    rw [retainedPaddedBranch_nativePacketMaskedVector]
    have hRow (w : W) :
        (M *ᵥ nativePacketIncomingMaskedVector pad u) (w,x) =
          if w = select raw then (actual *ᵥ nativePacketIncomingMaskedVector pad u) x else 0 := by
      by_cases he : w = select raw <;>
        simp only [Matrix.mulVec,dotProduct,M,Matrix.submatrix_apply,id_eq,nativePacketResponse_raw_mul,
          he,if_true,if_false,zero_mul,Finset.sum_const_zero,actual]
    rw [hRow]
    by_cases h : y = select raw+pad.1
    · rw [if_pos ((hGuard y pad).mpr h),if_pos h]
      change _ = ((actual * nativePacketInputPad (C := C) pad) *ᵥ u) x
      rw [← Matrix.mulVec_mulVec u actual (nativePacketInputPad (C := C) pad),nativePacketInputPad_mulVec]
    · simp only [if_neg h,if_neg ((hGuard y pad).not.mpr h),Matrix.zero_mulVec,Pi.zero_apply]
  calc
    _ = (Fintype.card (W × W) : ℂ)⁻¹ • ∑ pad : W × W, ∑ y ∈ accept,
        retainedPaddedBranch M y pad * τ * (retainedPaddedBranch M y pad)ᴴ := by
      apply congrArg (_ • ·)
      apply Finset.sum_congr rfl
      intro pad _
      rw [show (∑ y ∈ accept, retainedPaddedBranch M y pad * τ * (retainedPaddedBranch M y pad)ᴴ) =
        ∑ y ∈ accept, if y = select raw+pad.1 then V pad * τ * (V pad)ᴴ else 0 from by
        apply Finset.sum_congr rfl
        intro y _
        rw [hRetained]
        by_cases h : y = select raw+pad.1 <;> simp only [h,if_true,if_false,Matrix.zero_mul]]
      rw [Finset.sum_ite_eq']
    _ = _ := retainedReport_postselected_twirl M τ accept

/-- The complete adaptive reference history on the arbitrary native
prover, with measured input coordinates supplied by the prepared state. -/
noncomputable def nativePreparedPacketDirectHistoryOperator {n : ℕ} {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) :
    (k : ℕ) → NativePacketPauliHistory m step k → Matrix (Qubits n) (C k) ℂ
  | 0,_ => K
  | k+1,(old,raw,q) =>
    let tr := nativePacketPauliTranscript m step next initial k old
    let prior := nativePreparedPacketDirectHistoryOperator m step select next initial W K k old
    nativePacketResponsePauli (step k) (select k tr) (next tr) (prior * (W k tr)ᴴ) raw q

/-- The exact adaptive reference budget uses the same complete prover
replies as the direct ciphertext coefficient at each original cut. -/
theorem nativePreparedPacketDirectHistory_reference_on {n : ℕ} {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (rounds : ℕ) (hReference : ∀ k < rounds, ∀ tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (Ω rounds)
      (nativePreparedPacketDirectHistoryOperator m step select next initial W K rounds history)) =
        refMass (Ω 0) K := by
  induction rounds with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) K) = _
    simp
  | succ k ih =>
    rw [← ih (fun j hj => hReference j (hj.trans (Nat.lt_succ_self k)))]
    let Label := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)
    change (∑ history : NativePacketPauliHistory m step k × (Qubits (step k).outW.length × Label),
      refMass (Ω (k+1)) (nativePreparedPacketDirectHistoryOperator m step select next initial W K (k+1) history)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro prev _
    rw [Fintype.sum_prod_type]
    let tr := nativePacketPauliTranscript m step next initial k prev
    let prior := nativePreparedPacketDirectHistoryOperator m step select next initial W K k prev
    rw [hReference k (Nat.lt_succ_self k) tr]
    have h := nativePacketResponsePauli_reference (step k) (select k tr) (next tr) (prior * (W k tr)ᴴ) (Ω (k+1))
    simpa only [nativePreparedPacketDirectHistoryOperator,refMass,nativePreparedPacketReference,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,prior,tr] using h

theorem nativePreparedPacketDirectHistory_reference {n : ℕ} {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) (rounds : ℕ) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (Ω rounds)
      (nativePreparedPacketDirectHistoryOperator m step select next initial W K rounds history)) =
        refMass (Ω 0) K :=
  nativePreparedPacketDirectHistory_reference_on m step select next initial W K Ω rounds (fun k _ => hReference k)

end QSampVerif.NativeFixedTranscript
