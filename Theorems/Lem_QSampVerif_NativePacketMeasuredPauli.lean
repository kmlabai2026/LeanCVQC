import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath
import Theorems.Lem_QSampVerif_DistillationRetainedReport
import Definitions.Def_QSampVerif_refMass

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Kronecker Classical

abbrev NativeMeasuredWord (width : ℕ) := Fin width → ZMod 2

/-- Parse the measured prefix after the actual verifier clipping. Both
decoder width guards and the copy of the complete raw word stay separate
from this basis label. -/
def nativeMeasuredPrefix {reports : ℕ} (width cap : ℕ) (raw : Qubits reports) : NativeMeasuredWord width :=
  fun i => (((List.ofFn raw).take cap).getD i.val false).toNat

/-- A guarded native decoder uses exactly the first measured-width bits.
Trailing original reply bytes are still carried by the raw-row index. -/
theorem nativeMeasuredPrefix_get {reports width cap : ℕ} (raw : Qubits reports)
    (hReport : width ≤ reports) (hCap : width ≤ cap) (i : Fin width) :
    nativeMeasuredPrefix width cap raw i = (raw (i.castLE hReport)).toNat := by
  have hi : i.val < ((List.ofFn raw).take cap).length := by
    simp only [List.length_take,List.length_ofFn]
    exact i.isLt.trans_le (Nat.le_min.mpr ⟨hCap,hReport⟩)
  unfold nativeMeasuredPrefix
  rw [List.getD_eq_getElem _ _ hi,List.getElem_take,List.getElem_ofFn]
  rfl

/-- Retain every original reported coordinate and the entire arbitrary
prover workspace when extracting the word on which to expand the Pauli. -/
def nativePacketReportCopy {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (x : Qubits n) :
    NativeMeasuredWord width × (Qubits n × Qubits s.outW.length) :=
  let raw := x ∘ s.outW.get
  (select raw,x,raw)

theorem nativePacketReportCopy_word {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (x : Qubits n) :
    List.ofFn (nativePacketReportCopy s select x).2.2 = s.outW.map x := by
  change List.ofFn (x ∘ s.outW.get) = _
  rw [← List.map_ofFn,show List.ofFn s.outW.get = s.outW from List.ofFn_getElem]

/-- The actual arbitrary RoundStep on a measured packet and a general
reference. Its full raw classical word is present in the output basis. -/
noncomputable def nativePacketMeasuredRound {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) :
    Matrix (NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) (NativeMeasuredWord width × A) ℂ :=
  Matrix.of fun p q =>
    if nativePacketReportCopy s select p.2.1 = p then s.responseMatrix msg p.2.1 (chart q) else 0

private theorem nativePacketReportCopy_eq_iff {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width)
    (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) :
    nativePacketReportCopy s select p.2.1 = p ↔
      p.1 = select p.2.2 ∧ s.outW.map p.2.1 = List.ofFn p.2.2 := by
  rw [← nativePacketReportCopy_word s select p.2.1]
  rcases p with ⟨b,x,a⟩
  change (select (x ∘ s.outW.get),x,x ∘ s.outW.get) = (b,x,a) ↔
    b = select a ∧ List.ofFn (x ∘ s.outW.get) = List.ofFn a
  constructor
  · intro h
    have hA := congrArg (fun r : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length) => r.2.2) h
    exact ⟨(congrArg Prod.fst h).symm.trans (congrArg select hA),congrArg List.ofFn hA⟩
  · rintro ⟨hb,ha⟩
    have ha := List.ofFn_injective ha
    rw [ha,hb]

/-- At any prescribed raw report the native packet matrix is exactly the
actual transcript-projected RoundStep, including unused reported bytes. -/
theorem nativePacketMeasuredRound_mulVec {n width : ℕ} {A : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (u : NativeMeasuredWord width × A → ℂ)
    (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) :
    (nativePacketMeasuredRound s select msg chart *ᵥ u) p =
      if p.1 = select p.2.2 then rawResponse (some s) msg (List.ofFn p.2.2) (u ∘ chart.symm) p.2.1 else 0 := by
  let x := p.2.1
  have hReindex : (∑ j : NativeMeasuredWord width × A, s.responseMatrix msg x (chart j) * u j) =
      (s.responseMatrix msg *ᵥ (u ∘ chart.symm)) x := by
    change _ = ∑ y : Qubits n, s.responseMatrix msg x y * (u ∘ chart.symm) y
    exact Fintype.sum_equiv chart _ _ (fun j => by simp)
  unfold rawResponse
  have hCopy : nativePacketReportCopy s select x = p ↔
      p.1 = select p.2.2 ∧ s.outW.map x = List.ofFn p.2.2 :=
    nativePacketReportCopy_eq_iff s select p
  change (∑ j, (if nativePacketReportCopy s select x = p then s.responseMatrix msg x (chart j) else 0) * u j) =
    if p.1 = select p.2.2 then
      if s.outW.map x = List.ofFn p.2.2 then runLayered s.circ (loadX s.inW (padEnc msg) (u ∘ chart.symm)) x else 0
    else 0
  by_cases hb : p.1 = select p.2.2
  · by_cases hr : s.outW.map x = List.ofFn p.2.2
    · simp only [if_pos hb,if_pos hr,if_pos (hCopy.mpr ⟨hb,hr⟩)]
      rw [hReindex,RoundStep.responseMatrix_mulVec]
    · have hn := fun h => hr (hCopy.mp h).2
      simp only [if_pos hb,if_neg hr,if_neg hn,zero_mul,Finset.sum_const_zero]
  · have hn := fun h => hb (hCopy.mp h).1
    simp only [if_neg hb,if_neg hn,zero_mul,Finset.sum_const_zero]

/-- Recording the selected word and every original report retains the
native response's norm exactly. This holds for any selector, including
empty, shortened or repeated measured wire lists. -/
theorem nativePacketMeasuredRound_isometry {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) :
    (nativePacketMeasuredRound s select msg chart)ᴴ * nativePacketMeasuredRound s select msg chart = 1 := by
  ext i j
  have inj : Function.Injective (nativePacketReportCopy s select) := by
    intro x y he
    exact congrArg (fun p => p.2.1) he
  let e : Qubits n ↪ NativeMeasuredWord width × (Qubits n × Qubits s.outW.length) :=
    ⟨nativePacketReportCopy s select,inj⟩
  let U := s.responseMatrix msg
  let f (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) :=
    star (if nativePacketReportCopy s select p.2.1 = p then U p.2.1 (chart i) else 0) *
      (if nativePacketReportCopy s select p.2.1 = p then U p.2.1 (chart j) else 0)
  have hOutside (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length))
      (hp : p ∉ Finset.univ.map e) : f p = 0 := by
    have hn : nativePacketReportCopy s select p.2.1 ≠ p := fun he =>
      hp (Finset.mem_map.mpr ⟨p.2.1,Finset.mem_univ _,he⟩)
    simp [f,hn]
  change (∑ p, f p) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun p _ hp => hOutside p hp),Finset.sum_map]
  have hAt (x : Qubits n) : f (e x) = star (U x (chart i)) * U x (chart j) := by
    dsimp only [f,e,nativePacketReportCopy,Function.Embedding.coeFn_mk]
    simp only [if_true]
  simp only [hAt]
  change (Uᴴ * U) (chart i) (chart j) = _
  rw [RoundStep.responseMatrix_unitary,Matrix.one_apply,Matrix.one_apply]
  simp only [chart.injective.eq_iff]

/-- Fix the complete original raw report, leaving the measured-packet
output and native prover workspace as the two matrix row coordinates. -/
noncomputable def nativePacketRawRound {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (raw : Qubits s.outW.length) :
    Matrix (NativeMeasuredWord width × Qubits n) (NativeMeasuredWord width × A) ℂ :=
  (nativePacketMeasuredRound s select msg chart).submatrix (fun p => (p.1,p.2,raw)) id

theorem nativePacketRawRound_mulVec {n width : ℕ} {A : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (raw : Qubits s.outW.length)
    (u : NativeMeasuredWord width × A → ℂ) (w : NativeMeasuredWord width) (x : Qubits n) :
    (nativePacketRawRound s select msg chart raw *ᵥ u) (w,x) =
      if w = select raw then rawResponse (some s) msg (List.ofFn raw) (u ∘ chart.symm) x else 0 :=
  nativePacketMeasuredRound_mulVec s select msg chart u (w,x,raw)

/-- Pauli coefficients commute with selection of the original raw-word
record. The actual raw labels used by verifier feedback are still present. -/
theorem nativePacketRawRound_pauliCoeff {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (raw : Qubits s.outW.length)
    (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    measuredPauliCoeff (nativePacketRawRound s select msg chart raw) q =
      (measuredPauliCoeff (nativePacketMeasuredRound s select msg chart) q).submatrix (fun x => (x,raw)) id := rfl

private theorem nativePacket_refMass_rawRows {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (Ω : Matrix A A ℂ) (K : Matrix (B × R) A ℂ) :
    ∑ r, refMass Ω (K.submatrix (fun x : B => (x,r)) id) = refMass Ω K := by
  have h (r : R) : (K.submatrix (fun x : B => (x,r)) id) * Ω * (K.submatrix (fun x : B => (x,r)) id)ᴴ =
      (K * Ω * Kᴴ).submatrix (fun x : B => (x,r)) (fun x : B => (x,r)) := by
    symm
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
  simp only [refMass,h,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Complex.re_sum]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Each actual raw report remains a separate refinement of the native
Pauli expansion, with exactly the original total ciphertext reference
mass. The reference can be an arbitrary matrix. -/
theorem nativePacketRawRound_pauli_reference {n width : ℕ} {A : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) (Ω : Matrix A A ℂ) :
    (∑ raw : Qubits s.outW.length, ∑ q : NativeMeasuredWord width × NativeMeasuredWord width,
      refMass Ω (measuredPauliCoeff (nativePacketRawRound s select msg chart raw) q)) = Ω.trace.re := by
  rw [Finset.sum_comm]
  simp only [nativePacketRawRound_pauliCoeff,nativePacket_refMass_rawRows]
  let M := nativePacketMeasuredRound s select msg chart
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  rw [Complex.re_sum,Matrix.trace_mul_cycle,nativePacketMeasuredRound_isometry,Matrix.one_mul,
    Matrix.trace_kronecker,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul] at h
  exact h

/-- Add the new measured-packet Pauli history to a carried coherent
ciphertext operator while keeping the complete current raw report. -/
noncomputable def nativePacketPauliCarriedRawBranch {n width : ℕ} {A C : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord width × A) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    Matrix (Qubits n) C ℂ :=
  measuredPauliCoeff (nativePacketRawRound s select msg chart raw * K) q

/-- The exact native raw-and-Pauli refinement of an arbitrary already
carried ciphertext map preserves the previous live reference mass. -/
theorem nativePacketPauliCarriedRawBranch_reference {n width : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord width × A) (NativeMeasuredWord width × C) ℂ) (Ω : Matrix C C ℂ) :
    let W := NativeMeasuredWord width
    let Ω₀ := (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ Ω
    (∑ raw : Qubits s.outW.length, ∑ q : W × W,
      refMass Ω (nativePacketPauliCarriedRawBranch s select msg chart K raw q)) = refMass Ω₀ K := by
  intro W Ω₀
  let U := nativePacketMeasuredRound s select msg chart
  let M := U * K
  have hRaw (raw : Qubits s.outW.length) (q : W × W) :
      nativePacketPauliCarriedRawBranch s select msg chart K raw q =
        (measuredPauliCoeff M q).submatrix (fun x => (x,raw)) id := by
    have hComp : nativePacketRawRound s select msg chart raw * K =
        M.submatrix (fun p => (p.1,p.2,raw)) id := by
      unfold nativePacketRawRound M
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]
    rw [nativePacketPauliCarriedRawBranch,hComp]
    rfl
  rw [Finset.sum_comm]
  simp only [hRaw,nativePacket_refMass_rawRows]
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  simp only [refMass]
  simp only [Complex.re_sum] at h
  rw [h]
  change (((U * K) * Ω₀ * (U * K)ᴴ).trace).re = _
  have hRotate : (U * K) * Ω₀ * (U * K)ᴴ = U * (K * Ω₀ * Kᴴ) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hRotate,Matrix.trace_mul_cycle,nativePacketMeasuredRound_isometry,Matrix.one_mul]

/-- The original independently uniformly padded measured packet acts
on the complete incoming vector, with no restriction on its reference. -/
def nativePacketIncomingMaskedVector {width : ℕ} {A : Type*}
    (p : NativeMeasuredWord width × NativeMeasuredWord width) (u : NativeMeasuredWord width × A → ℂ) :
    NativeMeasuredWord width × A → ℂ :=
  fun q => PauliBinary.sign (p.2 ⬝ᵥ (q.1+p.1)) * u (q.1+p.1,q.2)

private theorem nativePacketPad_add_cancel {width : ℕ} (a b : NativeMeasuredWord width) :
    (a+b)+b = a := by
  funext i
  exact (by decide : ∀ x y : ZMod 2, (x+y)+y = x) (a i) (b i)

/-- Removing the consumed pad from the branch description preserves the
actual physical ket and the exact retained ciphertext report. -/
theorem retainedPaddedBranch_nativePacketMaskedVector {width : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (NativeMeasuredWord width × B) (NativeMeasuredWord width × A) ℂ)
    (decoded : NativeMeasuredWord width) (pad : NativeMeasuredWord width × NativeMeasuredWord width)
    (u : NativeMeasuredWord width × A → ℂ) (b : B) :
    (retainedPaddedBranch M decoded pad *ᵥ u) b =
      (M *ᵥ nativePacketIncomingMaskedVector pad u) (decoded+pad.1,b) := by
  let e := (Equiv.addRight pad.1).prodCongr (Equiv.refl A)
  simp only [Matrix.mulVec,dotProduct,retainedPaddedBranch,Matrix.of_apply]
  apply Fintype.sum_equiv e
  intro p
  change (M (decoded+pad.1,b) (p.1+pad.1,p.2) * PauliBinary.sign (pad.2 ⬝ᵥ p.1)) * u p =
    M (decoded+pad.1,b) (p.1+pad.1,p.2) *
      (PauliBinary.sign (pad.2 ⬝ᵥ ((p.1+pad.1)+pad.1)) * u ((p.1+pad.1)+pad.1,p.2))
  rw [nativePacketPad_add_cancel,mul_assoc]

/-- The shifted Pad-Pauli row used by the packet twirl is the exact raw
path of the actual arbitrary prover round. -/
theorem nativePacketRawRound_originalPad_branch {n width : ℕ} {A : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (decoded : NativeMeasuredWord width) (pad : NativeMeasuredWord width × NativeMeasuredWord width)
    (u : NativeMeasuredWord width × A → ℂ) (raw : Qubits s.outW.length) (x : Qubits n) :
    (retainedPaddedBranch (nativePacketRawRound s select msg chart raw) decoded pad *ᵥ u) x =
      if decoded+pad.1 = select raw then
        rawResponse (some s) msg (List.ofFn raw) (nativePacketIncomingMaskedVector pad u ∘ chart.symm) x
      else 0 := by
  rw [retainedPaddedBranch_nativePacketMaskedVector]
  exact nativePacketRawRound_mulVec s select msg chart raw _ _ x

end QSampVerif.NativeFixedTranscript
