import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath
import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput
import Theorems.Lem_QSampVerif_MBQCTrapPauliRecords

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation HNTest.NativeMeasurement
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- Retain the complete raw memory of the arbitrary prover round. Its first
report bit is the verifier's consumed bit, with the actual zero default
for a missing report. The output records every report coordinate. -/
def nativeMBQCReportCopy {n : ℕ} (s : RoundStep n) (cap : ℕ) (x : Qubits n) : W × (Qubits n × Qubits s.outW.length) :=
  let raw := x ∘ s.outW.get
  (fun _ => ((((List.ofFn raw).take cap).getD 0 false).toNat : ZMod 2),(x,raw))

/-- Secret-free physical round matrix with a first-report bit selected
for Pauli decomposition and all native raw memory visible in its output. -/
def nativeMBQCMeasuredRound {n : ℕ} {A : Type*} (s : RoundStep n) (cap : ℕ) (msg : Str)
    (chart : W × A ≃ Qubits n) :
    Matrix (W × (Qubits n × Qubits s.outW.length)) (W × A) ℂ :=
  Matrix.of fun p q => if nativeMBQCReportCopy s cap p.2.1 = p then s.responseMatrix msg p.2.1 (chart q) else 0

private theorem nativeMBQCReportCopy_raw {n : ℕ} (s : RoundStep n) (cap : ℕ) (x : Qubits n) :
    List.ofFn (nativeMBQCReportCopy s cap x).2.2 = s.outW.map x := by
  change List.ofFn (x ∘ s.outW.get) = _
  rw [← List.map_ofFn, show List.ofFn s.outW.get = s.outW from List.ofFn_getElem]

/-- Selecting any exact raw word and original first report bit gives the
literal native transcript response on the chart fiber, with no
renormalization. The same equality holds for repeated or empty outputs. -/
theorem nativeMBQCMeasuredRound_mulVec {n : ℕ} {A : Type*} [Fintype A] (s : RoundStep n) (cap : ℕ) (msg : Str)
    (chart : W × A ≃ Qubits n) (u : W × A → ℂ) (p : W × (Qubits n × Qubits s.outW.length)) :
    (nativeMBQCMeasuredRound s cap msg chart *ᵥ u) p =
      if p.1 = (fun _ : Fin 1 => ((((List.ofFn p.2.2).take cap).getD 0 false).toNat : ZMod 2)) then
        rawResponse (some s) msg (List.ofFn p.2.2) (u ∘ chart.symm) p.2.1 else 0 := by
  let x := p.2.1
  have hCopy : nativeMBQCReportCopy s cap x = p ↔
      p.1 = (fun _ : Fin 1 => ((((List.ofFn p.2.2).take cap).getD 0 false).toNat : ZMod 2)) ∧ s.outW.map x = List.ofFn p.2.2 := by
    rw [← nativeMBQCReportCopy_raw s cap x]
    rcases p with ⟨b,y,a⟩
    dsimp only [x, nativeMBQCReportCopy]
    let first (word : Qubits s.outW.length) : W := fun _ => ((((List.ofFn word).take cap).getD 0 false).toNat : ZMod 2)
    change (first (y ∘ s.outW.get),y,y ∘ s.outW.get) = (b,y,a) ↔ b = first a ∧ List.ofFn (y ∘ s.outW.get) = List.ofFn a
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      have hWords : y ∘ s.outW.get = a := congrArg Prod.snd h₂
      exact ⟨h₁.symm.trans (congrArg first hWords), congrArg List.ofFn hWords⟩
    · intro h
      have hWords : y ∘ s.outW.get = a := List.ofFn_injective h.2
      exact Prod.ext ((congrArg first hWords).trans h.1.symm) (Prod.ext rfl hWords)
  have hReindex : (∑ j : W × A, s.responseMatrix msg x (chart j) * u j) =
      ((s.responseMatrix msg) *ᵥ (u ∘ chart.symm)) x := by
    change _ = ∑ y : Qubits n, s.responseMatrix msg x y * (u ∘ chart.symm) y
    exact Fintype.sum_equiv chart _ _ (fun j => by simp)
  unfold rawResponse
  simp only [nativeMBQCMeasuredRound,Matrix.mulVec,dotProduct,Matrix.of_apply]
  change (∑ j, (if nativeMBQCReportCopy s cap x = p then s.responseMatrix msg x (chart j) else 0) * u j) = _
  let first : W := fun _ => ((((List.ofFn p.2.2).take cap).getD 0 false).toNat : ZMod 2)
  change (∑ j, (if nativeMBQCReportCopy s cap x = p then s.responseMatrix msg x (chart j) else 0) * u j) =
    (if p.1 = first then if s.outW.map x = List.ofFn p.2.2 then
      runLayered s.circ (loadX s.inW (padEnc msg) (u ∘ chart.symm)) x else 0 else 0)
  change nativeMBQCReportCopy s cap x = p ↔ p.1 = first ∧ s.outW.map x = List.ofFn p.2.2 at hCopy
  by_cases hb : p.1 = first
  · by_cases hRaw : s.outW.map x = List.ofFn p.2.2
    · rw [if_pos hb,if_pos hRaw]
      simp only [if_pos (hCopy.mpr ⟨hb,hRaw⟩)]
      rw [hReindex,RoundStep.responseMatrix_mulVec]
    · have hFalse : nativeMBQCReportCopy s cap x ≠ p := fun h => hRaw (hCopy.mp h).2
      simp only [if_pos hb,if_neg hRaw,if_neg hFalse,zero_mul,Finset.sum_const_zero]
  · have hFalse : nativeMBQCReportCopy s cap x ≠ p := fun h => hb (hCopy.mp h).1
    simp only [if_neg hb,if_neg hFalse,zero_mul,Finset.sum_const_zero]

private theorem nativeMBQCReportCopy_injective {n : ℕ} (s : RoundStep n) (cap : ℕ) : Function.Injective (nativeMBQCReportCopy s cap) := by
  intro x y h
  exact congrArg (fun q => q.2.1) h

/-- Copying all actual reports preserves the input norm. It supplies a
single rectangular matrix, including an empty reply's default first bit. -/
theorem nativeMBQCMeasuredRound_isometry {n : ℕ} {A : Type*} (s : RoundStep n) (cap : ℕ) (msg : Str)
    (chart : W × A ≃ Qubits n) :
    (nativeMBQCMeasuredRound s cap msg chart)ᴴ * nativeMBQCMeasuredRound s cap msg chart = 1 := by
  classical
  ext i j
  simp only [nativeMBQCMeasuredRound,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  let e : Qubits n ↪ W × (Qubits n × Qubits s.outW.length) :=
    ⟨nativeMBQCReportCopy s cap,nativeMBQCReportCopy_injective s cap⟩
  let U := s.responseMatrix msg
  let f (p : W × (Qubits n × Qubits s.outW.length)) : ℂ :=
    star (if nativeMBQCReportCopy s cap p.2.1 = p then U p.2.1 (chart i) else 0) *
      (if nativeMBQCReportCopy s cap p.2.1 = p then U p.2.1 (chart j) else 0)
  have hOutside : ∀ p ∉ Finset.univ.map e, f p = 0 := by
    intro p hp
    have hn : nativeMBQCReportCopy s cap p.2.1 ≠ p := by
      intro he
      exact hp (Finset.mem_map.mpr ⟨p.2.1,Finset.mem_univ _,he⟩)
    simp [f,hn]
  change (∑ p, f p) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun p _ hp => hOutside p hp),Finset.sum_map]
  have hOn (x : Qubits n) : f (e x) = star (U x (chart i)) * U x (chart j) := by
    dsimp only [f,e,nativeMBQCReportCopy,Function.Embedding.coeFn_mk]
    simp only [if_true]
  simp only [hOn]
  change (Uᴴ * U) (chart i) (chart j) = _
  rw [RoundStep.responseMatrix_unitary,Matrix.one_apply,Matrix.one_apply]
  simp [chart.injective.eq_iff]

/-- The actual real/ideal continuation retains the measured-Pauli
reference normalization for any residual density from the source.
The same ciphertext coefficient is used for every private source key. -/
theorem nativeMBQCMeasuredRound_pauli_reference {n : ℕ} {A : Type*} [Fintype A] (s : RoundStep n) (cap : ℕ) (msg : Str)
    (chart : W × A ≃ Qubits n) (Ω : Matrix A A ℂ) :
    ∑ q : W × W, refMass Ω (measuredPauliCoeff (nativeMBQCMeasuredRound s cap msg chart) q) = Ω.trace.re := by
  let M := nativeMBQCMeasuredRound s cap msg chart
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  rw [Complex.re_sum,Matrix.trace_mul_cycle, nativeMBQCMeasuredRound_isometry,Matrix.one_mul,
    Matrix.trace_kronecker,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul] at h
  exact h

/-- The measured-Pauli refinement of the actual horizontal round preserves
exactly the reference mass of any carried chronological source operator.
The saved raw report and the remaining quantum workspace are both live. -/
theorem nativeMBQCMeasuredRound_precomposed_reference {n : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (chart : W × A ≃ Qubits n)
    (K : Matrix (W × A) (W × C) ℂ) (Ω : Matrix C C ℂ) :
    let M := nativeMBQCMeasuredRound s cap msg chart * K
    let Ω₀ := (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ Ω
    ∑ q : W × W, refMass Ω (measuredPauliCoeff M q) = refMass Ω₀ K := by
  intro M Ω₀
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  simp only [Complex.re_sum] at h
  simp only [refMass]
  rw [h]
  let U := nativeMBQCMeasuredRound s cap msg chart
  have hNorm : Uᴴ * U = 1 := nativeMBQCMeasuredRound_isometry s cap msg chart
  change (((U * K) * Ω₀ * (U * K)ᴴ).trace).re = _
  have hRotate : (U*K)*Ω₀*(U*K)ᴴ = U*(K*Ω₀*Kᴴ)*Uᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hRotate,Matrix.trace_mul_cycle,hNorm,Matrix.one_mul]

/-- Inverse coordinates of the consumed pad. This is a basis permutation
with the exact Z character on the original, unshifted measured bit. -/
def nativeMBQCIncomingMaskedVector {A : Type*} (pad : W × W) (u : W × A → ℂ) : W × A → ℂ :=
  fun p => PauliBinary.sign (pad.2 ⬝ᵥ (p.1+pad.1)) * u (p.1+pad.1,p.2)

private theorem measuredPad_add_add_cancel (p r : W) : (p+r)+r = p := by
  funext i
  exact (by decide : ∀ b t : ZMod 2, (b+t)+t = b) (p i) (r i)

/-- The shifted measured-row operator is exactly the native copied report
on the original masked input, before taking any average. -/
theorem retainedPaddedBranch_nativeMaskedVector {A B : Type*} [Fintype A]
    (M : Matrix (W × B) (W × A) ℂ) (decoded : W) (pad : W × W) (u : W × A → ℂ) (b : B) :
    (retainedPaddedBranch M decoded pad *ᵥ u) b =
      (M *ᵥ nativeMBQCIncomingMaskedVector pad u) (decoded+pad.1,b) := by
  let e := (Equiv.addRight pad.1).prodCongr (Equiv.refl A)
  simp only [Matrix.mulVec,dotProduct,retainedPaddedBranch,Matrix.of_apply]
  apply Fintype.sum_equiv e
  intro p
  change (M (decoded+pad.1,b) (p.1+pad.1,p.2) * PauliBinary.sign (pad.2 ⬝ᵥ p.1)) * u p =
    M (decoded+pad.1,b) (p.1+pad.1,p.2) *
      (PauliBinary.sign (pad.2 ⬝ᵥ ((p.1+pad.1)+pad.1)) * u ((p.1+pad.1)+pad.1,p.2))
  rw [measuredPad_add_add_cancel,mul_assoc]

/-- The original native measured-report branch, including the full raw
memory, is the exact branch used by the retained-report Pauli identity. -/
theorem nativeMBQCMeasuredRound_originalPad_branch {n : ℕ} {A : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (chart : W × A ≃ Qubits n)
    (decoded : W) (pad : W × W) (u : W × A → ℂ) (x : Qubits n) (a : Qubits s.outW.length) :
    (retainedPaddedBranch (nativeMBQCMeasuredRound s cap msg chart) decoded pad *ᵥ u) (x,a) =
      if decoded+pad.1 = (fun _ : Fin 1 => ((((List.ofFn a).take cap).getD 0 false).toNat : ZMod 2)) then
        rawResponse (some s) msg (List.ofFn a) (nativeMBQCIncomingMaskedVector pad u ∘ chart.symm) x else 0 := by
  rw [retainedPaddedBranch_nativeMaskedVector]
  exact nativeMBQCMeasuredRound_mulVec s cap msg chart _ _

private def measuredRawCore {n : ℕ} (s : RoundStep n) (msg : Str) (a : Qubits s.outW.length) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  reportRows (s.responseMatrix msg) (fun x => decide ((fun i => x (s.outW.get i)) = a))

/-- The actual accepted suffix on an arbitrary density, including a
signed or unnormalized marked-source density, first reads the exact raw
report and sends the corresponding diagonal sector into the rest. -/
theorem nativeAcceptedOutput_measuredRawCore {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (s : RoundStep P.n) (hStep : P.steps[start]? = some s)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let msg := next history
    nativeAcceptedOutput P next output start (rounds+1) history ρ o =
      ∑ a : Qubits s.outW.length,
        let K := measuredRawCore s msg a
        nativeAcceptedOutput P next output (start+1) rounds (history ++ [(msg,List.ofFn a)]) (K * ρ * Kᴴ) o := by
  intro msg
  let E (tr : Transcript) := adaptiveEffect P next (fun h => decide (output h = some o)) (start+1) rounds tr
  change (adaptiveEffect P next (fun h => decide (output h = some o)) start (rounds+1) history * ρ).trace = _
  rw [adaptiveEffect,hStep]
  change ((∑ a, (measuredRawCore s msg a)ᴴ * E (history ++ [(msg,List.ofFn a)]) * measuredRawCore s msg a) * ρ).trace = _
  rw [Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  let T := E (history ++ [(msg,List.ofFn a)])
  let K := measuredRawCore s msg a
  change (Kᴴ * T * K * ρ).trace = (T * (K * ρ * Kᴴ)).trace
  calc
    _ = (Kᴴ * (T * (K * ρ))).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- The rows of the secret-free measured matrix with fixed first bit and
raw word are the exact physical raw response on the live ciphertext. -/
theorem nativeMBQCMeasuredRound_raw_submatrix {n : ℕ} {A : Type*}
    (s : RoundStep n) (cap : ℕ) (msg : Str) (chart : W × A ≃ Qubits n)
    (d : W) (a : Qubits s.outW.length) :
    (nativeMBQCMeasuredRound s cap msg chart).submatrix (fun x => (d,x,a)) id =
      if d = (fun _ : Fin 1 => ((((List.ofFn a).take cap).getD 0 false).toNat : ZMod 2)) then
        (measuredRawCore s msg a).submatrix id chart else 0 := by
  ext x y
  let first (word : Qubits s.outW.length) : W := fun _ => ((((List.ofFn word).take cap).getD 0 false).toNat : ZMod 2)
  let actual := x ∘ s.outW.get
  have hCopy : nativeMBQCReportCopy s cap x = (d,x,a) ↔ d = first a ∧ actual = a := by
    change (first actual,x,actual) = (d,x,a) ↔ _
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      have hA : actual = a := congrArg Prod.snd h₂
      exact ⟨h₁.symm.trans (congrArg first hA),hA⟩
    · rintro ⟨hd,ha⟩
      exact Prod.ext ((congrArg first ha).trans hd.symm) (Prod.ext rfl ha)
  change (if nativeMBQCReportCopy s cap x = (d,x,a) then s.responseMatrix msg x (chart y) else 0) =
    (if d = first a then (measuredRawCore s msg a).submatrix id chart else 0) x y
  simp only [hCopy]
  by_cases hd : d = first a
  · simp only [hd,true_and,if_true,Matrix.submatrix_apply,id_eq,measuredRawCore,reportRows,
      Matrix.of_apply,decide_eq_true_eq]
    rfl
  · simp only [hd,false_and,if_false,Matrix.zero_apply]

/-- The complete copied-report density splits into the original physical
raw-report branches. Select the same report on the left and right. -/
theorem nativeMBQCMeasuredRound_rawDensity {n : ℕ} {A : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (chart : W × A ≃ Qubits n)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (a : Qubits s.outW.length) :
    let K := measuredRawCore s msg a
    let U := nativeMBQCMeasuredRound s cap msg chart
    let D := U * (ρ.submatrix chart chart) * Uᴴ
    (∑ d : W, D.submatrix (fun x => (d,x,a)) (fun x => (d,x,a))) = K * ρ * Kᴴ := by
  intro K U D
  let first : W := fun _ => ((((List.ofFn a).take cap).getD 0 false).toNat : ZMod 2)
  let place (d : W) (x : Qubits n) := (d,x,a)
  let R := ρ.submatrix chart chart
  have hCore (d : W) : U.submatrix (place d) id = if d = first then K.submatrix id chart else 0 :=
    nativeMBQCMeasuredRound_raw_submatrix s cap msg chart d a
  have hMatrix (d : W) : D.submatrix (place d) (place d) = (U.submatrix (place d) id) * R * (U.submatrix (place d) id)ᴴ := by
    change (U * R * Uᴴ).submatrix (place d) (place d) = _
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.conjTranspose_submatrix,Matrix.submatrix_id_id]
  change (∑ d : W, D.submatrix (place d) (place d)) = _
  simp only [hMatrix,hCore]
  rw [Finset.sum_eq_single first]
  · rw [if_pos rfl,Matrix.conjTranspose_submatrix]
    change ((K.submatrix id chart) * (ρ.submatrix chart chart)) * (Kᴴ.submatrix chart id) = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  · intro j _ hj
    simp only [if_neg hj,Matrix.zero_mul]
  · simp

/-- Bind the measured-round Pauli representation to the actual adaptive
accepted output. The input may be the reindexed marked-source density.
The next message sees the entire original raw report and the quantum
continuation receives its exact unnormalized matrix block. -/
theorem nativeAcceptedOutput_measuredRound {O A : Type*} [DecidableEq O] [Fintype A]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds cap : ℕ) (history : Transcript) (s : RoundStep P.n) (hStep : P.steps[start]? = some s)
    (chart : W × A ≃ Qubits P.n) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let msg := next history
    let U := nativeMBQCMeasuredRound s cap msg chart
    let D := U * (ρ.submatrix chart chart) * Uᴴ
    nativeAcceptedOutput P next output start (rounds+1) history ρ o =
      ∑ a : Qubits s.outW.length,
        nativeAcceptedOutput P next output (start+1) rounds (history ++ [(msg,List.ofFn a)])
          (∑ d : W, D.submatrix (fun x => (d,x,a)) (fun x => (d,x,a))) o := by
  intro msg U D
  rw [nativeAcceptedOutput_measuredRawCore P next output start rounds history s hStep ρ o]
  apply Finset.sum_congr rfl
  intro a _
  rw [nativeMBQCMeasuredRound_rawDensity s cap msg chart ρ a]

/-- Feed the exact remaining raw report and the live prover state into
the actual adaptive continuation. This is a common linear map for all
refinements of the same updated verifier key. -/
def nativeMBQCAcceptedPostReports {O : Type*} [DecidableEq O]
    (P : Prover) (s : RoundStep P.n) (msg : Str)
    (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    Matrix (Qubits P.n × Qubits s.outW.length) (Qubits P.n × Qubits s.outW.length) ℂ →ₗ[ℂ] (O → ℂ) where
  toFun ρ := ∑ a : Qubits s.outW.length,
    nativeAcceptedOutput P next output start rounds (history ++ [(msg,List.ofFn a)])
      (ρ.submatrix (fun x => (x,a)) (fun x => (x,a)))
  map_add' ρ τ := by
    simp only [Matrix.submatrix_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.submatrix_smul,Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

/-- The physical masked real-copy row or checked trap row inherits the
retained-report Pauli identity under the actual adaptive continuation.
An arbitrary reindexed marked density can be used on the input, with
its raw source record fixed in the continuation history. -/
theorem nativeMBQCMeasuredRound_acceptedFeedback_cross {O A : Type*} [DecidableEq O]
    [Fintype A] [DecidableEq A]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (msg : Str)
    (chart : W × A ≃ Qubits P.n) (markedDensity : Matrix (W × A) (W × A) ℂ)
    (F : W → Matrix A A ℂ) (phase : W → ℂ) (hPhase : ∀ d, ‖phase d‖ = 1) (passed : Finset W)
    (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    let M := nativeMBQCMeasuredRound s cap msg chart
    let T := nativeMBQCAcceptedPostReports P s msg next output start rounds history
    let lifted (d : W) := (1 : Matrix W W ℂ) ⊗ₖ F d
    T ((Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W, ∑ d ∈ passed,
      (retainedPaddedBranch M d pad * (phase d • lifted d)) * markedDensity *
        (retainedPaddedBranch M d pad * (phase d • lifted d))ᴴ)) =
      ∑ q : W × W, ∑ d ∈ passed, T
        ((retainedDecodedPauliBranch (measuredPauliCoeff M) d q * lifted d) * markedDensity *
          (retainedDecodedPauliBranch (measuredPauliCoeff M) d q * lifted d)ᴴ) := by
  intro M T lifted
  rw [retainedReport_cross_feedback M M markedDensity F phase hPhase passed]
  simp only [map_sum,lifted]

end

end QSampVerif.NativeFixedTranscript
