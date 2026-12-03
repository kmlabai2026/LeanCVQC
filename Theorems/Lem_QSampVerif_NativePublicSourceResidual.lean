import Theorems.Lem_QSampVerif_NativePublicRetainedResponse

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix Classical

/-- The common continuation inserts only one of the physical words
used in the source residual. Both queries in a switch use that same
word. -/
inductive PublicSourceResidualWord where
  | reconstruct (phase : Qubits 9)
  | twirl (i : Fin 19) (pauli : Bool) (coins : Qubits i.val) (phase : Qubits 9)

def PublicSourceResidualWord.circuit (n : ℕ) (axes : SourceAxisRequest) :
    PublicSourceResidualWord → Layered (regularTagWidth n)
  | .reconstruct phase => classicalReconstructionWord axes phase []
  | .twirl i pauli coins phase => nativeTwirlOuterWord n i pauli coins ++ classicalReconstructionWord axes phase []

private noncomputable def residueUniformMean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

private theorem residueUniformMean_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    residueUniformMean f - residueUniformMean g = residueUniformMean (fun a => f a - g a) := by
  simp only [residueUniformMean,Finset.sum_sub_distrib,mul_sub]

private theorem residueUniformMean_const {A : Type*} [Fintype A] [Nonempty A] (v : ℝ) :
    residueUniformMean (fun _ : A => v) = v := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := A)).ne'
  simp only [residueUniformMean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ h,one_mul]

private theorem residueUniformMean_abs_le {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (η : ℝ)
    (h : ∀ a, |f a| ≤ η) : |residueUniformMean f| ≤ η := by
  have hNonneg : 0 ≤ (Fintype.card A : ℝ)⁻¹ := by positivity
  rw [residueUniformMean,abs_mul,abs_of_nonneg hNonneg]
  calc
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a, |f a| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs f Finset.univ) hNonneg
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _ : A, η :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) hNonneg
    _ = η := residueUniformMean_const η

/-- The physical value of the source residual before any switch. Twirl
and report-dephasing records are privately averaged at their exact
weights. -/
noncomputable def publicSourceResidualScore (value : PublicSourceResidualWord → Question 9 → ℝ)
    (axes : SourceAxisRequest) (reference : Question 9) : ℝ :=
  let read (q : Question 9) := residueUniformMean (fun phase => value (.reconstruct phase) q)
  let twirl (i : Fin 19) (pauli : Bool) (q : Question 9) :=
    residueUniformMean (fun coins => residueUniformMean (fun phase => value (.twirl i pauli coins phase) q))
  let gap (i : Fin 19) (pauli : Bool) := twirl i pauli reference -
    residueUniformMean (fun W => twirl i pauli (forcedSourceQuestion i W))
  read (preparationQuestion 9 axes) - read reference +
    ∑ i : Fin 19, (1 / 2 : ℝ) * (gap i false - gap i true)

/-- The source residual uses twenty units of computational error,
including all original public records in each physical readout. -/
theorem publicSourceResidualScore_abs_le (value : PublicSourceResidualWord → Question 9 → ℝ)
    (axes : SourceAxisRequest) (reference : Question 9) (η : ℝ)
    (hRef : reference.jointSize ≤ 3)
    (hide : ∀ word q p, q.jointSize ≤ 3 → p.jointSize ≤ 3 → |value word q - value word p| ≤ η) :
    |publicSourceResidualScore value axes reference| ≤ 20 * η := by
  unfold publicSourceResidualScore
  let read (q : Question 9) := residueUniformMean (fun phase => value (.reconstruct phase) q)
  let twirl (i : Fin 19) (pauli : Bool) (q : Question 9) :=
    residueUniformMean (fun coins => residueUniformMean (fun phase => value (.twirl i pauli coins phase) q))
  let gap (i : Fin 19) (pauli : Bool) := twirl i pauli reference -
    residueUniformMean (fun W => twirl i pauli (forcedSourceQuestion i W))
  have hPrep (W : SourceAxisRequest) : (preparationQuestion 9 W).jointSize ≤ 3 := by
    change 0 ≤ 3
    decide
  have hRead : |read (preparationQuestion 9 axes) - read reference| ≤ η := by
    unfold read
    rw [residueUniformMean_sub]
    exact residueUniformMean_abs_le _ η (fun phase => hide (.reconstruct phase) _ _ (hPrep axes) hRef)
  have hGap (i : Fin 19) (b : Bool) : |gap i b| ≤ η := by
    have hMean : gap i b = residueUniformMean (fun W => twirl i b reference - twirl i b (forcedSourceQuestion i W)) := by
      rw [← residueUniformMean_sub,residueUniformMean_const]
    rw [hMean]
    apply residueUniformMean_abs_le
    intro W
    unfold twirl
    rw [residueUniformMean_sub]
    apply residueUniformMean_abs_le
    intro coins
    rw [residueUniformMean_sub]
    exact residueUniformMean_abs_le _ η (fun phase => hide (.twirl i b coins phase) _ _ hRef (hPrep (forcedSourceAxes i W)))
  let term (i : Fin 19) := (1 / 2 : ℝ) * (gap i false - gap i true)
  have hTerm (i : Fin 19) : |term i| ≤ η := by
    unfold term
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hTriangle := abs_sub_le (gap i false) (0 : ℝ) (gap i true)
    simp only [sub_zero,zero_sub,abs_neg] at hTriangle
    linarith only [hTriangle,hGap i false,hGap i true]
  have hSum : |∑ i, term i| ≤ 19 * η := by
    refine (Finset.abs_sum_le_sum_abs term Finset.univ).trans ?_
    calc
      _ ≤ ∑ _ : Fin 19, η := Finset.sum_le_sum (fun i _ => hTerm i)
      _ = _ := by simp [nsmul_eq_mul]
  change |read (preparationQuestion 9 axes) - read reference + ∑ i, term i| ≤ _
  exact (abs_add_le ..).trans (by linarith only [hRead,hSum])

/-- Insert the precise source extraction and one residual word before
the fixed public-record-aware suffix. -/
def nativePublicResidualBody {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (K C : ℕ) (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (word : PublicSourceResidualWord) : Layered ((nativePublicRetainedBase first prep).dataSize K C) :=
  publicSourceChartBody first prep K C (nativeMarkedExtraction B anchor ++ word.circuit n axes) body

/-- The two-round adversary reads the challenge packet, the copied
first response and the reconstructed answer. -/
def nativePublicResidualAdversary {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (K C : ℕ) (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (word : PublicSourceResidualWord) (q p : Question 9) : Prover :=
  let T := nativePublicRetainedBase first prep
  let ℓ := Question.frameWidth 9
  T.publicCpaProver K C (publicReplyContinuation (first.outW.map (regularTagInputWire n))
    (nativePublicResidualBody first B prep anchor axes K C body word)) readout
    (true :: q.fixedCode ℓ ++ p.fixedCode ℓ)

/-- An accepted native source response with a fixed extraction, twirl
and label-reconstruction word. The ciphertext and the original raw
reply remain available to the suffix in every summand. -/
noncomputable def nativePublicResidualWordValue {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (word : PublicSourceResidualWord) (q : Question 9) : ℝ :=
  let ℓ := Question.frameWidth 9
  ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ)^S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
      nativePublicSourceBranchValue first prep (regularTagInputWire n) (retainedFlagWire n) K C
        (nativePublicResidualBody first B prep anchor axes K C body word) readout keys.2
        (S.enc κ keys.1 (q.fixedCode ℓ) (List.ofFn e))

/-- Under the binary IND-CPA guarantee at the actual adversary sizes,
the physical residual readout with the original public packet, raw
reply, and reconstructed label is bounded by twenty CPA errors. -/
theorem nativePublicSourceResidual_abs_le {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSize : ∀ word q p, q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      ((nativePublicResidualAdversary first B prep anchor axes K C body readout word q p).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u) :
    |publicSourceResidualScore
      (nativePublicResidualWordValue S κ L K C first B prep anchor axes body readout) axes reference| ≤ 20 * η := by
  apply publicSourceResidualScore_abs_le _ axes reference η hRef
  intro word q p hq hp
  let challenge (b : Bool) := if b then p else q
  have hJoint (b : Bool) : (challenge b).jointSize ≤ 3 := by
    cases b
    · exact hq
    · exact hp
  have hFits (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((challenge b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C :=
    hCap g e _ (sourceQuestion_frame_length (challenge b) (hJoint b))
  exact nativePublicSourceBranchValue_hiding S κ L K C first prep (regularTagInputWire n) (retainedFlagWire n)
    (nativePublicResidualBody first B prep anchor axes K C body word) readout challenge hJoint σ η hFits
    (hSize word q p hq hp) hSecure
    (publicSourceChartBody_protected first prep K C (nativeMarkedExtraction B anchor ++ word.circuit n axes) body hProtected)

end QSampVerif.HNTest.NativeLabel
