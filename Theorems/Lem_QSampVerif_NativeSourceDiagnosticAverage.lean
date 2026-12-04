import Theorems.Lem_QSampVerif_NativeSourceDiagnosticAxes

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 4850000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket HonestSourceEval
open scoped BigOperators Classical

private def sourceAuxiliarySplit (rounds bits : ℕ) :
    (Fin rounds → Qubits (sourceAuxBlockWidth bits)) ≃
      (Fin rounds → Qubits (tagSampleBits bits)) × (Fin rounds → Qubits 20) :=
  let split : Qubits (sourceAuxBlockWidth bits) ≃ Qubits (tagSampleBits bits) × Qubits 20 :=
    { toFun := fun u => (u ∘ coreWire (tagSampleBits bits) 20,u ∘ packetWire (tagSampleBits bits) 20)
      invFun := fun p => Fin.addCases (motive := fun _ => Bool) p.1 p.2
      left_inv := fun u => funext (Fin.addCases (fun i => Fin.addCases_left (motive := fun _ => Bool) i)
        (fun i => Fin.addCases_right (motive := fun _ => Bool) i))
      right_inv := by
        intro p
        apply Prod.ext
        · funext i
          exact Fin.addCases_left (motive := fun _ => Bool) (left := p.1) (right := p.2) i
        · funext i
          exact Fin.addCases_right (motive := fun _ => Bool) (left := p.1) (right := p.2) i }
  (Equiv.piCongrRight (fun _ => split)).trans (Equiv.arrowProdEquivProdArrow _ _ _)

/-- Split off the axes seeds while retaining the independent physical
twirl and phase choices for every original attempt. -/
theorem sourceAuxiliarySplit_average (rounds bits : ℕ)
    (f : (Fin rounds → Qubits (tagSampleBits bits)) → (Fin rounds → Qubits 20) → ℝ) :
    (∑ u : Fin rounds → Qubits (sourceAuxBlockWidth bits),
        (∏ _ : Fin rounds, ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹) *
          f (fun i => u i ∘ coreWire (tagSampleBits bits) 20) (fun i => u i ∘ packetWire (tagSampleBits bits) 20)) =
      ∑ v : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
        ∑ u : Fin rounds → Qubits (tagSampleBits bits), (∏ _ : Fin rounds, ((2 : ℝ)^tagSampleBits bits)⁻¹) * f u v := by
  let e := sourceAuxiliarySplit rounds bits
  let w : ℝ := ∏ _ : Fin rounds, ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹
  let a : ℝ := ∏ _ : Fin rounds, ((2 : ℝ)^tagSampleBits bits)⁻¹
  let b : ℝ := ∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹
  change (∑ u, w*f (e u).1 (e u).2) = ∑ v, b * ∑ u, a*f u v
  rw [e.sum_comp (fun p => w * f p.1 p.2),Fintype.sum_prod_type,Finset.sum_comm]
  have hw : w = a*b := by
    change (∏ _ : Fin rounds, ((2 : ℝ)^(tagSampleBits bits+20))⁻¹) = a*b
    unfold a b
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_add,mul_inv_rev,mul_comm]
  rw [hw]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u _ => by ring)

/-- Recombine the full exact diagnosis axes with the original remaining
auxiliary bits. Each axes representative decodes to the specified choice. -/
noncomputable def NativeSourceHistoryInputs.ofExactAxes {rounds K bits : ℕ} (original : Str) (tape : RSPMarkedTape K)
    (axes : Fin rounds → Fin 8 → Axis) (rest : Fin rounds → Qubits 20) : NativeSourceHistoryInputs rounds K bits where
  original := original
  tape := tape
  diagnostic i := sourceDiagnosticRepresentative bits (axes i)
  twirl i := rest i ∘ coreWire 19 1
  phase i := rest i (packetWire 19 1 0)

private noncomputable def sourceExactEntryMass {K : ℕ} (d : ℕ) (z : Fin K → Bool × Option SourceDefectFamily) : ℝ :=
  ∏ i, sourceMarkCoin ((d : ℝ)/(2*K)) (z i).1 * sourceDefectFamilyLaw (z i).2

private theorem sourceExactEntryMass_sum (K d : ℕ) :
    (∑ z : Fin K → Bool × Option SourceDefectFamily, sourceExactEntryMass d z) = 1 := by
  unfold sourceExactEntryMass
  rw [← Fintype.prod_sum (fun (_ : Fin K) (p : Bool × Option SourceDefectFamily) =>
    sourceMarkCoin ((d : ℝ)/(2*K)) p.1 * sourceDefectFamilyLaw p.2)]
  simp only [Fintype.sum_prod_type,← Finset.mul_sum,sourceDefectFamilyLaw_sum,mul_one,sourceMarkCoin_sum,Finset.prod_const_one]

/-- Use the paper's exact diagnosis axes on each original attempt,
independently of the exact mark and family law and the original tapes. -/
noncomputable def sourceHistoryExactDiagnosticAverage {original rounds K bits : ℕ} (d : ℕ)
    (F : NativeSourceHistoryInputs rounds K bits → ℝ) : ℝ :=
  rspFairAverage fun originalTape : Qubits original =>
    ∑ z : Fin K → Bool × Option SourceDefectFamily, sourceExactEntryMass d z *
      ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
        ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
          F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn originalTape) (sourceTapeOfEntries z) axes rest)

private theorem sourceAuxiliaryRestMass_sum (rounds : ℕ) :
    (∑ _ : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin rounds) (_ : Qubits 20) => ((2 : ℝ)^20)⁻¹)]
  have h := rspFairAverage_const 20 1
  unfold rspFairAverage at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h ⊢
  simp only [mul_comm _ ((2 : ℝ)^20)⁻¹,h,Finset.prod_const_one]

/-- The exact auxiliary axes cost one further rounding ticket per
original attempt, even for the original weighted counter payoff. -/
theorem sourceHistoryExactDiagnosticAverage_le {original rounds K bits : ℕ} (d : ℕ) (B : ℝ)
    (hr : (d : ℝ)/(2*K) ∈ Set.Icc 0 1) (F : NativeSourceHistoryInputs rounds K bits → ℝ)
    (hF : ∀ x, F x ∈ Set.Icc 0 B)
    (hDiag : ∀ x (u : Fin rounds → Qubits (tagSampleBits bits)),
      (∀ i, sampleRSPTagAxes bits (x.diagnostic i) = sampleRSPTagAxes bits (u i)) → F x = F {x with diagnostic := u}) :
    sourceHistoryExactDiagnosticAverage (original := original) d F ≤
      sourceHistoryExactAverage (original := original) d F + B*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  let W (z : Fin K → Bool × Option SourceDefectFamily) := sourceExactEntryMass d z
  let w : ℝ := ∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹
  let err := B*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹
  let eval (u : Qubits original) (z : Fin K → Bool × Option SourceDefectFamily) (v : Fin rounds → Qubits 20)
      (axes : Fin rounds → Fin 8 → Axis) :=
    F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn u) (sourceTapeOfEntries z) axes v)
  let exactMean (u : Qubits original) := ∑ z, W z * ∑ v, w *
    ∑ a : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (a i)) * eval u z v a
  let roundedMean (u : Qubits original) := ∑ z, W z * ∑ v, w *
    ∑ a : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticRoundedLaw bits (a i)) * eval u z v a
  have hW (z : Fin K → Bool × Option SourceDefectFamily) : 0 ≤ W z := by
    unfold W sourceExactEntryMass
    exact Finset.prod_nonneg (fun i _ => mul_nonneg (sourceMarkCoin_nonneg _ hr.1 hr.2 _) (sourceDefectFamilyLaw_nonneg _))
  have hNorm : (∑ z, W z) = 1 := sourceExactEntryMass_sum K d
  have hw : 0 ≤ w := by unfold w; positivity
  have hNorm' : (∑ _ : Fin rounds → Qubits 20, w) = 1 := sourceAuxiliaryRestMass_sum rounds
  have hPoint (u : Qubits original) : exactMean u ≤ roundedMean u + err := by
    have hTerm (z : Fin K → Bool × Option SourceDefectFamily) (v : Fin rounds → Qubits 20) :=
      sourceDiagnosticPayoff_le rounds bits B (eval u z v) (fun a => hF _)
    unfold exactMean roundedMean
    calc
      _ ≤ ∑ z, W z * ∑ v, w * ((∑ a : Fin rounds → Fin 8 → Axis,
          (∏ i, sourceDiagnosticRoundedLaw bits (a i)) * eval u z v a) + err) :=
        Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hTerm z v) hw)) (hW z))
      _ = _ := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hNorm',hNorm,one_mul]
  have hRounded : sourceHistoryExactAverage (original := original) d F = rspFairAverage roundedMean := by
    let read (u : Qubits original) (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) :=
      ∑ z, W z * F (NativeSourceHistoryInputs.ofBlocks (List.ofFn u) (sourceTapeOfEntries z) aux)
    let split := sourceProtectedCoinBlocks original rounds bits
    change rspFairAverage (fun s => read (split s).1 (split s).2) = _
    rw [sourceProtectedCoinBlocks_average original rounds bits read]
    apply congrArg (fun g : Qubits original → ℝ => rspFairAverage g)
    funext u
    change (∑ aux : Fin rounds → Qubits (sourceAuxBlockWidth bits),
       (∏ _ : Fin rounds, ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹) *
         ∑ z, W z * F (NativeSourceHistoryInputs.ofBlocks (List.ofFn u) (sourceTapeOfEntries z) aux)) = roundedMean u
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold roundedMean
    apply Finset.sum_congr rfl
    intro z _
    calc
      _ = W z * (∑ aux : Fin rounds → Qubits (sourceAuxBlockWidth bits),
        (∏ _ : Fin rounds, ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹) *
          eval u z (fun i => aux i ∘ packetWire (tagSampleBits bits) 20)
            (fun i => sampleRSPTagAxes bits (aux i ∘ coreWire (tagSampleBits bits) 20))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro aux _
        have hf := hDiag (NativeSourceHistoryInputs.ofBlocks (List.ofFn u) (sourceTapeOfEntries z) aux)
          (fun i => sourceDiagnosticRepresentative bits (sampleRSPTagAxes bits (aux i ∘ coreWire (tagSampleBits bits) 20)))
          (fun i => (sourceDiagnosticRepresentative_sample bits _).symm)
        change F (NativeSourceHistoryInputs.ofBlocks (List.ofFn u) (sourceTapeOfEntries z) aux) =
          eval u z (fun i => aux i ∘ packetWire (tagSampleBits bits) 20)
            (fun i => sampleRSPTagAxes bits (aux i ∘ coreWire (tagSampleBits bits) 20)) at hf
        rw [hf]
        ring
      _ = _ := by
        rw [sourceAuxiliarySplit_average rounds bits (fun a v => eval u z v (fun i => sampleRSPTagAxes bits (a i)))]
        simp_rw [sourceDiagnosticProduct_average]
        rw [Finset.mul_sum]
  change rspFairAverage exactMean ≤ sourceHistoryExactAverage (original := original) d F + err
  rw [hRounded,← rspFairAverage_const original err,← rspFairAverage_add]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => hPoint u)) (by positivity)

/-- In the whole-clock payoff the auxiliary draw enters only through
the actual sampled axes. The counters read the original raw reports. -/
theorem nativeSourceHistoryCounterPayoff_diagnostic_congr {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (pay : SourceCounters rounds modes.length d → ℝ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (u : Fin rounds → Qubits (tagSampleBits bits))
    (hAxes : ∀ i, sampleRSPTagAxes bits (x.diagnostic i) = sampleRSPTagAxes bits (u i)) :
    nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay x =
      nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay {x with diagnostic := u} := by
  let y : NativeSourceHistoryInputs rounds modes.length bits := {x with diagnostic := u}
  let step (v : NativeSourceHistoryInputs rounds modes.length bits) :=
    v.step S reference right P C₀ d κ L modes code clip anchor
  have hStep : step x = step y := x.step_diagnostic_congr S reference right P C₀ d κ L modes code clip anchor u hAxes
  unfold nativeSourceHistoryCounterPayoff
  apply Finset.sum_congr rfl
  intro p _
  have hBorn : bornWeight (nativeArenaHistoryKet (step x) (zeroState P.n) rounds p) =
      bornWeight (nativeArenaHistoryKet (step y) (zeroState P.n) rounds p) := by rw [hStep]
  exact congrArg₂ (· * ·) rfl hBorn

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
