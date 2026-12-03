import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminal

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ RealCompilerLayout Distillation
open scoped Matrix Kronecker Classical
attribute [local irreducible] targetTicketBits targetWorkNumbering

private abbrev FullWidth (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadRecord (v n : ℕ) := Fin n → Report v × Report v

/-- The original joint pad tape splits into the consumed output-packet
masks and the untouched compiler-work masks. This is a bijective
reindexing of the original variable, preserving its uniform measure. -/
noncomputable def targetTerminalPadSplit (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :
    PadRecord v (FullWidth lam C) ≃
      PadRecord v C.outW.length × PadRecord v (targetGoodWorkWidth lam C h) :=
  (selectedRegister (targetOutputSelection lam C h) (Report v × Report v)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr (targetWorkNumbering lam C h) (Equiv.refl _)))

/-- The conditional output amplitude just before the actual read, with
the work frame from the original full live register still applied. -/
noncomputable def targetGoodTerminalOriginalAmplitude {R : Type*}
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (FullWidth lam C)) (ξ : R → ℂ) (b : Qubits C.outW.length)
    (z : RegisterBasis v (targetGoodWorkWidth lam C h) × R) : ℂ :=
  let logical := RealInstr.run (compiledTargetWord lam C) (fun _ => false)
  focusSelectedRegister (targetOutputSelection lam C h) π keys
    (fun y r => (logical y : ℂ) * ξ r) b (z.1 ∘ targetWorkNumbering lam C h,z.2)

theorem targetGoodTerminalOriginalAmplitude_eq {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (FullWidth lam C)) (ξ : R → ℂ) (b : Qubits C.outW.length) :
    targetGoodTerminalOriginalAmplitude v lam C h π keys ξ b =
      (packetBankPadMatrix π (targetTerminalWorkKeys lam C h keys) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ
        targetGoodTerminalAmplitude v lam C h ξ b := by
  funext z
  rw [targetGoodTerminalOriginalAmplitude,targetGoodTerminal_focus_workPads]
  have hz : targetTerminalWorkBasis lam C h (z.1 ∘ targetWorkNumbering lam C h) = z.1 := by
    funext j
    change z.1 (targetWorkNumbering lam C h ((targetWorkNumbering lam C h).symm j)) = z.1 j
    rw [Equiv.apply_symm_apply]
  rw [hz,Prod.eta]

/-- Before the two terminal pad sums are reordered, this is the literal
decoder branch using the selected keys from the single original full
pad tape and its untouched work registers. -/
noncomputable def targetGoodTerminalOriginalDensity {R : Type*}
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (errors : RegisterKeys v C.outW.length) (pad : PadRecord v (FullWidth lam C)) (ξ : R → ℂ)
    (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    Matrix (RegisterBasis v (targetGoodWorkWidth lam C h) × R) (RegisterBasis v (targetGoodWorkWidth lam C h) × R) ℂ :=
  let keys := fun i => padComponents (Positions v) (pad i)
  terminalAttackedDecodedDensity π errors (keys ∘ targetOutputSelection lam C h)
    (targetGoodTerminalOriginalAmplitude v lam C h π keys ξ) raw b

private theorem uniformTerminalOperatorAverage {T M P J : Type*}
    [Fintype T] [Fintype M] [Fintype P] [Fintype J]
    (split : T ≃ M × P) (F : P → Matrix J J ℂ) (D : M → Matrix J J ℂ)
    (A : T → Matrix J J ℂ) (hTerm : ∀ k, A k = F (split k).2 * D (split k).1 * (F (split k).2)ᴴ) :
    (Fintype.card T : ℂ)⁻¹ • (∑ k, A k) =
      (Fintype.card P : ℂ)⁻¹ • (∑ p, F p * ((Fintype.card M : ℂ)⁻¹ • ∑ m, D m) * (F p)ᴴ) := by
  simp only [hTerm]
  rw [← Equiv.sum_comp split.symm,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_comm]
  have hCard : (Fintype.card T : ℂ) = (Fintype.card M : ℂ) * (Fintype.card P : ℂ) := by
    rw [Fintype.card_congr split,Fintype.card_prod,Nat.cast_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,← Finset.smul_sum,smul_smul,hCard,mul_inv_rev]

/-- The same original full pad sum equals its measured-output and
unused-work averages. Arbitrary quantum references and literal raw
report labels are preserved by this identity. -/
theorem targetGoodTerminal_originalKeys_average {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (errors : RegisterKeys v C.outW.length) (ξ : R → ℂ)
    (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    let T := PadRecord v (FullWidth lam C)
    (Fintype.card T : ℂ)⁻¹ • (∑ k : T, targetGoodTerminalOriginalDensity v lam C h π errors k ξ raw b) =
      targetGoodTerminalMatrix v lam C h π errors ξ raw b := by
  intro T
  let M := PadRecord v C.outW.length
  let P := PadRecord v (targetGoodWorkWidth lam C h)
  let split := targetTerminalPadSplit v lam C h
  let D (m : M) := terminalAttackedDecodedDensity π errors (fun i => padComponents (Positions v) (m i))
    (targetGoodTerminalAmplitude v lam C h ξ) raw b
  let F (p : P) := packetBankPadMatrix π (fun i => padComponents (Positions v) (p i)) ⊗ₖ (1 : Matrix R R ℂ)
  have hTerm (k : T) : targetGoodTerminalOriginalDensity v lam C h π errors k ξ raw b =
      F (split k).2 * D (split k).1 * (F (split k).2)ᴴ := by
    dsimp only [targetGoodTerminalOriginalDensity]
    have hAmp :
        targetGoodTerminalOriginalAmplitude v lam C h π (fun i => padComponents (Positions v) (k i)) ξ =
          fun a => F (split k).2 *ᵥ targetGoodTerminalAmplitude v lam C h ξ a :=
      funext (targetGoodTerminalOriginalAmplitude_eq v lam C h π _ ξ)
    rw [hAmp,terminalAttackedDecodedDensity_map]
    have hFirst : (split k).1 = k ∘ targetOutputSelection lam C h :=
      selectedRegister_apply_used (targetOutputSelection lam C h) k
    simp only [D,hFirst,Function.comp_apply]
    rfl
  exact uniformTerminalOperatorAverage split F D _ hTerm

/-- The good output law uses the original full key tape and original
decoder at each fixed raw report, before any key-coordinate splitting. -/
theorem targetGoodTerminal_originalKeys_good_sum {R B H : Type*}
    [Fintype R] [DecidableEq R] [Fintype B] [Fintype H]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : H → Equiv.Perm (Positions v)) (errors : H → RegisterKeys v C.outW.length)
    (hLow : ∀ j i, (MeasurementBasis.z.flipSupport (errors j i)).card < 3 ^ v)
    (ξ : H → R → ℂ)
    (K : H → RegisterBasis v C.outW.length → Matrix B (RegisterBasis v (targetGoodWorkWidth lam C h) × R) ℂ) :
    ∃ q : ℝ, ∀ b : Qubits C.outW.length,
      let T := PadRecord v (FullWidth lam C)
      (∑ j : H, ∑ raw, (Fintype.card T : ℝ)⁻¹ * ∑ k : T,
        refMass (targetGoodTerminalOriginalDensity v lam C h (π j) (errors j) k (ξ j) raw b) (K j raw)) =
      q * compiledTargetLaw lam C (some (List.ofFn b)) := by
  let T := PadRecord v (FullWidth lam C)
  let W := RegisterBasis v (targetGoodWorkWidth lam C h)
  let q := ∑ j : H, if ∀ i, MeasurementBasis.z.undetectedFlip v (π j) (errors j i) then
    (Fintype.card (RegisterBasis v C.outW.length) : ℝ)⁻¹ *
      ∑ raw, refMass (liveReference W (Matrix.vecMulVec (ξ j) (star (ξ j)))) (K j raw)
    else 0
  have hGood : ∀ b : Qubits C.outW.length,
      (∑ j, ∑ raw, refMass (targetGoodTerminalMatrix v lam C h (π j) (errors j) (ξ j) raw b) (K j raw)) =
        q * compiledTargetLaw lam C (some (List.ofFn b)) := targetGoodTerminal_good_sum v lam C h π errors hLow ξ K
  refine ⟨q,?_⟩
  intro b
  dsimp only
  rw [← hGood b]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro raw _
  have hh := congrArg (fun X : Matrix _ _ ℂ => refMass X (K j raw))
    (targetGoodTerminal_originalKeys_average v lam C h (π j) (errors j) (ξ j) raw b)
  change refMass ((Fintype.card T : ℂ)⁻¹ • ∑ k : T,
    targetGoodTerminalOriginalDensity v lam C h (π j) (errors j) k (ξ j) raw b) (K j raw) = _ at hh
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,refMass_realScale,refMass_sum] at hh
  exact hh

end QSampVerif
