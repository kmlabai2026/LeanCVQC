import Theorems.Lem_QSampVerif_HadamardSweep
import Theorems.Lem_QSampVerif_TriorthogonalHonestNetwork
import Theorems.Lem_QSampVerif_CCZDecoderHistory

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Matrix Classical

private def decoderPlusPosition (j : Fin 3) : Fin 14 := Fin.castAdd 9 (Fin.natAdd 2 j)

/-- Actual addresses of the nine decoder Hadamards on prepared plus ancillas. -/
def decoderPlusAddresses : Fin 3 × Fin 3 ↪ Fin 42 where
  toFun p := transversalAddress (decoderPlusPosition p.2) p.1
  inj' p q e := by
    have h := finProdFinEquiv.injective e
    apply Prod.ext
    · exact congrArg (fun x : Fin 3 × Fin 14 => x.1) h
    · have he := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) h
      exact Fin.ext (Nat.add_left_cancel he)

private def decoderPlusSites : List (Fin 3 × Fin 3) :=
  (List.finRange 3).product (List.finRange 3)

/-- The literal first nine final decoder Hadamards. -/
def decoderPlusWord : List (RealInstr 42) :=
  decoderPlusSites.map (fun p => .h (decoderPlusAddresses p))

/-- The remaining eleven H gates in exact verifier order. -/
def decoderHWord : List (RealInstr 42) :=
  decoderHadamards.map (fun p => .h (transversalAddress p.2 p.1))

theorem decoderHWord_split :
    decoderHWord = decoderPlusWord ++ [.h (transversalAddress 0 2), .h (transversalAddress 1 2)] := rfl

def logicalOutputAddress (j : Fin 2) : Fin 14 := Fin.castAdd 9 (Fin.castAdd 3 j)

/-- The computational basis of one candidate in the live native register. -/
def nativeLogicalColumn (j : Fin 2) (a : Qubits 42) : Qubits 3 :=
  fun r => a (transversalAddress (logicalOutputAddress j) r)

private theorem decoded_column_address (j : Fin 2) (a : Qubits 42) :
    logicalColumn (let p := transversalBasis a
      (decoderLogicals p.1, decoderLogicals p.2.1, decoderLogicals p.2.2)) j =
      nativeLogicalColumn j a := by
  funext r
  have hb (b : Bool) : decide ((if b then (1 : ZMod 2) else 0) = 1) = b := by decide +revert
  fin_cases r <;> exact hb _

def decoderZZeros (a : Qubits 42) : Prop :=
  let p := transversalBasis a
  (decoderZeros p.1,decoderZeros p.2.1,decoderZeros p.2.2) = 0

def decoderPlusZeros (a : Qubits 42) : Prop :=
  ∀ p : Fin 3 × Fin 3, a (decoderPlusAddresses p) = false

private theorem decoderZZeros_update (w : Fin 42) (a : Qubits 42) (b : Bool)
    (hw : ∀ (r : Fin 3) (i : Fin 9), transversalAddress (Fin.natAdd 5 i) r ≠ w) :
    decoderZZeros (Function.update a w b) ↔ decoderZZeros a := by
  have h (r : Fin 3) :
      decoderZeros (fun i => (bitsEquiv 42).symm (Function.update a w b) (transversalAddress i r)) =
        decoderZeros (fun i => (bitsEquiv 42).symm a (transversalAddress i r)) := by
    funext i
    change (if Function.update a w b (transversalAddress (Fin.natAdd 5 i) r) then 1 else 0) =
      (if a (transversalAddress (Fin.natAdd 5 i) r) then 1 else 0)
    rw [Function.update_of_ne (hw r i)]
  simp only [decoderZZeros, transversalBasis, h]

private theorem nativeLogicalColumn_update_off (j : Fin 2) (w : Fin 42) (a : Qubits 42) (b : Bool)
    (hw : ∀ r : Fin 3, transversalAddress (logicalOutputAddress j) r ≠ w) :
    nativeLogicalColumn j (Function.update a w b) = nativeLogicalColumn j a := by
  funext r
  exact Function.update_of_ne (hw r) b a

private theorem decoderPlus_ne_zeros (p : Fin 3 × Fin 3) (r : Fin 3) (i : Fin 9) :
    transversalAddress (Fin.natAdd 5 i) r ≠ decoderPlusAddresses p := by
  intro e
  have h := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) (finProdFinEquiv.injective e)
  change 5 + i.val = 2 + p.2.val at h
  have hp := p.2.isLt
  omega

private theorem decoderPlus_ne_logical (p : Fin 3 × Fin 3) (r : Fin 3) (j : Fin 2) :
    transversalAddress (logicalOutputAddress j) r ≠ decoderPlusAddresses p := by
  intro e
  have h := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) (finProdFinEquiv.injective e)
  change j.val = 2 + p.2.val at h
  have hj := j.isLt
  omega

private noncomputable def phaseRest {Ref : Type*} (η : Ref → ℂ) (a : Qubits 42) (r : Ref) : ℂ :=
  if decoderZZeros a then
    (phaseResourceColumn (nativeLogicalColumn 0 a) : ℂ) *
      (phaseResourceColumn (nativeLogicalColumn 1 a) : ℂ) * η r
  else 0

private theorem phaseRest_update {Ref : Type*} (η : Ref → ℂ) (p : Fin 3 × Fin 3)
    (a : Qubits 42) (b : Bool) (r : Ref) :
    phaseRest η (Function.update a (decoderPlusAddresses p) b) r = phaseRest η a r := by
  unfold phaseRest
  simp only [decoderZZeros_update _ _ _ (decoderPlus_ne_zeros p),
    nativeLogicalColumn_update_off _ _ _ _ (fun r => decoderPlus_ne_logical p r _)]

/-- The exact logical phase branches at the output of all inverse CNOTs. -/
noncomputable def decodedPhaseInput {Ref : Type*} (η : Ref → ℂ) (a : Qubits 42) (r : Ref) : ℂ :=
  ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) * phaseRest η a r

/-- A scalar carried by external physical wires is preserved by the
logical decoder phase input on the independent original data bank. -/
theorem decodedPhaseInput_factorReference {A Ref : Type*} (ext : A → Ref) (η : Ref → ℂ) (f : A → ℂ)
    (a : Qubits 42) (r : A) :
    decodedPhaseInput (fun t => η (ext t)*f t) a r = decodedPhaseInput η a (ext r)*f r := by
  unfold decodedPhaseInput phaseRest
  split_ifs <;> simp only [mul_assoc,mul_zero,zero_mul]

private theorem decoderPlus_initial (a : Qubits 42) :
    hadamardSweepAncillas decoderPlusAddresses ∅ a = ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) := by
  have hs : Real.sqrt 8 = Real.sqrt 2 ^ 3 := by
    rw [show (8 : ℝ) = 2*2*2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2*2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp only [hadamardSweepAncillas, Finset.notMem_empty, if_false, hadamard, Matrix.of_apply,
    Bool.and_false, Bool.false_eq_true, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, hs, ← inv_pow, Complex.ofReal_pow, Complex.ofReal_inv,
    ← pow_mul]

private theorem decoderPlus_final (a : Qubits 42) :
    hadamardSweepAncillas decoderPlusAddresses Finset.univ a = if decoderPlusZeros a then 1 else 0 := by
  classical
  unfold hadamardSweepAncillas decoderPlusZeros
  simp only [Finset.mem_univ, if_true]
  by_cases h : ∀ p : Fin 3 × Fin 3, a (decoderPlusAddresses p) = false
  · rw [if_pos h]
    simp only [h, if_true, Finset.prod_const_one]
  · obtain ⟨p, hp⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

/-- The nine literal authenticated H instructions will reset precisely their
plus coordinates in the plaintext. Both candidate states and all other
reference coordinates remain the same. -/
theorem decoderPlusWord_logical {Ref : Type*} (η : Ref → ℂ) :
    decoderPlusWord.foldl (fun state op => logicalInstruction op state) (decodedPhaseInput η) =
      fun a r => if decoderPlusZeros a then phaseRest η a r else 0 := by
  have init : decodedPhaseInput η = fun a r =>
      hadamardSweepAncillas decoderPlusAddresses ∅ a * phaseRest η a r := by
    funext a r
    rw [decoderPlus_initial]
    rfl
  have all : decoderPlusSites.toFinset = Finset.univ := by
    ext ⟨i,j⟩
    simp [decoderPlusSites]
  rw [init, decoderPlusWord,
    logicalHadamardWord_sweep decoderPlusAddresses decoderPlusSites (by decide)
      ∅ (by simp) (phaseRest η) (phaseRest_update η), all, Finset.union_empty]
  funext a r
  rw [decoderPlus_final]
  split <;> simp


private def candidateTarget (j : Fin 2) : Fin 42 :=
  transversalAddress (logicalOutputAddress j) 2

private theorem nativeLogicalColumn_update_target (j : Fin 2) (a : Qubits 42) (b : Bool) :
    nativeLogicalColumn j (Function.update a (candidateTarget j) b) =
      Function.update (nativeLogicalColumn j a) 2 b := by
  funext r
  by_cases h : r = 2
  · subst r
    simp only [nativeLogicalColumn, candidateTarget, Function.update_self]
  have hn : transversalAddress (logicalOutputAddress j) r ≠ candidateTarget j := by
    intro e
    exact h (congrArg Prod.fst (finProdFinEquiv.injective e))
  simp only [nativeLogicalColumn, Function.update_of_ne hn, Function.update_of_ne h]

private theorem nativeLogicalColumn_update_other (j k : Fin 2) (h : j ≠ k) (a : Qubits 42) (b : Bool) :
    nativeLogicalColumn j (Function.update a (candidateTarget k) b) = nativeLogicalColumn j a := by
  apply nativeLogicalColumn_update_off
  intro r e
  have he := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) (finProdFinEquiv.injective e)
  exact h (Fin.ext he)

private theorem decoderZeroChecks_update_target (j : Fin 2) (a : Qubits 42) (b : Bool) :
    (decoderPlusZeros (Function.update a (candidateTarget j) b) ∧
      decoderZZeros (Function.update a (candidateTarget j) b)) ↔ (decoderPlusZeros a ∧ decoderZZeros a) := by
  have h0 (r : Fin 3) (i : Fin 9) : transversalAddress (Fin.natAdd 5 i) r ≠ candidateTarget j := by
    intro e
    have he := congrArg (fun x : Fin 3 × Fin 14 => x.2.val) (finProdFinEquiv.injective e)
    change 5 + i.val = j.val at he
    have hj := j.isLt
    omega
  have hp (p : Fin 3 × Fin 3) : decoderPlusAddresses p ≠ candidateTarget j :=
    Ne.symm (decoderPlus_ne_logical p 2 j)
  simp only [decoderZZeros_update _ _ _ h0, decoderPlusZeros, Function.update_of_ne (hp _)]

/-- The two decoded logical columns and the verified zero ancillas in their
original order, with arbitrary external reference amplitude. -/
noncomputable def decodedColumns {Ref : Type*} (α β : Qubits 3 → ℂ) (η : Ref → ℂ)
    (a : Qubits 42) (r : Ref) : ℂ :=
  if decoderPlusZeros a ∧ decoderZZeros a then
    α (nativeLogicalColumn 0 a) * β (nativeLogicalColumn 1 a) * η r
  else 0

private noncomputable def finalColumnH (f : Qubits 3 → ℂ) (b : Qubits 3) : ℂ :=
  logicalHadamardAt 2 (fun x (_ : Unit) => f x) b ()

private theorem decodedColumns_h_first {Ref : Type*} (α β : Qubits 3 → ℂ) (η : Ref → ℂ) :
    logicalHadamardAt (candidateTarget 0) (decodedColumns α β η) =
      decodedColumns (finalColumnH α) β η := by
  funext a r
  unfold logicalHadamardAt decodedColumns finalColumnH
  simp only [decoderZeroChecks_update_target, nativeLogicalColumn_update_target,
    nativeLogicalColumn_update_other 1 0 (by decide)]
  have hBit : a (candidateTarget 0) = nativeLogicalColumn 0 a 2 := rfl
  rw [hBit]
  by_cases h : decoderPlusZeros a ∧ decoderZZeros a
  · simp only [h.1, h.2, true_and, if_true, logicalHadamardAt, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp only [h, if_false, mul_zero, Finset.sum_const_zero]

private theorem decodedColumns_h_second {Ref : Type*} (α β : Qubits 3 → ℂ) (η : Ref → ℂ) :
    logicalHadamardAt (candidateTarget 1) (decodedColumns α β η) =
      decodedColumns α (finalColumnH β) η := by
  funext a r
  unfold logicalHadamardAt decodedColumns finalColumnH
  simp only [decoderZeroChecks_update_target, nativeLogicalColumn_update_target,
    nativeLogicalColumn_update_other 0 1 (by decide)]
  have hBit : a (candidateTarget 1) = nativeLogicalColumn 1 a 2 := rfl
  rw [hBit]
  by_cases h : decoderPlusZeros a ∧ decoderZZeros a
  · simp only [h.1, h.2, true_and, if_true, logicalHadamardAt, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp only [h, if_false, mul_zero, Finset.sum_const_zero]

/-- All eleven native decoder Hadamards produce the two exact injection
resources while the other thirty-six logical locations return to zero. -/
theorem decoderHWord_logical {Ref : Type*} (η : Ref → ℂ) :
    decoderHWord.foldl (fun state op => logicalInstruction op state) (decodedPhaseInput η) =
      decodedColumns (fun b => (magicState (b 0,b 1,b 2) : ℂ))
        (fun b => (magicState (b 0,b 1,b 2) : ℂ)) η := by
  rw [decoderHWord_split, List.foldl_append, decoderPlusWord_logical]
  have hRest : (fun a r => if decoderPlusZeros a then phaseRest η a r else 0) =
      decodedColumns (fun b => (phaseResourceColumn b : ℂ)) (fun b => (phaseResourceColumn b : ℂ)) η := by
    funext a r
    by_cases hp : decoderPlusZeros a <;> by_cases hz : decoderZZeros a <;> simp [phaseRest,decodedColumns,hp,hz]
  rw [hRest]
  change logicalHadamardAt (candidateTarget 1) (logicalHadamardAt (candidateTarget 0)
      (decodedColumns (fun b => (phaseResourceColumn b : ℂ)) (fun b => (phaseResourceColumn b : ℂ)) η)) = _
  rw [decodedColumns_h_first, decodedColumns_h_second]
  have hFinal : finalColumnH (fun b => (phaseResourceColumn b : ℂ)) =
      fun b => (magicState (b 0,b 1,b 2) : ℂ) := funext phaseResourceColumn_finalH
  rw [hFinal]

private noncomputable def decoderHResources {v : ℕ} (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) :
    (locations : List (Fin 3 × Fin 14)) →
      HonestCircuitResources v 42 (locations.map (fun p => .h (transversalAddress p.2 p.1)))
  | [] => .nil
  | p :: ps => .cons (.hadamard (transversalAddress p.2 p.1) (keys p).1 (keys p).2) (decoderHResources keys ps)

noncomputable def decoderHSchedule {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) :
    HonestAuthenticatedSchedule v 42 Ref π decoderHWord :=
  (decoderHResources keys decoderHadamards).schedule π

/-- The literal eleven physical Hadamard consumptions after the CNOT decoder
produce the complete authenticated pair, with every original report retained. -/
theorem decoderHSchedule_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) (k : RegisterKeys v 42)
    (η : Ref → ℂ) (raw : InstructionRecords v decoderHWord) (c : ℂ) :
    let P : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π keys
    P.runPhysical raw k (c • encodeRegister v 42 π k (decodedPhaseInput η)) =
      (P.frameTrace raw k).map (fun out =>
        (out.1, (c * out.2) • encodeRegister v 42 π out.1
          (decodedColumns (fun b => (magicState (b 0,b 1,b 2) : ℂ))
            (fun b => (magicState (b 0,b 1,b 2) : ℂ)) η))) := by
  dsimp only
  rw [HonestAuthenticatedSchedule.runPhysical_factor, decoderHWord_logical]


/-- The inverse CNOT decoder leaves exactly the phased pair expected by
the eleven literal H commands, on every jointly entangled reference. -/
theorem decodeThreeBlockPhaseCipher_decodedPhaseInput {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (η : Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (encodeRegister v 42 π k (fun a r =>
      let p := transversalBasis a
      PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
        encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k) (decodedPhaseInput η) := by
  rw [decodeThreeBlockPhaseCipher]
  apply congrArg (encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k))
  funext a r
  dsimp only
  rw [decoded_column_address, decoded_column_address]
  unfold decodedPhaseInput phaseRest decoderZZeros
  by_cases hz : (decoderZeros (transversalBasis a).1, decoderZeros (transversalBasis a).2.1,
      decoderZeros (transversalBasis a).2.2) = 0 <;> simp [hz]

/-- The literal inverse CNOT synthesis and eleven verified Hadamards, in
order, produce the complete authenticated pair of injection states. -/
theorem decoderCnotThenH_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) (k : RegisterKeys v 42)
    (η : Ref → ℂ) (raw : InstructionRecords v decoderHWord) (c : ℂ) :
    let kCnot := runThreeBlockCnotKeys outerDecoderGates k
    let P : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π keys
    P.runPhysical raw kCnot (c • runThreeBlockCnot outerDecoderGates
      (encodeRegister v 42 π k (fun a r =>
        let p := transversalBasis a
        PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
          encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r))) =
      (P.frameTrace raw kCnot).map (fun out =>
        (out.1, (c * out.2) • encodeRegister v 42 π out.1
          (decodedColumns (fun b => (magicState (b 0,b 1,b 2) : ℂ))
            (fun b => (magicState (b 0,b 1,b 2) : ℂ)) η))) := by
  dsimp only
  rw [decodeThreeBlockPhaseCipher_decodedPhaseInput]
  exact decoderHSchedule_factor π keys _ η raw c

end QSampVerif.TriorthogonalCCZ
