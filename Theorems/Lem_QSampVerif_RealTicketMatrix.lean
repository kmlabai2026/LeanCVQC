import Theorems.Lem_QSampVerif_ObliviousAmplification
import Theorems.Lem_QSampVerif_RealCompilerLayout
import Theorems.Lem_QSampVerif_RealTBlockEncoding
import Theorems.Lem_QSampVerif_RealTicketSelector
import Theorems.Lem_QSampVerif_TicketWirePreparation

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem realTTicketMatrix_entry (i : Fin 6) (x y : Bool × Bool) :
    realTTicketMatrix i x y =
      realTicketBranchSign i true x.1 x.2 *
        (if y = (x.1, realTicketBranchBit i true x.2) then 1 else 0) := by
  fin_cases i
  · change (1 : Matrix (Bool × Bool) (Bool × Bool) ℝ) x y = (1 : ℝ) * (if y = (x.1, xor x.2 false) then 1 else 0)
    rw [Matrix.one_apply]
    simp only [Bool.xor_false, Prod.eta, one_mul]
    exact if_congr (eq_comm : x = y ↔ y = x) rfl rfl
  · change Matrix.diagonal (fun p : Bool × Bool => if p.1 then (-1 : ℝ) else 1) x y =
      (if x.1 then -1 else 1) * (if y = (x.1, xor x.2 false) then 1 else 0)
    simp only [Bool.xor_false, Prod.eta]
    by_cases h : x = y
    · subst y
      rw [Matrix.diagonal_apply_eq, if_pos rfl, mul_one]
    · rw [Matrix.diagonal_apply_ne _ h, if_neg (Ne.symm h), mul_zero]
  · change (if x.1 = y.1 ∧ x.2 ≠ y.2 then if y.2 then (-1 : ℝ) else 1 else 0) =
      (if !x.2 then -1 else 1) * (if y = (x.1, xor x.2 true) then 1 else 0)
    rcases x with ⟨a, b⟩
    rcases y with ⟨d, e⟩
    cases b <;> cases e <;> simp [eq_comm]
  · change (if x.1 = y.1 ∧ x.2 ≠ y.2 then if x.1 = y.2 then (-1 : ℝ) else 1 else 0) =
      (if xor x.1 x.2 then -1 else 1) * (if y = (x.1, xor x.2 true) then 1 else 0)
    rcases x with ⟨a, b⟩
    rcases y with ⟨d, e⟩
    cases a <;> cases b <;> cases e <;> simp [eq_comm]
  · change (1 : Matrix (Bool × Bool) (Bool × Bool) ℝ) x y = (1 : ℝ) * (if y = (x.1, xor x.2 false) then 1 else 0)
    rw [Matrix.one_apply]
    simp only [Bool.xor_false, Prod.eta, one_mul]
    exact if_congr (eq_comm : x = y ↔ y = x) rfl rfl
  · change (-(1 : Matrix (Bool × Bool) (Bool × Bool) ℝ)) x y = (-1 : ℝ) * (if y = (x.1, xor x.2 false) then 1 else 0)
    rw [Matrix.neg_apply, Matrix.one_apply]
    simp only [Bool.xor_false, Prod.eta]
    by_cases h : x = y
    · subst y
      simp
    · simp only [if_neg h, if_neg (Ne.symm h), neg_zero, mul_zero]

/-- An exact clean-workspace amplitude law gives the block-diagonal matrix of the selector
on the initialized workspace slice. -/
theorem realTicketSelector_submatrix_of_eval {b n : ℕ}
    (select : List (RealInstr n)) (basis : (Bool × Bool) × Qubits b → Qubits n)
    (hBasis : Function.Injective basis) (pick : Qubits b → Fin 6)
    (hAction : ∀ (ψ : Qubits n → ℝ) (x : Bool × Bool) (t : Qubits b),
      RealInstr.evalWord select ψ (basis (x, t)) =
        realTicketBranchSign (pick t) true x.1 x.2 *
          ψ (basis ((x.1, realTicketBranchBit (pick t) true x.2), t))) :
    (RealInstr.wordMatrix select).submatrix basis basis =
      Matrix.blockDiagonal (fun t => realTTicketMatrix (pick t)) := by
  ext ⟨x,t⟩ ⟨y,u⟩
  rw [Matrix.submatrix_apply]
  have hColumn : (RealInstr.wordMatrix select *ᵥ Pi.single (basis (y, u)) 1) (basis (x, t)) =
      RealInstr.wordMatrix select (basis (x, t)) (basis (y, u)) := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← hColumn, RealInstr.mulVec_wordMatrix, hAction, Matrix.blockDiagonal_apply]
  by_cases ht : t = u
  · subst u
    simp only [Pi.single_apply, hBasis.eq_iff, Prod.mk.injEq, and_true, if_true]
    simpa only [eq_comm] using (realTTicketMatrix_entry (pick t) x y).symm
  · have hDifferent : basis (y, u) ≠ basis ((x.1, realTicketBranchBit (pick t) true x.2), t) := by
      intro h
      exact ht (congrArg Prod.snd (hBasis h)).symm
    simp [ht, hDifferent]

section AmplificationError

open scoped Matrix.Norms.L2Operator

/-- The actual ambient prepare–select–unprepare word, amplified once, approximates the
realified T gate from a workspace initialized on the indicated spectator slice. -/
theorem norm_realTTicketPrepared_error {b n : ℕ} (hbits : 1 ≤ b) (wires : Fin b ↪ Fin n)
    (select : List (RealInstr n)) (k : Bool × Bool → TicketSpectators wires)
    (hk : Function.Injective k)
    (hAction :
      let basis := fun p : (Bool × Bool) × Qubits b => (ticketWireBasisEquiv wires).symm (k p.1, p.2)
      let pick := fun t : Qubits b => DyadicTickets.interval b hbits (ticketEquiv b t)
      ∀ (ψ : Qubits n → ℝ) (x : Bool × Bool) (t : Qubits b),
        RealInstr.evalWord select ψ (basis (x, t)) =
          realTicketBranchSign (pick t) true x.1 x.2 *
            ψ (basis ((x.1, realTicketBranchBit (pick t) true x.2), t)))
    (x : EuclideanSpace ℝ (Bool × Bool)) :
    let J := (ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)).submatrix id k
    let U := RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse)
    ‖Matrix.toEuclideanLin (obliviousAmplifier U Uᴴ (J * Jᴴ)) (Matrix.toEuclideanLin J x) -
      Matrix.toEuclideanLin J (Matrix.toEuclideanLin (realifyMatrix tMat) x)‖ ≤
        Real.sqrt (240 / (2 : ℝ) ^ b) * ‖x‖ := by
  let e := ticketWireBasisEquiv wires
  let basis (p : (Bool × Bool) × Qubits b) := e.symm (k p.1, p.2)
  let pick (t : Qubits b) := DyadicTickets.interval b hbits (ticketEquiv b t)
  let J := (ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)).submatrix id k
  let word := prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse
  let U := RealInstr.wordMatrix word
  have hBasis : Function.Injective basis := by
    intro p q h
    have hPair := e.symm.injective h
    have hTicket : p.2 = q.2 :=
      congrArg (fun z : TicketSpectators wires × Qubits b => z.2) hPair
    exact Prod.ext (hk (congrArg Prod.fst hPair)) hTicket
  have hSelect := realTicketSelector_submatrix_of_eval select basis hBasis pick hAction
  have hU : Uᴴ * U = 1 := by
    change (RealInstr.wordMatrix word)ᴴ * RealInstr.wordMatrix word = 1
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul word
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hJ : Jᴴ * J = 1 := ticketWireInclusion_zero_clean_isometry wires ⟨k, hk⟩
  have hSuccess : Jᴴ * U * J = ∑ t, (1 / (2 : ℝ) ^ b) • realTTicketMatrix (pick t) :=
    prepareSelectUnprepare_clean_block_average wires select k
      (fun t => realTTicketMatrix (pick t)) hSelect
  have hApprox : ‖Jᴴ * U * J - (1 / 2 : ℝ) • realifyMatrix tMat‖ ≤ 8 / (2 : ℝ) ^ b := by
    rw [hSuccess]
    exact norm_realTTicket_average_error b hbits
  have hConclusion := norm_obliviousAmplifier_initialized_sub_le U J (realifyMatrix tMat)
    hU hU' hJ realify_tMat_orthogonal _ (by positivity) hApprox x
  have hScalar : 30 * (8 / (2 : ℝ) ^ b) = 240 / (2 : ℝ) ^ b := by ring
  rw [hScalar] at hConclusion
  exact hConclusion

end AmplificationError


namespace RealCompilerLayout

/-- The six-way selector in the concrete comparator layout. -/
def tSelectWord (bits : ℕ) : List (RealInstr (width bits)) :=
  realTicketSelectorWord bits (comparator bits) (data bits) (phase bits) (zero bits) (spare bits)

/-- The unamplified T block encoding on the real compiler workspace. -/
def tBlockWord (bits : ℕ) : List (RealInstr (width bits)) :=
  prepareTicketWord (tickets bits) ++ tSelectWord bits ++ (prepareTicketWord (tickets bits)).reverse

/-- The physical H/CCZ word of one oblivious amplification step. -/
def amplifiedTWord (bits : ℕ) : List (RealInstr (width bits)) :=
  tBlockWord bits ++ reflectionWord bits ++ (tBlockWord bits).reverse ++
    reflectionWord bits ++ tBlockWord bits ++ minusWord bits

theorem amplifiedTWord_length (bits : ℕ) : (amplifiedTWord bits).length ≤ 9000 * (bits + 1) + 5000 := by
  have hS := realTicketSelectorWord_length bits (comparator bits) (data bits) (phase bits) (zero bits) (spare bits)
  change (tSelectWord bits).length ≤ _ at hS
  have hR := reflectionWord_length bits
  have hN := minusWord_length bits
  simp only [amplifiedTWord, tBlockWord, List.length_append, List.length_reverse,
    prepareTicketWord_length]
  omega

/-- Every CCZ in the amplified T implementation uses distinct wires. -/
theorem amplifiedTWord_distinct (bits : ℕ) :
    ∀ g ∈ amplifiedTWord bits, g.DistinctWires := by
  have hSelect : ∀ g ∈ tSelectWord bits, g.DistinctWires :=
    realTicketSelectorWord_distinct bits (comparator bits) (data bits) (phase bits)
      (zero bits) (spare bits) (comparator_ne_data bits) (comparator_ne_phase bits)
      (comparator_ne_zero bits) (comparator_ne_spare bits) (data_ne_spare bits)
      (phase_ne_spare bits) (zero_ne_spare bits)
  have hPrepare := prepareTicketWord_distinct (tickets bits)
  have hBlock : ∀ g ∈ tBlockWord bits, g.DistinctWires := by
    simp only [tBlockWord, List.forall_mem_append, List.mem_reverse, and_assoc]
    exact ⟨hPrepare, hSelect, hPrepare⟩
  simp only [amplifiedTWord, List.forall_mem_append, List.mem_reverse, and_assoc]
  exact ⟨hBlock, reflectionWord_distinct bits, hBlock, reflectionWord_distinct bits,
    hBlock, minusWord_distinct bits⟩

private theorem eval_tSelectWord (bits : ℕ) (hbits : 1 ≤ bits)
    (ψ : Qubits (width bits) → ℝ) (d : Bool × Bool) (t : Qubits bits) :
    let chosen := DyadicTickets.interval bits hbits (ticketEquiv bits t)
    RealInstr.evalWord (tSelectWord bits) ψ (basis bits d t) =
      realTicketBranchSign chosen true d.1 d.2 *
        ψ (basis bits (d.1, realTicketBranchBit chosen true d.2) t) := by
  have h := eval_realTicketSelectorWord bits hbits (comparator bits) (data bits)
    (phase bits) (zero bits) (spare bits) (comparator_ne_data bits) (comparator_ne_phase bits)
    (comparator_ne_zero bits) (comparator_ne_spare bits) (data_ne_phase bits) (phase_ne_zero bits)
    (data_ne_spare bits) (phase_ne_spare bits) (zero_ne_spare bits) ψ (basis bits d t)
    (basis_zero bits d t) (basis_clean_comparator bits d t)
  have hTicket : (fun i : Fin bits => ReversibleBitGate.restrictBasis (comparator bits) (basis bits d t) i.val) = t := by
    funext i
    exact basis_comparator_ticket bits d t i
  simpa only [tSelectWord, hTicket, ticketEquiv, Equiv.coe_fn_mk, basis_data, basis_phase,
    update_basis_phase] using h

private theorem compress_basis_submatrix {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix β β ℝ) (e : α → β) :
    let K := (1 : Matrix β β ℝ).submatrix id e
    Kᴴ * A * K = A.submatrix e e := by
  dsimp only
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  change (1 : Matrix β β ℝ).submatrix e (Equiv.refl β) *
      A.submatrix (Equiv.refl β) (Equiv.refl β) *
      (1 : Matrix β β ℝ).submatrix (Equiv.refl β) e = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one]

private theorem tSelectWord_clean_block (bits : ℕ) (hbits : 1 ≤ bits) :
    (cleanInclusion bits)ᴴ * RealInstr.wordMatrix (tSelectWord bits) * cleanInclusion bits =
      Matrix.blockDiagonal (fun t : Qubits bits => realTTicketMatrix
        (DyadicTickets.interval bits hbits (ticketEquiv bits t))) := by
  rw [cleanInclusion, compress_basis_submatrix]
  exact realTicketSelector_submatrix_of_eval (tSelectWord bits) (basisEmbedding bits)
    (basisEmbedding bits).injective _ (eval_tSelectWord bits hbits)

private theorem prepareTicketWord_clean_block (bits : ℕ) :
    (cleanInclusion bits)ᴴ * RealInstr.wordMatrix (prepareTicketWord (tickets bits)) * cleanInclusion bits =
      ticketRegisterMap (α := Bool × Bool) (RealInstr.wordMatrix (ticketHadamardWord bits)) := by
  rw [cleanInclusion, compress_basis_submatrix, prepareTicketWord_wordMatrix, Matrix.submatrix_submatrix]
  let e := ticketWireBasisEquiv (tickets bits)
  have hBasis (p : (Bool × Bool) × Qubits bits) :
      ticketWireBasisEquiv (tickets bits) (basisEmbedding bits p) = (spectators bits p.1, p.2) := by
    change e (basis bits p.1 p.2) = (spectators bits p.1, p.2)
    rw [basis_eq_ticketAssembly]
    exact e.apply_symm_apply _
  ext p q
  simp only [Matrix.submatrix_apply, Function.comp_apply, hBasis, ticketRegisterMap,
    localMatrixWithSpectators, Equiv.prodComm_apply, Prod.swap, Matrix.blockDiagonal_apply, (spectators bits).injective.eq_iff]

private theorem tBlockWord_intertwines (bits : ℕ) (hbits : 1 ≤ bits) :
    let H₀ := RealInstr.wordMatrix (ticketHadamardWord bits)
    let G : Qubits bits → Matrix (Bool × Bool) (Bool × Bool) ℝ := fun t =>
      realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))
    RealInstr.wordMatrix (tBlockWord bits) * cleanInclusion bits =
      cleanInclusion bits * ticketSelectEncoding H₀ G := by
  let K := cleanInclusion bits
  let H := RealInstr.wordMatrix (prepareTicketWord (tickets bits))
  let D := RealInstr.wordMatrix (tSelectWord bits)
  let H₀ := RealInstr.wordMatrix (ticketHadamardWord bits)
  let G (t : Qubits bits) := realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))
  let E := ticketRegisterMap (α := Bool × Bool) H₀
  let F := Matrix.blockDiagonal G
  have hK : Kᴴ * K = 1 := cleanInclusion_isometry bits
  have hH : Hᴴ * H = 1 := by
    dsimp only [H]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hH₀ : H₀ᴴ * H₀ = 1 := by
    dsimp only [H₀]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hE : Eᴴ * E = 1 := ticketRegisterMap_conjTranspose_mul_self H₀ hH₀
  have hD : Dᴴ * D = 1 := by
    dsimp only [D]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hF : Fᴴ * F = 1 := by
    have hG (t : Qubits bits) : (G t)ᴴ * G t = 1 := realTTicketMatrix_orthogonal _
    simp only [F, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, hG]
    exact Matrix.blockDiagonal_one
  have hHE : H * K = K * E := mul_clean_embedding_of_compressed_isometry H K E hH hK hE
    (prepareTicketWord_clean_block bits)
  have hDF : D * K = K * F := mul_clean_embedding_of_compressed_isometry D K F hD hK hF
    (tSelectWord_clean_block bits hbits)
  have hHAdj : Hᴴ * K = K * Eᴴ := by
    calc
      _ = (Hᴴ * K) * (E * Eᴴ) := by rw [mul_eq_one_comm.mp hE, Matrix.mul_one]
      _ = (Hᴴ * (K * E)) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hHE, ← Matrix.mul_assoc Hᴴ H, hH, Matrix.one_mul]
  simp only [tBlockWord, RealInstr.wordMatrix_append, RealInstr.wordMatrix_reverse]
  change Hᴴ * (D * H) * K = K * (Eᴴ * F * E)
  rw [Matrix.mul_assoc, Matrix.mul_assoc D H K, hHE, ← Matrix.mul_assoc D K E, hDF]
  rw [Matrix.mul_assoc K F E, ← Matrix.mul_assoc Hᴴ K (F * E), hHAdj]
  simp only [Matrix.mul_assoc]

/-- The complete concrete H/CCZ word approximates realified T on initialized workspace. -/
theorem norm_amplifiedTWord_initialized_error (bits : ℕ) (hbits : 1 ≤ bits)
    (x : EuclideanSpace ℝ (Bool × Bool)) :
    ‖Matrix.toEuclideanLin (RealInstr.wordMatrix (amplifiedTWord bits)) (Matrix.toEuclideanLin (initialization bits) x) -
      Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) x)‖ ≤
      Real.sqrt (240 / (2 : ℝ) ^ bits) * ‖x‖ := by
  let J := initialization bits
  let K := cleanInclusion bits
  let J₀ := cleanTicketInitialization bits
  let U := RealInstr.wordMatrix (tBlockWord bits)
  let F := RealInstr.wordMatrix (reflectionWord bits)
  let N := RealInstr.wordMatrix (minusWord bits)
  let H₀ := RealInstr.wordMatrix (ticketHadamardWord bits)
  let G := fun t : Qubits bits => realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))
  let U₀ := ticketSelectEncoding H₀ G
  have hU : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hH₀ : H₀ᴴ * H₀ = 1 := by
    dsimp only [H₀]
    rw [← RealInstr.wordMatrix_reverse]
    exact RealInstr.wordMatrix_reverse_mul _
  have hU₀ : U₀ * U₀ᴴ = 1 :=
    mul_eq_one_comm.mp (ticketSelectEncoding_conjTranspose_mul_self H₀ G hH₀
      (fun t => realTTicketMatrix_orthogonal _))
  have hF : F * K = K * (1 - 2 * (J₀ * J₀ᴴ)) := by
    simpa only [two_mul, two_smul] using reflectionWord_mul_cleanInclusion bits
  have hN : N * K = -K := minusWord_mul_cleanInclusion bits
  have hAmp := obliviousAmplifier_eq_on_clean_embedding U Uᴴ F N K J₀ U₀ U₀ᴴ
    hU hU₀ (cleanInclusion_isometry bits) (tBlockWord_intertwines bits hbits) hF hN
  rw [cleanInclusion_mul_cleanTicketInitialization bits] at hAmp
  have hWord : RealInstr.wordMatrix (amplifiedTWord bits) * J =
      obliviousAmplifier U Uᴴ (J * Jᴴ) * J := by
    simp only [amplifiedTWord, RealInstr.wordMatrix_append, RealInstr.wordMatrix_reverse]
    simpa only [J, U, F, N, Matrix.mul_assoc] using hAmp
  have hAct : Matrix.toEuclideanLin (RealInstr.wordMatrix (amplifiedTWord bits)) (Matrix.toEuclideanLin J x) =
      Matrix.toEuclideanLin (obliviousAmplifier U Uᴴ (J * Jᴴ)) (Matrix.toEuclideanLin J x) := by
    apply WithLp.ofLp_injective 2
    change RealInstr.wordMatrix (amplifiedTWord bits) *ᵥ (J *ᵥ x.ofLp) =
      obliviousAmplifier U Uᴴ (J * Jᴴ) *ᵥ (J *ᵥ x.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWord]
  rw [hAct]
  apply norm_realTTicketPrepared_error hbits (tickets bits) (tSelectWord bits) (spectators bits)
    (spectators bits).injective _ x
  dsimp only
  intro ψ d t
  simpa only [← basis_eq_ticketAssembly] using eval_tSelectWord bits hbits ψ d t

end RealCompilerLayout

end QSampVerif
