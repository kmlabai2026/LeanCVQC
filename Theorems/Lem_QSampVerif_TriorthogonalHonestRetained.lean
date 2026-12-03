import Theorems.Lem_QSampVerif_TriorthogonalHonestFinalH
import Theorems.Lem_QSampVerif_AuthenticatedSelectedTrace

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Classical

/-- Embed the two output candidates in the original register and set each
of the thirty-six decoded ancillary coordinates to zero. -/
def assembleCandidateColumns (b₀ b₁ : Qubits 3) (a : Fin 42) : Bool :=
  let p : Fin 3 × Fin 14 := finProdFinEquiv.symm a
  if p.2 = 0 then b₀ p.1 else if p.2 = 1 then b₁ p.1 else false

@[simp] private theorem assemble_at_address (b₀ b₁ : Qubits 3) (j : Fin 14) (r : Fin 3) :
    assembleCandidateColumns b₀ b₁ (transversalAddress j r) =
      if j = 0 then b₀ r else if j = 1 then b₁ r else false := by
  simp only [assembleCandidateColumns, transversalAddress, Equiv.symm_apply_apply]

private theorem assemble_first (b₀ b₁ : Qubits 3) :
    nativeLogicalColumn 0 (assembleCandidateColumns b₀ b₁) = b₀ := by
  funext r
  simp [nativeLogicalColumn, logicalOutputAddress]

private theorem assemble_second (b₀ b₁ : Qubits 3) :
    nativeLogicalColumn 1 (assembleCandidateColumns b₀ b₁) = b₁ := by
  funext r
  simp [nativeLogicalColumn, logicalOutputAddress]

private theorem assemble_plus_zero (b₀ b₁ : Qubits 3) :
    decoderPlusZeros (assembleCandidateColumns b₀ b₁) := by
  intro p
  let j := Fin.castAdd 9 (Fin.natAdd 2 p.2)
  change assembleCandidateColumns b₀ b₁ (transversalAddress j p.1) = false
  have h0 : j ≠ 0 := fun e => by
    have h := congrArg Fin.val e
    change 2 + p.2.val = 0 at h
    omega
  have h1 : j ≠ 1 := fun e => by
    have h := congrArg Fin.val e
    change 2 + p.2.val = 1 at h
    omega
  simp [h0,h1]

private theorem assemble_z_zero (b₀ b₁ : Qubits 3) :
    decoderZZeros (assembleCandidateColumns b₀ b₁) := by
  unfold decoderZZeros transversalBasis
  have h (r : Fin 3) :
      decoderZeros (fun i => (bitsEquiv 42).symm (assembleCandidateColumns b₀ b₁) (transversalAddress i r)) = 0 := by
    funext i
    change (if assembleCandidateColumns b₀ b₁ (transversalAddress (Fin.natAdd 5 i) r) then (1 : ZMod 2) else 0) = 0
    have h0 : Fin.natAdd 5 i ≠ 0 := fun e => by
      have h := congrArg Fin.val e
      change 5+i.val = 0 at h
      omega
    have h1 : Fin.natAdd 5 i ≠ 1 := fun e => by
      have h := congrArg Fin.val e
      change 5+i.val = 1 at h
      omega
    simp [h0,h1]
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

private theorem z_zero_address (a : Qubits 42) (hz : decoderZZeros a) (r : Fin 3) (i : Fin 9) :
    a (transversalAddress (Fin.natAdd 5 i) r) = false := by
  have he (r : Fin 3) :
      decoderZeros (fun i => (bitsEquiv 42).symm a (transversalAddress i r)) = 0 := by
    unfold decoderZZeros transversalBasis at hz
    fin_cases r
    · exact congrArg Prod.fst hz
    · exact congrArg (fun t => t.2.1) hz
    · exact congrArg (fun t => t.2.2) hz
  have h := congrFun (he r) i
  change (if a (transversalAddress (Fin.natAdd 5 i) r) then (1 : ZMod 2) else 0) = 0 at h
  cases hb : a (transversalAddress (Fin.natAdd 5 i) r)
  · rfl
  · exact ((by decide : (1 : ZMod 2) ≠ 0) (by simpa only [hb, if_true] using h)).elim

private theorem recover_assembled (a : Qubits 42) (h : decoderPlusZeros a ∧ decoderZZeros a) :
    assembleCandidateColumns (nativeLogicalColumn 0 a) (nativeLogicalColumn 1 a) = a := by
  funext address
  obtain ⟨⟨r,j⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective address
  change assembleCandidateColumns (nativeLogicalColumn 0 a) (nativeLogicalColumn 1 a)
    (transversalAddress j r) = a (transversalAddress j r)
  rw [assemble_at_address]
  by_cases h0 : j = 0
  · subst j
    rfl
  by_cases h1 : j = 1
  · subst j
    rfl
  rw [if_neg h0, if_neg h1]
  have hj0 : j.val ≠ 0 := fun e => h0 (Fin.ext e)
  have hj1 : j.val ≠ 1 := fun e => h1 (Fin.ext e)
  by_cases hj : j.val < 5
  · let p : Fin 3 := ⟨j.val-2, by omega⟩
    have hp : decoderPlusAddresses (r,p) = transversalAddress j r := by
      apply congrArg (fun w => transversalAddress w r)
      apply Fin.ext
      change 2+(j.val-2)=j.val
      omega
    rw [← hp]
    exact (h.1 (r,p)).symm
  · let i : Fin 9 := ⟨j.val-5, by have hj := j.isLt; omega⟩
    have hi : Fin.natAdd 5 i = j := by
      apply Fin.ext
      change 5+(j.val-5)=j.val
      omega
    exact (hi ▸ z_zero_address a h.2 r i).symm

/-- The complete computational support of the prepared decoder output is
exactly the two candidate triples. It contains no further free ancilla bit. -/
def decoderCandidateBasis : (Qubits 3 × Qubits 3) ≃
    {a : Qubits 42 // decoderPlusZeros a ∧ decoderZZeros a} where
  toFun b := ⟨assembleCandidateColumns b.1 b.2, assemble_plus_zero b.1 b.2, assemble_z_zero b.1 b.2⟩
  invFun a := (nativeLogicalColumn 0 a.1,nativeLogicalColumn 1 a.1)
  left_inv b := Prod.ext (assemble_first b.1 b.2) (assemble_second b.1 b.2)
  right_inv a := Subtype.ext (recover_assembled a.1 a.2)

private theorem sum_on_support {I J : Type*} [Fintype I] [Fintype J]
    (good : I → Prop) [DecidablePred good] (e : J ≃ {i : I // good i}) (w : I → ℝ) :
    (∑ a, if good a then w a else 0) = ∑ b, w (e b).1 := by
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact (Equiv.sum_comp e (fun a => w a.1)).symm

/-- Product normalization of the literal decoded magic pair and every
verified zero ancilla, before re-encoding or discarding the second triple. -/
theorem decodedMagicPair_weight :
    (∑ a : Qubits 42, ‖decodedColumns (fun b => (magicState (b 0,b 1,b 2) : ℂ))
      (fun b => (magicState (b 0,b 1,b 2) : ℂ)) (fun _ : Unit => 1) a ()‖ ^ 2) = 1 := by
  classical
  let m (b : Qubits 3) := (magicState (b 0,b 1,b 2) : ℂ)
  let good := fun (a : Qubits 42) => decoderPlusZeros a ∧ decoderZZeros a
  have h (a : Qubits 42) : ‖decodedColumns m m (fun _ : Unit => 1) a ()‖ ^ 2 =
      if good a then ‖m (nativeLogicalColumn 0 a)‖ ^ 2 * ‖m (nativeLogicalColumn 1 a)‖ ^ 2 else 0 := by
    unfold decodedColumns good
    split <;> simp [mul_pow]
  change (∑ a : Qubits 42, ‖decodedColumns m m (fun _ : Unit => 1) a ()‖ ^ 2) = 1
  let F (a : Qubits 42) := ‖m (nativeLogicalColumn 0 a)‖ ^ 2 * ‖m (nativeLogicalColumn 1 a)‖ ^ 2
  refine (Finset.sum_congr rfl (fun a _ => h a)).trans ((sum_on_support good decoderCandidateBasis F).trans ?_)
  rw [Fintype.sum_prod_type]
  have hPair (p : Qubits 3 × Qubits 3) :
      F (decoderCandidateBasis p).1 = ‖m p.1‖ ^ 2 * ‖m p.2‖ ^ 2 := by
    change ‖m (nativeLogicalColumn 0 (assembleCandidateColumns p.1 p.2))‖ ^ 2 *
      ‖m (nativeLogicalColumn 1 (assembleCandidateColumns p.1 p.2))‖ ^ 2 = _
    rw [assemble_first, assemble_second]
  simp only [hPair, ← Finset.mul_sum,
    show (∑ b, ‖m b‖ ^ 2) = 1 from magicColumn_weight, mul_one]


/-- Output labels of the first candidate, in the paper's block order. -/
def firstCandidateAddress : Fin 3 ↪ Fin 42 where
  toFun r := transversalAddress 0 r
  inj' _ _ e := congrArg (fun p : Fin 3 × Fin 14 => p.1) (finProdFinEquiv.injective e)

private def secondInOutside (b : Qubits 3) (i : OutsideSelection firstCandidateAddress) : Bool :=
  assembleCandidateColumns (fun _ => false) b i.1

private theorem secondInOutside_injective : Function.Injective secondInOutside := by
  intro a b h
  funext r
  have ho : transversalAddress 1 r ∉ Set.range firstCandidateAddress := by
    rintro ⟨j,e⟩
    have h := congrArg (fun p : Fin 3 × Fin 14 => p.2) (finProdFinEquiv.injective e)
    exact (by decide : (0 : Fin 14) ≠ 1) h
  have hEq := congrFun h ⟨transversalAddress 1 r,ho⟩
  simpa [secondInOutside] using hEq

private noncomputable def nativeMagicColumn (b : Qubits 3) : ℂ := (magicState (b 0,b 1,b 2) : ℂ)

private noncomputable def outsideCandidate (a : OutsideSelection firstCandidateAddress → Bool) : ℂ :=
  ∑ b : Qubits 3, if secondInOutside b = a then nativeMagicColumn b else 0

private theorem outsideCandidate_on (b : Qubits 3) :
    outsideCandidate (secondInOutside b) = nativeMagicColumn b := by
  unfold outsideCandidate
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl]
  · intro a _ h
    exact if_neg (fun e => h (secondInOutside_injective e))
  · simp

private theorem outsideCandidate_off (a : OutsideSelection firstCandidateAddress → Bool)
    (h : ∀ b, secondInOutside b ≠ a) : outsideCandidate a = 0 := by
  unfold outsideCandidate
  exact Finset.sum_eq_zero (fun b _ => if_neg (h b))

private theorem outsideCandidate_weight : (∑ a, ‖outsideCandidate a‖ ^ 2) = 1 := by
  classical
  have h (a : OutsideSelection firstCandidateAddress → Bool) :
      ‖outsideCandidate a‖ ^ 2 =
        ∑ b, if secondInOutside b = a then ‖nativeMagicColumn b‖ ^ 2 else 0 := by
    by_cases he : ∃ b, secondInOutside b = a
    · obtain ⟨b,rfl⟩ := he
      rw [outsideCandidate_on]
      simp only [secondInOutside_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · push Not at he
      simp [outsideCandidate_off a he,he]
  refine (Finset.sum_congr rfl (fun a _ => h a)).trans ?_
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true, nativeMagicColumn] using magicColumn_weight

private theorem restrictAssembledOutside (a b : Qubits 3) :
    (fun i : OutsideSelection firstCandidateAddress => assembleCandidateColumns a b i.1) = secondInOutside b := by
  funext i
  obtain ⟨⟨r,j⟩,he⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective i.1
  have ht : transversalAddress j r = i.1 := he
  have hn : j ≠ 0 := by
    intro e
    subst j
    exact i.2 ⟨r,ht⟩
  change assembleCandidateColumns a b i.1 = assembleCandidateColumns (fun _ => false) b i.1
  rw [← ht]
  simp [hn]

private theorem outsideReconstruction (a : Qubits 42) (b : Qubits 3)
    (h : secondInOutside b = fun i : OutsideSelection firstCandidateAddress => a i.1) :
    assembleCandidateColumns (nativeLogicalColumn 0 a) b = a := by
  funext i
  obtain ⟨⟨r,j⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective i
  change assembleCandidateColumns (nativeLogicalColumn 0 a) b (transversalAddress j r) =
    a (transversalAddress j r)
  by_cases h0 : j = 0
  · subst j
    rw [assemble_at_address, if_pos rfl]
    rfl
  · have hi : transversalAddress j r ∉ Set.range firstCandidateAddress := by
      rintro ⟨s,e⟩
      have h' := congrArg (fun p : Fin 3 × Fin 14 => p.2) (finProdFinEquiv.injective e)
      exact h0 h'.symm
    have h' := restrictAssembledOutside (nativeLogicalColumn 0 a) b
    rw [h] at h'
    exact congrFun h' ⟨transversalAddress j r,hi⟩

private theorem decodedColumns_product {Ref : Type*} (η : Ref → ℂ) :
    decodedColumns nativeMagicColumn nativeMagicColumn η =
      fun b r => (nativeMagicColumn ((selectedRegister firstCandidateAddress Bool b).1) * η r) *
        outsideCandidate ((selectedRegister firstCandidateAddress Bool b).2) := by
  funext a r
  let good := decoderPlusZeros a ∧ decoderZZeros a
  have hSelected : (selectedRegister firstCandidateAddress Bool a).1 = nativeLogicalColumn 0 a := rfl
  rw [hSelected]
  change (if good then _ else _) =
    (nativeMagicColumn (nativeLogicalColumn 0 a) * η r) *
      outsideCandidate (fun i : OutsideSelection firstCandidateAddress => a i.1)
  by_cases ha : good
  · rw [if_pos ha]
    have hE := restrictAssembledOutside (nativeLogicalColumn 0 a) (nativeLogicalColumn 1 a)
    rw [recover_assembled a ha] at hE
    rw [hE, outsideCandidate_on]
    ring
  · rw [if_neg ha, outsideCandidate_off, mul_zero]
    intro b hb
    have hE := outsideReconstruction a b hb
    apply ha
    dsimp only [good]
    rw [← hE]
    exact ⟨assemble_plus_zero _ _,assemble_z_zero _ _⟩

/-- Trace thirty-nine physical ciphertexts in the actual decoder output and
retain the first magic triple with precisely its three final verifier keys. -/
theorem traceDecodedSecondAndAncillas {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (η : Ref → ℂ) (a a' : RegisterBasis v 3) (r s : Ref) :
    let C := encodeRegister v 42 π k (decodedColumns nativeMagicColumn nativeMagicColumn η)
    let e := (selectedRegister firstCandidateAddress (Report v)).symm
    (∑ o, C (e (a,o)) r * star (C (e (a',o)) s)) =
      (authenticatedMagicColumn π (k ∘ firstCandidateAddress) a * η r) *
        star (authenticatedMagicColumn π (k ∘ firstCandidateAddress) a' * η s) := by
  dsimp only
  rw [decodedColumns_product]
  have h := traceOutsideSelection firstCandidateAddress π k
    (fun b t => nativeMagicColumn b * η t) outsideCandidate outsideCandidate_weight a a' r s
  have hCipher (x : RegisterBasis v 3) (t : Ref) :
      encodeRegister v 3 π (k ∘ firstCandidateAddress) (fun b q => nativeMagicColumn b * η q) x t =
        authenticatedMagicColumn π (k ∘ firstCandidateAddress) x * η t := by
    unfold authenticatedMagicColumn nativeMagicColumn
    unfold encodeRegister
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [hCipher] at h
  exact h


/-- The exact authenticated decoder suffix has total accepted physical
weight one, before tracing its normalized discarded ciphertexts. -/
theorem honestDecoderAcceptedWeight {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : Fin 3 × Fin 14 → Pad (Positions v) × Pad (Positions v)) (k : RegisterKeys v 42) :
    let inner := runThreeBlockCnotKeys outerDecoderGates k
    let P : HonestAuthenticatedSchedule v 42 Unit π decoderHWord := decoderHSchedule π keys
    let init := runThreeBlockCnot outerDecoderGates (encodeRegister v 42 π k (fun a (r : Unit) =>
      let p := transversalBasis a
      PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
        encodeThree (fun _ (_ : Unit) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6) p r))
    (∑ raw, (P.runPhysical raw inner init).elim 0
      (fun out => ∑ a, ‖out.2 a ()‖ ^ 2)) = 1 := by
  dsimp only
  let P : HonestAuthenticatedSchedule v 42 Unit π decoderHWord := decoderHSchedule π keys
  let key := runThreeBlockCnotKeys outerDecoderGates k
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans (P.traceWeight_sum key)
  have h := decoderCnotThenH_factor π keys k (fun _ : Unit => 1) raw 1
  simp only [one_smul, one_mul, mul_one] at h
  rw [h]
  change ((P.frameTrace raw key).map _).elim 0 _ = _
  cases hd : P.frameTrace raw key with
  | none => rfl
  | some z =>
    simp only [Option.map_some, Option.elim_some, Pi.smul_apply, smul_eq_mul,
      norm_mul, mul_pow, ← Finset.mul_sum, encodeRegister_total_weight,
      decodedMagicPair_weight, mul_one, acceptedTraceWeight]

/-- At the literal split of the decoded ciphertext, the first candidate
and its coherent reference are tensor-separated from a normalized discarded
register. -/
theorem decodedCipher_selected_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (η : Ref → ℂ) :
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ (a : RegisterBasis v 3) (o : OutsideSelection firstCandidateAddress → Report v) (r : Ref),
        encodeRegister v 42 π k (decodedColumns nativeMagicColumn nativeMagicColumn η)
          ((selectedRegister firstCandidateAddress (Report v)).symm (a,o)) r =
          (authenticatedMagicColumn π (k ∘ firstCandidateAddress) a * η r) * outside o := by
  refine ⟨encodeOutsideSelection firstCandidateAddress π k outsideCandidate, ?_, ?_⟩
  · exact (encodeOutsideSelection_weight firstCandidateAddress π k outsideCandidate).trans outsideCandidate_weight
  · intro a o r
    rw [decodedColumns_product, encodeRegister_selected_product firstCandidateAddress π k
      (fun b t => nativeMagicColumn b * η t) outsideCandidate a o r]
    congr 1
    unfold authenticatedMagicColumn nativeMagicColumn encodeRegister
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

end QSampVerif.TriorthogonalCCZ
