import Theorems.Lem_QSampVerif_ProtocolTargetInitialCipherProduct
import Theorems.Lem_QSampVerif_ProtocolTargetRetiredPadBank
import Theorems.Lem_QSampVerif_ProtocolTargetPacketBankAverage

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadPair (v : ℕ) := Report v × Report v

private structure TargetInitialPadChart {v : ℕ} (π : Equiv.Perm (Positions v)) {A P : Type}
    (M : P → Matrix A A ℂ) where
  index : Type
  finite : Fintype index
  basis : A ≃ (index → Report v)
  keys : P ≃ (index → Pad (Positions v))
  matrix_eq (p : P) : M p = (@packetBankPadMatrix index finite v π (keys p)).submatrix basis basis

private noncomputable def TargetInitialPadChart.ofBank {v : ℕ} {I : Type} [Fintype I] (π : Equiv.Perm (Positions v)) :
    TargetInitialPadChart π (fun p : I → PadPair v => packetBankPadMatrix π (padComponents _ ∘ p)) where
  index := I
  finite := inferInstance
  basis := Equiv.refl _
  keys := (Equiv.refl I).arrowCongr (padComponents _)
  matrix_eq _ := rfl

private noncomputable def TargetInitialPadChart.empty {v : ℕ} (π : Equiv.Perm (Positions v)) :
    TargetInitialPadChart π (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) where
  index := Empty
  finite := inferInstance
  basis := Equiv.ofUnique _ _
  keys := Equiv.ofUnique _ _
  matrix_eq _ := by
    ext x y
    cases x
    cases y
    simp only [Matrix.one_apply_eq,Matrix.submatrix_apply,packetBankPadMatrix_entry_prod,Finset.univ_eq_empty,Finset.prod_empty]

private noncomputable def TargetInitialPadChart.reindex {v : ℕ} {A B P Q : Type} {π : Equiv.Perm (Positions v)}
    {M : P → Matrix A A ℂ} {N : Q → Matrix B B ℂ}
    (F : TargetInitialPadChart π N) (E : A ≃ B) (K : P ≃ Q)
    (h : ∀ p, (M p).submatrix E.symm E.symm = N (K p)) : TargetInitialPadChart π M where
  index := F.index
  finite := F.finite
  basis := E.trans F.basis
  keys := K.trans F.keys
  matrix_eq p := by
    have he := congrArg (fun D : Matrix B B ℂ => D.submatrix E E) ((h p).trans (F.matrix_eq (K p)))
    ext x y
    have he' := congrFun (congrFun he x) y
    simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.trans_apply] at he' ⊢
    exact he'

private noncomputable def TargetInitialPadChart.prod {v : ℕ} {A B P Q : Type} {π : Equiv.Perm (Positions v)}
    {M : P → Matrix A A ℂ} {N : Q → Matrix B B ℂ}
    (F : TargetInitialPadChart π M) (J : TargetInitialPadChart π N) :
    TargetInitialPadChart π (fun p : P × Q => M p.1 ⊗ₖ N p.2) := by
  letI := F.finite
  letI := J.finite
  refine ⟨F.index ⊕ J.index,inferInstance,
    (F.basis.prodCongr J.basis).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm,
    (F.keys.prodCongr J.keys).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm,?_⟩
  intro p
  rw [F.matrix_eq,J.matrix_eq]
  ext x y
  exact (congrArg (fun D => D (F.basis x.1,J.basis x.2) (F.basis y.1,J.basis y.2))
    (packetBankPadMatrix_sum π (F.keys p.1) (J.keys p.2))).symm

private noncomputable def targetPairPadChart {v : ℕ} (π : Equiv.Perm (Positions v)) :
    TargetInitialPadChart π (fun p : PadPair v × PadPair v =>
      packetPairPadMatrix v π (padComponents _ p.1) (padComponents _ p.2)) :=
  (TargetInitialPadChart.ofBank (I := Fin 2) π).reindex (finTwoArrowEquiv _).symm (finTwoArrowEquiv _).symm fun p => by
    let F := finTwoArrowEquiv (Report v)
    let key := padComponents (Positions v) ∘ (finTwoArrowEquiv (PadPair v)).symm p
    have h : (packetBankPadMatrix π key).submatrix F.symm F.symm =
        packetPairPadMatrix v π (padComponents _ p.1) (padComponents _ p.2) :=
      packetBankPadMatrix_pair π key
    ext x y
    have he := congrFun (congrFun h (F x)) (F y)
    change (packetBankPadMatrix π key) (F.symm (F x)) (F.symm (F y)) = _ at he
    rw [F.symm_apply_apply,F.symm_apply_apply] at he
    exact he.symm

private noncomputable def targetFreshPadChart {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) :
    TargetInitialPadChart π (targetGateFreshPad π split tracks b i) := by
  cases hGate : (compiledTargetWord lam C)[i] with
  | h q =>
    exact (targetPairPadChart π).reindex (Equiv.cast (targetGateFresh_hadamard v i q hGate))
      (Equiv.cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i q hGate)))
      (targetGateFreshPad_hadamard π split tracks b i q hGate)
  | ccz a d e =>
    let F := (TargetInitialPadChart.ofBank (I := Fin 3) π).prod (TargetInitialPadChart.ofBank (I := TargetCCZAuxPacket) π)
    let op : Fin 3 → Fin (Width lam C) := ![a,d,e]
    have h : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2) := hGate
    exact F.reindex (Equiv.cast (targetGateFresh_ccz v i a d e hGate))
      (Equiv.cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz π split tracks b i op h)))
      (targetGateFreshPad_ccz π split tracks b i op h)

private noncomputable def targetFuturePadChart {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    ∀ (h i : ℕ), i+h ≤ Last lam C → TargetInitialPadChart π (targetGateFuturePad π split tracks b i h)
  | 0, i, _ => by
    have h : targetGateFuturePad π split tracks b i 0 = (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) := by
      funext p
      rw [targetGateFuturePad]
      ext x y
      cases x
      cases y
      simp only [Matrix.one_apply_eq]
    rw [h]
    exact TargetInitialPadChart.empty π
  | h+1, i, hi =>
    (targetFreshPadChart π split tracks b ⟨i,by omega⟩).prod (targetFuturePadChart π split tracks b h (i+1) (by omega))

/-- The independent original initialized and unopened ciphertext keys
produce the maximally mixed whole-gate input before the first read. -/
theorem targetChronologicalInitialPad_average {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (ρ : Matrix (targetChronologicalBasis v lam C Unit hOut split tracks 0)
      (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℂ)⁻¹ • (∑ p : OriginalTargetPadTape π split tracks b,
      let D := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0
      D * ρ * Dᴴ) = ρ.trace • nativePacketUniformReference B := by
  intro B
  let P := OriginalTargetPadTape π split tracks b
  let padFintype : Fintype P := inferInstanceAs (Fintype (OriginalTargetPadTape π split tracks b))
  let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
  let F := (TargetInitialPadChart.ofBank (I := Fin (Width lam C)) π).prod
    (targetFuturePadChart π split tracks b (Last lam C) 0 (Nat.zero_add _).le)
  let G : B ≃ (F.index → Report v) × Unit :=
    E.trans (((Equiv.prodAssoc _ _ _).symm).trans (F.basis.prodCongr (Equiv.refl Unit)))
  let _ : Fintype F.index := F.finite
  let D (p : P) := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0
  have hD (p : P) : D p = (packetBankPadMatrix π (F.keys p) ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix G G := by
    have h := targetChronologicalPad_gateAt hOut π split tracks b (1 : Matrix Unit Unit ℂ) p
      0 (Nat.zero_le (Last lam C)) 0 rfl
    refine h.trans ?_
    ext x y
    let M := packetBankPadMatrix π (padComponents _ ∘ p.1)
    let N := targetGateFuturePad π split tracks b 0 (Last lam C) p.2
    let x' := E x
    let y' := E y
    have hF := congrArg (fun L => L (x'.1,x'.2.1) (y'.1,y'.2.1)) (F.matrix_eq p)
    change M x'.1 y'.1 * N x'.2.1 y'.2.1 =
      packetBankPadMatrix π (F.keys p) (G x).1 (G y).1 at hF
    change M x'.1 y'.1 * (N x'.2.1 y'.2.1 * (1 : Matrix Unit Unit ℂ) x'.2.2 y'.2.2) =
      packetBankPadMatrix π (F.keys p) (G x).1 (G y).1 * (1 : Matrix Unit Unit ℂ) x'.2.2 y'.2.2
    rw [← mul_assoc,hF]
  simp only [show ∀ p : OriginalTargetPadTape π split tracks b,
    targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0 = _ from hD]
  exact (@packetBankPadMatrix_indexed_average_on B F.index Unit P inferInstance F.finite inferInstance
    inferInstance inferInstance padFintype v π G F.keys ρ).trans (liveReference_reindex_trace_unit G ρ)

end QSampVerif
