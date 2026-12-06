import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalCharacterReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalSelected
import Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformChart
import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus

set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation MBQCPadWord
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Basis (I S : Type*) := (I → Bool) × S

/-- A terminal discarded-row basis label gives exactly the rectangular
ciphertext operator used by the original selected-resource replay. -/
def mbqcOriginalTerminalSelectedOperator {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (G : Matrix O (Basis I S) ℂ)
    (f : I → MBQCOriginalKeyCharacter) (z : Drop e → Bool) : Matrix O (Basis A S) ℂ :=
  let _ : Fintype (Drop e) := Fintype.ofFinite _
  let _ : DecidableEq (Drop e) := Classical.decEq _
  let _ : DecidableEq (Drop e → Bool) := Classical.decEq _
  let _ : DecidableEq (Basis A S) := Classical.decEq _
  let E := mbqcOriginalTerminalSelectionBasis e S
  let U := mbqcOriginalTerminalCharacterGauge (S := S) f
  let c := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
  discardedResourceResidual ((c • (G*U)).submatrix id E.symm) z

/-- The discarded-row reference average, including the original charged
terminal gauge, preserves exactly the joint ciphertext reference mass. -/
theorem mbqcOriginalTerminalSelectedOperator_reference {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O]
    (e : A ↪ I) (τ : I → ZMod 4) (G : Matrix O (Basis I S) ℂ)
    (f : I → MBQCOriginalKeyCharacter) (Ω : Matrix S S ℂ) :
    let _ : DecidableEq (Drop e) := Classical.decEq _
    let _ : Fintype (Drop e) := Fintype.ofFinite _
    (∑ z : Drop e → Bool, refMass (liveReference (A → Bool) Ω) (mbqcOriginalTerminalSelectedOperator e τ G f z)) =
      refMass (liveReference (I → Bool) Ω) G := by
  intro _ _
  let _ : DecidableEq (Drop e → Bool) := Classical.decEq _
  let _ : DecidableEq (Basis A S) := Classical.decEq _
  let E := mbqcOriginalTerminalSelectionBasis e S
  let U := mbqcOriginalTerminalCharacterGauge (S := S) f
  let c := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
  let K := c • (G*U)
  let L := K.submatrix id E.symm
  let start := liveReference (I → Bool) Ω
  let kept := liveReference (A → Bool) Ω
  let full := liveReference (Drop e → Bool) kept
  have hGram : (∑ z : Drop e → Bool, refMass kept (discardedResourceResidual L z)) = refMass full L := by
    simp only [refMass,← Complex.re_sum,← Matrix.trace_sum]
    exact congrArg (fun M : Matrix O O ℂ => M.trace.re)
      (by simpa only [full,liveReference,Complex.ofReal_inv,Complex.ofReal_natCast] using
        discardedResourceResidual_reconstruct L kept)
  have hRef : full.submatrix E E = start := by
    let split : (I → Bool) ≃ (Drop e → Bool) × (A → Bool) :=
      ((Equiv.prodUnique (I → Bool) Unit).symm.trans (mbqcOriginalTerminalSelectionBasis e Unit)).trans
        ((Equiv.refl (Drop e → Bool)).prodCongr (Equiv.prodUnique (A → Bool) Unit))
    have hE : E = ((split.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)) := by
      ext p : 1
      rfl
    rw [hE]
    exact mbqcLiveReference_regroup split Ω
  change (∑ z : Drop e → Bool, refMass kept (discardedResourceResidual L z)) = refMass start G
  rw [hGram,refMass_reindex_columns,Equiv.symm_symm,hRef]
  exact mbqcOriginalTerminalCharacterGauge_refMass f τ G Ω

private theorem leftResponse_reference {A B I : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq B]
    (Ω : Matrix A A ℂ) (G : Matrix B A ℂ) (K : I → Matrix B B ℂ)
    (hK : (∑ i, (K i)ᴴ * K i) = 1) :
    (∑ i, refMass Ω (K i * G)) = refMass Ω G := by
  let X := G * Ω * Gᴴ
  simp only [refMass,← Complex.re_sum]
  apply congrArg Complex.re
  calc
    _ = ∑ i, (((K i)ᴴ * K i) * X).trace := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.conjTranspose_mul]
      have hEval : (K i * G) * Ω * (Gᴴ * (K i)ᴴ) = (K i * X) * (K i)ᴴ := by
        simp only [X,Matrix.mul_assoc]
      rw [hEval,Matrix.trace_mul_comm,Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.trace_sum,← Matrix.sum_mul,hK,Matrix.one_mul]

/-- The complete original terminal response, its public inverse, and the
exact discarded-row basis refinement preserve the live reference on
the actual selected-resource entry of the following protocol. -/
theorem mbqcOriginalTerminalSelectedResponse_reference {A I S : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (P : Prover) (next : Transcript → Str) (start count : ℕ) (past : Transcript)
    (e : A ↪ I) (τ : I → ZMod 4) (G : Matrix (Qubits P.n) (Basis I S) ℂ)
    (f : I → MBQCOriginalKeyCharacter) (Ω : Matrix S S ℂ) :
    let _ : DecidableEq (Drop e) := Classical.decEq _
    let _ : Fintype (Drop e) := Fintype.ofFinite _
    let U := mbqcOriginalTerminalBankUndo τ
    let K (a : Path P start count) := (adaptivePathKraus P next start count a past * G) * U
    (∑ a : Path P start count, ∑ z : Drop e → Bool,
      refMass (liveReference (A → Bool) Ω) (mbqcOriginalTerminalSelectedOperator e τ (K a) f z)) =
      refMass (liveReference (I → Bool) Ω) G := by
  intro _ _ U K
  let T (i : I) := gateT ^ (-((τ i).val : ZMod 8)).val
  let V := rowTensor T
  have hAdj : Vᴴ = rowTensor (fun i => (T i)ᴴ) := by
    ext x y
    simp only [V,rowTensor,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]
  have hV : V * Vᴴ = 1 := by
    rw [hAdj]
    change rowTensor T * rowTensor (fun i => (T i)ᴴ) = _
    rw [rowTensor_mul]
    have hT (i : I) : T i * (T i)ᴴ = 1 := mul_eq_one_comm.mp (mbqcGateTPower_isometry _)
    simp only [hT,rowTensor_one]
  have hKeep : U * liveReference (I → Bool) Ω * Uᴴ = liveReference (I → Bool) Ω :=
    liveReference_unitary V hV Ω
  let B (a : Path P start count) := adaptivePathKraus P next start count a past
  have hTerm (a : Path P start count) :
      (∑ z : Drop e → Bool, refMass (liveReference (A → Bool) Ω) (mbqcOriginalTerminalSelectedOperator e τ (K a) f z)) =
        refMass (liveReference (I → Bool) Ω) (B a * G) := by
    rw [mbqcOriginalTerminalSelectedOperator_reference]
    change refMass _ ((B a * G) * U) = _
    simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [show U * (liveReference (I → Bool) Ω * (Uᴴ * (Gᴴ * (B a)ᴴ))) =
      (U * liveReference (I → Bool) Ω * Uᴴ) * (Gᴴ * (B a)ᴴ) by simp only [Matrix.mul_assoc],hKeep]
  simp only [hTerm]
  exact leftResponse_reference (liveReference (I → Bool) Ω) G B (adaptivePathKraus_gram P next start count past)

end

end QSampVerif
