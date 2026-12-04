import Theorems.Lem_QSampVerif_NativeSourceSelectedWordDyad
import Theorems.Lem_QSampVerif_NativeSourceLabelEnsemble
import Theorems.Lem_QSampVerif_NativeSourceOrdinaryLoggedCalls

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeSourceSelectedFirstKet nativeSourceRetainedWordKet nativeMarkedSecondLinear

/-- The selected word's actual retained kets are co-indexed with
the encrypted first reply and its recorded reconstructed label. -/
noncomputable def nativeSourceSelectedWordBranches {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (q : Question 9)
    (word : Layered (regularTagWidth (nativeSourceWidth n k)))
    (ψ : QState (nativeSourceWidth n k)) :
    NativeSourceReservedBranches (nativeSourceWidth n k) (SourceRecord S κ L first × Qubits 9) where
  record r :=
    let p := nativeSourceOriginalPacket S κ L first q r.1
    (p.1,p.2,r.2)
  state r := nativeSourceSelectedFirstKet S κ L first next anchor q word r.1 r.2 ψ

/-- The actual selected source operators expand to their original
raw records and final verifier label density. -/
theorem nativeSourceSelectedWord_labelPaths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (q : Question 9) (axes : SourceAxisRequest)
    (word : PublicSourceResidualWord) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := word.circuit (nativeSourceWidth n k) axes
    let T := nativeSourceSelectedWordBranches k S κ L first next anchor q w ψ
    let K := nativeSourceWordKetStep k S κ L first next anchor axes word q
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      T.density Finset.univ next anchor (nativeSourceLabels history) := by
  intro w T K
  have hFirst : K (Finsupp.single (history,ψ) 1) = T.paths k Finset.univ history := by
    unfold NativeSourceReservedBranches.paths
    rw [Fintype.sum_prod_type]
    simp only [K,nativeSourceWordKetStep,Finsupp.linearCombination_single,one_smul,T,
      nativeSourceSelectedWordBranches,w,nativeSourceSelectedFirstKet]
  exact (congrArg (fun x => nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor x)) hFirst).trans
    (T.read_paths k Finset.univ next anchor history)

end QSampVerif.HNTest.NativeLabel
