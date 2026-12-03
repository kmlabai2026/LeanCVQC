import Theorems.Lem_QSampVerif_NativeSourceRealWindowPaths
import Theorems.Lem_QSampVerif_NativeSourcePhysicalRecordsPlacement

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- Extend every original live branch to the chosen coordinate frame. -/
noncomputable def nativeSourceKets_place {n k : ℕ} (e : Fin n ↪ Fin (nativeSourceWidth n k)) :
    NativeSourceKetHistory n 0 →ₗ[ℝ] NativeSourceKetHistory n k :=
  Finsupp.linearCombination ℝ fun p => Finsupp.single (p.1,Steane.onRegister e p.2) 1

/-- The real retained instrument on the original live coordinates.
The retained label and public ciphertext leave the quantum register. -/
noncomputable def nativeSourceCoreRetainedStep {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (axes : List NativeSourcePublicRecord → SourceAxisRequest)
    (decode : RSPFirstDecoder) : NativeSourceKetHistory n 0 →ₗ[ℝ] NativeSourceKetHistory n 0 :=
  Finsupp.linearCombination ℝ fun p => ∑ r : SourceRecord S κ L first, ∑ a : Qubits next.outW.length,
    let q := preparationQuestion 9 (axes p.1)
    let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) p.2 r
    let ψ' := response (some next) [] ψ (show Outcome (some next) from a)
    let packet := nativeSourceOriginalPacket S κ L first q r
    let label := preparationBits (oldSourceLabel S κ L first (axes p.1) decode r)
    Finsupp.single (p.1 ++ [(packet.1,tup [packet.2,List.ofFn a],label)],ψ') 1

/-- Tests and surplus preparations have precisely the original core
transition after any initialized placement of the same prover. -/
theorem nativeUnretainedKetStep_place {n k : ℕ} (e : Fin n ↪ Fin (nativeSourceWidth n k))
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (x : NativeSourceKetHistory n 0) :
    nativeUnretainedKetStep k S κ L (placeSourceRound e first) (placeSourceRound e next) decode request
        (nativeSourceKets_place e x) =
      nativeSourceKets_place e (nativeUnretainedKetStep 0 S κ L first next decode request x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [nativeSourceKets_place,nativeUnretainedKetStep,Finsupp.linearCombination_single,map_smul,
      map_sum,one_smul]
    congr 1
    let E := (placeFirstRecord e S κ L (Question.frameWidth 9) first).prodCongr (placedFirstReplyEquiv next.outW e)
    let A := request p.1
    let q := A.first.fixedCode (Question.frameWidth 9)
    let branch (r : NativeUnretainedAttemptRecord S κ L (placeSourceRound e first) (placeSourceRound e next)) : NativeSourceKetHistory n k :=
      Finsupp.single (p.1 ++ [nativeUnretainedPublicRecord S κ L (placeSourceRound e first) (placeSourceRound e next) decode A r],
        response (some (placeSourceRound e next)) A.secondMessage
          (compiledCHSHFirstState S κ L (Question.frameWidth 9) (placeSourceRound e first) q (Steane.onRegister e p.2) r.1)
          (show Outcome (some (placeSourceRound e next)) from r.2)) 1
    trans (∑ r, branch (E r))
    · exact (E.sum_comp branch).symm
    apply Finset.sum_congr rfl
    intro r _
    let r' := placeFirstRecord e S κ L (Question.frameWidth 9) first r.1
    let a' := placedFirstReplyEquiv next.outW e r.2
    have hs := placedCompiledTwoReplyState_onRegister e S κ L (Question.frameWidth 9) first next q A.secondMessage p.2 r.1 r.2
    have hr := nativeUnretainedPublicRecord_place e S κ L first next decode A r
    change Finsupp.single
      (p.1 ++ [nativeUnretainedPublicRecord S κ L (placeSourceRound e first) (placeSourceRound e next) decode A (r',a')],
        response (some (placeSourceRound e next)) A.secondMessage
          (compiledCHSHFirstState S κ L (Question.frameWidth 9) (placeSourceRound e first) q (Steane.onRegister e p.2) r')
          (show Outcome (some (placeSourceRound e next)) from a')) 1 = _
    rw [hr,hs]

/-- The retained real response also reduces to the same original core.
Only the position of the untouched extraction workspace changes. -/
theorem nativeRetainedKetStep_place {n k : ℕ} (e : Fin n ↪ Fin (nativeSourceWidth n k))
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (axes : List NativeSourcePublicRecord → SourceAxisRequest) (decode : RSPFirstDecoder)
    (x : NativeSourceKetHistory n 0) :
    nativeRetainedKetStep k S κ L (placeSourceRound e first) (placeSourceRound e next) axes decode
        (nativeSourceKets_place e x) =
      nativeSourceKets_place (k := k+1) (e.trans (regularTagInputWire (nativeSourceWidth n k)))
        (nativeSourceCoreRetainedStep S κ L first next axes decode x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [nativeSourceKets_place,nativeRetainedKetStep,nativeSourceCoreRetainedStep,Finsupp.linearCombination_single,
      map_smul,map_sum,one_smul]
    congr 1
    let E := placeFirstRecord e S κ L (Question.frameWidth 9) first
    let F := placedFirstReplyEquiv next.outW e
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro r _
    let q := preparationQuestion 9 (axes p.1)
    let first' := placeSourceRound e first
    let r' := E r
    let packet' := nativeSourceOriginalPacket S κ L first' q r'
    let edge := regularTagInputWire (nativeSourceWidth n k)
    let branch (raw : Qubits (placeSourceRound e next).outW.length) : NativeSourceKetHistory n (k+1) :=
      Finsupp.single
        (p.1 ++ [(packet'.1,tup [packet'.2,List.ofFn raw],preparationBits (oldSourceLabel S κ L first' (axes p.1) decode r'))],
          Steane.onRegister edge (response (some (placeSourceRound e next)) []
            (compiledCHSHFirstState S κ L (Question.frameWidth 9) first' (q.fixedCode (Question.frameWidth 9))
              (Steane.onRegister e p.2) r')
            (show Outcome (some (placeSourceRound e next)) from raw))) 1
    trans (∑ a, branch (F a))
    · exact (F.sum_comp branch).symm
    apply Finset.sum_congr rfl
    intro a _
    let a' := F a
    have hs := placedCompiledTwoReplyState_onRegister e S κ L (Question.frameWidth 9) first next
      (q.fixedCode (Question.frameWidth 9)) [] p.2 r a
    have hr := nativeRetainedPublicRecord_place e S κ L first next (axes p.1) decode r a
    change Finsupp.single
      (p.1 ++ [(packet'.1,tup [packet'.2,List.ofFn a'],preparationBits (oldSourceLabel S κ L first' (axes p.1) decode r'))],
        Steane.onRegister edge (response (some (placeSourceRound e next)) []
          (compiledCHSHFirstState S κ L (Question.frameWidth 9) first' (q.fixedCode (Question.frameWidth 9))
            (Steane.onRegister e p.2) r')
          (show Outcome (some (placeSourceRound e next)) from a'))) 1 = _
    rw [hr,hs,Steane.onRegister_comp]

end QSampVerif.HNTest.NativeLabel
