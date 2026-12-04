import Theorems.Lem_QSampVerif_ProtocolFourLiteralAcceptance
import Theorems.Lem_QSampVerif_ProtocolFourTerminalRoster
import Theorems.Lem_QSampVerif_ProtocolPreparedBinaryGadget
import Theorems.Lem_QSampVerif_NativePacketPauliPathHistory
import Theorems.Lem_QSampVerif_CCZPhysicalGateInstruments

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer NativeProgramEncoding
open Distillation NativeFixedTranscript CCZInjection QSampVerif.NativeEvalProgram TrapCode TriorthogonalCCZ GardenHose PauliBinary
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2

namespace FourRosterReplay

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private theorem gadgetLeaves_first (i : Fin (gadgetTerminalJobIndices jobs).length) :
    (R.gadgetLeaves i).first =
      ((jobs.take (gadgetTerminalJobIndices jobs)[i]).map fun k => k.copies depth).sum := by
  have castFirst {a b : PreparationTreeKind} {plans : List MBQCCopyPlan} (h : a = b)
      (L : PreparationLeafPlacement a v base ambient sourceRounds plans) :
      (h ▸ L : PreparationLeafPlacement b v base ambient sourceRounds plans).first = L.first := by
    cases h
    rfl
  unfold gadgetLeaves preparationRosterGadgetPlacement
  rw [castFirst]
  exact preparationRevealCopyOffset_eq v depth bits π jobs tapes R.rows _

/-- The original CNOT decoration uses the same physical root on two
private tapes that disclosed the same ordered selected copies. -/
theorem gadgetPlace_of_publicSelection
    (R' : FourRosterReplay v depth bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (i : Fin (gadgetTerminalJobIndices jobs).length)
    (hSelected : (R.gadgetLeaves i).selected = (R'.gadgetLeaves i).selected) :
    R.gadgetPlace i = R'.gadgetPlace i := by
  have hGeometry := (preparationRosterPlans_geometry v depth bits π jobs tapes R.rows).trans
    (preparationRosterPlans_geometry v depth bits π' jobs tapes' R'.rows).symm
  ext row
  change ((R.gadgetLeaves i).wire ⟨0,R.gadgetLeaves_nonempty i⟩ row).val =
    ((R'.gadgetLeaves i).wire ⟨0,R'.gadgetLeaves_nonempty i⟩ row).val
  rw [PreparationLeafPlacement.wire_publicValue,PreparationLeafPlacement.wire_publicValue,
    R.gadgetLeaves_first i,R'.gadgetLeaves_first i]
  have hLeaf := congrArg (fun l : List ℕ => l.getD 0 0) hSelected
  rw [List.getD_eq_getElem _ _ (R.gadgetLeaves_nonempty i),List.getD_eq_getElem _ _ (R'.gadgetLeaves_nonempty i)] at hLeaf
  change (R.gadgetLeaves i).selected[(⟨0,R.gadgetLeaves_nonempty i⟩ : Fin (R.gadgetLeaves i).selected.length)] =
    (R'.gadgetLeaves i).selected[(⟨0,R'.gadgetLeaves_nonempty i⟩ : Fin (R'.gadgetLeaves i).selected.length)] at hLeaf
  rw [hLeaf]
  unfold mbqcPlanVertices
  simp only [List.map_take,hGeometry]

theorem gadgetEval_of_publicSelection
    (R' : FourRosterReplay v depth bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (i : Fin (gadgetTerminalJobIndices jobs).length)
    (hSelected : (R.gadgetLeaves i).selected = (R'.gadgetLeaves i).selected) :
    gadgetTerminalEval v (R.gadgetPlace i) = gadgetTerminalEval v (R'.gadgetPlace i) :=
  congrArg (gadgetTerminalEval v) (R.gadgetPlace_of_publicSelection R' i hSelected)

end FourRosterReplay

namespace FourRosterReplay

/-- At the literal successful Four-to-gadget clock the arbitrary
prover gets the public CNOT decoration command for the disclosed
root, independently of the retained private leaf keys or order. -/
theorem literalGadgetNext_of_publicSelection {front V : ClassicalVerifier}
    {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover}
    {v depth bits base sourceRounds : ℕ} {π π' : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute V send terminalSend)
    (hFit : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit)
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (R' : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π' jobs tapes' keys')
    (tape : Str) (tr : Transcript) (i : Fin (gadgetTerminalJobIndices jobs).length)
    (hSelection : (R.gadgetLeaves i).selected = (R'.gadgetLeaves i).selected)
    (hJobs : jobs = protocolPreparationJobs lam C)
    (hClock : rounds jobs depth = protocolFourDistillationRounds lam C)
    (hg : 2*(3*7^v) ≤ protocolFourGateSlots lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    let j := rounds jobs depth+i.val
    tr.length = cut+1+j →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys →
    bounds x = tup [unary (Pprep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)] →
    (∀ r : Fin (rounds jobs depth), R.literalVerdicts (front := front) (V := V) x tr r.val = true) →
    (V.next (V.view x tape tr)).take (V.msgBound x) =
      gadgetTerminalProgram v (R'.gadgetPlace i) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) := by
  intro x cut j hLen hFront hContext hBounds hPass
  have hTotal : j < protocolFourAndGadgetRounds lam C := by
    change rounds jobs depth+i.val < protocolFourDistillationRounds lam C+(gadgetTerminalJobIndices (protocolPreparationJobs lam C)).length
    rw [← hClock,← hJobs]
    exact Nat.add_lt_add_left i.isLt _
  have h := R.literalPrefix_original hCB hState hRoute lam C tape tr j hLen hTotal.le hClock hFront hContext
  have hNext := h.2
  change V.next (V.view x tape tr) =
    (if j < protocolFourAndGadgetRounds lam C ∧ (∀ r : Fin j,
      R.literalVerdicts (front := front) (V := V) x tr r.val = true)
      then send (tup [V.view x tape tr,unary j]) else []) at hNext
  have hAll (r : Fin j) : R.literalVerdicts (front := front) (V := V) x tr r.val = true := by
    by_cases hr : r.val < rounds jobs depth
    · exact hPass ⟨r.val,hr⟩
    · unfold literalVerdicts
      rw [dif_neg (fun h => hr h.1)]
  have hDispatch : send (tup [V.view x tape tr,unary j]) = terminalSend (tup [V.view x tape tr,unary i.val]) := by
    change send (tup [V.view x tape tr,unary (rounds jobs depth+i.val)]) = _
    rw [hClock]
    exact hTerminalRoute lam C tape tr i
  rw [hNext,if_pos ⟨hTotal,hAll⟩,hDispatch,R.terminalSend_eq hTerminal x tape tr i hContext hBounds hg]
  let E := gadgetTerminalEval v (R.gadgetPlace i)
  have hCap := hFit.takeProgram lam C E (le_rfl : E.N ≤ (Pprep lam C).n)
  exact hCap.trans (congrArg (fun site => gadgetTerminalProgram v site (protocolFourGateSlots lam C) (protocolFourReportSlots lam C))
    (R.gadgetPlace_of_publicSelection R' i hSelection))

end FourRosterReplay

/-- Factor the literal arbitrary response to the public decoration as
one ciphertext operator followed by the updated resource pad on the
same carried root and reference. The rectangular operator includes
every joint earlier prover operation. -/
theorem nativeGadgetTerminalResponse_factor {ambient v : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (s : RoundStep ambient) (msg : Str) (raw : Qubits s.outW.length)
    (G : Matrix (Qubits ambient) (Word (PreparationTreeKind.cnotPair.resourceRows v) × R) ℂ)
    (pad : Word (PreparationTreeKind.cnotPair.resourceRows v) × Word (PreparationTreeKind.cnotPair.resourceRows v))
    (ψ : Word (PreparationTreeKind.cnotPair.resourceRows v) × R → ℂ) :
    let CNOT := gadgetTerminalLayer v
    let U := CNOT.matrix R
    let K := answerOperator s msg raw
    K *ᵥ (G *ᵥ rootPad pad ψ) =
      (K * G * Uᴴ) *ᵥ rootPad (CNOT.padUpdate pad) (U *ᵥ ψ) := by
  intro CNOT U K
  have hUpdate : U *ᵥ rootPad pad ψ = rootPad (CNOT.padUpdate pad) (U *ᵥ ψ) := CNOT.matrix_rootPad pad ψ
  have hMatrix : K * G * Uᴴ * U = K * G := by
    rw [Matrix.mul_assoc (K * G),CNOT.matrix_isometry,Matrix.mul_one]
  calc
    _ = (K * G) *ᵥ rootPad pad ψ := Matrix.mulVec_mulVec (rootPad pad ψ) K G
    _ = _ := by rw [← hUpdate,Matrix.mulVec_mulVec,hMatrix]

private theorem nativeCNOTLayer_padded_column {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (L : CNOTLayer n) (p : Word n × Word n) (φ : Word n → ℂ) (ξ : R → ℂ)
    (x : Word n) (r : R) :
    let ψ (s : Word n × R) := φ s.1 * ξ s.2
    rootPad (L.padUpdate p) (L.matrix R *ᵥ ψ) (x,r) =
      (wordPadMatrix p *ᵥ φ) (L.pullback x) * ξ r := by
  intro ψ
  rw [← L.matrix_rootPad,CNOTLayer.matrix,Matrix.permMatrix_mulVec,wordPadMatrix_apply]
  change PauliBinary.sign (p.2 ⬝ᵥ (L.pullback x+p.1)) * (φ (L.pullback x+p.1) * ξ r) = _
  rw [mul_assoc]

/-- The clear decorated root on the surviving word is exactly the two
original routed member columns with their updated pads. Every outside
reference amplitude remains on its original coordinate. -/
theorem nativeGadgetTerminalRoot_column {v : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : Word (PreparationTreeKind.cnotPair.resourceRows v) × Word (PreparationTreeKind.cnotPair.resourceRows v))
    (ξ : R → ℂ) (x : Word (PreparationTreeKind.cnotPair.resourceRows v)) (r : R) :
    let CNOT := gadgetTerminalLayer v
    let U := CNOT.matrix R
    let ψ (s : Word (PreparationTreeKind.cnotPair.resourceRows v) × R) :=
      PreparationTreeKind.cnotPair.plainResourceColumn v order π s.1 * ξ s.2
    let final := gadgetTerminalPacketKeys (PreparationTreeKind.cnotPair.binaryResourcePads v p)
    rootPad (CNOT.padUpdate p) (U *ᵥ ψ) (x,r) =
      (∏ m : Bool, indexedCipherColumn (PreparationTreeKind.reportPerm v π)
        (fun e : GadgetMemberEndpoint 2 => final (PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2)))
        (decoratedRoutedMember (m ^^ order) 0 1)
        (fun e q => packetBit ((bitsEquiv _ x) (gadgetTerminalLayout v (((m,e.1),e.2),finProdFinEquiv q))))) * ξ r := by
  intro CNOT U ψ final
  refine (nativeCNOTLayer_padded_column CNOT p (PreparationTreeKind.cnotPair.plainResourceColumn v order π) ξ x r).trans ?_
  exact congrArg (· * ξ r) (PreparationTreeKind.wordPad_plainResourceColumn_decoratedPair v order π p x)

/-- The actual native decoration reply acts on arbitrary signed input
dyads by the same updated root chart on both arms. -/
theorem nativeGadgetTerminalResponse_dyad {v : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (P : Prover) (j : ℕ) (actual publicMsg : Str) (hCommand : actual = publicMsg)
    (raw : Qubits (nativePacketProverStep P j).outW.length)
    (G H : Matrix (Qubits P.n) (Word (PreparationTreeKind.cnotPair.resourceRows v) × R) ℂ)
    (p : Word (PreparationTreeKind.cnotPair.resourceRows v) × Word (PreparationTreeKind.cnotPair.resourceRows v))
    (ψ φ : Word (PreparationTreeKind.cnotPair.resourceRows v) × R → ℂ) :
    let s := nativePacketProverStep P j
    let K := answerOperator s actual raw
    let U := (gadgetTerminalLayer v).matrix R
    let L := answerOperator s publicMsg raw
    let update (w : Word (PreparationTreeKind.cnotPair.resourceRows v) × R → ℂ) :=
      rootPad ((gadgetTerminalLayer v).padUpdate p) (U *ᵥ w)
    K * Matrix.vecMulVec (G *ᵥ rootPad p ψ) (star (H *ᵥ rootPad p φ)) * Kᴴ =
      Matrix.vecMulVec ((L * G * Uᴴ) *ᵥ update ψ) (star ((L * H * Uᴴ) *ᵥ update φ)) := by
  subst actual
  intro s K U L update
  have h := physicalConjugation_dyad K (G *ᵥ rootPad p ψ) (H *ᵥ rootPad p φ)
  refine h.trans ?_
  exact congrArg₂ Matrix.vecMulVec (nativeGadgetTerminalResponse_factor s publicMsg raw G p ψ)
    (congrArg star (nativeGadgetTerminalResponse_factor s publicMsg raw H p φ))


/-- Summing all complete original replies preserves the common
ciphertext mass after transporting the same reference through the
publicMsg CNOT layer. -/
theorem nativeGadgetTerminalResponse_reference {ambient v : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (s : RoundStep ambient) (msg : Str)
    (G : Matrix (Qubits ambient) (Word (PreparationTreeKind.cnotPair.resourceRows v) × R) ℂ)
    (Ω : Matrix (Word (PreparationTreeKind.cnotPair.resourceRows v) × R)
      (Word (PreparationTreeKind.cnotPair.resourceRows v) × R) ℂ) :
    let U := (gadgetTerminalLayer v).matrix R
    (∑ raw : Qubits s.outW.length, refMass Ω (answerOperator s msg raw * G * Uᴴ)) =
      refMass (Uᴴ * Ω * U) G := by
  intro U
  let K := answerOperator s msg
  let T := G * (Uᴴ * Ω * U) * Gᴴ
  have h (r : Qubits s.outW.length) : refMass Ω (K r * G * Uᴴ) = ((K r)ᴴ * K r * T).trace.re := by
    have hTrace := congrArg Complex.re (Matrix.trace_mul_comm (K r * T) (K r)ᴴ)
    simpa only [T,refMass,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using hTrace
  change (∑ r : Qubits s.outW.length, refMass Ω (K r * G * Uᴴ)) = _
  simp only [h]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,show (∑ r, (K r)ᴴ * K r) = 1 from answerOperator_gram s msg,
    Matrix.one_mul]
  rfl


end QSampVerif.HNTest.NativeMeasurement
