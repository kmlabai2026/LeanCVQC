import Theorems.Lem_QSampVerif_ProtocolTargetCCZAuxCipherProduct
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalReadBasis
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadInput
import Theorems.Lem_QSampVerif_ProtocolTargetFrozenResources

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private theorem targetFreshCipher_reindex {A B : Type*} [Fintype A] [Fintype B]
    (E : A ≃ B) (old : Matrix A A ℂ) (new : Matrix B B ℂ) (clear : A → ℂ) (φ : B → ℂ)
    (hMatrix : old.submatrix E.symm E.symm = new) (hClear : clear = φ ∘ E) (x : A) :
    (old *ᵥ clear) x = (new *ᵥ φ) (E x) := by
  have h := congrFun (Matrix.submatrix_mulVec_equiv old φ E.symm E.symm) (E x)
  rw [hMatrix] at h
  change (new *ᵥ φ) (E x) = (old *ᵥ (φ ∘ E)) (E.symm (E x)) at h
  rw [E.symm_apply_apply,← hClear] at h
  exact h.symm

/-- The actual original unopened gate input is exactly the clear
resource column with the original retained H or CCZ keys in its
physical packet positions. -/
theorem targetPhysicalFreshCipher_fromAccepted {ambient lam : ℕ} {C : TargetCircuit}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C)) (resource : QState ambient) (support : Set (Fin ambient)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let s := targetGatePadStateAt R.π split tracks b (keys.tape R.π split tracks b) i.val i.isLt.le
      let order (j : ℕ) := if hj : j < Last lam C then b.order ⟨j,hj⟩ else fun _ => false
      TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) resource support →
      ∀ x : Qubits ambient,
        (targetGateFreshPad R.π split tracks b i (s.openFuture i).1 *ᵥ targetClearGateFresh v lam C order i)
          (targetPhysicalFreshRead input i x) = resource x := by
  intro μ v depth B R hJobs hDepth state initial resource support input keys s order hResource x
  let pad := (s.openFuture i).1
  let clear := targetClearGateFresh v lam C order i
  let row := targetPhysicalFreshRead input i x
  have hOrder : order i = b.order i := dif_pos i.isLt
  rcases hResource with ⟨q,hGate,pads,hSupport,hResource,hPads⟩ | ⟨op,hGate,bank,hResource,hSupport⟩
  · let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
    let pair := keys.hadamard j
    let E := Equiv.cast (targetGateFresh_hadamard v i q hGate)
    let φ (a : BellRecord v) := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2
    have hPad : cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard R.π split tracks b i q hGate)) pad = pair :=
      keys.tape_hadamard R.π split tracks b i q hGate
    have hM := targetGateFreshPad_hadamard R.π split tracks b i q hGate pad
    dsimp only at hM
    rw [hPad] at hM
    have hMove := targetFreshCipher_reindex E (targetGateFreshPad R.π split tracks b i pad)
      (packetPairPadMatrix v R.π (padComponents _ pair.1) (padComponents _ pair.2)) clear φ hM
      (funext (targetClearGateFresh_hadamard order i q hGate)) row
    let place := (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place
    have hRead : E row = ((ambientPacketBasis place x).1 0,(ambientPacketBasis place x).1 1) := by
      have h := targetPhysicalFreshRead_hadamard input i x q hGate
      change E row = _ at h
      rw [h]
      have hPlace : input.hadamard j = place := B.selectedPhysicalInput_hadamard R hJobs hDepth state i q hGate
      apply Prod.ext
      · funext p
        exact (congrArg (packetBit ∘ x) (congrFun hPlace (0,finProdFinEquiv p))).trans
          (ambientPacketBasis_used place x 0 p).symm
      · funext p
        exact (congrArg (packetBit ∘ x) (congrFun hPlace (1,finProdFinEquiv p))).trans
          (ambientPacketBasis_used place x 1 p).symm
    obtain ⟨L,_,_,_,hRoster,_⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
      lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
    have hKeys := B.selectedPadInput_hadamard R hJobs hDepth state initial j L hRoster
    have hFirst : padComponents _ pair.1 = pads 0 := hKeys.1.trans (hPads L hRoster 0).symm
    have hLast : padComponents _ pair.2 = pads 1 := hKeys.2.trans (hPads L hRoster 1).symm
    refine hMove.trans ((targetHadamardFreshPad_originalColumn R.π _ _ (E row)).trans ?_)
    rw [hFirst,hLast,hRead]
    exact (hResource x).symm
  · let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
    let a := op 0
    let d := op 1
    let e := op 2
    let fresh := keys.ccz j
    let E := Equiv.cast (targetGateFresh_ccz v i a d e hGate)
    have hOp : (![a,d,e] : Fin 3 → Fin (Width lam C)) = op := by funext r; fin_cases r <;> rfl
    have hPad : cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz R.π split tracks b i op hGate)) pad = fresh := by
      have h := keys.tape_ccz R.π split tracks b j a d e hGate
      have hc (u w : Fin 3 → Fin (Width lam C)) (hu : (compiledTargetWord lam C)[i] = .ccz (u 0) (u 1) (u 2))
          (hw : (compiledTargetWord lam C)[i] = .ccz (w 0) (w 1) (w 2)) (e : u = w) :
          cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz R.π split tracks b i u hu)) pad =
          cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz R.π split tracks b i w hw)) pad := by
        cases e
        rfl
      exact (hc ![a,d,e] op hGate hGate hOp).symm.trans h
    have hM := targetGateFreshPad_ccz R.π split tracks b i op hGate pad
    dsimp only at hM
    rw [hPad] at hM
    have hCipher : clear = targetClearCCZFresh (b.order i) ∘ E := by
      funext x
      have h := targetClearGateFresh_ccz order i a d e hGate x
      rw [hOrder] at h
      exact h
    have hMove := targetFreshCipher_reindex E (targetGateFreshPad R.π split tracks b i pad) (targetCCZGateFreshPad R.π fresh)
      clear (targetClearCCZFresh (b.order i)) hM hCipher row
    let k := targetCCZRootOrdinal lam C i.val
    let hk := (List.getElem?_eq_some_iff.mp (hJobs.symm ▸ targetCCZRootIndex_at j)).choose
    let root := R.rootAt ⟨k,hk⟩
    let P := root.layout
    let rootPlace := targetCCZRootPlacement P hDepth (k*cczDistillationNodes depth) state
    let auxKey (r : TargetCCZAuxPacket) :=
      let origin := bank.keyOrigin r
      nativePreparedPacketKeys origin.kind v origin.bank origin.first origin.height origin.row
    have hRead := targetPhysicalFreshRead_ccz input i x a d e hGate
    have hPlaces := B.selectedPhysicalInput_ccz R hJobs hDepth state j
    change input.root j = rootPlace ∧ input.auxiliary j = P.targetUseFreshPlacement at hPlaces
    have hRootRead : (E row).1 = (ambientPacketBasis rootPlace x).1 := by
      have h : E row = _ := hRead
      rw [h]
      funext i r
      rw [ambientPacketBasis_used]
      exact congrArg (packetBit ∘ x) (congrFun hPlaces.1 (i,finProdFinEquiv r))
    have hAuxRead : (E row).2 = fun r (w : Positions v) => packetBit (x (P.targetUseFreshPlacement (r,finProdFinEquiv w))) := by
      have h : E row = _ := hRead
      rw [h]
      funext i r
      exact congrArg (packetBit ∘ x) (congrFun hPlaces.2 (i,finProdFinEquiv r))
    have hPads := B.selectedPadInput_ccz R hJobs hDepth state initial j
    have hRootPad : padComponents _ ∘ fresh.1 =
        state.live rootPlace (targetCCZRootOrigin P hDepth (k*cczDistillationNodes depth) state root.keyDigits) :=
      funext fun r => (hPads.1 r).symm
    have hAuxPad : padComponents _ ∘ fresh.2 = auxKey := funext fun r => (hPads.2 bank r).symm
    refine hMove.trans ((targetCCZGateFreshPad_originalColumn R.π fresh (b.order i) (E row)).trans ?_)
    rw [hRootRead,hAuxRead,hRootPad,hAuxPad,hResource]
    rfl

end QSampVerif
