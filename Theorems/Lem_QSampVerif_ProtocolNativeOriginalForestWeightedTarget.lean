import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTerminalRow
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestTargetPads
import Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetCleanRows

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection FourRosterReplay CCZGlobalPreparationLayout
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Selectors (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C → Pad (Positions (V lam C))
private abbrev Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (past : ℕ) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam past : ℕ} {C : TargetCircuit}

/-- The clean live forest and the untouched retired physical factors
at a completed original verifier boundary. -/
structure OriginalForestCleanPreparedState
    (A : Boundary Vfy beforeCCZ Pprep split tracks lam C past) (hDepth : 0 < D lam C) where
  fault : Roots A.run → Fin (14^D lam C) → Bool
  clear : Roots A.run → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ
  low : ∀ j, (Finset.univ.filter (fun l => fault j l = true)).card < 2^D lam C
  clean : A.run.OriginalCCZForestClearInvariant fault A.run.nodes clear
  retired : Roots A.run → QState (Pprep lam C).n
  blank : QState (Pprep lam C).n
  retiredSupport : ∀ j, (A.run.originalCCZReplayBlock A.layout A.jobs j).TreeResidueSupported (A.member j)
    (A.run.originalCCZTreePrefix A.run.nodes j) (retired j)
  blankSupport : SupportedAwayFrom (Set.range (A.run.originalCCZForestPlaceOn
    (A.run.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed)
    (A.run.originalCCZForestSlots lam C A.run.nodes A.member))) blank

/-- The retained live target resources on the original forest's actual
physical wires, with the same retired factors as its normalized reference. -/
def OriginalForestCleanPreparedState.ket
    {A : Boundary Vfy beforeCCZ Pprep split tracks lam C past} {hDepth : 0 < D lam C}
    (F : OriginalForestCleanPreparedState A hDepth) (slots : Slots lam C) (fresh : Fresh lam C) : QState (Pprep lam C).n :=
  A.run.originalCCZForestPureKet A.layout A.jobs A.run.nodes A.member
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots F.clear (A.physicalPad fresh)
    A.layout.originalTargetCCZOrder (targetOriginalFreshPacketPlacement A.layout A.run A.jobs A.roster hDepth A.seed)
    F.retired F.blank

/-- The original retained exterior as a function on ambient bits. -/
def OriginalForestCleanPreparedState.exterior
    {A : Boundary Vfy beforeCCZ Pprep split tracks lam C past} {hDepth : 0 < D lam C}
    (F : OriginalForestCleanPreparedState A hDepth) : QState (Pprep lam C).n :=
  fun x => (∏ j, F.retired j x) * F.blank x

/-- On a fixed visible clean-forest cell, the exact independent
original code, target order, and terminal pad average has the literal
clean target law and its quantitative first-high exception. A code
with zero entering weight requires no admitted verifier realization. -/
theorem protocolNativeOriginalForestWeightedTarget_decompose
    {prior : ClassicalVerifier} {bank context seed retained offset : Str → Str}
    (P : Prover) (hOut : C.outW.Nodup) (hContext : TargetFrontContextSpec prior.rounds bank context)
    (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (hJobs : R.jobs = Jobs lam C)
    (member : Roots R → CCZPublicMembers (D lam C)) (hDepth : 0 < D lam C) (slots : Slots lam C)
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (chart : TargetSelectedPhysicalInput (V lam C) lam C (Pprep lam C).n)
    (K : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (χ : QState (Pprep lam C).n)
    (aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C))))
    (common : Transcript) (w : Equiv.Perm (Positions (V lam C)) → ℝ)
    (hPos : ∀ π, 0 ≤ w π) (hUnit : ∀ π, w π ≤ 1) :
    let x := commonInput lam C
    let cap := Vfy.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let v := V lam C
    let d := D lam C
    let st := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let S := TargetPhysicalSecrets v lam C
    let Live := R.originalCCZForestSlots lam C R.nodes member
    let E := R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member
    let η := targetOriginalAmbientExterior chart χ
    let G := K * targetOriginalInitialPlacement chart hOut split tracks η
    let budget := refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) G
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    offset x = unary (offset x).length →
    ∀ (tape : S → Str) (past : S → Transcript) (input : S → QState P.n),
      (∀ k : S, w k.1 ≠ 0 →
        ∃ L : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x st g r split tracks lam C,
          let p : Live → Pad (Positions v) := E.symm k.2.2
          let A := L.witness p
          let fresh := L.fresh p
          let orders (i : TargetCCZIndex lam C) (a : Fin 3) := k.2.1 (i,a)
          ProtocolOriginalForestTargetData prior bank retained offset place orders slots A fresh ∧
          A.run.π = k.1 ∧ tape k = A.tape ∧ past k = A.prior ∧
          A.layout.selectedPhysicalInput A.run A.jobs hDepth A.seed = chart ∧
          ∃ F : OriginalForestCleanPreparedState A hDepth,
            input k = K *ᵥ F.ket slots fresh ∧ F.exterior = χ) →
      let born (k : S) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (Vfy.next (Vfy.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := Vfy.output (Vfy.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) ((w k.1 : ℂ) • amplitudeDensity (input k)) (List.ofFn z)).re
      let average (z : Qubits C.outW.length) := ∑ k : S, (Fintype.card S : ℝ)⁻¹ * born k z
      ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ average z = q * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x cap start count v d st g r S Live E η G budget hCommon hCount hWidths hOffset tape past input hRows born average
  let W (k : S) (hw : w k.1 ≠ 0) := (hRows k hw).choose
  let pad (k : S) : Live → Pad (Positions v) := E.symm k.2.2
  let A (k : S) (hw : w k.1 ≠ 0) := (W k hw).witness (pad k)
  let fresh (k : S) (hw : w k.1 ≠ 0) := (W k hw).fresh (pad k)
  let order (k : S) (i : TargetCCZIndex lam C) (a : Fin 3) := k.2.1 (i,a)
  have data (k : S) (hw : w k.1 ≠ 0) :
      ProtocolOriginalForestTargetData prior bank retained offset place (order k) slots (A k hw) (fresh k hw) :=
    (hRows k hw).choose_spec.1
  have code (k : S) (hw : w k.1 ≠ 0) : (A k hw).run.π = k.1 := (hRows k hw).choose_spec.2.1
  have tapeEq (k : S) (hw : w k.1 ≠ 0) : tape k = (A k hw).tape := (hRows k hw).choose_spec.2.2.1
  have pastEq (k : S) (hw : w k.1 ≠ 0) : past k = (A k hw).prior := (hRows k hw).choose_spec.2.2.2.1
  have chartEq (k : S) (hw : w k.1 ≠ 0) :
      (A k hw).layout.selectedPhysicalInput (A k hw).run (A k hw).jobs hDepth (A k hw).seed = chart := (hRows k hw).choose_spec.2.2.2.2.1
  let hState (k : S) (hw : w k.1 ≠ 0) := (hRows k hw).choose_spec.2.2.2.2.2
  let F (k : S) (hw : w k.1 ≠ 0) := (hState k hw).choose
  have hLast (k : S) (hw : w k.1 ≠ 0) : R.nodes = (A k hw).run.nodes :=
    congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes d) (hJobs.trans (A k hw).jobs.symm)
  let outputRow (k : S) (hw : w k.1 ≠ 0) := protocolOriginalForestTargetData_terminalRow hOut hContext hSeed
    place (order k) slots (A k hw) (fresh k hw) (data k hw) (hLast k hw) hDepth
  let init (k : S) (hw : w k.1 ≠ 0) := (outputRow k hw).2.choose
  have keyEq (k : S) (hw : w k.1 ≠ 0) :
      (A k hw).layout.selectedPadInput (A k hw).run (A k hw).jobs hDepth (A k hw).seed (init k hw) = k.2.2 := by
    have hp := OriginalCCZPhysicalBoundaryFamily.selectedPadInput_eq_of_terminal R member (W k hw) hDepth slots
      (pad k) (init k hw) (data k hw).fresh_eq (outputRow k hw).2.choose_spec.1
    have he : R.targetOriginalCCZForestTerminalPadEquiv (W k hw).originalJobs hDepth member (pad k) = k.2.2 :=
      E.apply_symm_apply _
    exact hp.trans he
  have hTarget := protocolNativeLiteralTargetMass_decompose_weightedCleanPlaced Vfy beforeCCZ prior Pprep hContext hSeed
    split tracks hRuntime lam C hOut P common hCommon hCount hWidths chart tape past input (fun _ => K) (fun _ => η)
    aux w hPos hUnit
  have hc := hTarget (by
    intro k hw hn
    let B := A k hw
    have hV := (outputRow k hw).2.choose_spec.2.1
    refine ⟨(congrArg List.length (pastEq k hw)).trans (outputRow k hw).1,hOffset,B.layout,B.run,B.jobs,hDepth,B.seed,init k hw,
      (data k hw).view.perm,B.roster,code k hw,chartEq k hw,keyEq k hw,?_,?_⟩
    · rw [tapeEq k hw]
      funext i
      exact congrFun ((data k hw).orders_eq i.1) i.2
    · rw [tapeEq k hw,pastEq k hw]
      exact hV)
    (by
      intro k z record raw hw hGuard
      let B := A k hw
      let state := F k hw
      let targetRecord := (record.withOutput z).padRefinement k.2.1
      let oldChart := B.layout.selectedPhysicalInput B.run B.jobs hDepth B.seed
      let oldKey := B.layout.selectedPadInput B.run B.jobs hDepth B.seed (init k hw)
      let oldExterior (x : Qubits (Pprep lam C).n) := (∏ j, state.retired j x) * state.blank x
      let outer (c : TargetSelectedPhysicalInput v lam C (Pprep lam C).n) (f : QState (Pprep lam C).n) :=
        K * targetOriginalInitialPlacement c hOut split tracks (targetOriginalAmbientExterior c f)
      let column (π : Equiv.Perm (Positions v)) (key : TargetPhysicalPadInput v lam C) :=
        key.initialCipherColumn hOut π split tracks targetRecord 1 (fun _ : Unit => 1)
      let adapted := targetOriginalInitialPlacement chart hOut split tracks η *ᵥ
        k.2.2.initialCipherColumn hOut k.1 split tracks targetRecord 1 (fun _ : Unit => 1)
      refine ⟨adapted,?_,rfl⟩
      have hd : amplitudeDensity (K *ᵥ state.ket slots (fresh k hw)) =
          amplitudeDensity (outer oldChart oldExterior *ᵥ column B.run.π oldKey) :=
        ((outputRow k hw).2.choose_spec.2.2 state.fault state.clear state.low state.clean
          state.retired state.blank state.retiredSupport state.blankSupport (record.withOutput z) P.n K).1
      have hInput : input k = K *ᵥ state.ket slots (fresh k hw) := (hState k hw).choose_spec.1
      have hExt : oldExterior = χ := (hState k hw).choose_spec.2
      have hOuter : outer oldChart oldExterior = outer chart χ := congrArg₂ outer (chartEq k hw) hExt
      have hColumn : column B.run.π oldKey = column k.1 k.2.2 := congrArg₂ column (code k hw) (keyEq k hw)
      change amplitudeDensity (input k) = amplitudeDensity (K *ᵥ adapted)
      rw [hInput,Matrix.mulVec_mulVec]
      exact hd.trans (congrArg₂ (fun M u => amplitudeDensity (M *ᵥ u)) hOuter hColumn))
  obtain ⟨q,hq,high,hHigh,hBound⟩ := hc
  refine ⟨q,hq,high,hHigh,?_⟩
  dsimp only at hBound
  have hBudget : (Fintype.card (Selectors lam C) : ℝ)⁻¹ * (∑ _ : Selectors lam C, budget) = budget := by
    have hn : (Fintype.card (Selectors lam C) : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  exact hBound.trans (congrArg (fun m : ℝ => (2/3 : ℝ)^(3^v)*m) hBudget).le

end

end QSampVerif.HNTest.NativeMeasurement
