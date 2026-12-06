import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZAuxPadRecords

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9700
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical BigOperators

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadPair (v : ℕ) := Report v × Report v
private abbrev Internal (v depth lam : ℕ) (C : TargetCircuit) := TargetOriginalFourInternalPackets v depth lam C → PadPair v

/-- The part of the original retained Four key used by the target, indexed by its actual prepared packets. -/
abbrev TargetOriginalFourPadBanks (v lam : ℕ) (C : TargetCircuit) :=
  (((Fin (Width lam C) → PadPair v) × (TargetHadamardIndex lam C → PadPair v × PadPair v)) ×
    (TargetCCZIndex lam C × TargetCCZAuxPacket → PadPair v))

noncomputable instance (v lam : ℕ) (C : TargetCircuit) : Fintype (TargetOriginalFourPadBanks v lam C) := by
  classical
  letI : Fintype (Fin (Width lam C) → PadPair v) := Pi.instFintype
  letI : Fintype (TargetHadamardIndex lam C → PadPair v × PadPair v) := Pi.instFintype
  letI : Fintype (TargetCCZIndex lam C × TargetCCZAuxPacket → PadPair v) := Pi.instFintype
  exact instFintypeProd _ _

/-- Separate the target's fresh original pads from the keys retained for the intervening CCZ distillation. -/
def targetOriginalFourPadBanksEquiv (v depth lam : ℕ) (C : TargetCircuit) :
    TargetOriginalFourRootPads v lam C ≃ (TargetOriginalFourPadBanks v lam C × Internal v depth lam C) :=
  (targetOriginalFourCompletePadSplit v depth lam C).trans (Equiv.prodAssoc _ _ _).symm

/-- Add the original live magic-root keys to the fresh target pad table. -/
def TargetOriginalFourPadBanks.targetInput {v lam : ℕ} {C : TargetCircuit}
    (bank : TargetOriginalFourPadBanks v lam C) (magic : TargetCCZIndex lam C → Fin 3 → PadPair v) :
    TargetPhysicalPadInput v lam C where
  initial := bank.1.1
  hadamard := bank.1.2
  ccz i := (magic i,fun p => bank.2 (i,p))

private theorem uniform_equiv_prod {A B C Y : Type} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid Y] [Module ℂ Y] (E : A ≃ B × C) (read : B → C → Y) :
    (Fintype.card A : ℂ)⁻¹ • ∑ p : A, read (E p).1 (E p).2 =
      (Fintype.card B : ℂ)⁻¹ • ∑ b : B, (Fintype.card C : ℂ)⁻¹ • ∑ c : C, read b c := by
  let observe (z : B × C) := read z.1 z.2
  have hCard := (Fintype.card_congr E).trans (Fintype.card_prod B C)
  change (Fintype.card A : ℂ)⁻¹ • (∑ p, observe (E p)) = _
  rw [E.sum_comp observe,Fintype.sum_prod_type,hCard,Nat.cast_mul,mul_comm,mul_inv_rev,← smul_smul]
  simp only [observe,Finset.smul_sum]

/-- The original uniform retained Four pad average has an independent uniform fresh target bank. -/
theorem targetOriginalFourPadBanks_average {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
    (v depth lam : ℕ) (C : TargetCircuit) (read : TargetOriginalFourPadBanks v lam C → Internal v depth lam C → Y) :
    let E := targetOriginalFourPadBanksEquiv v depth lam C
    (Fintype.card (TargetOriginalFourRootPads v lam C) : ℂ)⁻¹ •
      ∑ p : TargetOriginalFourRootPads v lam C, read (E p).1 (E p).2 =
        (Fintype.card (TargetOriginalFourPadBanks v lam C) : ℂ)⁻¹ • ∑ b : TargetOriginalFourPadBanks v lam C,
          (Fintype.card (Internal v depth lam C) : ℂ)⁻¹ • ∑ c : Internal v depth lam C, read b c :=
  uniform_equiv_prod (targetOriginalFourPadBanksEquiv v depth lam C) read

private theorem physicalPadInput_eq {v lam : ℕ} {C : TargetCircuit} {a b : TargetPhysicalPadInput v lam C}
    (hZero : a.initial = b.initial) (hH : a.hadamard = b.hadamard) (hCCZ : a.ccz = b.ccz) : a = b := by
  cases a
  cases b
  cases hZero
  cases hH
  cases hCCZ
  rfl

/-- At an accepted original handoff, completing the fresh physical keys with the actual live Section 10
root keys yields the same literal target pad input. -/
theorem TargetAcceptedLayout.actualFourPadBanks_targetInput
    {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (run : NativeCCZRun v depth ambient) (hJobs : run.jobs = protocolPreparationJobs lam C)
    (hRoster : run.roster = B.roster) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
    (initial : RegisterKeys v (Width lam C)) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    let selected := B.selectedPadInput run hJobs hDepth state initial
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
    ((targetOriginalFourPadBanksEquiv v depth lam C F.originalRosterKeyTape.1).1).targetInput
      (fun i => (selected.ccz i).1) = selected := by
  intro F plans selected hInitial
  let keys := F.originalRosterKeyTape.1
  let bank := (targetOriginalFourPadBanksEquiv v depth lam C keys).1
  let actual := bank.targetInput (fun i => (selected.ccz i).1)
  have h := B.actualFourRootPadSplit_selectedInput hSlots run hJobs hDepth state initial hInitial
  rcases h with ⟨hZero,hH⟩
  have hAux : actual.ccz = selected.ccz := by
    funext i
    refine Prod.ext rfl (funext fun p => ?_)
    exact B.actualFourCompletePadSplit_cczAux hSlots run hJobs hRoster hDepth state initial i p
  exact physicalPadInput_eq (a := actual) (b := selected) hZero hH hAux

end
end QSampVerif
