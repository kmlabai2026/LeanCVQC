import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptivePlacedReference

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Check (v : ℕ) := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)
private abbrev Fresh (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11
private abbrev Cuts := 14*10
private abbrev Wire (v : ℕ) := Fin (3*7^v)
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Wire v ↪ Fin ambient
attribute [local irreducible] originalNodeAdaptiveUseReferenceSum originalNodeUseTerminalOuter
  originalNodeAdaptiveTailBudget originalNodeAdaptivePlacedTailCharge originalNodeParentReferenceEquiv originalNodeLoadedInputBasis
  originalCCZOutsideReferenceChart ambientPacketBasis refMass liveReference Matrix.submatrix

set_option maxRecDepth 12500 in
/-- The complete original 154-round ciphertext instrument transports
the reference of the full incoming physical forest to the sum of all
placed outgoing branch references. Other trees, original future pads
and the unmeasured coherent exterior are all carried in those charges. -/
theorem originalNodeAdaptivePlacedReference_total {n roles outside later : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (all : Placed v roles ambient) (outsideWires : Placed v outside ambient) (advance : Placed v later ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range outsideWires))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range outsideWires)
    (hNext : Set.range advance = Set.range (P.originalNodeDecoderActivePlace node member) ∪ Set.range outsideWires)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range advance)
    (ξ : AmbientPacketReference all → ℂ) (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let Ω := (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix (ambientPacketBasis all) (ambientPacketBasis all)
    P.originalNodeAdaptiveUseReferenceSum node member split tr cap step next initial G
      (fun history records K => P.originalNodeAdaptivePlacedTailCharge node member split tr cap step next history records K
        all advance ξ) = refMass Ω G := by
  intro Ω
  let X := originalCCZPlacedOutsideReference (P.fullBankPlace node member) outsideWires all ξ
  let Ω₀ := liveReference (Alt v) X
  let sum := P.originalNodeAdaptiveUseReferenceSum node member split tr cap step next initial G
  let E := P.originalNodeParentReferenceEquiv node member split tr
  let L := P.originalNodeLoadedFreshBasis node member
  let B := P.originalNodeLoadedInputBasis node member split tr
  let W := P.originalNodeEncoderMatrix node
  let ρ₀ := (liveReference (Check v × Fresh v) Ω₀).submatrix L L
  let ρ := (liveReference (NativeUseLayerLive v split tr 0) ρ₀).submatrix B B
  let F := P.fullNodeBankBasis node member
  let out (history : Transcript) (records : Fin 14 → UseBankReports v)
      (K : Matrix (Qubits n) (NativeUseLayerRegister v split tr Cuts (P.Load node member)) ℂ) :=
    P.originalNodeAdaptivePlacedTailCharge node member split tr cap step next history records K all advance ξ
  let old (history : Transcript) (records : Fin 14 → UseBankReports v)
      (K : Matrix (Qubits n) (NativeUseLayerRegister v split tr Cuts (P.Load node member)) ℂ) :=
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
    P.originalNodeAdaptiveTailBudget node member cap step next history
      (P.originalNodeUseTerminalOuter node member split tr records K)
      (liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω₀).submatrix E E))
  have hPoint : out = old := funext fun history => funext fun records => funext fun K =>
    (P.originalNodeAdaptiveTailBudget_placed node member split tr cap step next history records
      K all outsideWires advance hApart hAll hNext hRetired ξ).symm
  have hNode : sum old = refMass (Wᴴ * ρ * W) G :=
    P.originalNodeAdaptiveUseReferenceSum_eq node member split tr Ω₀ cap step next initial G
  have hBank : refMass (Wᴴ * ρ * W) G = refMass ((liveReference (NativeNodeFullBank → Report v) X).submatrix F F) G :=
    P.originalNodeAdaptiveReference_fullBankInput node member split tr X G
  have hAmbient : (liveReference (NativeNodeFullBank → Report v) X).submatrix F F = Ω := by
    have hExact := P.originalCCZFrontierReference_union node member outsideWires all hApart hAll (amplitudeDensity ξ)
    let law (D : DecidableEq NativeNodeFullBank) : Prop := by
      letI := D
      exact (liveReference (NativeNodeFullBank → Report v) X).submatrix F F = Ω
    have hClassical : law (Classical.decEq _) := hExact
    have hSame : Classical.decEq NativeNodeFullBank = (inferInstance : DecidableEq NativeNodeFullBank) :=
      Subsingleton.elim _ _
    exact Eq.mp (congrArg law hSame) hClassical
  exact (congrArg sum hPoint).trans (hNode.trans (hBank.trans (congrArg (fun M => refMass M G) hAmbient)))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
