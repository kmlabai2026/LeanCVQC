import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourLeafAverage
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPadFamily
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPublicRows
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourKeptOutput
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourUniformInput
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadProjection
import Theorems.Lem_QSampVerif_ProtocolFourOriginalGraphColumns

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open TrapCode TriorthogonalCCZ CCZInjection FourOriginalClearFrontier FourRosterReplay RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys
attribute [local irreducible] protocolPreparationJobs protocolPreparationRunTapes protocolPrivatePermutation
  fourTreeNodeOrder originalRosterSelectedGraphPadSplit originalRosterSelectedGraphSplit

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Letter := ZMod 2 × ZMod 2
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : FourJobs jobs, Fin (4^d) → Key (originalRosterWidth jobs v j)
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

private theorem originalGraphFour_reindex {A B C Y : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid Y] [Module ℂ Y] (E : A ≃ B × C)
    (hsum : ∀ f : B → C → Y, (Fintype.card A : ℂ)⁻¹ • (∑ a : A, f (E a).1 (E a).2) =
      (Fintype.card C : ℂ)⁻¹ • ∑ c : C, (Fintype.card B : ℂ)⁻¹ • ∑ b : B, f b c)
    (read : A → Y) :
    (Fintype.card A : ℂ)⁻¹ • (∑ a : A, read a) =
      (Fintype.card C : ℂ)⁻¹ • ∑ c : C, (Fintype.card B : ℂ)⁻¹ • ∑ b : B, read (E.symm (b,c)) := by
  simpa only [Prod.mk.eta,Equiv.symm_apply_apply] using hsum (fun b c => read (E.symm (b,c)))

/-- The exact positive output and reference budget of the original
Four continuation with the unopened CCZ complement retained. -/
abbrev OriginalGraphFourUniformResult
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := Jobs lam C
    let CCZ := CCZRows v d jobs
    let _Ref' := (CCZ → Bool) × Ref
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let width := originalRosterWidth jobs v
    let _pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let _Roots := ∀ j, Key (width j)
    let _D := Path P cut 1
    let _Raw := Path P start N
    let _Q := ∀ i : Fin N, Key (3*fourOriginalRosterWidth d width i.val)
    let _Leaf := Leaves jobs v d
    let Table := Rows v d jobs → Letter
    let _basis := originalRosterSelectedGraphSplit v d jobs Ref
    ∀ (_observe : Table → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ))
      (_columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
      (_fault : FourJobs jobs → Fin (4^d) → Bool)
      (_η : Ref → ℂ) (_aux : Matrix Ref Ref ℂ) (_G : Matrix (Qubits P.n) ((Rows v d jobs → Bool) × Ref) ℂ), Prop := by
  intro x μ v d jobs CCZ Ref' cut start N width pattern Roots D Raw Q Leaf Table basis observe columns fault η aux G
  exact
      let π := protocolPrivatePermutation lam C (offset x).length reference
      let tapes := protocolPreparationRunTapes lam C (offset x).length reference
      let auxAt (c : CCZ → Letter) := mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η
      let G' := G.submatrix id basis.symm
      let read (p : Table) :=
        observe p (amplitudeDensity (G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ originalRosterGraphColumnVector columns η)))
      let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (V.msgBound x)
      let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
      ∃ (css : ∀ i : FourJobs jobs, AddSubgroup (Word (width i))) (s : FourJobs jobs → ℂ)
        (F : FourOriginalRosterClear d width pattern css s 0)
        (outer : (CCZ → Letter) → D → Raw → Q →
          Matrix (Qubits P.n) (FourOriginalRosterWords d width N × Ref') ℂ)
        (weight : (CCZ → Letter) → D → Raw → Q → ℝ)
        (w : (CCZ → Letter) → Leaf → Str × Transcript) (pub : (CCZ → Letter) → Transcript → Str),
        let kept (c : CCZ → Letter) := originalGraphFourKeptOutput P front beforeCCZ V lam C
          (fun l => (w c l).1) (fun l => (w c l).2) disclosure decode css (pub c)
        let rootColumn (c : CCZ → Letter) (root : Roots) :=
          (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j) (auxAt c)
        ProtocolNativeOriginalGraphFourLiteralHistories S b front prior V Pprep suffix offset physicalBase family
          lam C P reference observe w pub ∧
        (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) ∧
        (∀ i, let j := originalRosterJobIndex jobs i
          mixedSingleWalsh (publicFrameSplit (pattern i))
            (jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) = cssAmplitudes (css i) (s i)) ∧
        (∀ (i : FourJobs jobs) (y : Fin 3 → Word (width i)),
          let j := originalRosterJobIndex jobs i
          preparationDistillationDecodedChecks jobs[j] ((secrets tapes).getD j.val false)
            (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css i) y) ∧
        (∀ i l, (F i).bad l = fault i l.val) ∧
        (∀ c a r q,
          let past := (w c (fun _ _ => 0)).2
          let disclosed := fun _ : Transcript => disclosure
          let after := adaptiveResourceHistory P disclosed cut 1 a past
          let path := originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) after r css
          let A := adaptivePathKraus P disclosed cut 1 a past
          outer c a r q = (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
            (A*G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1) ∧
        (∀ c c' a r q, outer c a r q = outer c' a r q ∧ weight c a r q = weight c' a r q) ∧
        (∀ c a r q, 0 ≤ weight c a r q ∧ weight c a r q ≤ F.weight) ∧
        (∀ c, (∑ a : D, ∑ r : Raw, ∑ q : Q, weight c a r q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root, bornWeight (outer c a r q *ᵥ rootColumn c root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity (auxAt c))) G') ∧
        (Fintype.card Table : ℂ)⁻¹ • (∑ p, read p) =
          (Fintype.card (CCZ → Letter) : ℂ)⁻¹ • ∑ c, ∑ a : D, ∑ r : Raw,
            (Fintype.card Roots : ℂ)⁻¹ • ∑ root, ∑ q : Q,
              (weight c a r q : ℂ) • kept c a r root (amplitudeDensity (outer c a r q *ᵥ rootColumn c root))

/-- The output and reference budget of a clean original Four graph
branch, with the same unopened CCZ complement at each Four pad. -/
def ProtocolNativeOriginalGraphFourUniformSpec
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := Jobs lam C
    let CCZ := CCZRows v d jobs
    let Ref' := (CCZ → Bool) × Ref
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let Roots := ∀ j, Key (width j)
    let D := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, Key (3*fourOriginalRosterWidth d width i.val)
    let Leaf := Leaves jobs v d
    let Table := Rows v d jobs → Letter
    let basis := originalRosterSelectedGraphSplit v d jobs Ref
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref')
      suffix offset physicalBase family lam C P reference →
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (observe : Table → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference observe →
    ∀ (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
      (fault : FourJobs jobs → Fin (4^d) → Bool),
      let π := protocolPrivatePermutation lam C (offset x).length reference
      let tapes := protocolPreparationRunTapes lam C (offset x).length reference
      (∀ i l, fault i l = false →
        let j := originalRosterJobIndex jobs i
        ∃ z : ℂ, columns j (FourRosterReplay.fourLeafIndex d i l) =
          z • jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) →
      (∀ i, (Finset.univ.filter fun l => fault i l = true).card < 2^d) →
      ∀ (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ) (G : Matrix (Qubits P.n) ((Rows v d jobs → Bool) × Ref) ℂ),
        OriginalGraphFourUniformResult (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
          (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
          (family := family) lam C P reference observe columns fault η aux G

/-- The uniform selected graph-pad observer reduces to the actual
accepted Four histories on every fixed unopened CCZ pad table. The
output is a sum over the disclosure reply, original raw Four replies,
retained root key and measured Pauli history, with their exact
original coefficients. -/
theorem protocolNativeOriginalGraph_fourUniform
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    ProtocolNativeOriginalGraphFourUniformSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset)
      (physicalBase := physicalBase) (family := family) (Ref := Ref) lam C P reference := by
  unfold ProtocolNativeOriginalGraphFourUniformSpec
  intro x μ v d jobs CCZ Ref' cut start N width pattern Roots D Raw Q Leaf Table basis
    hFour hPrior hTarget observe hRep columns fault π tapes hClean hLow η aux G
  unfold OriginalGraphFourUniformResult
  intro _π _tapes auxAt G' read disclosure decode
  let E := originalRosterSelectedGraphPadSplit v d jobs
  unfold ProtocolNativeOriginalGraphPadFamily at hRep
  dsimp only at hRep
  choose tape history roster hSuffix hLength hPass hTable hObserve using hRep
  let R := roster (fun _ => 0)
  have hSecret (j : Fin jobs.length) : (secrets tapes).getD j.val false = R.originalJobSecret j := by
    have hPos : j.val < (secrets tapes).length := by
      rw [secrets,List.length_map,← R.rows]
      exact j.isLt
    exact List.getD_eq_getElem _ _ hPos
  have hClear :
      ∀ i l, fault i l = false →
        ∃ z : ℂ, columns (originalRosterJobIndex jobs i) (FourRosterReplay.fourLeafIndex d i l) =
          z • jobs[originalRosterJobIndex jobs i].plainResourceColumn v
            (R.originalJobSecret (originalRosterJobIndex jobs i)) π := by
    intro i l hf
    let j := originalRosterJobIndex jobs i
    have h := hClean i l hf
    change (∃ z : ℂ, columns j (FourRosterReplay.fourLeafIndex d i l) =
      z • jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) at h
    rw [hSecret j] at h
    exact h
  obtain ⟨css,s,F,hScale,hUnit,hCSS,hSupport,hColumns,hFrame,hBad⟩ :=
    R.originalRosterInitialClear_of_graphColumns columns fault hClear
  have hCommonFrame (i : FourJobs jobs) :
      let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) = cssAmplitudes (css i) (s i) := by
    intro j
    rw [hSecret j]
    exact hFrame i
  have hCommonCSS (i : FourJobs jobs) (y : Fin 3 → Word (width i)) :
      let j := originalRosterJobIndex jobs i
      preparationDistillationDecodedChecks jobs[j] ((secrets tapes).getD j.val false)
        (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css i) y := by
    intro j
    rw [hSecret j]
    exact hCSS i y
  let p (c : CCZ → Letter) (l : Leaf) := E.symm (l,c)
  have he (c : CCZ → Letter) (l : Leaf) : E (p c l) = (l,c) := E.apply_symm_apply _
  have hFourPads (c : CCZ → Letter) (l : Leaf) :
      (roster (p c l)).originalRosterLeafPads = l := by
    rw [← (roster (p c l)).originalRosterSelectedGraphPadSplit_recorded,hTable (p c l)]
    exact congrArg Prod.fst (he c l)
  have hCCZPads (c : CCZ → Letter) (l m : Leaf) (j : Fin jobs.length) (hCCZ : jobs[j] = .ccz)
      (i : Fin (jobs[j].realCopies d)) :
      (roster (p c l)).originalLeafPads j i.val = (roster (p c m)).originalLeafPads j i.val := by
    apply (roster (p c l)).originalRosterSelectedGraphPadSplit_ccz_eq (roster (p c m)) _ j hCCZ i
    rw [hTable (p c l),hTable (p c m)]
    exact (congrArg Prod.snd (he c l)).trans (congrArg Prod.snd (he c m)).symm
  let w (c : CCZ → Letter) (l : Leaf) : Str × Transcript := (tape (p c l),history (p c l))
  let pub (c : CCZ → Letter) := (roster (p c (fun _ _ => 0))).originalRosterPublicNext start
  let kept (c : CCZ → Letter) := originalGraphFourKeptOutput P front beforeCCZ V lam C
    (fun l => (w c l).1) (fun l => (w c l).2) disclosure decode css (pub c)
  have hLiteral : ProtocolNativeOriginalGraphFourLiteralHistories S b front prior V Pprep suffix offset physicalBase
      family lam C P reference observe w pub := by
    unfold ProtocolNativeOriginalGraphFourLiteralHistories
    intro _x _μ _v _d _bits _jobs _boundary _setup _sourceRounds _π _tapes _cut _E _decode c l
    let t := p c l
    have hPub : (roster t).originalRosterPublicNext start = pub c :=
      (roster t).originalRosterPublicNext_eq_of_recordedKeys (roster (p c (fun _ _ => 0))) start
    exact ⟨hSuffix t,hLength t,hPass t,hObserve t,roster t,hTable t,hPub⟩
  let h₀ := history (fun _ => 0)
  let A₀ (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a h₀
  let path₀ (a : D) (r : Raw) := originalRosterReadPath P (R.originalRosterPublicNext start) start
    (beforeCCZ.msgBound x) (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a h₀) r css
  let out₀ (a : D) (r : Raw) (q : Q) :=
    (fourOriginalRosterFramedHistory (path₀ a r).step (path₀ a r).msg (path₀ a r).raw (path₀ a r).select
      (A₀ a * G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
  let wt₀ (a : D) (r : Raw) (q : Q) := originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) (path₀ a r) F q
  have hLocal (c : CCZ → Letter) :
      ∃ (out : D → Raw → Q → Matrix (Qubits P.n) (FourOriginalRosterWords d width N × Ref') ℂ)
        (wt : D → Raw → Q → ℝ),
        let rootColumn (root : Roots) :=
          (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j) (auxAt c)
        (∀ a r q,
          let past := (w c (fun _ _ => 0)).2
          let disclosed := fun _ : Transcript => disclosure
          let after := adaptiveResourceHistory P disclosed cut 1 a past
          let path := originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) after r css
          let A := adaptivePathKraus P disclosed cut 1 a past
          out a r q = (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
            (A*G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1) ∧
        (∀ a r q, out a r q = out₀ a r q ∧ wt a r q = wt₀ a r q) ∧
        (∀ a r q, 0 ≤ wt a r q ∧ wt a r q ≤ F.weight) ∧
        (∑ a : D, ∑ r : Raw, ∑ q : Q, wt a r q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root, bornWeight (out a r q *ᵥ rootColumn root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity (auxAt c))) G' ∧
        (Fintype.card Leaf : ℂ)⁻¹ • (∑ l, read (p c l)) =
          ∑ a : D, ∑ r : Raw, (Fintype.card Roots : ℂ)⁻¹ • ∑ root, ∑ q : Q,
            (wt a r q : ℂ) • kept c a r root (amplitudeDensity (out a r q *ᵥ rootColumn root)) := by
    let t := tape ∘ p c
    let h := history ∘ p c
    let R' l := roster (p c l)
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (h (fun _ _ => 0))
    let A (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a (h (fun _ _ => 0))
    let path (a : D) (r : Raw) := originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) (past a) r css
    let out (a : D) (r : Raw) (q : Q) :=
      (fourOriginalRosterFramedHistory (path a r).step (path a r).msg (path a r).raw (path a r).select
        (A a * G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    let wt (a : D) (r : Raw) (q : Q) := originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) (path a r) F q
    unfold ProtocolNativeOriginalFourLeafAverageSpec at hFour
    have hFiber := hFour hPrior hTarget t h R' css s (fun l => hSuffix (p c l)) (fun l => hLength (p c l))
      (fun l => hPass (p c l)) (hFourPads c) (hCCZPads c) hScale
      (fun l => (R' l).originalRosterCSS_of_recordedKeys R css hCSS)
    unfold OriginalRosterTargetLeafAverageResult at hFiber
    dsimp only at hFiber
    obtain ⟨hWeight,hFormula,hMass⟩ := hFiber G' F (auxAt c) fault hSupport hLow hUnit
    have hRows (a : D) (r : Raw) : A a = A₀ a ∧ path a r = path₀ a r :=
      (R' (fun _ _ => 0)).originalGraphFour_publicRows_eq R P cut (beforeCCZ.msgBound x)
        disclosure (h (fun _ _ => 0)) h₀ ((hLength (p c (fun _ _ => 0))).trans (hLength (fun _ => 0)).symm) a r css
    have hCells (a : D) (r : Raw) (q : Q) : out a r q = out₀ a r q ∧ wt a r q = wt₀ a r q := by
      obtain ⟨hA,hP⟩ := hRows a r
      let fold (p : NativePacketReadPath P.n (fun k => 3*fourOriginalRosterWidth d width k))
          (M : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
        (fourOriginalRosterFramedHistory p.step p.msg p.raw p.select
          (M * G') F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
      exact ⟨congrArg₂ fold hP hA,congrArg (fun p => originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) p F q) hP⟩
    refine ⟨out,wt,fun _ _ _ => rfl,hCells,hWeight,hMass,?_⟩
    refine (congrArg ((Fintype.card Leaf : ℂ)⁻¹ • ·) (Finset.sum_congr rfl (fun l _ => ?_))).trans hFormula
    have hPad : (E (p c l)).1 = (R' l).originalRosterLeafPads :=
      (congrArg Prod.fst (he c l)).trans (hFourPads c l).symm
    let load (u : Leaf × (CCZ → Letter)) := G' *ᵥ F.padded (fun i a => u.1 i a.val) (auxAt u.2)
    have hInput : G *ᵥ (mbqcOriginalTerminalBankPauli (p c l) aux *ᵥ originalRosterGraphColumnVector columns η) =
        load (E (p c l)) :=
      (R' l).originalGraphFour_padFiberInput css s (p c l) columns η aux G F hColumns hPad
    have hColumn := hInput.trans (congrArg load (he c l))
    let observeKet (read : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)) (ψ : QState P.n) := read (amplitudeDensity ψ)
    exact congrArg₂ observeKet (hObserve (p c l)) hColumn
  choose outer weight hOuter hCells hWeight hMass hFormula using hLocal
  have hCommon (c c' : CCZ → Letter) (a : D) (r : Raw) (q : Q) :
      outer c a r q = outer c' a r q ∧ weight c a r q = weight c' a r q :=
    ⟨(hCells c a r q).1.trans (hCells c' a r q).1.symm,(hCells c a r q).2.trans (hCells c' a r q).2.symm⟩
  refine ⟨css,s,F,outer,weight,w,pub,hLiteral,hColumns,hCommonFrame,hCommonCSS,hBad,hOuter,hCommon,hWeight,hMass,?_⟩
  refine (originalGraphFour_reindex E (originalRosterSelectedGraphPadSplit_average v d jobs) read).trans ?_
  apply congrArg ((Fintype.card (CCZ → Letter) : ℂ)⁻¹ • ·)
  exact Finset.sum_congr rfl fun c _ => hFormula c

end

end QSampVerif.HNTest.NativeMeasurement
