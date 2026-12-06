import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterReadPath
import Theorems.Lem_QSampVerif_NativeFourOriginalRosterCleanMass

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Width (jobs : List PreparationTreeKind) (v d k : ℕ) := fourOriginalRosterWidth d (originalRosterWidth jobs v) k

/-- Select a literal accepted readout for each kept key that occurs.
This keeps the original continuation when consumed pads vary on
accepting histories with the same kept key. -/
noncomputable def originalRosterKeptReadout {Raw Leaves Roots A : Type*} [Zero A]
    (root : Leaves → Roots) (passes : Raw → Leaves → Prop) (readout : Raw → Leaves → A) :
    Raw → Roots → A :=
  fun a p => if h : ∃ l, root l = p ∧ passes a l then readout a h.choose else 0

theorem originalRosterKeptReadout_agrees {Raw Leaves Roots A : Type*} [Zero A]
    (root : Leaves → Roots) (passes : Raw → Leaves → Prop) (readout : Raw → Leaves → A)
    (hReadout : ∀ a l l', passes a l → passes a l' → root l = root l' → readout a l = readout a l')
    (a : Raw) (l : Leaves) (hPass : passes a l) :
    readout a l = originalRosterKeptReadout root passes readout a (root l) := by
  have h : ∃ p, root p = root l ∧ passes a p := ⟨l,rfl,hPass⟩
  rw [originalRosterKeptReadout,dif_pos h]
  exact hReadout a l h.choose hPass h.choose_spec.2 h.choose_spec.1.symm

/-- The coefficient of an original public Four path is determined
by its clipped raw widths and the clear Four roster. -/
noncomputable def originalRosterAcceptedPathWeight {n : ℕ} {v d : ℕ} {jobs : List PreparationTreeKind}
    {pattern : ∀ j : FourJobs jobs, Fin (originalRosterWidth jobs v j) → Bool}
    {V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j))}
    {s : FourJobs jobs → ℂ} (cap : ℕ)
    (path : NativePacketReadPath n (fun k => 3*Width jobs v d k))
    (F : FourOriginalRosterClear d (originalRosterWidth jobs v) pattern V s 0)
    (q : ∀ i : Fin (Cuts jobs d), Key (3*Width jobs v d i.val)) : ℝ :=
  fourOriginalRosterAcceptedClearWeight
    (fun k => decide (3*Width jobs v d k ≤ ((List.ofFn (path.raw k)).take cap).length)) F q

/-- A public Four window on the original prover paths transforms the
uniform entering leaf-key average into an exact clean root-key average.
Every path's weight is charged to the same input reference, and the
later original readout may retain its full raw path and kept keys. -/
theorem originalRosterPublicPaths_leafAverage_cleanOutput {S A : Type*}
    [Fintype S] [DecidableEq S] [AddCommMonoid A] [Module ℂ A]
    {jobs : List PreparationTreeKind} {v d : ℕ}
    (pattern : ∀ j : FourJobs jobs, Fin (originalRosterWidth jobs v j) → Bool)
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (s : FourJobs jobs → ℂ) (hScale : ∀ j, s j ≠ 0)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (past : Transcript)
    (G : Matrix (Qubits P.n) (FourOriginalRosterWords d (originalRosterWidth jobs v) 0 × S) ℂ)
    (F : FourOriginalRosterClear d (originalRosterWidth jobs v) pattern V s 0) (aux : S → ℂ)
    (fault : FourJobs jobs → Fin (4^d) → Bool) (hSupport : ∀ j, (F j).SupportBound (fault j))
    (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let width := originalRosterWidth jobs v
    let N := Cuts jobs d
    let m k := 3*Width jobs v d k
    let Raw := Path P start N
    let Q := ∀ i : Fin N, Key (m i.val)
    let Roots := ∀ j, Key (width j)
    let Leaves := ∀ j, Fin (4^d) → Key (width j)
    let book := fourOriginalRosterKeyEquiv d width pattern
    let path (a : Raw) := originalRosterReadPath P next start cap past a V
    let tape (p : Leaves) := fourOriginalRosterMeasuredEquiv width (book p).2
    let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let outer (a : Raw) (q : Q) := (fourOriginalRosterFramedHistory (path a).step (path a).msg (path a).raw
      (path a).select G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    ∀ (readout : Raw → Leaves → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] A)
      (keptReadout : Raw → Roots → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] A),
      (∀ a p, (path a).passes 0 N (tape p) → readout a p = keptReadout a (book p).1) →
      let weight (a : Raw) (q : Q) := originalRosterAcceptedPathWeight cap (path a) F q
      (∀ a q, 0 ≤ weight a q ∧ weight a q ≤ F.weight) ∧
        ((Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, ∑ a : Raw, readout a p
          (nativePacketPhysicalSuffix m (path a).step (path a).msg (path a).raw (path a).select (path a).accept 0 N
            (tape p) (amplitudeDensity (G *ᵥ F.padded (fun j l => p j l.val) aux)))) =
          ∑ a : Raw, (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q, (weight a q : ℂ) •
            keptReadout a root (amplitudeDensity (outer a q *ᵥ clearRoot root)))) ∧
        (∑ a : Raw, ∑ q : Q, weight a q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (outer a q *ᵥ clearRoot root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)) G := by
  intro width N m Raw Q Roots Leaves book path tape clearRoot outer readout keptReadout hFreeze weight
  let ready (a : Raw) (k : ℕ) := decide (m k ≤ ((List.ofFn ((path a).raw k)).take cap).length)
  let input (p : Leaves) := G *ᵥ F.padded (fun j l => p j l.val) aux
  let density (a : Raw) (p : Leaves) := nativePacketPhysicalSuffix m (path a).step (path a).msg (path a).raw
    (path a).select (path a).accept 0 N (tape p) (amplitudeDensity (input p))
  have hOne (a : Raw) := nativeFourOriginalRosterLeafAverage_cleanDensity aux hScale
    (path a).step (path a).msg (path a).raw (path a).select (ready a) G F fault hSupport hLow hUnit (keptReadout a)
  have hWeight (a : Raw) : ∀ q, 0 ≤ weight a q ∧ weight a q ≤ F.weight := (hOne a).1
  have hExact (a : Raw) := (hOne a).2
  have hRow (a : Raw) :
      (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, keptReadout a (book p).1 (density a p)) =
        (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q, (weight a q : ℂ) •
          keptReadout a root (amplitudeDensity (outer a q *ᵥ clearRoot root))) := hExact a
  refine ⟨hWeight,?_,?_⟩
  · change ((Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, ∑ a : Raw, readout a p (density a p))) = _
    rw [Finset.sum_comm,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← hRow a]
    apply congrArg ((Fintype.card Leaves : ℂ)⁻¹ • ·)
    refine Finset.sum_congr rfl (fun p _ => ?_)
    exact (path a).physicalSuffix_readout_congr 0 N (tape p) (input p) (readout a p) (keptReadout a (book p).1)
      (hFreeze a p)
  · let step k := nativePacketProverStep P (start+k)
    let E := nativePacketProverPathArray P start N
    let Rows := ∀ i : Fin N, Qubits (step i.val).outW.length
    let select k (_ : Transcript) (r : Qubits (step k).outW.length) :=
      originalRosterReplyWord (Width jobs v d k) ((List.ofFn r).take cap)
    let tableOuter (raw : Rows) (q : Q) :=
      let tr := nativePacketTranscriptFromRows step next past (fourOriginalRosterRawRow raw)
      (fourOriginalRosterFramedHistory step (fun j => next (tr j)) (fourOriginalRosterRawRow raw)
        (fun j => select j (tr j)) G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    have hOuter (a : Raw) (q : Q) : outer a q = tableOuter (E a) q := by
      let K (raw : ∀ k, Qubits (step k).outW.length) :=
        (fourOriginalRosterFramedHistory step (fun k => next (nativePacketTranscriptFromRows step next past raw k))
          raw (fun k => select k past) G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
      exact congrArg K (originalRosterReadPath_rawRows P next start cap past a V)
    let μ (raw : Rows) := ∑ q : Q, weight (E.symm raw) q *
      ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (tableOuter raw q *ᵥ clearRoot root))
    calc
      _ = ∑ a : Raw, μ (E a) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun q _ => ?_))
        simp only [Equiv.symm_apply_apply,hOuter]
      _ = ∑ raw : Rows, μ raw := Equiv.sum_comp E μ
      _ ≤ _ := nativeFourOriginalRosterCleanMass_le aux step next past select G F hUnit
        (fun r q => weight (E.symm r) q) (fun r q => (hWeight (E.symm r) q).2)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
