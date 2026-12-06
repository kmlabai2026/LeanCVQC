import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterCleanOutput
import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutFourOutput

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 11500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- The clean original Four formula also sums over the actual disclosure
response. Different original preparation transcripts may be kept in the
later effects. The disclosure and public Four paths spend one entering
reference across all those outcomes. -/
theorem originalRosterDisclosurePaths_leafAverage_cleanOutput {S A : Type*}
    [Fintype S] [DecidableEq S] [AddCommMonoid A] [Module ℂ A]
    {jobs : List PreparationTreeKind} {v d : ℕ}
    (pattern : ∀ j : FourJobs jobs, Fin (originalRosterWidth jobs v j) → Bool)
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (s : FourJobs jobs → ℂ) (hScale : ∀ j, s j ≠ 0)
    (P : Prover) (next : Transcript → Str) (cut cap : ℕ) (history : Transcript) (disclosure : Str)
    (hNext : ∀ u w : Transcript, u.length = w.length → next u = next w)
    (G : Matrix (Qubits P.n) (FourOriginalRosterWords d (originalRosterWidth jobs v) 0 × S) ℂ)
    (F : FourOriginalRosterClear d (originalRosterWidth jobs v) pattern V s 0) (aux : S → ℂ)
    (fault : FourJobs jobs → Fin (4^d) → Bool) (hSupport : ∀ j, (F j).SupportBound (fault j))
    (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let width := originalRosterWidth jobs v
    let N := Cuts jobs d
    let start := cut+1
    let m k := 3*fourOriginalRosterWidth d width k
    let D := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, Key (m i.val)
    let Roots := ∀ j, Key (width j)
    let Leaves := ∀ j, Fin (4^d) → Key (width j)
    let book := fourOriginalRosterKeyEquiv d width pattern
    let A₁ (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a history
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history
    let path (a : D) (b : Raw) := originalRosterReadPath P next start cap (past a) b V
    let tape (p : Leaves) := fourOriginalRosterMeasuredEquiv width (book p).2
    let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let outer (a : D) (b : Raw) (q : Q) :=
      (fourOriginalRosterFramedHistory (path a b).step (path a b).msg (path a b).raw (path a b).select
        (A₁ a * G) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    ∀ (actualPast : D → Leaves → Transcript)
      (readout : D → Raw → Leaves → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] A),
      (∀ a p, (actualPast a p).length = (past a).length) →
      (∀ a b p p', (path a b).passes 0 N (tape p) → (path a b).passes 0 N (tape p') →
        (book p).1 = (book p').1 → readout a b p = readout a b p') →
      let keptReadout (a : D) := originalRosterKeptReadout (fun p : Leaves => (book p).1)
        (fun b p => (path a b).passes 0 N (tape p)) (readout a)
      let weight (a : D) (b : Raw) (q : Q) := originalRosterAcceptedPathWeight cap (path a b) F q
      (∀ a b q, 0 ≤ weight a b q ∧ weight a b q ≤ F.weight) ∧
        ((Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, ∑ a : D, ∑ b : Raw,
          let packet := originalRosterReadPath P next start cap (actualPast a p) b V
          readout a b p (nativePacketPhysicalSuffix m packet.step packet.msg packet.raw packet.select packet.accept 0 N
            (tape p) (amplitudeDensity (A₁ a *ᵥ (G *ᵥ F.padded (fun j l => p j l.val) aux))))) =
          ∑ a : D, ∑ b : Raw, (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q, (weight a b q : ℂ) •
            keptReadout a b root (amplitudeDensity (outer a b q *ᵥ clearRoot root)))) ∧
        (∑ a : D, ∑ b : Raw, ∑ q : Q, weight a b q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (outer a b q *ᵥ clearRoot root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)) G := by
  intro width N start m D Raw Q Roots Leaves book A₁ past path tape clearRoot outer actualPast readout hLen hPair keptReadout weight
  have hOne (a : D) := originalRosterPublicPaths_leafAverage_cleanOutput pattern V s hScale
    P next start cap (past a) (A₁ a * G) F aux fault hSupport hLow hUnit (readout a) (keptReadout a)
    (fun b p => originalRosterKeptReadout_agrees _ _ _ (hPair a) b p)
  have hWeight (a : D) : ∀ b q, 0 ≤ weight a b q ∧ weight a b q ≤ F.weight := (hOne a).1
  have hExact (a : D) := (hOne a).2.1
  have hMass (a : D) := (hOne a).2.2
  refine ⟨hWeight,?_,?_⟩
  · let density (a : D) (b : Raw) (p : Leaves) (Qpath : NativePacketReadPath P.n m) :=
      readout a b p (nativePacketPhysicalSuffix m Qpath.step Qpath.msg Qpath.raw Qpath.select Qpath.accept 0 N
        (tape p) (amplitudeDensity (A₁ a *ᵥ (G *ᵥ F.padded (fun j l => p j l.val) aux))))
    have hPacket (a : D) (b : Raw) (p : Leaves) :
        originalRosterReadPath P next start cap (actualPast a p) b V = path a b :=
      originalRosterReadPath_eq_of_length P next next start cap (actualPast a p) (past a) b V (hLen a p) hNext
    change (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, ∑ a : D, ∑ b : Raw,
      density a b p (originalRosterReadPath P next start cap (actualPast a p) b V)) = _
    rw [Finset.sum_comm,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hPacket,density,Matrix.mulVec_mulVec]
    exact hExact a
  · let Ω := liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)
    calc
      _ ≤ ∑ a : D, F.weight * refMass Ω (A₁ a * G) := Finset.sum_le_sum (fun a _ => hMass a)
      _ = _ := by rw [← Finset.mul_sum,adaptiveDisclosure_refMass P (fun _ => disclosure) cut history Ω G]

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
