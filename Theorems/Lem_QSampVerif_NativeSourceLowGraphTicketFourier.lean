import Theorems.Lem_QSampVerif_NativeSourceLowGraphReticketOperators
import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedDescriptions

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass MBQCPadWord
open scoped Classical Matrix

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- Factor a physical reticketed source arm and its prescribed marked
reply check through the Fourier coordinates of the marked original
graph inputs. Both graph input modes use their own original character
group. The same proof applies to either arm of the physical dyad. -/
theorem reticketGraph_guardedFourierOperator {S : QFHEScheme} {κ L bits N : ℕ}
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (plans : List MBQCCopyPlan) :
    let m := mbqcPlanVertices plans
    let K₀ := modes.length
    let pick := rspIndexedChoice calibration K₀ defect coins
    let windows := rspSourceKeepWindows pick K₀ N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (p : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      {K : ℕ} (hLen : windows.before.length = K) (D : Finset (Fin K))
      (_hD : ∀ i : Fin K, i ∈ D ↔ (family (Fin.cast hLen.symm i)).isSome = true),
    let marked := mbqcOriginalActiveMarkedSlots plans (hSlots.trans hLen.le) D
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    let hFit : m ≤ (rspKeptIndices pick K₀ N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K₀ N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K₀ N m hFit
    let equator := marked.filter fun j => mode j = false
    let comp := marked.filter fun j => mode j = true
    let describe := mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp)
    ∀ (labels : (Fin m → Key) → ∀ i, NativeSourceLowFreshLabel (family i))
      (word : ↥marked → Bool) (copied : Fin K → Bool) (side : Bool),
    let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let raw := (∀ i : Fin K, Qubits 9 ⊕ (I i × Qubits 9)) ×
      ({j : Fin (nativeSourceWidth P.n K) // j ∉ Set.range (nativeSourceLiveCore P.n K)} → Bool)
    let bank := Qubits (nativeSourceWidth P.n 0) × (NativeSourceUnreadBank K 0 → Qubits 9)
    let read (key : Fin m → Key) : raw → Matrix (Qubits P.n) bank ℂ :=
      let tickets := originalRSPGraphSeedTickets mode key
      let request := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets coins)
      let path := p.withFreshLabels request (labels key)
      if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word then
        nativeSourceOrientationPathOperator (fun i => (path.retained (Fin.cast hLen.symm i) side).ideal)
          D I (fun i => (path.retained (Fin.cast hLen.symm i) side).marked) copied
          (cast (congrArg (Density P.n) hLen) path.trailing.2)
      else 0
    ∃ F : ((Fin equator.card → ZMod 8) × (Fin comp.card → ZMod 2)) → raw → Matrix (Qubits P.n) bank ℂ,
      ∀ key : MBQCOriginalRosterKeys plans 0, F (describe key) = read (mbqcOriginalRosterInputKeysEquiv plans key) := by
  intro m K₀ pick windows family p hSlots K hLen D hD marked mode hFit site equator comp describe labels word copied side I raw bank read
  apply mbqcOriginalRosterSourceDescriptions_rankFactor plans marked mode read
  intro left right hPair
  have hWord : (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (left j.val)).2) =
      fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (right j.val)).2 :=
    funext (fun j => congrArg Prod.snd (hPair j.val j.property))
  have hAxis (j : Fin m) (hj : (family (j.castLE hSlots)).isSome = true) :
      (modes.getD j.val .computational).axis (bitsEquivFin 2 (originalRSPGraphSeedTickets mode left j).1.1) =
        (modes.getD j.val .computational).axis (bitsEquivFin 2 (originalRSPGraphSeedTickets mode right j).1.1) := by
    have hAddress : j.castLE (hSlots.trans hLen.le) = Fin.cast hLen (j.castLE hSlots) := Fin.ext rfl
    have hMarked : j ∈ marked := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [hAddress,hD,Fin.cast_cast,Fin.cast_eq_self]
      exact hj
    have hMode : (if mode j then RSPComputationMode.computational else .equatorial) = modes.getD j.val .computational := by
      unfold mode
      cases modes.getD j.val .computational <;> rfl
    have ha := congrArg Prod.fst (originalRSPGraphSeedTickets_axisReply mode left j)
    have hb := congrArg Prod.fst (originalRSPGraphSeedTickets_axisReply mode right j)
    dsimp only at ha hb
    rw [hMode] at ha hb
    exact ha.trans ((congrArg Prod.fst (hPair j hMarked)).trans hb.symm)
  have hOp := p.reticketGraph_orientationPathOperator P calibration defect modes coins hSlots hLen D hD
    (originalRSPGraphSeedTickets mode left) (originalRSPGraphSeedTickets mode right) (labels left) (labels right) copied side hAxis
  unfold read
  rw [hWord]
  split
  · exact hOp
  · rfl

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
