import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceReticket
import Theorems.Lem_QSampVerif_NativeSourceLowPathOperatorResampling

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- The flattened original graph prefix and the physical source windows
identify the same retained attempt at every graph source position. -/
theorem originalGraphRetainedAttemptEmbedding_window (pick : ℕ → Bool) (K N m : ℕ)
    (hSlots : m ≤ (rspSourceKeepWindows pick K N).before.length) (j : Fin m) :
    let windows := rspSourceKeepWindows pick K N
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    originalGraphRetainedAttemptEmbedding pick K N m hFit j = (windows.before.get (j.castLE hSlots)).2 := by
  intro windows hFit
  let kept := rspKeptIndices pick K N
  have h := congrArg (fun is : List ℕ => is[j.val]?) (rspSourceKeepWindows_spec pick K N).1
  have hJ : j.val < (windows.before.map Prod.snd).length := by
    rw [List.length_map]
    exact j.isLt.trans_le hSlots
  have hKeep : j.val < kept.length := j.isLt.trans_le hFit
  change (windows.before.map Prod.snd)[j.val]? = kept[j.val]? at h
  have hAt : (windows.before.get (j.castLE hSlots)).2 = kept[j.val] := by
    simpa only [List.getElem?_eq_getElem hJ,List.getElem?_eq_getElem hKeep,Option.some.injEq,
      List.getElem_map,List.get_eq_getElem,Fin.val_castLE] using h
  exact hAt.symm

/-- With the original raw source cell fixed, the two ciphertext
operators depend on the first-axis tickets only at marked graph
positions. The full private first-answer words are supplied separately. -/
theorem reticketGraph_orientationPathOperator {S : QFHEScheme} {κ L bits N m : ℕ}
    (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) :
    let pick := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows pick modes.length N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (p : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      {K : ℕ} (hLen : windows.before.length = K) (D : Finset (Fin K))
      (_hD : ∀ i : Fin K, i ∈ D ↔ (family (Fin.cast hLen.symm i)).isSome = true),
    let hFit : m ≤ (rspKeptIndices pick modes.length N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick modes.length N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick modes.length N m hFit
    let request (q : Fin m → Ticket) := rspIndexedRequest C₀ d modes (originalGraphReticketCoins site q coins)
    ∀ (left right : Fin m → Ticket) (a b : ∀ i, NativeSourceLowFreshLabel (family i))
      (copied : Fin K → Bool) (side : Bool),
    let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let op (q : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :=
      let path := p.withFreshLabels (request q) fresh
      nativeSourceOrientationPathOperator (fun i => (path.retained (Fin.cast hLen.symm i) side).ideal)
        D I (fun i => (path.retained (Fin.cast hLen.symm i) side).marked) copied
        (cast (congrArg (Density P.n) hLen) path.trailing.2)
    (∀ j : Fin m, (family (j.castLE hSlots)).isSome = true →
      (modes.getD j.val .computational).axis (bitsEquivFin 2 (left j).1.1) =
        (modes.getD j.val .computational).axis (bitsEquivFin 2 (right j).1.1)) →
    op left a = op right b := by
  intro pick windows family p hSlots K hLen D hD hFit site request left right a b copied side I op hAxis
  have hChron := rspSourceKeepWindows_spec pick modes.length N
  have hSite (j : Fin m) : site j = (windows.before.get (j.castLE hSlots)).2 :=
    originalGraphRetainedAttemptEmbedding_window pick modes.length N m hSlots j
  have hOff (j : ℕ) (hj : j ∉ Set.range site) : request left j = request right j :=
    (originalGraphReticket_request_off C₀ d modes site left coins j hj).trans
      (originalGraphReticket_request_off C₀ d modes site right coins j hj).symm
  have hUnkept (j : ℕ) (hj : j ∈ (windows.before.flatMap Prod.fst) ++ windows.after) :
      request left j = request right j := by
    apply hOff j
    rintro ⟨i,rfl⟩
    have hMem : site i ∈ windows.before.map Prod.snd := by
      rw [hSite i]
      exact List.mem_map_of_mem (f := Prod.snd) (List.get_mem windows.before (i.castLE hSlots))
    exact List.disjoint_left.mp (rspKeepWindows_unretained_disjoint windows N hChron.2) hj hMem
  have hMarked (i : Fin windows.before.length) (hi : (family i).isSome = true) :
      request left (windows.before.get i).2 = request right (windows.before.get i).2 := by
    by_cases hRange : (windows.before.get i).2 ∈ Set.range site
    · obtain ⟨j,hj⟩ := hRange
      have hNo : (windows.before.map Prod.snd).Nodup := by
        rw [hChron.1]
        exact (List.nodup_range.filter _).take
      have hRanks : j.castLE hSlots = i := by
        apply Fin.ext
        have hRows : (windows.before.map Prod.snd)[j.val]'(by rw [List.length_map]; exact j.isLt.trans_le hSlots) =
            (windows.before.map Prod.snd)[i.val]'(by simpa only [List.length_map] using i.isLt) := by
          simpa only [List.getElem_map,List.get_eq_getElem,Fin.val_castLE] using (hSite j).symm.trans hj
        exact congrArg (fun u : Fin (windows.before.map Prod.snd).length => u.val) (hNo.get_inj_iff.mp hRows)
      have hLeft := originalGraphReticket_request_at (N := N) C₀ d modes coins left hFit j
      have hRight := originalGraphReticket_request_at (N := N) C₀ d modes coins right hFit j
      rw [← hj]
      refine hLeft.trans ((congrArg (fun axis => RSPAttemptRequest.prepare
        (Fin.cons axis (sampleRSPTagAxes bits (coins (site j)).tags))) (hAxis j (hRanks.symm ▸ hi))).trans hRight.symm)
    · exact hOff _ hRange
  let L := p.withFreshLabels (request left) a
  have hReplay : L.withFreshLabels (request right) b = p.withFreshLabels (request right) b := by
    unfold L withFreshLabels
    dsimp only
    rw [Equiv.apply_symm_apply]
  have h := L.withFreshLabels_orientationPathOperator hLen (request right) b D hD
    (fun i j hj => hUnkept j (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.get_mem _ i,hj⟩)))
    hMarked (fun j hj => hUnkept j (List.mem_append_right _ hj)) copied side
  dsimp only at h
  rw [hReplay] at h
  exact h.symm

/-- A physical source arm on a shared original raw cell admits a
reference family on the actual first-axis table. The full reply and
pad tickets can be summed independently in this reference family. -/
theorem reticketGraph_axisOperator {S : QFHEScheme} {κ L bits N m : ℕ}
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) :
    let pick := rspIndexedChoice calibration modes.length defect coins
    let windows := rspSourceKeepWindows pick modes.length N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (p : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      {K : ℕ} (hLen : windows.before.length = K) (D : Finset (Fin K))
      (_hD : ∀ i : Fin K, i ∈ D ↔ (family (Fin.cast hLen.symm i)).isSome = true)
      (copied : Fin K → Bool) (side : Bool),
    let hFit : m ≤ (rspKeptIndices pick modes.length N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick modes.length N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick modes.length N m hFit
    let axis (q : Fin m → Ticket) (j : Fin m) :=
      (modes.getD j.val .computational).axis (bitsEquivFin 2 (q j).1.1)
    let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let raw := (∀ i : Fin K, Qubits 9 ⊕ (I i × Qubits 9)) ×
      ({j : Fin (nativeSourceWidth P.n K) // j ∉ Set.range (nativeSourceLiveCore P.n K)} → Bool)
    let bank := Qubits (nativeSourceWidth P.n 0) × (NativeSourceUnreadBank K 0 → Qubits 9)
    let op (q : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :
        raw → Matrix (Qubits P.n) bank ℂ :=
      let request := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site q coins)
      let path := p.withFreshLabels request fresh
      nativeSourceOrientationPathOperator (fun i => (path.retained (Fin.cast hLen.symm i) side).ideal)
        D I (fun i => (path.retained (Fin.cast hLen.symm i) side).marked) copied
        (cast (congrArg (Density P.n) hLen) path.trailing.2)
    ∃ F : (Fin m → Axis) → raw → Matrix (Qubits P.n) bank ℂ, ∀ q fresh, F (axis q) = op q fresh := by
  intro pick windows family p hSlots K hLen D hD copied side hFit site axis I raw bank op
  let Input := (Fin m → Ticket) × (∀ i, NativeSourceLowFreshLabel (family i))
  let coordinates (x : Input) := axis x.1
  let source (x : Input) := op x.1 x.2
  have h : source.FactorsThrough coordinates := by
    intro a b hAxis
    exact p.reticketGraph_orientationPathOperator P calibration defect modes coins hSlots hLen D hD
      a.1 b.1 a.2 b.2 copied side (fun j _ => congrFun hAxis j)
  exact ⟨Function.extend coordinates source (fun _ => 0), fun q fresh => h.extend_apply _ (q,fresh)⟩

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
