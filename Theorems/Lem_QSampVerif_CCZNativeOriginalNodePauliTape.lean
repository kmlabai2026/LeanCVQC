import Theorems.Lem_QSampVerif_CCZNativeOriginalAmbientLayer
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderKeyTape
import Theorems.Lem_QSampVerif_CCZNativeTerminalBoundary
import Theorems.Lem_QSampVerif_CCZOneBadSyndromePads
import Theorems.Lem_QSampVerif_CCZNativeTreeRosterReplay

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev UseKeys (v : ℕ) := Fin 14 → OriginalUsePads v
private abbrev UseTape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev UseLive (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev SynKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev SynTape (v : ℕ) := NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))
private abbrev BellTape (v : ℕ) := FutureUseMasks (fun _ => 1*(3*7^v+3*7^v)) 0 11
private abbrev HKeys (v : ℕ) := CCZGlobalPreparationLayout.DecoderPairKeys v

/-- The original terminal data keys of the fourteen uses, moved into
the actual row-major outer syndrome chart. -/
def originalUseLiveSyndromeKeyEquiv (v : ℕ) : UseLive v ≃ RegisterKeys v 42 :=
  let E : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr E (padComponents (Positions v)))

theorem originalUseLiveSyndromeKeyEquiv_apply {v : ℕ} (p : UseLive v) :
    originalUseLiveSyndromeKeyEquiv v p = nativeUseLayerSyndromeKeys v p := by
  funext j
  let e : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv
  obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective j
  change originalUseLiveSyndromeKeyEquiv v p (transversalAddress i r) = nativeUseLayerSyndromeKeys v p (transversalAddress i r)
  rw [nativeUseLayerSyndromeKeys_coordinate]
  change padComponents (Positions v) (p (e.symm (e (i,r))).1 (e.symm (e (i,r))).2) = _
  rw [Equiv.symm_apply_apply]

/-- The original surviving use pads and independently supplied check
pad keys are jointly the original input keys of the syndrome round. -/
def nodeSyndromeInputKeyEquiv (v : ℕ) : UseLive v × SynKeys v ≃ RegisterKeys v 78 :=
  ((originalUseLiveSyndromeKeyEquiv v).prodCongr (Equiv.prodComm _ _)).trans (syndromeRegisterBasis (Pad (Positions v))).symm

theorem nodeSyndromeInputKeyEquiv_apply {v : ℕ} (l : UseLive v) (p : SynKeys v) :
    nodeSyndromeInputKeyEquiv v (l,p) = interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v l) p := by
  change (syndromeRegisterBasis (Pad (Positions v))).symm (originalUseLiveSyndromeKeyEquiv v l,p.2,p.1) =
    (syndromeRegisterBasis (Pad (Positions v))).symm (nativeUseLayerSyndromeKeys v l,p.2,p.1)
  rw [originalUseLiveSyndromeKeyEquiv_apply]

/-- A single exact key disintegration across the original 140 use
reads, the physical syndrome read and the eleven decoder reads. The
lower bank and all original surviving decoder keys are retained. -/
noncomputable def originalNodePauliTapeEquiv {v : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) :
    UseKeys v × (SynKeys v × HKeys v) ≃
      UseTape v × (SynTape v × (BellTape v × (Lower v × OriginalDecoderOutsidePads v))) :=
  let E := nativeCCZOriginalLayerTapeEquiv π split tr b
  let W := nodeSyndromeInputKeyEquiv v
  let S := nativeOriginalSyndromePadTape v
  let B := originalDecoderInputPadTape v
  let a : (UseTape v × (UseLive v × Lower v)) × (SynKeys v × HKeys v) ≃
      UseTape v × ((UseLive v × SynKeys v) × (HKeys v × Lower v)) :=
    ⟨fun x => (x.1.1,((x.1.2.1,x.2.1),(x.2.2,x.1.2.2))),
      fun x => ((x.1,(x.2.1.1,x.2.2.2)),(x.2.1.2,x.2.2.1)),fun _ => rfl,fun _ => rfl⟩
  let c : (SynTape v × RegisterKeys v 42) × (HKeys v × Lower v) ≃
      SynTape v × ((RegisterKeys v 42 × HKeys v) × Lower v) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
  let d : (BellTape v × OriginalDecoderOutsidePads v) × Lower v ≃
      BellTape v × (Lower v × OriginalDecoderOutsidePads v) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  (E.prodCongr (Equiv.refl _)).trans
    (a.trans ((Equiv.refl _).prodCongr (((W.trans S).prodCongr (Equiv.refl _)).trans
      (c.trans ((Equiv.refl _).prodCongr ((B.prodCongr (Equiv.refl _)).trans d))))))

attribute [local irreducible] nativeOriginalSyndromePadTape originalDecoderInputPadTape nativeCCZOriginalLayerTapeEquiv

/-- Every component of the joint tape is the actual chronological
native use, syndrome, or decoder key table, with no resampling. -/
theorem originalNodePauliTapeEquiv_apply {v : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (p : UseKeys v) (s : SynKeys v) (h : HKeys v) :
    let u := nativeCCZOriginalLayerTapeEquiv π split tr b p
    let k := runSyndromeKeys (interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v u.2.1) s)
    let d := originalDecoderInputPadTape v (syndromeDataKeys k,h)
    originalNodePauliTapeEquiv π split tr b (p,s,h) =
      (u.1,nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys k),d.1,u.2.2,d.2) := by
  intro u k d
  unfold originalNodePauliTapeEquiv
  change (u.1,(nativeOriginalSyndromePadTape v (nodeSyndromeInputKeyEquiv v (u.2.1,s))).1,
    (originalDecoderInputPadTape v ((nativeOriginalSyndromePadTape v (nodeSyndromeInputKeyEquiv v (u.2.1,s))).2,h)).1,
    u.2.2,(originalDecoderInputPadTape v ((nativeOriginalSyndromePadTape v (nodeSyndromeInputKeyEquiv v (u.2.1,s))).2,h)).2) = _
  rw [nodeSyndromeInputKeyEquiv_apply,nativeOriginalSyndromePadTape_apply]

attribute [local semireducible] nativeCCZOriginalLayerTapeEquiv

namespace CCZGlobalPreparationLayout

variable {v depth : ℕ}

/-- When the pad tape is filled from the actual original node roster,
the syndrome input is precisely the production verifier's node key
table after the chosen fourteen original invocations. -/
theorem originalNodePauliTape_syndromeKeys (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) :
    let p := originalNodeUsePads node member tr K child
    let u := nativeCCZOriginalLayerTapeEquiv π split tr b p
    interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v u.2.1) (originalNodeCheckKeys K) =
      originalNodeSyndromeKeys node member split tr π K child b := by
  intro p u
  unfold originalNodeSyndromeKeys
  congr 1
  funext j
  let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  obtain ⟨⟨r,i⟩,rfl⟩ := E.surjective j
  have hu : u.2.1 = (originalUseSuffixPadEquiv split tr π b p).1 := rfl
  change nativeUseLayerSyndromeKeys v u.2.1 (transversalAddress i r) =
    nativeUseBoundaryWorkingKeys split tr π (p (E.symm (E (r,i))).2) (b (E.symm (E (r,i))).2)
      10 (E.symm (E (r,i))).1
  rw [Equiv.symm_apply_apply,nativeUseLayerSyndromeKeys_coordinate,hu,originalUseSuffixPadEquiv_retained_key]
  unfold nativeUseBoundaryWorkingKeys
  rw [nativeUseBoundaryKeys_last]
  have h : Fin.ofNat 6 r.val = r.castAdd 3 := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [h]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
