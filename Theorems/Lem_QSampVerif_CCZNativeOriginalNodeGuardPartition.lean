import Theorems.Lem_QSampVerif_CCZNativeOriginalStrictPhysicalNode

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodePauliTapeEquiv
  nativeCCZOriginalLayerTapeEquiv originalDecoderInputPadTape

private abbrev Cuts := 14*10
private abbrev UseKeys (v : ℕ) := Fin 14 → OriginalUsePads v
private abbrev CheckKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

/-- The three literal guarded native paths of a fixed original node,
indexed by the complete refined use and Bell labels. The node's
original keys are used before any averaging. -/
noncomputable def originalNodeTapeGuards {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (labels : Labels) : Prop :=
  let u := nativeCCZOriginalLayerTapeEquiv π split tracks labels.1 p
  let t := originalNodeRetainedTapeEquiv π split tracks labels.1 labels.2 (p,s,d)
  let K := nodeSyndromeInputKeyEquiv v (u.2.1,s)
  (nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tracks labels.1).passes 0 Cuts t.1 ∧
    originalNodeSyndromePasses π cap F K ∧
    (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π labels.2).passes 0 11 t.2.2.1

private theorem originalNodeTapeGuard_useResults {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (labels : Labels) (guard : originalNodeTapeGuards π split tracks cap F p s d labels) :
    (∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length) ∧
    ∀ i, decodeNativeUse split tracks π (originalNativeUseAux (p i)) (originalNativeUseKeys (p i))
      (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) i) = some (labels.1 i) := by
  let u := nativeCCZOriginalLayerTapeEquiv π split tracks labels.1 p
  let t := originalNodeRetainedTapeEquiv π split tracks labels.1 labels.2 (p,s,d)
  let F₁ := originalNodeFieldSuffix F 1
  have ht := originalNodeRetainedTape_readMasks π split tracks labels.1 labels.2 (p,s,d)
  have hm := originalNodePauliTapeEquiv_apply π split tracks labels.1 p s d
  dsimp only at hm ht
  have hKey : t.1 = u.1 := ht.1.trans (congrArg Prod.fst hm)
  have h : (nativeCCZOriginalLayerReadPath cap F₁ π split tracks labels.1).passes 0 Cuts t.1 := guard.1
  rw [hKey] at h
  exact (nativeCCZOriginalLayerReadPath_passes_decoders cap F₁ π split tracks labels.1 p).1 h

/-- A strict accepted native node has a complete clipped reply at
each original use cut. This condition follows from its physical guards. -/
theorem originalNodeTapeGuards_useWidth {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (labels : Labels) (guard : originalNodeTapeGuards π split tracks cap F p s d labels) :
    ∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length :=
  (originalNodeTapeGuard_useResults π split tracks cap F p s d labels guard).1

private theorem originalNodeTapeGuard_bell {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (guard : originalNodeTapeGuards π split tracks cap F p s d (b,bell)) :
    let u := nativeCCZOriginalLayerTapeEquiv π split tracks b p
    let K := nodeSyndromeInputKeyEquiv v (u.2.1,s)
    let k := runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys K))
    ∀ g, decodeBell v π (k (decoderHData g)) (d g).1
      (originalDecoderClippedBell v cap (F.raw (143+g.val))) = some (bell g) := by
  intro u K k
  let t := originalNodeRetainedTapeEquiv π split tracks b bell (p,s,d)
  let F₃ := originalNodeFieldSuffix F 143
  let c := syndromeDataKeys (runSyndromeKeys K)
  let h := originalDecoderInputPadTape v (c,d)
  have ht := originalNodeRetainedTape_readMasks π split tracks b bell (p,s,d)
  have hm := originalNodePauliTapeEquiv_apply π split tracks b p s d
  dsimp only at hm ht
  have hK : interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v u.2.1) s = K :=
    (nodeSyndromeInputKeyEquiv_apply u.2.1 s).symm
  change interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v (nativeCCZOriginalLayerTapeEquiv π split tracks b p).2.1)
    s = K at hK
  rw [hK] at hm
  have hKey : t.2.2.1 = h.1 := ht.2.2.trans (congrArg (fun x => x.2.2.1) hm)
  have hD : h.1 = originalDecoderPadTape v (fun j => (k (decoderHData j),(d j).1)) :=
    congrArg Prod.fst (originalDecoderInputPadTape_apply c d)
  have hPass : (originalDecoderLiteralReadPath cap F₃ π bell).passes 0 11 t.2.2.1 := guard.2.2
  rw [hKey,hD] at hPass
  exact fun g => ((originalDecoderLiteralReadPath_passes cap F₃ π bell _).1 hPass g).2

/-- The physical guards determine a unique joint clear refinement at
fixed literal raw replies and original node keys. Uniform averaging
may therefore sum over refinements without counting a raw event twice. -/
theorem originalNodeTapeGuards_unique {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    {a b : Labels}
    (ha : originalNodeTapeGuards π split tracks cap F p s d a)
    (hb : originalNodeTapeGuards π split tracks cap F p s d b) : a = b := by
  obtain ⟨a,α⟩ := a
  obtain ⟨b,β⟩ := b
  have h : a = b := funext fun i => Option.some.inj
    (((originalNodeTapeGuard_useResults π split tracks cap F p s d (a,α) ha).2 i).symm.trans
      ((originalNodeTapeGuard_useResults π split tracks cap F p s d (b,β) hb).2 i))
  subst b
  have h : α = β := funext fun j => Option.some.inj
    ((originalNodeTapeGuard_bell π split tracks cap F p s d a α ha j).symm.trans
      (originalNodeTapeGuard_bell π split tracks cap F p s d a β hb j))
  exact congrArg ((a,·)) h

/-- Partition any fixed original node replay contribution by its
unique compatible strict use and Bell labels. -/
theorem originalNodeTapeGuards_sum {v n : ℕ} {A : Type*} [AddCommMonoid A]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (p : UseKeys v) (s : CheckKeys v) (d : DecoderPairKeys v)
    (x : A) :
    let G := originalNodeTapeGuards π split tracks cap F p s d
    (∑ labels : Labels, if G labels then x else 0) = if ∃ labels, G labels then x else 0 := by
  intro G
  classical
  by_cases h : ∃ labels, G labels
  · rw [if_pos h,Finset.sum_eq_single h.choose]
    · exact if_pos h.choose_spec
    · intro a _ hn
      exact if_neg (fun ha => hn (originalNodeTapeGuards_unique π split tracks cap F p s d ha h.choose_spec))
    · simp
  · rw [if_neg h,Finset.sum_eq_zero]
    intro a _
    exact if_neg (fun ha => h ⟨a,ha⟩)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
