import Theorems.Lem_QSampVerif_NativeSourceTapeTerminalMarginal
import Theorems.Lem_QSampVerif_NativeAdaptiveReportTape

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

private noncomputable def nativeSourceTerminalWire {r m p : ℕ} (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p)
    (i : Fin p) : Fin (m+p) :=
  if h : ∃ j, dst j = i then coreWire m p (src h.choose) else packetWire m p i

/-- The terminal circuit shares exactly the original prover wires.
Its remaining wires, including the copy of the protected source tape,
occupy fresh space appended to the full retained source chart. -/
noncomputable def nativeSourceTerminalPlacement {r m p : ℕ} (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p) :
    Fin p ↪ Fin (m+p) where
  toFun := nativeSourceTerminalWire src dst
  inj' := by
    intro i j h
    unfold nativeSourceTerminalWire at h
    split at h
    · next hi =>
      split at h
      · next hj =>
        have he := src.injective ((coreWire m p).injective h)
        exact hi.choose_spec.symm.trans ((congrArg dst he).trans hj.choose_spec)
      · have hv := congrArg Fin.val h
        change (src hi.choose).val = m+j.val at hv
        have bound := (src hi.choose).isLt
        omega
    · split at h
      · next hj =>
        have hv := congrArg Fin.val h
        change m+i.val = (src hj.choose).val at hv
        have bound := (src hj.choose).isLt
        omega
      · exact (packetWire m p).injective h

theorem nativeSourceTerminalPlacement_shared {r m p : ℕ} (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p) (j : Fin r) :
    nativeSourceTerminalPlacement src dst (dst j) = coreWire m p (src j) := by
  let h : ∃ i, dst i = dst j := ⟨j,rfl⟩
  change nativeSourceTerminalWire src dst (dst j) = _
  rw [nativeSourceTerminalWire,dif_pos h]
  exact congrArg (fun i => coreWire m p (src i)) (dst.injective h.choose_spec)

theorem nativeSourceTerminalPlacement_fresh {r m p : ℕ} (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p)
    (j : Fin p) (h : j ∉ Set.range dst) : nativeSourceTerminalPlacement src dst j = packetWire m p j := by
  change nativeSourceTerminalWire src dst j = _
  rw [nativeSourceTerminalWire,dif_neg (show ¬ ∃ i, dst i = j from h)]

theorem nativeSourceTerminalPlacement_off {r m p : ℕ} (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p)
    (j : Fin m) (h : j ∉ Set.range src) : coreWire m p j ∉ Set.range (nativeSourceTerminalPlacement src dst) := by
  rintro ⟨i,hi⟩
  by_cases he : i ∈ Set.range dst
  · obtain ⟨k,rfl⟩ := he
    rw [nativeSourceTerminalPlacement_shared] at hi
    exact h ⟨k,(coreWire m p).injective hi⟩
  · rw [nativeSourceTerminalPlacement_fresh _ _ _ he] at hi
    have hv := congrArg Fin.val hi
    change m+i.val = j.val at hv
    have bound := j.isLt
    omega

theorem nativeSourceTerminalPlacement_unused {r m p : ℕ} (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p)
    (j : Fin r) : packetWire m p (dst j) ∉ Set.range (nativeSourceTerminalPlacement src dst) := by
  rintro ⟨i,hi⟩
  by_cases he : i ∈ Set.range dst
  · obtain ⟨k,rfl⟩ := he
    rw [nativeSourceTerminalPlacement_shared] at hi
    have hv := congrArg Fin.val hi
    change (src k).val = m+(dst j).val at hv
    have bound := (src k).isLt
    omega
  · rw [nativeSourceTerminalPlacement_fresh _ _ _ he] at hi
    exact he ⟨j,((packetWire m p).injective hi).symm⟩

/-- The new arena's spectators are the original retained workspace
and the unused appended copies of the already shared prover wires. -/
noncomputable def nativeSourceTerminalSpectators {r m p : ℕ} (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p) :
    ({j : Fin m // j ∉ Set.range src} ⊕ Fin r) ≃
      {j : Fin (m+p) // j ∉ Set.range (nativeSourceTerminalPlacement src dst)} := by
  let put : ({j : Fin m // j ∉ Set.range src} ⊕ Fin r) →
      {j : Fin (m+p) // j ∉ Set.range (nativeSourceTerminalPlacement src dst)} :=
    Sum.elim (fun j => ⟨coreWire m p j.val,nativeSourceTerminalPlacement_off src dst j.val j.property⟩)
      (fun j => ⟨packetWire m p (dst j),nativeSourceTerminalPlacement_unused src dst j⟩)
  refine Equiv.ofBijective put ⟨?_,?_⟩
  · intro i j hij
    cases i <;> cases j
    · next a b => exact congrArg Sum.inl (Subtype.ext ((coreWire m p).injective (congrArg Subtype.val hij)))
    · next a b =>
      have hv := congrArg (fun z => z.val.val) hij
      change a.val.val = m+(dst b).val at hv
      have hBound := a.val.isLt
      omega
    · next a b =>
      have hv := congrArg (fun z => z.val.val) hij
      change m+(dst a).val = b.val.val at hv
      have hBound := b.val.isLt
      omega
    · next a b => exact congrArg Sum.inr (dst.injective ((packetWire m p).injective (congrArg Subtype.val hij)))
  · rintro ⟨i,hi⟩
    revert hi
    refine Fin.addCases ?_ ?_ i
    · intro j hj
      by_cases hs : j ∈ Set.range src
      · obtain ⟨k,rfl⟩ := hs
        exact (hj ⟨dst k,nativeSourceTerminalPlacement_shared src dst k⟩).elim
      · exact ⟨.inl ⟨j,hs⟩,rfl⟩
    · intro j hj
      by_cases hs : j ∈ Set.range dst
      · obtain ⟨k,rfl⟩ := hs
        exact ⟨.inr k,rfl⟩
      · exact (hj ⟨j,nativeSourceTerminalPlacement_fresh src dst j hs⟩).elim

/-- Copy the original protected record into the fresh inputs of the
terminal circuit. Every gate targets the new bank only. -/
def nativeSourceTerminalCopy {m p tape : ℕ} (src : Fin tape ↪ Fin m) (dst : Fin tape ↪ Fin p) : Layered (m+p) :=
  let out : List (Fin m) := List.ofFn src
  let e := (finCongr (List.length_ofFn (f := fun i => src i))).toEmbedding.trans dst
  NativeWireGather.circuit (reportIntoTapeLayout out e)

theorem nativeSourceTerminalCopy_size {m p tape : ℕ} (src : Fin tape ↪ Fin m) (dst : Fin tape ↪ Fin p) :
    numInstr (nativeSourceTerminalCopy src dst) ≤ tape := by
  simpa only [nativeSourceTerminalCopy,List.length_ofFn] using
    reportIntoTape_cost (List.ofFn src) ((finCongr (List.length_ofFn (f := fun i => src i))).toEmbedding.trans dst)

/-- The copied input is the actual protected tape on each recorded
branch, with every unnormalized amplitude and original wire preserved. -/
theorem nativeSourceTerminalCopy_run {m p tape : ℕ} (src : Fin tape ↪ Fin m) (dst : Fin tape ↪ Fin p)
    (ψ : QState m) (a : Qubits tape) (hBasis : ∀ x, ψ x ≠ 0 → x ∘ src = a) :
    runLayered (nativeSourceTerminalCopy src dst) (withPacket (n := m) (packet := p) ψ (fun _ => false)) =
      withPacket ψ (Steane.replaceBits dst (fun _ => false) a) := by
  let out : List (Fin m) := List.ofFn src
  let cast := finCongr (List.length_ofFn (f := fun i => src i))
  let e := cast.toEmbedding.trans dst
  funext x
  rw [show nativeSourceTerminalCopy src dst = NativeWireGather.circuit (reportIntoTapeLayout out e) from rfl,
    reportIntoTape_fiber out e ψ (fun _ => false) (fun _ => rfl) x]
  let data := x ∘ coreWire m p
  let bank := x ∘ packetWire m p
  let raw := bank ∘ e
  have hOut (j : Fin out.length) : out.get j = src (cast j) := by
    simp [out,cast,List.get_eq_getElem]
    rfl
  have hProject : (∀ j : Fin out.length, data (out.get j) = raw j) ↔ data ∘ src = bank ∘ dst := by
    simp only [hOut,raw,Function.comp_def,e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
    constructor
    · intro h
      funext j
      have hj := h (cast.symm j)
      simpa only [cast.apply_symm_apply] using hj
    · intro h j
      exact congrFun h (cast j)
  have hBank : Steane.replaceBits e (fun _ => false) raw = Steane.replaceBits dst (fun _ => false) (bank ∘ dst) := by
    funext j
    by_cases h : j ∈ Set.range dst
    · obtain ⟨i,rfl⟩ := h
      have he : e (cast.symm i) = dst i := by simp only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,cast.apply_symm_apply]
      rw [← he,Steane.replaceBits_inside,he,Steane.replaceBits_inside]
      exact congrArg bank he
    · have hOff : j ∉ Set.range e := fun ⟨i,hi⟩ => h ⟨cast i,hi⟩
      rw [Steane.replaceBits_outside _ _ _ _ hOff,Steane.replaceBits_outside _ _ _ _ h]
  have hReplace : bank ∘ dst = a → Steane.replaceBits dst (fun _ => false) (bank ∘ dst) = Steane.replaceBits dst (fun _ => false) a :=
    congrArg (Steane.replaceBits dst (fun _ => false))
  change (if bank = Steane.replaceBits e (fun _ => false) raw then
    (if ∀ j : Fin out.length, data (out.get j) = raw j then ψ data else 0) else 0) = _
  simp only [hProject,hBank]
  change _ = (if bank = Steane.replaceBits dst (fun _ => false) a then ψ data else 0)
  by_cases hZero : ψ data = 0
  · simp only [hZero,ite_self]
  · rw [hBasis data hZero]
    by_cases h : bank ∘ dst = a
    · rw [hReplace h,if_pos h.symm]
    · have hOff : bank ≠ Steane.replaceBits dst (fun _ => false) a := fun he => h
        (funext fun i => (congrFun he (dst i)).trans (Steane.replaceBits_inside dst _ _ i))
      have hReverse : a ≠ bank ∘ dst := fun he => h he.symm
      rw [if_neg hReverse,if_neg hOff]
      split <;> rfl

theorem nativeSourceTerminalCopy_preserves {m p tape : ℕ} (src : Fin tape ↪ Fin m) (dst : Fin tape ↪ Fin p)
    (i : Fin m) : ∀ l ∈ nativeSourceTerminalCopy src dst, ∀ g ∈ l,
    historyMixingWire g ≠ some (coreWire m p i) := by
  intro l hl g hg hMix
  let out : List (Fin m) := List.ofFn src
  let e := (finCongr (List.length_ofFn (f := fun j => src j))).toEmbedding.trans dst
  let A := reportIntoTapeLayout out e
  change l ∈ NativeWireGather.circuit A at hl
  rw [NativeWireGather.circuit_eq_templates] at hl
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hl
  have hC : l ∈ [[Instr.cnot (A.input (out.get j)) (A.output j) (A.disjoint _ _)]] := by
    simpa only [A,reportIntoTapeLayout,NativeWireGather.copyTemplate_embed] using h
  obtain rfl := List.mem_singleton.mp hC
  obtain rfl := List.mem_singleton.mp hg
  have he : packetWire m p (e j) = coreWire m p i := Option.some.inj hMix
  have hv := congrArg Fin.val he
  change m+(e j).val = i.val at hv
  have hBound := i.isLt
  omega

/-- Reuse the original prover wires for the terminal circuit, and
give it a copy of the protected source tape on its fresh input ports. -/
noncomputable def nativeSourceCopiedTerminal {r m p tape : ℕ}
    (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p) (old : Fin tape ↪ Fin m) (new : Fin tape ↪ Fin p)
    (W : Layered p) : Layered (m+p) :=
  nativeSourceTerminalCopy old new ++ Steane.embedCircuit (nativeSourceTerminalPlacement src dst) W

theorem nativeSourceCopiedTerminal_preserves {r m p tape : ℕ}
    (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p) (old : Fin tape ↪ Fin m) (new : Fin tape ↪ Fin p)
    (W : Layered p) (i : Fin m) (h : i ∉ Set.range src) : ∀ l ∈ nativeSourceCopiedTerminal src dst old new W,
    ∀ g ∈ l, historyMixingWire g ≠ some (coreWire m p i) := by
  intro l hl g hg hMix
  rcases List.mem_append.mp hl with hl | hl
  · exact nativeSourceTerminalCopy_preserves old new i l hl g hg hMix
  · exact nativeSourceTerminalPlacement_off src dst i h
      (embeddedSuffix_mixing_mem (nativeSourceTerminalPlacement src dst) W l hl g hg _ hMix)

theorem nativeSourceCopiedTerminal_run {r m p tape : ℕ}
    (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p) (old : Fin tape ↪ Fin m) (new : Fin tape ↪ Fin p)
    (W : Layered p) (ψ : QState m) (a : Qubits tape) (hBasis : ∀ x, ψ x ≠ 0 → x ∘ old = a) :
    runLayered (nativeSourceCopiedTerminal src dst old new W) (withPacket (n := m) (packet := p) ψ (fun _ => false)) =
      runLayered (Steane.embedCircuit (nativeSourceTerminalPlacement src dst) W)
        (withPacket ψ (Steane.replaceBits new (fun _ => false) a)) := by
  unfold nativeSourceCopiedTerminal
  rw [show ∀ U V : Layered (m+p), ∀ φ : QState (m+p), runLayered (U++V) φ = runLayered V (runLayered U φ) from
    fun _ _ _ => List.foldl_append ..,nativeSourceTerminalCopy_run old new ψ a hBasis]

theorem nativeSourceCopiedTerminal_size {r m p tape : ℕ}
    (src : Fin r ↪ Fin m) (dst : Fin r ↪ Fin p) (old : Fin tape ↪ Fin m) (new : Fin tape ↪ Fin p) (W : Layered p) :
    numInstr (nativeSourceCopiedTerminal src dst old new W) ≤ tape+numInstr W := by
  have hAppend {n : ℕ} (U V : Layered n) : numInstr (U++V) = numInstr U+numInstr V := by simp [numInstr]
  rw [nativeSourceCopiedTerminal,hAppend,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_right (nativeSourceTerminalCopy_size old new) _

end QSampVerif.HNTest.NativeLabel
