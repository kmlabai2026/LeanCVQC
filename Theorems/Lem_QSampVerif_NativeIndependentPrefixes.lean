import Theorems.Lem_QSampVerif_NativeFirstSuccessEffects

set_option autoImplicit false

namespace QSampVerif.NativeIndependentPrefixes

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical Matrix

/-- A prefix trial's retained quantum payload and Boolean event flag reside in its
local register. Other wires of that register keep all remembered prefix data. -/
structure Layout (n trials payload localWidth : ℕ) where
  selection : NativeFirstSuccess.Layout n trials payload
  trial : Fin trials × Fin localWidth ↪ Fin n
  payloadWire : Fin payload ↪ Fin localWidth
  eventWire : Fin localWidth
  payload_eq : ∀ i j, trial (i, payloadWire j) = selection (.candidate i j)
  event_eq : ∀ i, trial (i, eventWire) = selection (.accept i)
  offOutput : ∀ i j a, trial (i, j) ≠ selection (.output a)
  offSeen : ∀ i j a, trial (i, j) ≠ selection (.seen a)
  offSelected : ∀ i j a, trial (i, j) ≠ selection (.selected a)

/-- Space for independent full trial registers, one fallback payload, and
the two first-success marker banks. -/
def width (trials payload localWidth : ℕ) : ℕ :=
  trials * localWidth + (payload + ((trials + 1) + trials))

private abbrev Banks (r k d : ℕ) :=
  (Fin r × Fin d) ⊕ (Fin k ⊕ (Fin (r + 1) ⊕ Fin r))

private def packing (r k d : ℕ) : Banks r k d ≃ Fin (width r k d) :=
  let markers : Fin (r + 1) ⊕ Fin r ≃ Fin ((r + 1) + r) := finSumFinEquiv
  let tail := (Equiv.sumCongr (Equiv.refl (Fin k)) markers).trans finSumFinEquiv
  (Equiv.sumCongr finProdFinEquiv tail).trans finSumFinEquiv

private def selectorTag {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d) :
    NativeFirstSuccess.Wire r k → Banks r k d
  | .accept i => .inl (i, event)
  | .candidate i j => .inl (i, payload j)
  | .output j => .inr (.inl j)
  | .seen j => .inr (.inr (.inl j))
  | .selected j => .inr (.inr (.inr j))

private theorem selectorTag_injective {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) : Function.Injective (selectorTag (r := r) payload event) := by
  have hReverse (j) : event ≠ payload j := (hSep j).symm
  intro a b h
  cases a <;> cases b <;> simp_all [selectorTag]

/-- Place any native trial with specified payload wires and one distinct event
flag in the concrete independent-copy register. -/
def onBanks {k d : ℕ} (r : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) : Layout (width r k d) r k d where
  selection := ⟨fun x => packing r k d (selectorTag payload event x),
    fun _ _ h => selectorTag_injective payload event hSep ((packing r k d).injective h)⟩
  trial := ⟨fun x => packing r k d (.inl x), fun _ _ h => Sum.inl.inj ((packing r k d).injective h)⟩
  payloadWire := payload
  eventWire := event
  payload_eq _ _ := rfl
  event_eq _ := rfl
  offOutput i j a h := by
    have he := (packing r k d).injective h
    change (Sum.inl (i, j) : Banks r k d) = .inr (.inl a) at he
    cases he
  offSeen i j a h := by
    have he := (packing r k d).injective h
    change (Sum.inl (i, j) : Banks r k d) = .inr (.inr (.inl a)) at he
    cases he
  offSelected i j a h := by
    have he := (packing r k d).injective h
    change (Sum.inl (i, j) : Banks r k d) = .inr (.inr (.inr a)) at he
    cases he

def trialWire {n r k d : ℕ} (L : Layout n r k d) (i : Fin r) : Fin d ↪ Fin n :=
  ⟨fun j => L.trial (i, j), fun _ _ h => congrArg Prod.snd (L.trial.injective h)⟩

abbrev fallbackWire {n r k d : ℕ} (L : Layout n r k d) : Fin k ↪ Fin n :=
  NativeFirstSuccess.outputWire L.selection

private def onTrialOrFallback {n r k d : ℕ} (L : Layout n r k d) (a : Fin n) : Prop :=
  (∃ j, fallbackWire L j = a) ∨ ∃ i j, trialWire L i j = a

/-- All tracks not belonging to a trial or the fallback bank start at zero. -/
def Clean {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) : Prop :=
  ∀ j, ¬onTrialOrFallback L j → x j = false

/-- The prefix-copy register is a tensor product of the individual trial states,
with disjoint retained classical records and a fresh zero fallback. -/
noncomputable def productState {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d) : QState n :=
  fun x => if Clean L x then zeroState k (x ∘ fallbackWire L) * ∏ i, states i (x ∘ trialWire L i) else 0

private theorem outsideSeen {n r k d : ℕ} (L : Layout n r k d) (a : Fin (r + 1)) :
    ¬onTrialOrFallback L (L.selection (.seen a)) := by
  rintro (⟨j, hj⟩ | ⟨i, j, hj⟩)
  · have he : L.selection (.output j) = L.selection (.seen a) := hj
    cases L.selection.injective he
  · exact L.offSeen i j a hj

private theorem outsideSelected {n r k d : ℕ} (L : Layout n r k d) (a : Fin r) :
    ¬onTrialOrFallback L (L.selection (.selected a)) := by
  rintro (⟨j, hj⟩ | ⟨i, j, hj⟩)
  · have he : L.selection (.output j) = L.selection (.selected a) := hj
    cases L.selection.injective he
  · exact L.offSelected i j a hj

theorem productState_markers {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (x : Qubits n) (hx : productState L states x ≠ 0) :
    (∀ j, x (L.selection (.seen j)) = false) ∧ (∀ j, x (L.selection (.selected j)) = false) := by
  have hClean : Clean L x := by
    by_contra h
    exact hx (if_neg h)
  exact ⟨fun a => hClean _ (outsideSeen L a), fun a => hClean _ (outsideSelected L a)⟩

theorem productState_zero {n r k d : ℕ} (L : Layout n r k d) :
    productState L (fun _ => zeroState d) = zeroState n := by
  funext x
  by_cases h : x = (fun _ => false)
  · subst x
    have hClean : Clean L (fun _ => false) := fun _ _ => rfl
    simp [productState, zeroState, hClean, Function.comp_def]
  · have hVar : (∀ i, x ∘ trialWire L i = (fun _ => false)) →
        x ∘ fallbackWire L = (fun _ => false) → Clean L x → False := by
      intro hTrial hFallback hClean
      apply h
      funext j
      by_cases hj : onTrialOrFallback L j
      · rcases hj with ⟨a, rfl⟩ | ⟨i, a, rfl⟩
        · exact congrFun hFallback a
        · exact congrFun (hTrial i) a
      · exact hClean _ hj
    by_cases hc : Clean L x
    · by_cases hf : x ∘ fallbackWire L = (fun _ => false)
      · have ht : ∃ i, x ∘ trialWire L i ≠ (fun _ => false) := by
          by_contra hn
          push Not at hn
          exact hVar hn hf hc
        obtain ⟨i, hi⟩ := ht
        have hProd : (∏ a, zeroState d (x ∘ trialWire L a)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
        rw [productState, if_pos hc, hProd, mul_zero, zeroState, if_neg h]
      · simp [productState, zeroState, h, hc, hf]
    · simp [productState, zeroState, h, hc]

private theorem replaceTrial_fallback {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n)
    (i : Fin r) (v : Qubits d) :
    Steane.replaceBits (trialWire L i) x v ∘ fallbackWire L = x ∘ fallbackWire L := by
  funext j
  exact Steane.replaceBits_outside _ _ _ _
    (fun ⟨a, ha⟩ => L.offOutput i a j ha)

private theorem replaceTrial_other {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n)
    (i j : Fin r) (hji : j ≠ i) (v : Qubits d) :
    Steane.replaceBits (trialWire L i) x v ∘ trialWire L j = x ∘ trialWire L j := by
  funext a
  apply Steane.replaceBits_outside
  rintro ⟨b, hb⟩
  change L.trial (i, b) = L.trial (j, a) at hb
  exact hji (congrArg Prod.fst (L.trial.injective hb)).symm

private theorem replaceTrial_clean {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n)
    (i : Fin r) (v : Qubits d) :
    Clean L (Steane.replaceBits (trialWire L i) x v) ↔ Clean L x := by
  have hout (j : Fin n) (hj : ¬onTrialOrFallback L j) :
      Steane.replaceBits (trialWire L i) x v j = x j :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨a, ha⟩ => hj (.inr ⟨i, a, ha⟩))
  exact ⟨fun h j hj => (hout j hj).symm.trans (h j hj), fun h j hj => (hout j hj).trans (h j hj)⟩

private theorem productState_fiber {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (x : Qubits n) (i : Fin r) (v : Qubits d) :
    productState L states (Steane.replaceBits (trialWire L i) x v) =
      if Clean L x then
        (zeroState k (x ∘ fallbackWire L) * ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j)) * states i v
      else 0 := by
  simp only [productState, replaceTrial_clean, replaceTrial_fallback]
  split
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hSelf : Steane.replaceBits (trialWire L i) x v ∘ trialWire L i = v :=
      funext (Steane.replaceBits_inside _ _ _)
    have hOther :
        (∏ j ∈ Finset.univ.erase i, states j (Steane.replaceBits (trialWire L i) x v ∘ trialWire L j)) =
        ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [replaceTrial_other L x i j (Finset.mem_erase.mp hj).1 v]
    rw [hSelf, hOther]
    ring
  · rfl

/-- Running an embedded prefix circuit changes only the selected factor of
the product, for arbitrary pure input states on all the independent copies. -/
theorem run_trial {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (i : Fin r) (program : Layered d) :
    runLayered (Steane.embedCircuit (trialWire L i) program) (productState L states) =
      productState L (Function.update states i (runLayered program (states i))) := by
  funext x
  rw [Steane.runEmbedded_apply]
  have hProd :
      (∏ j ∈ Finset.univ.erase i, Function.update states i (runLayered program (states i)) j
        (x ∘ trialWire L j)) =
      ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hExpected :
      productState L (Function.update states i (runLayered program (states i))) x =
        if Clean L x then (zeroState k (x ∘ fallbackWire L) *
          ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j)) *
          (runLayered program (states i)) (x ∘ trialWire L i) else 0 := by
    unfold productState
    split
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, hProd]
      ring
    · rfl
  rw [hExpected]
  by_cases hx : Clean L x
  · let a := zeroState k (x ∘ fallbackWire L) * ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j)
    have hf : (fun v => productState L states (Steane.replaceBits (trialWire L i) x v)) = a • states i := by
      funext v
      exact (productState_fiber L states x i v).trans (if_pos hx)
    have hScale : runLayered program (a • states i) = a • runLayered program (states i) := by
      rw [← nativeCircuitLinear_apply program (a • states i), map_smul, nativeCircuitLinear_apply]
    rw [hf, hScale, if_pos hx]
    rfl
  · have hf : (fun v => productState L states (Steane.replaceBits (trialWire L i) x v)) = 0 := by
      funext v
      exact (productState_fiber L states x i v).trans (if_neg hx)
    rw [hf, if_neg hx]
    exact congrFun (Steane.runLayered_zero program) _


private theorem layered_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private def copiesFor {n r k d : ℕ} (L : Layout n r k d) (program : Layered d)
    (active : List (Fin r)) : Layered n :=
  active.flatMap fun i => Steane.embedCircuit (trialWire L i) program

private theorem copiesFor_run {n r k d : ℕ} (L : Layout n r k d) (program : Layered d)
    (active : List (Fin r)) (hDistinct : active.Nodup) (states : Fin r → QState d) :
    runLayered (copiesFor L program active) (productState L states) =
      productState L (fun i => if i ∈ active then runLayered program (states i) else states i) := by
  induction active generalizing states with
  | nil => simp [copiesFor, runLayered]
  | cons a active ih =>
    change runLayered (Steane.embedCircuit (trialWire L a) program ++ copiesFor L program active)
      (productState L states) = _
    rw [layered_append, run_trial, ih (List.nodup_cons.mp hDistinct).2]
    apply congrArg (productState L)
    funext i
    by_cases h : i = a
    · subst i
      simp [(List.nodup_cons.mp hDistinct).1]
    · simp [h]

/-- Prepare each independent trial in its own register and select the first
accepted payload, or keep the fresh fallback if no trial accepts. -/
def circuit {n r k d : ℕ} (L : Layout n r k d) (program : Layered d) : Layered n :=
  singletonLayers (copiesFor L program (List.finRange r) ++ NativeFirstSuccess.circuit L.selection)

theorem circuit_run {n r k d : ℕ} (L : Layout n r k d) (program : Layered d) :
    runLayered (circuit L program) (zeroState n) =
      runLayered (NativeFirstSuccess.circuit L.selection)
        (productState L (fun _ => runLayered program (zeroState d))) := by
  rw [circuit, singletonLayers_run, layered_append, ← productState_zero L,
    copiesFor_run L program _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]

private theorem numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by
  simp [numInstr]

private theorem copiesFor_numInstr {n r k d : ℕ} (L : Layout n r k d) (program : Layered d)
    (active : List (Fin r)) : numInstr (copiesFor L program active) = active.length * numInstr program := by
  induction active with
  | nil => simp [copiesFor, numInstr]
  | cons i active ih =>
    change numInstr (Steane.embedCircuit (trialWire L i) program ++ copiesFor L program active) = _
    rw [numInstr_append, NativeRoutedLookup.embedCircuit_numInstr, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem circuit_numInstr {n r k d : ℕ} (L : Layout n r k d) (program : Layered d) :
    numInstr (circuit L program) = r * (numInstr program + 78 + k * 39) := by
  rw [circuit, singletonLayers_numInstr, numInstr_append, copiesFor_numInstr, List.length_finRange,
    NativeFirstSuccess.circuit_numInstr]
  ring

theorem circuit_valid {n r k d : ℕ} (L : Layout n r k d) (program : Layered d) :
    ∀ l ∈ circuit L program, LayerOk l :=
  singletonLayers_layerOk _


private theorem replace_nested {n d k : ℕ} (outer : Fin d ↪ Fin n) (inner : Fin k ↪ Fin d)
    (x : Qubits n) (v : Qubits k) :
    Steane.replaceBits (inner.trans outer) x v =
      Steane.replaceBits outer x (Steane.replaceBits inner (x ∘ outer) v) := by
  funext j
  by_cases hj : ∃ a, outer a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    by_cases ha : ∃ b, inner b = a
    · obtain ⟨b, rfl⟩ := ha
      exact (Steane.replaceBits_inside (inner.trans outer) x v b).trans
        (Steane.replaceBits_inside inner _ v b).symm
    · rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨b, hb⟩ => ha ⟨b, outer.injective hb⟩),
        Steane.replaceBits_outside _ _ _ _ ha]
      rfl
  · rw [Steane.replaceBits_outside _ _ _ _ hj,
      Steane.replaceBits_outside _ _ _ _ (fun ⟨b, hb⟩ => hj ⟨inner b, hb⟩)]

/-- A matrix effect on one trial's payload sees exactly that copy's native
state, with the other amplitudes acting as an independent scalar. -/
theorem productState_candidate_action {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (i : Fin r) (x : Qubits n) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ productState L states) x =
      if Clean L x then
        (zeroState k (x ∘ fallbackWire L) * ∏ j ∈ Finset.univ.erase i, states j (x ∘ trialWire L j)) *
        (embedOp M L.payloadWire *ᵥ states i) (x ∘ trialWire L i)
      else 0 := by
  have hCandidate : NativeFirstSuccess.candidateWire L.selection i = L.payloadWire.trans (trialWire L i) := by
    ext j
    exact congrArg Fin.val (L.payload_eq i j).symm
  rw [hCandidate, NativeFirstSuccess.embedOp_mulVec_fiber]
  simp only [replace_nested, productState_fiber]
  by_cases hClean : Clean L x
  · simp only [if_pos hClean, NativeFirstSuccess.embedOp_mulVec_fiber]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change M ((x ∘ trialWire L i) ∘ L.payloadWire) j * _ = _
    ring
  · simp [hClean]

/-- The fresh fallback has its original local state when an effect is applied,
regardless of the compiled trial amplitudes. -/
theorem productState_fallback_action {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (x : Qubits n) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (embedOp M (fallbackWire L) *ᵥ productState L states) x =
      if Clean L x then
        (∏ i, states i (x ∘ trialWire L i)) * (M *ᵥ zeroState k) (x ∘ fallbackWire L)
      else 0 := by
  have hf (v : Qubits k) : Steane.replaceBits (fallbackWire L) x v ∘ fallbackWire L = v :=
    funext (Steane.replaceBits_inside _ _ _)
  have hp (v : Qubits k) (i : Fin r) :
      Steane.replaceBits (fallbackWire L) x v ∘ trialWire L i = x ∘ trialWire L i := by
    funext j
    exact Steane.replaceBits_outside _ _ _ _
      (fun ⟨a, ha⟩ => L.offOutput i j a ha.symm)
  have hc (v : Qubits k) : Clean L (Steane.replaceBits (fallbackWire L) x v) ↔ Clean L x := by
    have ho (j : Fin n) (hj : ¬onTrialOrFallback L j) :
        Steane.replaceBits (fallbackWire L) x v j = x j :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨a, ha⟩ => hj (.inl ⟨a, ha⟩))
    exact ⟨fun h j hj => (ho j hj).symm.trans (h j hj), fun h j hj => (ho j hj).trans (h j hj)⟩
  rw [NativeFirstSuccess.embedOp_mulVec_fiber]
  simp only [productState, hf, hp, hc]
  by_cases hClean : Clean L x
  · simp only [if_pos hClean, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  · simp [hClean]


private def assemble {r k d : ℕ} (fallback : Qubits k) (copies : Fin r → Qubits d) :
    Qubits (width r k d) :=
  (Sum.elim (fun a => copies a.1 a.2) (Sum.elim fallback (fun _ => false))) ∘ (packing r k d).symm

private theorem assemble_trial {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (fallback : Qubits k) (copies : Fin r → Qubits d) (i : Fin r) :
    assemble fallback copies ∘ trialWire (onBanks r payload event hSep) i = copies i := by
  funext j
  change assemble fallback copies (packing r k d (.inl (i, j))) = copies i j
  simp [assemble]

private theorem assemble_fallback {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (fallback : Qubits k) (copies : Fin r → Qubits d) :
    assemble fallback copies ∘ fallbackWire (onBanks r payload event hSep) = fallback := by
  funext j
  change assemble fallback copies (packing r k d (.inr (.inl j))) = fallback j
  simp [assemble]

private theorem assemble_clean {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (fallback : Qubits k) (copies : Fin r → Qubits d) :
    Clean (onBanks r payload event hSep) (assemble fallback copies) := by
  intro j hj
  obtain ⟨a, rfl⟩ := (packing r k d).surjective j
  rcases a with ⟨i, j⟩ | (j | j)
  · exact (hj (.inr ⟨i, j, rfl⟩)).elim
  · exact (hj (.inl ⟨j, rfl⟩)).elim
  · simp [assemble]

private theorem assemble_of_clean {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (x : Qubits (width r k d)) (hClean : Clean (onBanks r payload event hSep) x) :
    let L := onBanks r payload event hSep
    assemble (x ∘ fallbackWire L) (fun i => x ∘ trialWire L i) = x := by
  let L := onBanks r payload event hSep
  change assemble (x ∘ fallbackWire L) (fun i => x ∘ trialWire L i) = x
  funext j
  obtain ⟨a, rfl⟩ := (packing r k d).surjective j
  rcases a with ⟨i, j⟩ | (j | (j | j))
  · exact congrFun (assemble_trial payload event hSep _ _ i) j
  · exact congrFun (assemble_fallback payload event hSep _ _) j
  · have hx : x (packing r k d (.inr (.inr (.inl j)))) = false := hClean _ (outsideSeen L j)
    simp [assemble, hx]
  · have hx : x (packing r k d (.inr (.inr (.inr j)))) = false := hClean _ (outsideSelected L j)
    simp [assemble, hx]

private theorem sum_clean_onBanks {A : Type*} [AddCommMonoid A] {r k d : ℕ}
    (payload : Fin k ↪ Fin d) (event : Fin d) (hSep : ∀ j, payload j ≠ event)
    (f : Qubits (width r k d) → A) :
    (∑ x, if Clean (onBanks r payload event hSep) x then f x else 0) =
      ∑ u : Qubits k × (Fin r → Qubits d), f (assemble u.1 u.2) := by
  let L := onBanks r payload event hSep
  change (∑ x, if Clean L x then f x else 0) = _
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun x _ => (x ∘ fallbackWire L, fun i => x ∘ trialWire L i))
    (fun u _ => assemble u.1 u.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_univ _
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, assemble_clean payload event hSep _ _⟩
  · intro x hx
    exact assemble_of_clean payload event hSep x (Finset.mem_filter.mp hx).2
  · intro u hu
    exact Prod.ext (assemble_fallback payload event hSep _ _)
      (funext (assemble_trial payload event hSep _ _))
  · intro x hx
    rw [assemble_of_clean payload event hSep x (Finset.mem_filter.mp hx).2]


private def ampWeight {d : ℕ} (state : QState d) (x : Qubits d) : ℂ := star (state x) * state x

private theorem productState_candidate_pair {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (i : Fin r) (x : Qubits n) (hClean : Clean L x) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    star (productState L states x) *
        (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ productState L states) x =
      ampWeight (zeroState k) (x ∘ fallbackWire L) *
        (∏ j ∈ Finset.univ.erase i, ampWeight (states j) (x ∘ trialWire L j)) *
        (star (states i (x ∘ trialWire L i)) * (embedOp M L.payloadWire *ᵥ states i) (x ∘ trialWire L i)) := by
  rw [productState_candidate_action, if_pos hClean, productState, if_pos hClean,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ampWeight, star_mul, star_prod, Finset.prod_mul_distrib]
  ring

private theorem productState_fallback_pair {n r k d : ℕ} (L : Layout n r k d) (states : Fin r → QState d)
    (x : Qubits n) (hClean : Clean L x) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    star (productState L states x) *
        (embedOp M (fallbackWire L) *ᵥ productState L states) x =
      (∏ j, ampWeight (states j) (x ∘ trialWire L j)) *
        (star (zeroState k (x ∘ fallbackWire L)) * (M *ᵥ zeroState k) (x ∘ fallbackWire L)) := by
  rw [productState_fallback_action, if_pos hClean, productState, if_pos hClean]
  simp only [ampWeight, star_mul, star_prod, Finset.prod_mul_distrib]
  ring

private theorem readAccepted_at {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) (i : Fin r) :
    NativeFirstSuccess.readAccepted L.selection x i.val = (x ∘ trialWire L i) L.eventWire := by
  rw [NativeFirstSuccess.readAccepted, dif_pos i.isLt]
  exact congrArg x (L.event_eq i).symm

private theorem firstAt_trials {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) (i : Fin r) :
    NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val = true ↔
    (x ∘ trialWire L i) L.eventWire = true ∧
      ∀ j : Fin r, j.val < i.val → (x ∘ trialWire L j) L.eventWire = false := by
  rw [NativeFirstSuccess.firstAt_eq_true, readAccepted_at]
  constructor
  · rintro ⟨hi, hj⟩
    refine ⟨hi, fun j hjlt => ?_⟩
    simpa only [readAccepted_at] using hj j.val hjlt
  · rintro ⟨hi, hj⟩
    refine ⟨hi, fun j hji => ?_⟩
    let a : Fin r := ⟨j, hji.trans i.isLt⟩
    exact (readAccepted_at L x a).trans (hj a hji)

private theorem seenAll_trials {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) :
    NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r = false ↔
      ∀ i : Fin r, (x ∘ trialWire L i) L.eventWire = false := by
  rw [Bool.eq_false_iff]
  constructor
  · intro h i
    apply Bool.eq_false_iff.mpr
    intro hi
    exact h ((NativeFirstSuccess.seenBefore_eq_true _ _).mpr
      ⟨i.val, i.isLt, (readAccepted_at L x i).trans hi⟩)
  · intro h hs
    obtain ⟨i, hi, he⟩ := (NativeFirstSuccess.seenBefore_eq_true _ _).mp hs
    let j : Fin r := ⟨i, hi⟩
    exact Bool.false_ne_true ((h j).symm.trans ((readAccepted_at L x j).symm.trans he))


private theorem prod_requires_all {I : Type*} [Fintype I] (condition : I → Prop) (f : I → ℂ) :
    (∏ j, if condition j then f j else 0) =
      if ∀ j, condition j then ∏ j, f j else 0 := by
  by_cases h : ∀ j, condition j
  · simp [h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem ampWeight_zero_sum (k : ℕ) : ∑ z : Qubits k, ampWeight (zeroState k) z = 1 := by
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [ampWeight, zeroState]
  · intro z _ hz
    simp [ampWeight, zeroState, hz]
  · simp

private def firstRequires {r d : ℕ} (event : Fin d) (i j : Fin r) (z : Qubits d) : Prop :=
  (j = i → z event = true) ∧ (j.val < i.val → z event = false)

private def firstValue {r k d : ℕ} (payload : Fin k ↪ Fin d) (states : Fin r → QState d)
    (i j : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) (z : Qubits d) : ℂ :=
  if j = i then star (states i z) * (embedOp M payload *ᵥ states i) z
  else ampWeight (states j) z

private noncomputable def firstFactor {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (states : Fin r → QState d) (i j : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) (z : Qubits d) : ℂ :=
  if firstRequires event i j z then firstValue payload states i j M z else 0

private theorem firstRequires_iff {n r k d : ℕ} (L : Layout n r k d) (x : Qubits n) (i : Fin r) :
    (∀ j, firstRequires L.eventWire i j (x ∘ trialWire L j)) ↔
      NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val = true := by
  rw [firstAt_trials]
  constructor
  · intro h
    exact ⟨(h i).1 rfl, fun j hj => (h j).2 hj⟩
  · rintro ⟨h1, h2⟩ j
    exact ⟨fun h => h ▸ h1, h2 j⟩

private theorem traceFirst_product {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (states : Fin r → QState d) (i : Fin r)
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let L := onBanks r payload event hSep
    let ψ := productState L states
    (∑ x : Qubits (width r k d), if NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val then
      star (ψ x) * (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ ψ) x else 0) =
      ∏ j, ∑ z : Qubits d, firstFactor payload event states i j M z := by
  let L := onBanks r payload event hSep
  let ψ := productState L states
  let factor := fun j => firstFactor payload event states i j M
  dsimp only
  have hPoint (x : Qubits (width r k d)) :
      (if NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val then
        star (ψ x) * (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ ψ) x else 0) =
      if Clean L x then ampWeight (zeroState k) (x ∘ fallbackWire L) * ∏ j, factor j (x ∘ trialWire L j) else 0 := by
    by_cases hc : Clean L x
    · rw [if_pos hc]
      have hFactors :
          (∏ j, factor j (x ∘ trialWire L j)) =
          if NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val
          then ∏ j, firstValue payload states i j M (x ∘ trialWire L j) else 0 := by
        change (∏ j, if firstRequires L.eventWire i j (x ∘ trialWire L j)
          then firstValue payload states i j M (x ∘ trialWire L j) else 0) = _
        rw [prod_requires_all]
        simp only [firstRequires_iff L x i]
      rw [hFactors]
      by_cases hs : NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val
      · simp only [hs, if_true]
        rw [productState_candidate_pair L states i x hc M, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hErased :
            (∏ j ∈ Finset.univ.erase i, firstValue payload states i j M (x ∘ trialWire L j)) =
              ∏ j ∈ Finset.univ.erase i, ampWeight (states j) (x ∘ trialWire L j) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [firstValue, (Finset.mem_erase.mp hj).1]
        rw [hErased]
        simp only [firstValue, if_true]
        have hp : L.payloadWire = payload := rfl
        rw [hp]
        ring
      · simp [hs]
    · have hz : ψ x = 0 := if_neg hc
      simp [hc, hz]
  calc
    _ = ∑ x, if Clean L x then ampWeight (zeroState k) (x ∘ fallbackWire L) *
        ∏ j, factor j (x ∘ trialWire L j) else 0 := Finset.sum_congr rfl (fun x _ => hPoint x)
    _ = ∑ u : Qubits k × (Fin r → Qubits d),
        ampWeight (zeroState k) u.1 * ∏ j, factor j (u.2 j) := by
      rw [sum_clean_onBanks payload event hSep]
      simp only [L, assemble_fallback, assemble_trial]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum]
      rw [← Finset.sum_mul, ampWeight_zero_sum, one_mul]
      exact (Fintype.prod_sum (fun j z => factor j z)).symm


private noncomputable def rejectFactor {d : ℕ} (event : Fin d) (state : QState d) (z : Qubits d) : ℂ :=
  if z event = false then ampWeight state z else 0

/-- The acceptance probability of one physical prefix trial. The full local
register can include the original quantum memory and retained raw reports. -/
noncomputable def eventProbability {d : ℕ} (event : Fin d) (state : QState d) : ℝ :=
  ∑ z, if z event then ‖state z‖ ^ 2 else 0

/-- Unnormalized expectation of a local payload effect on the event branch.
The event wire is retained, and the other history wires are traced out. -/
noncomputable def acceptedEffect {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (state : QState d) (M : Matrix (Qubits k) (Qubits k) ℂ) : ℂ :=
  ∑ z, if z event then star (state z) * (embedOp M payload *ᵥ state) z else 0

/-- The effect evaluated on the fresh zero fallback. -/
noncomputable def fallbackEffect {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) : ℂ :=
  ∑ z, star (zeroState k z) * (M *ᵥ zeroState k) z

private theorem traceFallback_product {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (states : Fin r → QState d)
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let L := onBanks r payload event hSep
    let ψ := productState L states
    (∑ x : Qubits (width r k d), if !(NativeFirstSuccess.seenBefore
      (NativeFirstSuccess.readAccepted L.selection x) r) then
      star (ψ x) * (embedOp M (fallbackWire L) *ᵥ ψ) x else 0) =
      (∏ j, ∑ z : Qubits d, rejectFactor event (states j) z) * fallbackEffect M := by
  let L := onBanks r payload event hSep
  let ψ := productState L states
  let f (z : Qubits k) := star (zeroState k z) * (M *ᵥ zeroState k) z
  let q (j : Fin r) := rejectFactor event (states j)
  dsimp only
  have hPoint (x : Qubits (width r k d)) :
      (if !(NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r) then
        star (ψ x) * (embedOp M (fallbackWire L) *ᵥ ψ) x else 0) =
      if Clean L x then (∏ j, q j (x ∘ trialWire L j)) * f (x ∘ fallbackWire L) else 0 := by
    by_cases hc : Clean L x
    · rw [if_pos hc]
      have hFactors :
          (∏ j, q j (x ∘ trialWire L j)) =
          if NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r = false
          then ∏ j, ampWeight (states j) (x ∘ trialWire L j) else 0 := by
        change (∏ j, if (x ∘ trialWire L j) L.eventWire = false
          then ampWeight (states j) (x ∘ trialWire L j) else 0) = _
        by_cases hNone : NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r = false
        · rw [if_pos hNone]
          apply Finset.prod_congr rfl
          intro j _
          rw [if_pos ((seenAll_trials L x).mp hNone j)]
        · rw [if_neg hNone]
          have hn : ¬∀ j, (x ∘ trialWire L j) L.eventWire = false :=
            fun h => hNone ((seenAll_trials L x).mpr h)
          push Not at hn
          obtain ⟨j, hj⟩ := hn
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hFactors]
      cases ha : NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r
      · simp only [Bool.not_false, if_true]
        exact productState_fallback_pair L states x hc M
      · simp
    · have hz : ψ x = 0 := if_neg hc
      simp [hc, hz]
  calc
    _ = ∑ x, if Clean L x then (∏ j, q j (x ∘ trialWire L j)) * f (x ∘ fallbackWire L) else 0 :=
      Finset.sum_congr rfl (fun x _ => hPoint x)
    _ = ∑ u : Qubits k × (Fin r → Qubits d), (∏ j, q j (u.2 j)) * f u.1 := by
      rw [sum_clean_onBanks payload event hSep]
      simp only [L, assemble_fallback, assemble_trial]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul]
      rw [← Finset.mul_sum]
      exact congrArg (· * fallbackEffect M) (Fintype.prod_sum (fun j z => q j z)).symm


private theorem ampWeight_norm {d : ℕ} (ψ : QState d) (z : Qubits d) :
    ampWeight ψ z = ↑(‖ψ z‖ ^ 2 : ℝ) := by
  change (starRingEnd ℂ) (ψ z) * ψ z = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem ampWeight_sum {d : ℕ} (ψ : QState d) (hNorm : bornWeight ψ = 1) :
    (∑ z, ampWeight ψ z) = 1 := by
  simp only [ampWeight_norm, ← Complex.ofReal_sum]
  exact_mod_cast hNorm

private theorem rejectFactor_sum {d : ℕ} (event : Fin d) (ψ : QState d) (hNorm : bornWeight ψ = 1) :
    (∑ z, rejectFactor event ψ z) = 1 - (↑(eventProbability event ψ) : ℂ) := by
  have hp : (∑ z, if z event then ampWeight ψ z else 0) = (↑(eventProbability event ψ) : ℂ) := by
    unfold eventProbability
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro z _
    cases z event <;> simp [ampWeight_norm]
  rw [← hp, ← ampWeight_sum ψ hNorm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun z _ => by cases hz : z event <;> simp [rejectFactor, hz])

private theorem firstFactor_sum_repeat {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (ψ : QState d) (hNorm : bornWeight ψ = 1) (i j : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (∑ z : Qubits d, firstFactor payload event (fun _ : Fin r => ψ) i j M z) =
      if j = i then acceptedEffect payload event ψ M else
        if j.val < i.val then 1 - (↑(eventProbability event ψ) : ℂ) else 1 := by
  by_cases hij : j = i
  · subst j
    simp [firstFactor, firstRequires, firstValue, acceptedEffect]
  · by_cases hj : j.val < i.val
    · simpa [firstFactor, firstRequires, firstValue, hij, hj, rejectFactor] using
        rejectFactor_sum event ψ hNorm
    · simpa [firstFactor, firstRequires, firstValue, hij, hj] using ampWeight_sum ψ hNorm

private theorem firstFactor_product_repeat {r k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (ψ : QState d) (hNorm : bornWeight ψ = 1) (i : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (∏ j, ∑ z : Qubits d, firstFactor payload event (fun _ : Fin r => ψ) i j M z) =
      (1 - (↑(eventProbability event ψ) : ℂ)) ^ i.val * acceptedEffect payload event ψ M := by
  let q : ℂ := 1 - (↑(eventProbability event ψ) : ℂ)
  let f := acceptedEffect payload event ψ M
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [firstFactor_sum_repeat payload event ψ hNorm]
  have hErase :
      (∏ j ∈ Finset.univ.erase i, if j = i then f else if j.val < i.val then q else 1) =
        ∏ j ∈ Finset.univ.erase i, if j.val < i.val then q else 1 := by
    exact Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)
  change f * (∏ j ∈ Finset.univ.erase i, if j = i then f else if j.val < i.val then q else 1) = q ^ i.val * f
  rw [hErase, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hSet : (Finset.univ.erase i).filter (fun j : Fin r => j.val < i.val) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨And.right, fun hj => ⟨ne_of_lt hj, hj⟩⟩
  rw [hSet, Fin.card_Iio, mul_comm]

/-- The physical repeated-prefix circuit realizes the exact geometric mixture
for every matrix effect on its retained output. The independent trials may
contain arbitrary live quantum memory and the saved history as spectators. -/
theorem circuit_effect_mixture {k d : ℕ} (r : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d)
    (hp : eventProbability event (runLayered program (zeroState d)) ≠ 0)
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let L := onBanks r payload event hSep
    let ψ := runLayered program (zeroState d)
    let p : ℂ := ↑(eventProbability event ψ)
    let out := runLayered (circuit L program) (zeroState (width r k d))
    (∑ x : Qubits (width r k d), star (out x) * (embedOp M (fallbackWire L) *ᵥ out) x) =
      (1 - (1 - p) ^ r) * (acceptedEffect payload event ψ M / p) +
        (1 - p) ^ r * fallbackEffect M := by
  let L := onBanks r payload event hSep
  let ψ := runLayered program (zeroState d)
  let p : ℂ := ↑(eventProbability event ψ)
  let q : ℂ := 1 - p
  let f := acceptedEffect payload event ψ M
  have hNorm : bornWeight ψ = 1 := (runLayered_preserves_born_weight program _).trans (bornWeight_zeroState d)
  have hP : p ≠ 0 := fun h => hp (Complex.ofReal_eq_zero.mp h)
  dsimp only
  rw [circuit_run, NativeFirstSuccess.circuit_effect_split _ _
    (fun x hx => productState_markers L _ x hx)]
  let res := productState L (fun _ => ψ)
  let firstTerm (i : Fin r) : ℂ := ∑ x : Qubits (width r k d),
    if NativeFirstSuccess.firstAt (NativeFirstSuccess.readAccepted L.selection x) i.val then
      star (res x) * (embedOp M (NativeFirstSuccess.candidateWire L.selection i) *ᵥ res) x else 0
  let fallbackTerm : ℂ := ∑ x : Qubits (width r k d),
    if !(NativeFirstSuccess.seenBefore (NativeFirstSuccess.readAccepted L.selection x) r) then
      star (res x) * (embedOp M (fallbackWire L) *ᵥ res) x else 0
  change (∑ i, firstTerm i) + fallbackTerm = (1 - q ^ r) * (f / p) + q ^ r * fallbackEffect M
  have hFirst (i : Fin r) : firstTerm i = q ^ i.val * f :=
    (traceFirst_product payload event hSep (fun _ => ψ) i M).trans
      (firstFactor_product_repeat payload event ψ hNorm i M)
  have hFallback : fallbackTerm = q ^ r * fallbackEffect M := calc
    _ = (∏ _j : Fin r, ∑ z : Qubits d, rejectFactor event ψ z) * fallbackEffect M :=
      traceFallback_product (r := r) payload event hSep (fun _ => ψ) M
    _ = _ := by simp only [rejectFactor_sum event ψ hNorm, q, p, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hFirst, hFallback]
  have hGeo : (∑ i : Fin r, q ^ i.val) * p = 1 - q ^ r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => q ^ i)]
    have h := geom_sum_mul q r
    dsimp only [q] at h ⊢
    linear_combination -h
  rw [← Finset.sum_mul, (eq_div_iff hP).mpr hGeo]
  ring

end QSampVerif.NativeIndependentPrefixes
