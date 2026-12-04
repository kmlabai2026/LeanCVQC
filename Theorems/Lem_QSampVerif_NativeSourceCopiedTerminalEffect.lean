import Theorems.Lem_QSampVerif_NativeSourceTapeTerminalPlacement

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

/-- The physical terminal copy preserves the original grouped effect
on every fixed source record. The effect acts on the live prover's
marginal, with arbitrary entanglement in retained source spectators. -/
theorem nativeSourceCopiedTerminal_event_eq_effect {r m p tape : ℕ}
    (src : Fin r ↪ Fin m) (place : Fin (r+tape) ↪ Fin p) (old : Fin tape ↪ Fin m)
    (W : Layered p) (accept : Qubits p → Bool) (a : Qubits tape) (ψ : QState m)
    (hBasis : ∀ x, ψ x ≠ 0 → x ∘ old = a)
    (E : Matrix (Qubits r) (Qubits r) ℂ)
    (hEffect : ∀ φ : QState r, (∑ y : Qubits p, if accept y then
      ‖runLayered W (Steane.onRegister place (withPacket φ a)) y‖^2 else 0) = (quad E φ).re) :
    let dst := (coreWire r tape).trans place
    let new := (packetWire r tape).trans place
    let e := nativeSourceTerminalPlacement src dst
    (∑ x : Qubits (m+p), if accept (x ∘ e) then
      ‖runLayered (nativeSourceCopiedTerminal src dst old new W) (withPacket ψ (fun _ => false)) x‖^2 else 0) =
      (E * referenceMarginal src (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  intro dst new e
  rw [nativeSourceCopiedTerminal_run src dst old new W ψ a hBasis,nativeSourcePlacedTerminal_event_fibers]
  let sourceSplit := wireSubsetBasisEquiv src
  let split := wireSubsetBasisEquiv e
  let original := {j : Fin m // j ∉ Set.range src}
  let extra := {j : Fin (m+p) // j ∉ Set.range e}
  let pos := nativeSourceTerminalSpectators src dst
  let specs : ((original → Bool) × Qubits r) ≃ (extra → Bool) :=
    (Equiv.sumArrowEquivProdArrow original (Fin r) Bool).symm.trans (Equiv.arrowCongr pos (Equiv.refl Bool))
  let seed := Steane.replaceBits new (fun _ => false) a
  let sourceFiber (q : original → Bool) (u : Qubits r) := ψ (sourceSplit.symm (u,q))
  let terminalFiber (q : extra → Bool) (y : Qubits p) := withPacket ψ seed (split.symm (y,q))
  have hDisjoint (i : Fin r) (j : Fin tape) : dst i ≠ new j := by
    intro h
    have he := congrArg Fin.val (place.injective h)
    change i.val = r+j.val at he
    omega
  have hRange (j : Fin p) : j ∈ Set.range place ↔ j ∈ Set.range dst ∨ j ∈ Set.range new := by
    constructor
    · rintro ⟨k,rfl⟩
      refine Fin.addCases ?_ ?_ k
      · exact fun i => Or.inl ⟨i,rfl⟩
      · exact fun i => Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨coreWire r tape i,rfl⟩
      · exact ⟨packetWire r tape j,rfl⟩
  have hFiber (q : original → Bool) (b : Qubits r) (y : Qubits p) :
      terminalFiber (specs (q,b)) y =
        if b = (fun _ => false) then Steane.onRegister place (withPacket (sourceFiber q) a) y else 0 := by
    let x := split.symm (y,specs (q,b))
    have hX : split x = (y,specs (q,b)) := split.apply_symm_apply _
    have hData : x ∘ e = y := congrArg Prod.fst hX
    have hSide : (fun j : extra => x j.val) = specs (q,b) := congrArg Prod.snd hX
    have hOld (i : original) : x (coreWire m p i.val) = q i := by
      have h := congrFun hSide (pos (.inl i))
      change x (coreWire m p i.val) = _ at h
      unfold specs at h
      simpa only [Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_apply,Equiv.symm_apply_apply,
        Equiv.sumArrowEquivProdArrow_symm_apply_inl] using h
    have hUnused (i : Fin r) : x (packetWire m p (dst i)) = b i := by
      have h := congrFun hSide (pos (.inr i))
      change x (packetWire m p (dst i)) = _ at h
      unfold specs at h
      simpa only [Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_apply,Equiv.symm_apply_apply,
        Equiv.sumArrowEquivProdArrow_symm_apply_inr] using h
    have hFresh (j : Fin p) (hj : j ∉ Set.range dst) : x (packetWire m p j) = y j :=
      (congrArg x (nativeSourceTerminalPlacement_fresh src dst j hj)).symm.trans (congrFun hData j)
    have hCore : x ∘ coreWire m p = sourceSplit.symm (y ∘ dst,q) := by
      apply sourceSplit.injective
      rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · funext i
        exact (congrArg x (nativeSourceTerminalPlacement_shared src dst i)).symm.trans (congrFun hData (dst i))
      · funext i
        exact hOld i
    have hBank : x ∘ packetWire m p = seed ↔ b = (fun _ => false) ∧ Steane.outsideZero place y ∧ y ∘ new = a := by
      constructor
      · intro h
        refine ⟨?_,?_,?_⟩
        · funext j
          exact ((hUnused j).symm.trans (congrFun h (dst j))).trans
            (Steane.replaceBits_outside new _ _ _ (fun ⟨i,hi⟩ => hDisjoint j i hi.symm))
        · intro j hj
          have hn : j ∉ Set.range new := fun hm => hj ((hRange j).mpr (Or.inr hm))
          have hd : j ∉ Set.range dst := fun hm => hj ((hRange j).mpr (Or.inl hm))
          exact ((hFresh j hd).symm.trans (congrFun h j)).trans (Steane.replaceBits_outside new _ _ j hn)
        · funext i
          exact ((hFresh (new i) (fun ⟨j,hj⟩ => hDisjoint j i hj)).symm.trans (congrFun h (new i))).trans
            (Steane.replaceBits_inside new _ _ i)
      · rintro ⟨hb,hClean,hTape⟩
        funext j
        by_cases hd : j ∈ Set.range dst
        · obtain ⟨i,rfl⟩ := hd
          exact ((hUnused i).trans (congrFun hb i)).trans
            (Steane.replaceBits_outside new (fun _ => false) a _ (fun ⟨j,hj⟩ => hDisjoint i j hj.symm)).symm
        · by_cases hn : j ∈ Set.range new
          · obtain ⟨i,rfl⟩ := hn
            exact ((hFresh (new i) hd).trans (congrFun hTape i)).trans (Steane.replaceBits_inside new _ _ i).symm
          · exact ((hFresh j hd).trans (hClean j (fun he => ((hRange j).mp he).elim hd hn))).trans
              (Steane.replaceBits_outside new (fun _ => false) a j hn).symm
    change withPacket ψ seed x = _
    simp only [withPacket,hCore,Steane.onRegister,hBank]
    change (if b = (fun _ => false) ∧ Steane.outsideZero place y ∧ y ∘ new = a then sourceFiber q (y ∘ dst) else 0) =
      (if b = (fun _ => false) then if Steane.outsideZero place y then
        if y ∘ new = a then sourceFiber q (y ∘ dst) else 0 else 0 else 0)
    by_cases hb : b = (fun _ => false) <;> by_cases hC : Steane.outsideZero place y <;>
      by_cases hR : y ∘ new = a <;> simp [hb,hC,hR]
  let value (q : extra → Bool) := ∑ y : Qubits p, if accept y then ‖runLayered W (terminalFiber q) y‖^2 else 0
  change (∑ q, value q) = _
  rw [← specs.sum_comp value,Fintype.sum_prod_type]
  have hSum (q : original → Bool) : (∑ b : Qubits r, value (specs (q,b))) = (quad E (sourceFiber q)).re := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · have h := funext (hFiber q (fun _ => false))
      simp only [if_true] at h
      unfold value
      rw [h]
      exact hEffect (sourceFiber q)
    · intro b _ hb
      have h := funext (hFiber q b)
      simp only [if_neg hb] at h
      change terminalFiber (specs (q,b)) = 0 at h
      unfold value
      rw [h,← nativeCircuitLinear_apply,map_zero]
      simp
    · simp
  simp only [hSum]
  rw [← Complex.re_sum,referenceMarginal_quad_trace]

end QSampVerif.HNTest.NativeLabel
