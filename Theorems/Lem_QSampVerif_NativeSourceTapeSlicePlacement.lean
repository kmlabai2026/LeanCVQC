import Theorems.Lem_QSampVerif_NativeSourceTapeStages

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- A chronological operation has its own raw, diagnosis, answer, and
guard tape cells together with the shared quantum chart. Other attempts'
tape cells remain separate in the same physical register. -/
def nativeSourceTapeSlicePlacement (n : ℕ) {size tape : ℕ} (e : Fin size ↪ Fin tape) :
    Fin (n+size) ↪ Fin (n+tape) :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin n)).sumMap e).trans finSumFinEquiv.toEmbedding)

theorem nativeSourceTapeSlicePlacement_core {n size tape : ℕ} (e : Fin size ↪ Fin tape) (j : Fin n) :
    nativeSourceTapeSlicePlacement n e (coreWire n size j) = coreWire n tape j := by
  simp only [nativeSourceTapeSlicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem nativeSourceTapeSlicePlacement_packet {n size tape : ℕ} (e : Fin size ↪ Fin tape) (j : Fin size) :
    nativeSourceTapeSlicePlacement n e (packetWire n size j) = packetWire n tape (e j) := by
  simp only [nativeSourceTapeSlicePlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,packetWire,
    Fin.natAddEmb_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem nativeSourceTapeSlicePlacement_packet_off {n size tape : ℕ} (e : Fin size ↪ Fin tape)
    (j : Fin tape) (hj : j ∉ Set.range e) :
    packetWire n tape j ∉ Set.range (nativeSourceTapeSlicePlacement n e) := by
  rintro ⟨i,hi⟩
  revert hi
  refine Fin.addCases ?_ ?_ i
  · intro q h
    change nativeSourceTapeSlicePlacement n e (coreWire n size q) = packetWire n tape j at h
    rw [nativeSourceTapeSlicePlacement_core] at h
    have hVal := congrArg Fin.val h
    change q.val = n+j.val at hVal
    omega
  · intro q h
    change nativeSourceTapeSlicePlacement n e (packetWire n size q) = packetWire n tape j at h
    rw [nativeSourceTapeSlicePlacement_packet] at h
    exact hj ⟨q,(packetWire n tape).injective h⟩

private theorem tapeSlice_replace_eq {size tape : ℕ} (e : Fin size ↪ Fin tape) (a b : Qubits tape) (c : Qubits size) :
    b = Steane.replaceBits e a c ↔ b ∘ e = c ∧ ∀ j, j ∉ Set.range e → b j = a j := by
  constructor
  · rintro rfl
    exact ⟨funext (Steane.replaceBits_inside e a c),fun j hj => Steane.replaceBits_outside e a c j hj⟩
  · rintro ⟨hIn,hOff⟩
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      exact (congrFun hIn i).trans (Steane.replaceBits_inside e a c i).symm
    · exact (hOff j hj).trans (Steane.replaceBits_outside e a c j hj).symm

/-- Place one complete native attempt on its own tape cells. Its state
on the common chart follows the exact local raw branches while every
other attempt's recorded tape keeps its original basis values. -/
theorem nativeSourceTapeSlicePlacement_guarded_run {n size tape : ℕ} {R : Type*} [Fintype R]
    (e : Fin size ↪ Fin tape) (C : Layered (n+size)) (a : Qubits tape) (ψ : QState n)
    (record : R → Qubits size) (ket : R → QState n) (guard : Qubits (n+size) → Bool)
    (hLocal : markedHistoryFiber guard true (runLayered C (withPacket ψ (a ∘ e))) =
      ∑ r, withPacket (ket r) (record r)) :
    markedHistoryFiber (fun x => guard (x ∘ nativeSourceTapeSlicePlacement n e)) true
      (runLayered (Steane.embedCircuit (nativeSourceTapeSlicePlacement n e) C) (withPacket ψ a)) =
      ∑ r, withPacket (ket r) (Steane.replaceBits e a (record r)) := by
  funext x
  let p := nativeSourceTapeSlicePlacement n e
  let b := x ∘ packetWire n tape
  let outside := ∀ j, j ∉ Set.range e → b j = a j
  have hCore (y : Qubits (n+size)) : Steane.replaceBits p x y ∘ coreWire n tape = y ∘ coreWire n size := by
    funext i
    exact (show Steane.replaceBits p x y (coreWire n tape i) = y (coreWire n size i) by
      rw [← nativeSourceTapeSlicePlacement_core e i]; exact Steane.replaceBits_inside p x y _)
  have hTape (y : Qubits (n+size)) :
      Steane.replaceBits p x y ∘ packetWire n tape = a ↔ (y ∘ packetWire n size = a ∘ e) ∧ outside := by
    have hInside (i : Fin size) :
        Steane.replaceBits p x y (packetWire n tape (e i)) = y (packetWire n size i) := by
      rw [← nativeSourceTapeSlicePlacement_packet e i]
      exact Steane.replaceBits_inside p x y _
    have hOutside (j : Fin tape) (hj : j ∉ Set.range e) :
        Steane.replaceBits p x y (packetWire n tape j) = b j :=
      Steane.replaceBits_outside p x y _ (nativeSourceTapeSlicePlacement_packet_off e j hj)
    constructor
    · intro h
      exact ⟨funext fun i => (hInside i).symm.trans (congrFun h (e i)),
        fun j hj => (hOutside j hj).symm.trans (congrFun h j)⟩
    · rintro ⟨h,hRest⟩
      funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hj
        exact (hInside i).trans (congrFun h i)
      · exact (hOutside j hj).trans (hRest j hj)
  have hOutCore : (x ∘ p) ∘ coreWire n size = x ∘ coreWire n tape :=
    funext fun i => congrArg x (nativeSourceTapeSlicePlacement_core e i)
  have hOutTape : (x ∘ p) ∘ packetWire n size = b ∘ e :=
    funext fun i => congrArg x (nativeSourceTapeSlicePlacement_packet e i)
  change (if guard (x ∘ p) = true then
    runLayered (Steane.embedCircuit p C) (withPacket ψ a) x else 0) = _
  rw [Steane.runEmbedded_apply,Finset.sum_apply]
  by_cases h : outside
  · have hIn : (fun y => withPacket ψ a (Steane.replaceBits p x y)) = withPacket ψ (a ∘ e) := by
      funext y
      simp only [withPacket,hCore,hTape,h,and_true]
    rw [hIn]
    change markedHistoryFiber guard true (runLayered C (withPacket ψ (a ∘ e))) (x ∘ p) = _
    rw [hLocal,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    change (if (x ∘ p) ∘ packetWire n size = record r then ket r ((x ∘ p) ∘ coreWire n size) else 0) =
      if b = Steane.replaceBits e a (record r) then ket r (x ∘ coreWire n tape) else 0
    rw [hOutCore]
    apply if_congr _ rfl rfl
    rw [hOutTape,tapeSlice_replace_eq]
    exact ⟨fun he => ⟨he,h⟩,And.left⟩
  · have hIn : (fun y => withPacket ψ a (Steane.replaceBits p x y)) = (0 : QState (n+size)) := by
      funext y
      simp only [withPacket,hTape,h,and_false,if_false,Pi.zero_apply]
    rw [hIn,show runLayered C (0 : QState (n+size)) (x ∘ p) = 0 from congrFun (Steane.runLayered_zero C) _]
    unfold outside at h
    simp only [ite_self,withPacket,show x ∘ packetWire n tape = b from rfl,tapeSlice_replace_eq,h,and_false,
      if_false,Finset.sum_const_zero]

end QSampVerif.HNTest.NativeLabel
