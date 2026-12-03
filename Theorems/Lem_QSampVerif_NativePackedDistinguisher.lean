import Theorems.Lem_QSampVerif_NativeAdaptiveTapeSchedule
import Theorems.Lem_QSampVerif_NativeSharedHonestEvents

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private theorem withPacket_sum_norm_sq {n tape : ℕ} {I : Type} [Fintype I] (record : I → Qubits tape)
    (hRecord : Function.Injective record) (ψ : I → QState n) (x : Qubits (n+tape)) :
    ‖(∑ p, withPacket (ψ p) (record p)) x‖^2 = ∑ p, ‖withPacket (ψ p) (record p) x‖^2 := by
  let branch (p : I) := withPacket (ψ p) (record p)
  have hAt (p : I) (x : Qubits (n+tape)) (h : x ∘ packetWire n tape ≠ record p) : branch p x = 0 := by
    simp only [branch,withPacket,if_neg h]
  change ‖(∑ p, branch p) x‖^2 = ∑ p, ‖branch p x‖^2
  rw [Finset.sum_apply]
  by_cases hex : ∃ p, x ∘ packetWire n tape = record p
  · obtain ⟨p,hp⟩ := hex
    have hOther (q : I) (hq : q ≠ p) : branch q x = 0 :=
      hAt q x (fun he => hq (hRecord (he.symm.trans hp)))
    rw [Finset.sum_eq_single p (fun q _ hq => hOther q hq) (by simp),
      Finset.sum_eq_single p (fun q _ hq => by rw [hOther q hq]; simp) (by simp)]
  · have hz (p : I) : branch p x = 0 := hAt p x (fun he => hex ⟨p,he⟩)
    simp only [hz,Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]

/-- Distinct copied transcript packets permit a final event that reads
both the classical packet and a separate live quantum output wire. -/
theorem withPacket_sum_jointEvent {n tape : ℕ} {I : Type} [Fintype I] (record : I → Qubits tape)
    (hRecord : Function.Injective record) (ψ : I → QState n) (event : Qubits n → Qubits tape → Bool) :
    (∑ x : Qubits (n+tape), if event (x ∘ coreWire n tape) (x ∘ packetWire n tape)
      then ‖(∑ p, withPacket (ψ p) (record p)) x‖^2 else 0) =
      ∑ p, ∑ y : Qubits n, if event y (record p) then ‖ψ p y‖^2 else 0 := by
  let branch (p : I) := withPacket (ψ p) (record p)
  have hAt (p : I) (x : Qubits (n+tape)) (h : x ∘ packetWire n tape ≠ record p) : branch p x = 0 := by
    simp only [branch,withPacket,if_neg h]
  have hBorn (x : Qubits (n+tape)) : ‖(∑ p, branch p) x‖^2 = ∑ p, ‖branch p x‖^2 :=
    withPacket_sum_norm_sq record hRecord ψ x
  calc
    _ = ∑ x : Qubits (n+tape), ∑ p : I,
        if event (x ∘ coreWire n tape) (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change (if event (x ∘ coreWire n tape) (x ∘ packetWire n tape) then ‖(∑ p, branch p) x‖^2 else 0) = _
      rw [hBorn]
      split <;> simp_all
    _ = ∑ p : I, ∑ x : Qubits (n+tape),
        if event (x ∘ coreWire n tape) (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ∑ x : Qubits (n+tape), if event (x ∘ coreWire n tape) (record p) then ‖branch p x‖^2 else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases he : x ∘ packetWire n tape = record p
          · rw [he]
          · rw [hAt p x he]
            simp
        _ = _ := withPacket_event (ψ p) (record p) (fun y => event y (record p))

/-- A real weight read from a distinct recorded packet can be summed
before or after measuring its branch. -/
theorem withPacket_sum_weight {n tape : ℕ} {I : Type} [Fintype I] (record : I → Qubits tape)
    (hRecord : Function.Injective record) (ψ : I → QState n) (weight : Qubits tape → ℝ) :
    (∑ x : Qubits (n+tape), weight (x ∘ packetWire n tape) * ‖(∑ p, withPacket (ψ p) (record p)) x‖^2) =
      ∑ p, weight (record p) * bornWeight (ψ p) := by
  let branch (p : I) := withPacket (ψ p) (record p)
  have hBorn (x : Qubits (n+tape)) : ‖(∑ p, branch p) x‖^2 = ∑ p, ‖branch p x‖^2 :=
    withPacket_sum_norm_sq record hRecord ψ x
  calc
    _ = ∑ x : Qubits (n+tape), ∑ p : I, weight (x ∘ packetWire n tape) * ‖branch p x‖^2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hBorn,Finset.mul_sum]
    _ = ∑ p : I, ∑ x : Qubits (n+tape), weight (x ∘ packetWire n tape) * ‖branch p x‖^2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ∑ x : Qubits (n+tape), weight (record p) * ‖branch p x‖^2 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases he : x ∘ packetWire n tape = record p
          · rw [he]
          · simp [branch,withPacket,he]
        _ = _ := by
          rw [← Finset.mul_sum]
          congr 1
          simpa only [branch,bornWeight,if_true] using withPacket_event (ψ p) (record p) (fun _ => true)

private theorem packet_core_ne (n tape : ℕ) (j : Fin tape) (i : Fin n) :
    packetWire n tape j ≠ coreWire n tape i := by
  intro h
  have hs := congrArg Fin.val h
  change n+j.val=i.val at hs
  omega

/-- Load the actual padded verifier output into the supplied quantum
distinguisher using read-only transcript bits, then run its circuit. -/
def packedDistinguisher {tape : ℕ} (D : QDistinguisher) (h : D.inW.Nodup) (bank : Fin D.inW.length ↪ Fin tape) :
    Layered (D.n+tape) :=
  transfer D.inW h (coreWire D.n tape) (bank.trans (packetWire D.n tape)) (fun i j => packet_core_ne D.n tape (bank i) j) ++
    Steane.embedCircuit (coreWire D.n tape) D.circ

theorem packedDistinguisher_valid {tape : ℕ} (D : QDistinguisher) (h : D.Valid) (bank : Fin D.inW.length ↪ Fin tape) :
    ∀ l ∈ packedDistinguisher D h.1 bank, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact transfer_valid D.inW h.1 (coreWire D.n tape) (bank.trans (packetWire D.n tape))
      (fun i j => packet_core_ne D.n tape (bank i) j) l hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ h.2 l hl

theorem packedDistinguisher_size_le {tape : ℕ} (D : QDistinguisher) (h : D.inW.Nodup) (bank : Fin D.inW.length ↪ Fin tape) :
    numInstr (packedDistinguisher D h bank) ≤ D.inW.length+numInstr D.circ := by
  have hApp {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
  simp only [packedDistinguisher,hApp,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_right (transfer_numInstr_le ..) _

set_option backward.isDefEq.respectTransparency false in
private theorem packedDistinguisher_run {tape : ℕ} (D : QDistinguisher) (h : D.inW.Nodup) (bank : Fin D.inW.length ↪ Fin tape)
    (a : Qubits tape) (o : Option Str) (hBit : ∀ i, a (bank i) = (padEnc (encOpt o)).getD i.val false) :
    runLayered (packedDistinguisher D h bank) (withPacket (zeroState D.n) a) =
      withPacket (runLayered D.circ (loadX D.inW (padEnc (encOpt o)) (zeroState D.n))) a := by
  let load := transfer D.inW h (coreWire D.n tape) (bank.trans (packetWire D.n tape))
    (fun i j => packet_core_ne D.n tape (bank i) j)
  let circuit := Steane.embedCircuit (coreWire D.n tape) D.circ
  let initial := withPacket (zeroState D.n) a
  have hRun : runLayered (load++circuit) initial = runLayered circuit (runLayered load initial) := List.foldl_append ..
  change runLayered (load++circuit) initial = _
  rw [hRun]
  have hLoad := withPacket_transfer D.inW h bank (padEnc (encOpt o)) (zeroState D.n) a hBit
  change runLayered (Steane.embedCircuit (coreWire D.n tape) D.circ) (runLayered load initial) = _
  rw [show runLayered load initial = _ from hLoad,withPacket_embed]

private theorem packetZeroCore_expand {n tape : ℕ} (ψ : QState tape) :
    Steane.onRegister (packetWire n tape) ψ = ∑ a : Qubits tape, ψ a • withPacket (zeroState n) a := by
  classical
  funext x
  let p := x ∘ packetWire n tape
  have hOutside : Steane.outsideZero (packetWire n tape) x ↔ x ∘ coreWire n tape = (fun _ => false) := by
    constructor
    · intro h
      funext i
      exact h (coreWire n tape i) (fun ⟨j,hj⟩ => packet_core_ne n tape j i hj)
    · intro h i hi
      refine Fin.addCases (motive := fun j => j ∉ Set.range (packetWire n tape) → x j = false) (fun k _ => congrFun h k)
        (fun j hj => False.elim (hj ⟨j,rfl⟩)) i hi
  rw [Finset.sum_apply,Finset.sum_eq_single p]
  · by_cases h : x ∘ coreWire n tape = (fun _ => false)
    · simp [Steane.onRegister,hOutside,h,withPacket,zeroState,p]
    · simp [Steane.onRegister,hOutside,h,withPacket,zeroState,p]
  · intro q _ hq
    simp only [Pi.smul_apply,withPacket,show x ∘ packetWire n tape ≠ q from hq.symm,if_false,smul_zero]
  · simp

/-- Running the original quantum distinguisher on a coherent packed
verifier output gives its exact acceptance weight on every enabled
transcript. Disabled branches contribute zero to the joint event. -/
theorem packedDistinguisher_jointAcceptance {tape : ℕ} (D : QDistinguisher) (h : D.inW.Nodup)
    (bank : Fin D.inW.length ↪ Fin tape) (ψ : QState tape) (output : Qubits tape → Option Str) (enabled : Qubits tape → Bool)
    (hBit : ∀ a, ψ a ≠ 0 → ∀ i, a (bank i) = (padEnc (encOpt (output a))).getD i.val false) :
    (∑ x : Qubits (D.n+tape), if enabled (x ∘ packetWire D.n tape) && x (coreWire D.n tape D.outWire)
      then ‖runLayered (packedDistinguisher D h bank) (Steane.onRegister (packetWire D.n tape) ψ) x‖^2 else 0) =
      ∑ a, if enabled a then ‖ψ a‖^2 * D.accept (output a) else 0 := by
  classical
  let final (a : Qubits tape) : QState D.n := runLayered D.circ (loadX D.inW (padEnc (encOpt (output a))) (zeroState D.n))
  have hRun : runLayered (packedDistinguisher D h bank) (Steane.onRegister (packetWire D.n tape) ψ) =
      ∑ a : Qubits tape, withPacket (ψ a • final a) a := by
    rw [packetZeroCore_expand,← nativeCircuitLinear_apply,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul,nativeCircuitLinear_apply]
    by_cases ha : ψ a = 0
    · simp only [ha,zero_smul]
      funext x
      simp only [withPacket,Pi.zero_apply,ite_self]
    · rw [packedDistinguisher_run _ _ _ _ _ (hBit a ha)]
      funext x
      simp only [withPacket,Pi.smul_apply,smul_ite,smul_zero,final]
  rw [hRun]
  let event (y : Qubits D.n) (a : Qubits tape) := enabled a && y D.outWire
  change (∑ x : Qubits (D.n+tape), if event (x ∘ coreWire D.n tape) (x ∘ packetWire D.n tape)
      then ‖(∑ a, withPacket (ψ a • final a) a) x‖^2 else 0) = _
  refine (withPacket_sum_jointEvent (fun a : Qubits tape => a) (fun _ _ h => h) (fun a => ψ a • final a) event).trans ?_
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [event,id]
  by_cases he : enabled a = true
  · rw [if_pos he]
    unfold QDistinguisher.accept
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [he,Bool.true_and,Pi.smul_apply]
    by_cases hy : y D.outWire = true
    · simp only [if_pos hy,smul_eq_mul,Complex.norm_mul,mul_pow,final]
    · simp only [if_neg hy,mul_zero]
  · simp only [Bool.eq_false_of_not_eq_true he,Bool.false_and,Bool.false_eq_true,if_false,Finset.sum_const_zero]

end QSampVerif.NativeFixedTranscript
