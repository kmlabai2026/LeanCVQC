import Theorems.Lem_QSampVerif_NativeSourceGrowingCircuit
import Theorems.Lem_QSampVerif_NativePacketCpaRounds

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- Compile the post-challenge stages at their fixed eventual wire
width, starting at the actual selected chart index. -/
def nativeSourceGrowingFrom (n k : ℕ) (preparation : Layered (nativeSourceWidth n k)) :
    (extra : ℕ) → (∀ j : Fin extra, Layered (nativeSourceWidth n (k+j.val+1))) → Layered (nativeSourceWidth n (k+extra))
  | 0, _ => preparation
  | extra+1, C =>
    let earlier : Layered (nativeSourceWidth n (k+(extra+1))) :=
      Steane.embedCircuit (regularTagInputWire (nativeSourceWidth n (k+extra)))
        (nativeSourceGrowingFrom n k preparation extra (fun j => C j.castSucc))
    let last : Layered (nativeSourceWidth n (k+(extra+1))) := C (Fin.last extra)
    earlier ++ last

private theorem embedSourceCircuit_append {n m : ℕ} (e : Fin n ↪ Fin m) (a b : Layered n) :
    Steane.embedCircuit e (a++b) = Steane.embedCircuit e a ++ Steane.embedCircuit e b :=
  List.map_append

private theorem embedSourceCircuit_trans {n m p : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin p)
    (c : Layered n) :
    Steane.embedCircuit f (Steane.embedCircuit e c) = Steane.embedCircuit (e.trans f) c := by
  have hi (i : Instr n) : Steane.embedInstr f (Steane.embedInstr e i) = Steane.embedInstr (e.trans f) i := by cases i <;> rfl
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change (List.map (Steane.embedInstr f) (List.map (Steane.embedInstr e) l)) ::
      Steane.embedCircuit f (Steane.embedCircuit e ls) =
      List.map (Steane.embedInstr (e.trans f)) l :: Steane.embedCircuit (e.trans f) ls
    rw [ih,List.map_map]
    exact congrArg (fun h => List.map h l :: Steane.embedCircuit (e.trans f) ls) (funext hi)

/-- A single physical source word splits exactly into the preparation
and a suffix. No later circuit alters the placement of the preparation or
moves the opaque challenged packet to an earlier stage. -/
theorem nativeSourceGrowingFrom_cut (n k extra : ℕ)
    (preparation : Layered (nativeSourceWidth n k))
    (C : ∀ j : Fin extra, Layered (nativeSourceWidth n (k+j.val+1))) :
    nativeSourceGrowingFrom n k preparation extra C =
      Steane.embedCircuit (nativeSourceFuturePlacement n k extra) preparation ++ nativeSourceGrowingFrom n k [] extra C := by
  induction extra with
  | zero =>
    have h : Steane.embedCircuit (Function.Embedding.refl (Fin (nativeSourceWidth n k))) preparation = preparation := by
      have hi (a : Instr (nativeSourceWidth n k)) : Steane.embedInstr (Function.Embedding.refl _) a = a := by
        cases a <;> rfl
      induction preparation with
      | nil => rfl
      | cons l ls ih =>
        change List.map _ l :: Steane.embedCircuit (Function.Embedding.refl _) ls = l::ls
        have he : Steane.embedInstr (Function.Embedding.refl (Fin (nativeSourceWidth n k))) = id := funext hi
        rw [ih,he,List.map_id]
    simp only [nativeSourceGrowingFrom,nativeSourceFuturePlacement,h,List.append_nil]
  | succ extra ih =>
    simp only [nativeSourceGrowingFrom,nativeSourceFuturePlacement,ih,embedSourceCircuit_append,embedSourceCircuit_trans,List.append_assoc]

/-- On the fixed output register, running the physically placed partial
preparation matches the exact live state, with future chart
wires still untouched and in their initial zero state. -/
theorem nativeSourceGrowingCut_prepared (n k extra : ℕ)
    (C : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1))) (ψ : QState n) :
    runLayered (Steane.embedCircuit (nativeSourceFuturePlacement n k extra) (nativeSourceGrowingCircuit n k C))
      (Steane.onRegister (nativeSourceLiveCore n (k+extra)) ψ) =
    Steane.onRegister (nativeSourceFuturePlacement n k extra) (nativeSourceGrowingState n ψ k C) := by
  rw [← nativeSourceLiveCore_trans_future,← Steane.onRegister_comp,Steane.run_onRegister,nativeSourceGrowingCircuit_run]

/-- Place the original challenged response between the prepared and
remaining source words. Its address lists retain their order and
multiplicities, as required for repeated original prover inputs. -/
def nativeSourceGrowingChallenge (n k extra : ℕ)
    (preparation : Layered (nativeSourceWidth n k)) (first : RoundStep (nativeSourceWidth n k))
    (tail : Layered (nativeSourceWidth n (k+extra))) (answer : Fin (nativeSourceWidth n (k+extra))) :
    NativePacket.FixedPacketTest (nativeSourceWidth n (k+extra)) :=
  ⟨Steane.embedCircuit (nativeSourceFuturePlacement n k extra) preparation,
    placeSourceRound (nativeSourceFuturePlacement n k extra) first,tail,answer⟩

/-- On every actual encoded challenge string the fixed larger preparation
and the challenged first step return the expected live state,
independently of how the later stages will use the fresh workspace. -/
theorem nativeSourceGrowingChallenge_first (n k extra : ℕ)
    (C : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1))) (first : RoundStep (nativeSourceWidth n k))
    (tail : Layered (nativeSourceWidth n (k+extra))) (answer : Fin (nativeSourceWidth n (k+extra))) (msg : Str)
    (ψ : QState n) :
    let T := nativeSourceGrowingChallenge n k extra (nativeSourceGrowingCircuit n k C) first tail answer
    runLayered T.first.circ (loadX T.first.inW msg
      (runLayered T.prepare (Steane.onRegister (nativeSourceLiveCore n (k+extra)) ψ))) =
    Steane.onRegister (nativeSourceFuturePlacement n k extra)
      (runLayered first.circ (loadX first.inW msg (nativeSourceGrowingState n ψ k C))) := by
  intro T
  let e := nativeSourceFuturePlacement n k extra
  change runLayered (Steane.embedCircuit e first.circ) (loadX (first.inW.map e) msg
    (runLayered (Steane.embedCircuit e (nativeSourceGrowingCircuit n k C))
      (Steane.onRegister (nativeSourceLiveCore n (k+extra)) ψ))) = _
  rw [nativeSourceGrowingCut_prepared,Steane.onRegister_loadX,Steane.run_onRegister]

end QSampVerif.HNTest.NativeLabel
