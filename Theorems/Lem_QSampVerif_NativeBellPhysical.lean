import Theorems.Lem_QSampVerif_NativePacketSemantics
import Theorems.Lem_QSampVerif_NativeAuthenticatedGateProgram
import Theorems.Lem_QSampVerif_NativeAuthenticatedBellReply
import Theorems.Lem_QSampVerif_CCZPhysicalBellMatrices
import Theorems.Lem_QSampVerif_CCZSequentialBellReads
import Theorems.Lem_QSampVerif_CCZNativeLoadedRounds

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical Matrix

/-- Pair register slots occur in the literal first-packet, second-packet
order of the Bell command. -/
def bellPacketBasis (v pairs : ℕ) : RegisterBasis v (pairs*2) ≃ (Fin pairs → BellRecord v) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Report v))).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ : Fin pairs => finTwoArrowEquiv (Report v)))

@[simp] theorem bellPacketBasis_left {v pairs : ℕ} (x : RegisterBasis v (pairs*2)) (i : Fin pairs) :
    (bellPacketBasis v pairs x i).1 = x (bellReadPacketRole i 0) := rfl

@[simp] theorem bellPacketBasis_right {v pairs : ℕ} (x : RegisterBasis v (pairs*2)) (i : Fin pairs) :
    (bellPacketBasis v pairs x i).2 = x (bellReadPacketRole i 1) := rfl

private theorem bellCnotChart {v pairs : ℕ} (i : Fin pairs) (x : RegisterBasis v (pairs*2)) :
    bellPacketBasis v pairs (Function.update x (bellReadPacketRole i 1)
      (x (bellReadPacketRole i 1) + x (bellReadPacketRole i 0))) =
      Function.update (bellPacketBasis v pairs x) i ((bellPacketBasis v pairs x i).1,
        (bellPacketBasis v pairs x i).2 + (bellPacketBasis v pairs x i).1) := by
  have hSlot {j k : Fin pairs} {b c : Fin 2} (h : bellReadPacketRole j b = bellReadPacketRole k c) :
      j = k ∧ b = c := Prod.ext_iff.mp (finProdFinEquiv.injective h)
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact Prod.ext (Function.update_of_ne (fun he => (by decide : (0 : Fin 2) ≠ 1) (hSlot he).2) ..)
      (Function.update_self ..)
  · rw [Function.update_of_ne h]
    exact Prod.ext (Function.update_of_ne (fun he => h (hSlot he).1) ..)
      (Function.update_of_ne (fun he => h (hSlot he).1) ..)

private def cnotPairTable {v pairs : ℕ} (s : List (Fin pairs)) (x : Fin pairs → BellRecord v) : Fin pairs → BellRecord v :=
  fun i => if i ∈ s then ((x i).1,(x i).2 + (x i).1) else x i

private theorem cnotPairTable_cons {v pairs : ℕ} (i : Fin pairs) (ls : List (Fin pairs)) (h : i ∉ ls)
    (x : Fin pairs → BellRecord v) :
    Function.update (cnotPairTable ls x) i (((cnotPairTable ls x i).1),
      (cnotPairTable ls x i).2 + (cnotPairTable ls x i).1) = cnotPairTable (i::ls) x := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [cnotPairTable,h]
  · simp [cnotPairTable,hji]

private theorem runBellCnotPairs {Ref : Type*} {v pairs : ℕ} (ls : List (Fin pairs))
    (h : ls.Nodup) (φ : (Fin pairs → BellRecord v) → Ref → ℂ) (x : RegisterBasis v (pairs*2)) (r : Ref) :
    runPacketCipher (ls.map (CipherPacketGate.cnot ∘ bellReadAddressPair))
      (fun a => φ (bellPacketBasis v pairs a)) x r = φ (cnotPairTable ls (bellPacketBasis v pairs x)) r := by
  induction ls generalizing φ with
  | nil => rfl
  | cons i ls ih =>
    rw [List.nodup_cons] at h
    let F (a : Fin pairs → BellRecord v) := φ (Function.update a i ((a i).1,(a i).2 + (a i).1))
    have hh : applyPacketGate (.cnot (bellReadAddressPair i)) (fun a => φ (bellPacketBasis v pairs a)) =
        fun a : RegisterBasis v (pairs*2) => F (bellPacketBasis v pairs a) := by
      funext a t
      change φ (bellPacketBasis v pairs (Function.update a (bellReadPacketRole i 1)
        (a (bellReadPacketRole i 1) + a (bellReadPacketRole i 0)))) t = _
      rw [bellCnotChart]
    change runPacketCipher (ls.map (CipherPacketGate.cnot ∘ bellReadAddressPair))
      (applyPacketGate (.cnot (bellReadAddressPair i)) (fun a => φ (bellPacketBasis v pairs a))) x r = _
    rw [hh, ih h.2 F]
    unfold F
    rw [cnotPairTable_cons i ls h.1]

/-- At the midpoint of a Bell command the full ciphertext pair table has
its CNOTs applied, including when all the pairs share an entangled input. -/
theorem runBellCnotWord {Ref : Type*} {v pairs : ℕ} (φ : (Fin pairs → BellRecord v) → Ref → ℂ)
    (x : RegisterBasis v (pairs*2)) (r : Ref) :
    runPacketCipher ((List.finRange pairs).map (CipherPacketGate.cnot ∘ bellReadAddressPair))
      (fun a => φ (bellPacketBasis v pairs a)) x r =
      φ (fun i => ((bellPacketBasis v pairs x i).1,
        (bellPacketBasis v pairs x i).2 + (bellPacketBasis v pairs x i).1)) r := by
  rw [runBellCnotPairs _ (List.nodup_finRange _) φ]
  congr 1
  funext i
  simp [cnotPairTable]

private noncomputable def bellFourierAt {Ref : Type*} {v pairs : ℕ} (i : Fin pairs)
    (φ : (Fin pairs → BellRecord v) → Ref → ℂ) (a : Fin pairs → BellRecord v) (r : Ref) : ℂ :=
  TrapCode.fourier (fun b t => φ (Function.update a i (b,(a i).2)) t) (a i).1 r

private theorem bellHChart {v pairs : ℕ} (i : Fin pairs) (x : RegisterBasis v (pairs*2)) (a : Report v) :
    bellPacketBasis v pairs (Function.update x (bellReadPacketRole i 0) a) =
      Function.update (bellPacketBasis v pairs x) i (a,(bellPacketBasis v pairs x i).2) := by
  have hSlot {j k : Fin pairs} {b c : Fin 2} (h : bellReadPacketRole j b = bellReadPacketRole k c) :
      j = k ∧ b = c := Prod.ext_iff.mp (finProdFinEquiv.injective h)
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact Prod.ext (Function.update_self ..)
      (Function.update_of_ne (fun he => (by decide : (1 : Fin 2) ≠ 0) (hSlot he).2) ..)
  · rw [Function.update_of_ne h]
    exact Prod.ext (Function.update_of_ne (fun he => h (hSlot he).1) ..)
      (Function.update_of_ne (fun he => h (hSlot he).1) ..)

private theorem runBellH_congr {Ref : Type*} {v pairs : ℕ} (ls : List (Fin pairs))
    (φ : (Fin pairs → BellRecord v) → Ref → ℂ) (x : RegisterBasis v (pairs*2)) (r : Ref) :
    runPacketCipher (ls.map (fun i => CipherPacketGate.hadamard (bellReadPacketRole i 0)))
      (fun a => φ (bellPacketBasis v pairs a)) x r =
        ls.foldl (fun ψ i => bellFourierAt i ψ) φ (bellPacketBasis v pairs x) r := by
  induction ls generalizing φ with
  | nil => rfl
  | cons i ls ih =>
    have hh : applyPacketGate (.hadamard (bellReadPacketRole i 0))
        (fun a => φ (bellPacketBasis v pairs a)) =
        fun a : RegisterBasis v (pairs*2) => bellFourierAt i φ (bellPacketBasis v pairs a) := by
      funext a t
      change TrapCode.fourier (fun b r => φ (bellPacketBasis v pairs (Function.update a (bellReadPacketRole i 0) b)) r)
        (a (bellReadPacketRole i 0)) t = bellFourierAt i φ (bellPacketBasis v pairs a) t
      have hIn : (fun b r => φ (bellPacketBasis v pairs (Function.update a (bellReadPacketRole i 0) b)) r) =
          fun b r => φ (Function.update (bellPacketBasis v pairs a) i (b,(bellPacketBasis v pairs a i).2)) r := by
        funext b r
        rw [bellHChart]
      rw [hIn]
      rfl
    change runPacketCipher (ls.map (fun i => CipherPacketGate.hadamard (bellReadPacketRole i 0)))
      (applyPacketGate (.hadamard (bellReadPacketRole i 0)) (fun a => φ (bellPacketBasis v pairs a))) x r = _
    rw [hh,ih (bellFourierAt i φ)]
    rfl

private theorem bellFourier_tail {Ref : Type*} {v pairs : ℕ} (ls : List (Fin pairs))
    (φ : (Fin (pairs+1) → BellRecord v) → Ref → ℂ) (head : BellRecord v)
    (tail : Fin pairs → BellRecord v) (r : Ref) :
    (ls.map Fin.succ).foldl (fun ψ i => bellFourierAt i ψ) φ (Fin.cons head tail) r =
      ls.foldl (fun ψ i => bellFourierAt i ψ) (fun a => φ (Fin.cons head a)) tail r := by
  induction ls generalizing φ with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih (bellFourierAt i.succ φ)]
    have h : (fun a : Fin pairs → BellRecord v => bellFourierAt i.succ φ (Fin.cons head a)) =
        bellFourierAt i (fun a => φ (Fin.cons head a)) := by
      funext a t
      unfold bellFourierAt
      simp only [Fin.cons_succ,Fin.cons_update]
    rw [h]

private theorem bellFourier_afterCnot {Ref : Type*} {v : ℕ} (pairs : ℕ)
    (φ : (Fin pairs → BellRecord v) → Ref → ℂ) (x : Fin pairs → BellRecord v) (r : Ref) :
    (List.finRange pairs).foldl (fun ψ i => bellFourierAt i ψ)
      (fun a => φ (fun j => ((a j).1,(a j).2+(a j).1))) x r = sequentialBellReads v pairs φ x r := by
  induction pairs with
  | zero =>
    change φ (fun j : Fin 0 => _) r = φ Fin.elim0 r
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    let a := x 0
    let tail := Fin.tail x
    have hx : x = Fin.cons a tail := (Fin.cons_self_tail x).symm
    rw [List.finRange_succ,List.foldl_cons]
    conv_lhs => rw [hx]
    rw [bellFourier_tail]
    let P (s : Fin n → BellRecord v) := measureRawPair (fun y z t => φ (Fin.cons (y,z) s) t) a
    have hCut : (fun w : Fin n → BellRecord v => bellFourierAt 0
        (fun u => φ (fun j : Fin (n+1) => ((u j).1,(u j).2+(u j).1))) (Fin.cons a w)) =
          fun w => P (fun j => ((w j).1,(w j).2+(w j).1)) := by
      funext w t
      unfold bellFourierAt P measureRawPair
      simp only [Fin.cons_zero,Fin.update_cons_zero]
      let c (z : Report v) : Fin (n+1) → BellRecord v := Fin.cons (z,a.2) w
      have hCons (z : Report v) : (fun j : Fin (n+1) => ((c z j).1,(c z j).2+(c z j).1)) =
          Fin.cons (z,a.2+z) (fun j : Fin n => ((w j).1,(w j).2+(w j).1)) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      unfold TrapCode.fourier
      simp only [c] at hCons
      simp only [hCons]
    rw [hCut]
    exact ih P tail

/-- Exact placed Bell amplitudes, including all physical outcomes and
arbitrary entanglement with the prover's remaining wires. -/
theorem nativeBellReadEval_measureRawPairs {v pairs ambient : ℕ}
    (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient)
    (φ : (Fin pairs → BellRecord v) → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    runLayered (nativeBellReadEval place).circ (ambientPacketState place (fun b => φ (bellPacketBasis v pairs b))) x =
      measureRawPairs v pairs φ (bellPacketBasis v pairs a.1) a.2 := by
  intro a
  let C := (List.finRange pairs).map (CipherPacketGate.cnot ∘ bellReadAddressPair)
  let H := (List.finRange pairs).map (fun i => CipherPacketGate.hadamard (bellReadPacketRole i 0))
  have hPlaced : (C ++ H).map CipherPacketGate.placed = nativeBellReadGateWord pairs := by
    simp only [C,H,nativeBellReadGateWord,List.map_append,List.map_map]
    rfl
  have hRun := packetCliffordEval_run place (C ++ H) (List.finRange (pairs*2)) (fun b => φ (bellPacketBasis v pairs b))
  rw [hPlaced] at hRun
  change runLayered (packetCliffordEval (nativeBellReadGateWord pairs) (List.finRange (pairs*2)) place).circ
    (ambientPacketState place (fun b => φ (bellPacketBasis v pairs b))) x = _
  rw [hRun]
  unfold ambientPacketState
  have hSeq : runPacketCipher (C ++ H) (fun b => φ (bellPacketBasis v pairs b)) =
      runPacketCipher H (runPacketCipher C (fun b => φ (bellPacketBasis v pairs b))) := List.foldl_append ..
  have hC : runPacketCipher C (fun b => φ (bellPacketBasis v pairs b)) =
      fun x r => φ (fun i => ((bellPacketBasis v pairs x i).1,
        (bellPacketBasis v pairs x i).2+(bellPacketBasis v pairs x i).1)) r := by
    funext x r
    exact runBellCnotWord φ x r
  rw [hSeq,hC]
  let F (w : Fin pairs → BellRecord v) := φ (fun i => ((w i).1,(w i).2+(w i).1))
  change runPacketCipher H (fun b => F (bellPacketBasis v pairs b)) a.1 a.2 = _
  refine (runBellH_congr (List.finRange pairs) F a.1 a.2).trans ?_
  exact (bellFourier_afterCnot pairs φ (bellPacketBasis v pairs a.1) a.2).trans
    (sequentialBellReads_eq_measureRawPairs v pairs φ (bellPacketBasis v pairs a.1) a.2)

/-- The placed command has the clean Bell measurement matrix used by the
physical cut analysis, with all additional operations acting afterward. -/
theorem nativeBellReadEval_matrix {v pairs ambient : ℕ}
    (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient)
    (φ : (Fin pairs → BellRecord v) → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    runLayered (nativeBellReadEval place).circ (ambientPacketState place (fun b => φ (bellPacketBasis v pairs b))) x =
      (bellReadMatrix v pairs (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) *ᵥ (φ · a.2)) (bellPacketBasis v pairs a.1) := by
  intro a
  exact (nativeBellReadEval_measureRawPairs place φ x).trans
    (bellReadMatrix_clean v pairs φ (bellPacketBasis v pairs a.1) a.2).symm

/-- The decoder's original Bell words are exactly the paired reports of that
same placed command. -/
theorem nativeBellReadEval_rawPairs {v pairs ambient : ℕ}
    (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    nativeBellRawPair (HonestSourceEval.evalReport (nativeBellReadEval place) ((pairs*2)*(3*7^v)) x) =
      bellPacketBasis v pairs (ambientPacketBasis place x).1 := by
  have h (j : Fin (pairs*2)) :
      nativeRawPacket (HonestSourceEval.evalReport (nativeBellReadEval place) ((pairs*2)*(3*7^v)) x) j =
        (ambientPacketBasis place x).1 j := by
    have hn : (List.finRange (pairs*2)).length = pairs*2 := List.length_finRange
    have hRaw := packetCliffordEval_rawPacket_of_length place (nativeBellReadGateWord pairs)
      (List.finRange (pairs*2)) hn x j
    have hGet : (List.finRange (pairs*2)).get (j.cast hn.symm) = j := by
      apply Fin.ext
      simp only [List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
    rw [hGet] at hRaw
    exact hRaw
  funext i
  exact Prod.ext (h (bellReadPacketRole i 0)) (h (bellReadPacketRole i 1))

/-- Compare the physical Bell command directly with the loaded authorized
cut matrix, after routing packet and survivor coordinates through `P`. -/
theorem nativeBellReadEval_loadedPrepare {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    {v pairs ambient : ℕ} (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient)
    (P : Matrix ((Fin pairs → BellRecord v) × A) C ℂ) (ψ : C → ℂ)
    (spectator : AmbientPacketReference place → A) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    let φ (w : Fin pairs → BellRecord v) (r : AmbientPacketReference place) := (P *ᵥ ψ) (w,spectator r)
    runLayered (nativeBellReadEval place).circ (ambientPacketState place (fun b => φ (bellPacketBasis v pairs b))) x =
      (preparePhysicalBellRead v pairs (Equiv.refl _) P *ᵥ ψ)
        (packBellWords v pairs (bellPacketBasis v pairs a.1),spectator a.2) := by
  intro a φ
  rw [nativeBellReadEval_measureRawPairs,preparePhysicalBellRead_apply_physicalReport,
    sequentialBellReads_eq_measureRawPairs]
  rfl

end QSampVerif.TriorthogonalCCZ
