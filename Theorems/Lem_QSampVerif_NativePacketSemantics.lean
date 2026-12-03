import Theorems.Lem_QSampVerif_TriorthogonalNativePhysicalCNOT
import Theorems.Lem_QSampVerif_NativePlacedHadamards
import Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeReply
import Theorems.Lem_QSampVerif_NativeAuthenticatedGateProgram

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical Matrix

private def packetWireEmbed {roles width ambient : ℕ} (place : Fin roles × Fin width ↪ Fin ambient)
    (row : Fin roles) : Fin width ↪ Fin ambient :=
  ⟨fun j => place (row,j),fun _ _ h => congrArg Prod.snd (place.injective h)⟩

private def packetReportEquiv (v : ℕ) : Qubits (3*7^v) ≃ Report v :=
  (bitsEquiv (3*7^v)).symm.trans (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (ZMod 2)))

private theorem packetReportEquiv_at {v : ℕ} (b : Qubits (3*7^v)) (p : Positions v) :
    packetReportEquiv v b p = packetBit (b (finProdFinEquiv p)) := rfl

private theorem packetReplace {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (row : Fin roles) (x : Qubits ambient) (b : Qubits (3*7^v)) :
    let a := ambientPacketBasis place x
    ambientPacketBasis place (Steane.replaceBits (packetWireEmbed place row) x b) =
      (Function.update a.1 row (packetReportEquiv v b),a.2) := by
  intro a
  apply Prod.ext
  · funext r p
    change (ambientPacketBasis place (Steane.replaceBits (packetWireEmbed place row) x b)).1 r p =
      Function.update a.1 row (packetReportEquiv v b) r p
    rw [ambientPacketBasis_used]
    by_cases hr : r = row
    · subst r
      rw [Function.update_self,packetReportEquiv_at]
      change packetBit (Steane.replaceBits (packetWireEmbed place row) x b
        (packetWireEmbed place row (finProdFinEquiv p))) = _
      rw [Steane.replaceBits_inside]
    · rw [Function.update_of_ne hr,ambientPacketBasis_used,Steane.replaceBits_outside]
      rintro ⟨j,h⟩
      exact hr (congrArg Prod.fst (place.injective h)).symm
  · funext r
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused,Steane.replaceBits_outside]
    rintro ⟨j,h⟩
    exact r.2 ⟨(row,j),h⟩

private theorem packetKernel {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (row : Fin roles) (x : Qubits ambient) (b : Qubits (3*7^v)) :
    (∏ j, hMat (x (packetWireEmbed place row j)) (b j)) =
      plusTrapScale (Positions v) * PauliBinary.sign ((ambientPacketBasis place x).1 row ⬝ᵥ packetReportEquiv v b) := by
  let g (p : Positions v) := (ambientPacketBasis place x).1 row p * packetReportEquiv v b p
  have hSign (s : Finset (Positions v)) : PauliBinary.sign (∑ p ∈ s, g p) = ∏ p ∈ s, PauliBinary.sign (g p) := by
    induction s using Finset.induction_on with
    | empty => simp [PauliBinary.sign]
    | insert p s hp ih => rw [Finset.sum_insert hp,Finset.prod_insert hp,PauliBinary.sign_add,ih]
  have hScale : plusTrapScale (Positions v) = ∏ _ : Positions v, (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [plusTrapScale]
  unfold dotProduct
  change _ = plusTrapScale (Positions v) * PauliBinary.sign (∑ p, g p)
  rw [hSign,hScale,← Finset.prod_mul_distrib]
  refine (Equiv.prod_comp (finProdFinEquiv : Positions v ≃ Fin (3*7^v))
    (fun j => hMat (x (packetWireEmbed place row j)) (b j))).symm.trans ?_
  apply Finset.prod_congr rfl
  intro p _
  unfold g
  rw [ambientPacketBasis_used,packetReportEquiv_at]
  change hMat (x (place (row,finProdFinEquiv p))) (b (finProdFinEquiv p)) = _
  generalize x (place (row,finProdFinEquiv p)) = a
  generalize b (finProdFinEquiv p) = c
  change hMat a c = (Real.sqrt 2 : ℂ)⁻¹ * PauliBinary.sign (packetBit a * packetBit c)
  cases a <;> cases c <;> simp [hMat,packetBit,PauliBinary.sign]

/-- The single-packet Fourier basis change used by every X read and Bell read. -/
noncomputable def physicalPacketFourierAt {Ref : Type*} {v roles : ℕ} (row : Fin roles)
    (φ : RegisterBasis v roles → Ref → ℂ) (a : RegisterBasis v roles) (r : Ref) : ℂ :=
  TrapCode.fourier (fun b t => φ (Function.update a row b) t) (a row) r

theorem alignedHadamardPacketEval_run {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (row : Fin roles) (φ : RegisterBasis v roles → AmbientPacketReference place → ℂ) :
    runLayered (packetCliffordEval [PacketGate.hadamard row] [] place).circ (ambientPacketState place φ) =
      ambientPacketState place (physicalPacketFourierAt row φ) := by
  funext x
  change Qubits ambient at x
  have hWord : (packetCliffordEval [PacketGate.hadamard row] [] place).circ =
      List.ofFn (fun j : Fin (3*7^v) => [Instr.h (packetWireEmbed place row j)]) := by
    rw [packetCliffordEval_circuit,List.flatMap_singleton]
    rfl
  rw [hWord]
  change runLayered (List.ofFn (fun j => [Instr.h (packetWireEmbed place row j)]))
    (ambientPacketState place φ) x = _
  rw [runPlacedHadamards]
  simp only [packetKernel,ambientPacketState,packetReplace]
  unfold physicalPacketFourierAt TrapCode.fourier
  rw [Finset.mul_sum]
  simpa only [mul_assoc] using Equiv.sum_comp (packetReportEquiv v) (fun b =>
    plusTrapScale (Positions v) *
      (PauliBinary.sign ((ambientPacketBasis place x).1 row ⬝ᵥ b) *
        φ (Function.update (ambientPacketBasis place x).1 row b) (ambientPacketBasis place x).2))

/-- The two packet gates used by the placed Section 10 Clifford words. -/
inductive CipherPacketGate (roles : ℕ) where
  | cnot (rows : Fin 2 ↪ Fin roles)
  | hadamard (row : Fin roles)

def CipherPacketGate.placed {roles : ℕ} : CipherPacketGate roles → PacketGate roles
  | .cnot rows => PacketGate.cnot rows
  | .hadamard row => PacketGate.hadamard row

noncomputable def applyPacketGate {Ref : Type*} {v roles : ℕ} (g : CipherPacketGate roles)
    (φ : RegisterBasis v roles → Ref → ℂ) : RegisterBasis v roles → Ref → ℂ :=
  match g with
  | .cnot g => physicalCNOTAt g φ
  | .hadamard i => physicalPacketFourierAt i φ

noncomputable def runPacketCipher {Ref : Type*} {v roles : ℕ} (gs : List (CipherPacketGate roles))
    (φ : RegisterBasis v roles → Ref → ℂ) : RegisterBasis v roles → Ref → ℂ :=
  gs.foldl (fun ψ g => applyPacketGate g ψ) φ

theorem packetCliffordEval_run {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (gs : List (CipherPacketGate roles)) (reads : List (Fin roles))
    (φ : RegisterBasis v roles → AmbientPacketReference place → ℂ) :
    runLayered (packetCliffordEval (gs.map CipherPacketGate.placed) reads place).circ (ambientPacketState place φ) =
      ambientPacketState place (runPacketCipher gs φ) := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    let a : Layered ambient := (packetCliffordEval [g.placed] [] place).circ
    let b : Layered ambient := (packetCliffordEval (gs.map CipherPacketGate.placed) reads place).circ
    have hAppend : (packetCliffordEval ((g::gs).map CipherPacketGate.placed) reads place).circ = a ++ b := by
      simp only [a,b,packetCliffordEval_circuit,List.map_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    have hRun : runLayered (a ++ b) (ambientPacketState place φ) =
        runLayered b (runLayered a (ambientPacketState place φ)) := List.foldl_append ..
    have hA : runLayered a (ambientPacketState place φ) = ambientPacketState place (applyPacketGate g φ) := by
      cases g with
      | cnot h => exact alignedCnotPacketEval_run place h φ
      | hadamard r => exact alignedHadamardPacketEval_run place r φ
    rw [hAppend]
    change runLayered (a ++ b) (ambientPacketState place φ) = _
    rw [hRun,hA]
    exact ih (applyPacketGate g φ)

/-- The literal read list taken from the public command preserves the
selected packet order and every physical coordinate in a packet. -/
theorem packetCliffordEval_rawPacket {v roles ambient : ℕ}
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (gs : List (PacketGate roles))
    (reads : List (Fin roles)) (x : Qubits ambient) (i : Fin reads.length) :
    nativeRawPacket (HonestSourceEval.evalReport (packetCliffordEval gs reads place)
      (reads.length*(3*7^v)) x) i = (ambientPacketBasis place x).1 (reads.get i) := by
  let n := 3*7^v
  let index : Fin reads.length × Fin n ≃ Fin (reads.length*n) := finProdFinEquiv
  let out (j : Fin (reads.length*n)) : Fin ambient := place (reads.get (index.symm j).1,(index.symm j).2)
  have hOut : (packetCliffordEval gs reads place).outW = List.ofFn out := by
    change (reads.flatMap fun r => List.ofFn fun p : Fin n => place (r,p)) = _
    unfold out
    rw [List.ofFn_mul,List.flatMap_def]
    apply congrArg List.flatten
    conv_lhs => rw [← List.ofFn_get reads,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    have hVal : (index (i,j)).val = i.val*n+j.val := by
      change j.val+n*i.val = i.val*n+j.val
      ac_rfl
    have hBound : i.val*n+j.val < reads.length*n := hVal ▸ (index (i,j)).isLt
    have hi : index (i,j) = ⟨i.val*n+j.val,hBound⟩ := by
      apply Fin.ext
      exact hVal
    change place (reads.get i,j) = place (reads.get (index.symm ⟨i.val*n+j.val,hBound⟩).1,
      (index.symm ⟨i.val*n+j.val,hBound⟩).2)
    rw [← hi,Equiv.symm_apply_apply]
  have hCell (j : Fin (reads.length*n)) : HonestSourceEval.evalReport (packetCliffordEval gs reads place)
      (reads.length*n) x j = x (out j) := by
    change (((packetCliffordEval gs reads place).outW[j.val]?).map x).getD false = _
    rw [hOut]
    change ((List.ofFn out)[j.val]?.map x).getD false = x (out j)
    have hj : j.val < (List.ofFn out).length := by simpa only [List.length_ofFn] using j.isLt
    rw [List.getElem?_eq_getElem hj,List.getElem_ofFn]
    rfl
  funext p
  change ((HonestSourceEval.evalReport (packetCliffordEval gs reads place) (reads.length*n) x
    (index (i,finProdFinEquiv p))).toNat : ZMod 2) = _
  rw [hCell,ambientPacketBasis_used]
  simp only [out,Equiv.symm_apply_apply]
  exact (by decide : ∀ b : Bool, (b.toNat : ZMod 2) = packetBit b) _

theorem packetCliffordEval_rawPacket_of_length {v roles ambient reports : ℕ}
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (gs : List (PacketGate roles))
    (reads : List (Fin roles)) (h : reads.length = reports) (x : Qubits ambient) (i : Fin reports) :
    nativeRawPacket (HonestSourceEval.evalReport (packetCliffordEval gs reads place)
      (reports*(3*7^v)) x) i = (ambientPacketBasis place x).1 (reads.get (i.cast h.symm)) := by
  subst reports
  exact packetCliffordEval_rawPacket place gs reads x i

/-- A literal one-packet read is its physical X or Z branch on an arbitrary
joint state, keeping the entire unmeasured core as reference. -/
theorem nativePacketReadEval_amplitude {v ambient : ℕ} (basis : MeasurementBasis)
    (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient)
    (φ : Report v → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    runLayered (nativePacketReadEval basis place).circ (ambientPacketState place (fun b => φ (b 0))) x =
      basis.amplitude φ (a.1 0) a.2 := by
  intro a
  cases basis with
  | z => rfl
  | x =>
    change runLayered (packetCliffordEval [PacketGate.hadamard 0] [0] place).circ
      (ambientPacketState place (fun b => φ (b 0))) x = _
    have h := alignedHadamardPacketEval_run place 0 (fun b => φ (b 0))
    change runLayered (packetCliffordEval [PacketGate.hadamard 0] [0] place).circ
      (ambientPacketState place (fun b => φ (b 0))) = _ at h
    rw [h]
    simp only [ambientPacketState,physicalPacketFourierAt,Function.update_self,MeasurementBasis.amplitude]
    rfl

end QSampVerif.TriorthogonalCCZ
