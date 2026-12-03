import Theorems.Lem_QSampVerif_TriorthogonalNativePhysicalCNOT
import Theorems.Lem_QSampVerif_NativePlacedHadamards
import Theorems.Lem_QSampVerif_TriorthogonalHonestSyndromeRead
import Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeReply

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical Matrix

private abbrev SyndromeXCoordinate (v : ℕ) := Fin 3 × Fin 3 × Positions v
private abbrev SyndromeXWord (v : ℕ) := Fin 3 → Fin 3 → Report v
private abbrev SyndromeXSize (v : ℕ) := 3*(3*(3*7^v))

private def syndromeXFlat (v : ℕ) : Fin (SyndromeXSize v) ≃ Fin 3 × Fin 3 × Fin (3*7^v) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finProdFinEquiv.symm)

private def syndromeXIndex (v : ℕ) : Fin (SyndromeXSize v) ≃ SyndromeXCoordinate v :=
  (syndromeXFlat v).trans ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr finProdFinEquiv.symm))

private def syndromeXAmbient {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient) :
    Fin (SyndromeXSize v) ↪ Fin ambient where
  toFun i := let a := syndromeXIndex v i; place (syndromeXSite a.1 a.2.1,finProdFinEquiv a.2.2)
  inj' := by
    intro i j h
    apply (syndromeXIndex v).injective
    let a := syndromeXIndex v i
    let b := syndromeXIndex v j
    have hEq := place.injective h
    have hPair : (a.1,a.2.1) = (b.1,b.2.1) := Sum.inl.inj (Sum.inr.inj (syndromeSites.injective (congrArg Prod.fst hEq)))
    change a = b
    exact Prod.ext (congrArg (Prod.fst : Fin 3 × Fin 3 → Fin 3) hPair)
      (Prod.ext (congrArg (Prod.snd : Fin 3 × Fin 3 → Fin 3) hPair)
        (finProdFinEquiv.injective (congrArg Prod.snd hEq)))

private theorem syndromeXAmbient_at {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (i j : Fin 3) (p : Positions v) :
    syndromeXAmbient place ((syndromeXIndex v).symm (i,j,p)) = place (syndromeXSite i j,finProdFinEquiv p) := by
  change place (syndromeXSite ((syndromeXIndex v) ((syndromeXIndex v).symm (i,j,p))).1
      ((syndromeXIndex v) ((syndromeXIndex v).symm (i,j,p))).2.1,
    finProdFinEquiv ((syndromeXIndex v) ((syndromeXIndex v).symm (i,j,p))).2.2) = _
  rw [Equiv.apply_symm_apply]

private def syndromeXWordEquiv (v : ℕ) : Qubits (SyndromeXSize v) ≃ SyndromeXWord v :=
  (bitsEquiv (SyndromeXSize v)).symm.trans ((Equiv.arrowCongr (syndromeXIndex v) (Equiv.refl _)).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ : Fin 3 => Equiv.curry _ _ _)))

private theorem syndromeXWord_at (v : ℕ) (b : Qubits (SyndromeXSize v)) (i j : Fin 3) (p : Positions v) :
    syndromeXWordEquiv v b i j p = packetBit (b ((syndromeXIndex v).symm (i,j,p))) := rfl

private theorem ofFn_product {m n : ℕ} {A : Type*} (f : Fin m × Fin n → A) :
    List.ofFn (f ∘ (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm) =
      (List.finRange m).flatMap fun i => List.ofFn fun j => f (i,j) := by
  rw [List.ofFn_mul,List.flatMap_def,← List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  apply (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change i.val*n+j.val = j.val+n*i.val
  ac_rfl

private theorem syndromeXPlacedCircuit {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient) :
    (packetCliffordEval (syndromeXReadSites.map PacketGate.hadamard) [] place).circ =
      (List.ofFn fun i => [Instr.h (syndromeXAmbient place i)] : Layered ambient) := by
  rw [packetCliffordEval_circuit,List.flatMap_map]
  change (syndromeXReadSites.flatMap fun r => List.ofFn fun p : Fin (3*7^v) => [Instr.h (place (r,p))]) = _
  have hFlat (i : Fin (SyndromeXSize v)) : syndromeXAmbient place i =
      place (syndromeXSite (syndromeXFlat v i).1 (syndromeXFlat v i).2.1,(syndromeXFlat v i).2.2) := by
    change place (syndromeXSite (syndromeXFlat v i).1 (syndromeXFlat v i).2.1,
      finProdFinEquiv (finProdFinEquiv.symm (syndromeXFlat v i).2.2)) = _
    rw [Equiv.apply_symm_apply]
  simp only [hFlat]
  let f (r : Fin 3) (a : Fin 3 × Fin (3*7^v)) := [Instr.h (place (syndromeXSite r a.1,a.2))]
  let g (a : Fin 3 × Fin (3*(3*7^v))) := f a.1 ((finProdFinEquiv : Fin 3 × Fin (3*7^v) ≃ Fin (3*(3*7^v))).symm a.2)
  change _ = List.ofFn (g ∘ (finProdFinEquiv : Fin 3 × Fin (3*(3*7^v)) ≃ Fin (SyndromeXSize v)).symm)
  rw [ofFn_product]
  unfold syndromeXReadSites
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro r _
  have hr := ofFn_product (f r)
  change (List.ofFn (syndromeXSite r)).flatMap (fun s => List.ofFn fun p => [Instr.h (place (s,p))]) =
    List.ofFn (f r ∘ (finProdFinEquiv : Fin 3 × Fin (3*7^v) ≃ Fin (3*(3*7^v))).symm)
  rw [hr,List.ofFn_eq_map,List.flatMap_map]

private theorem syndromeXReplace_off {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (b : Qubits (SyndromeXSize v)) (row : Fin 78) (p : Positions v)
    (hRow : ∀ r j, row ≠ syndromeXSite r j) :
    (ambientPacketBasis place (Steane.replaceBits (syndromeXAmbient place) x b)).1 row p =
      (ambientPacketBasis place x).1 row p := by
  rw [ambientPacketBasis_used,ambientPacketBasis_used,Steane.replaceBits_outside]
  rintro ⟨k,h⟩
  exact hRow _ _ (congrArg Prod.fst (place.injective h)).symm

private theorem syndromeXReplace_chart {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (b : Qubits (SyndromeXSize v)) :
    let a := ambientPacketBasis place x
    let A := syndromeRegisterBasis (Report v) a.1
    ambientPacketBasis place (Steane.replaceBits (syndromeXAmbient place) x b) =
      ((syndromeRegisterBasis (Report v)).symm (A.1,syndromeXWordEquiv v b,A.2.2),a.2) := by
  intro a A
  let y := Steane.replaceBits (syndromeXAmbient place) x b
  apply Prod.ext
  · apply (syndromeRegisterBasis (Report v)).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext r p
      let row := syndromeSites (.inl ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm r))
      change (ambientPacketBasis place y).1 row p = (ambientPacketBasis place x).1 row p
      apply syndromeXReplace_off
      intro i j he
      exact Sum.inl_ne_inr (syndromeSites.injective he)
    · apply Prod.ext
      · funext i j p
        change (ambientPacketBasis place y).1 (syndromeXSite i j) p = syndromeXWordEquiv v b i j p
        rw [ambientPacketBasis_used,syndromeXWord_at]
        let k := (syndromeXIndex v).symm (i,j,p)
        have he : syndromeXAmbient place k = place (syndromeXSite i j,finProdFinEquiv p) := syndromeXAmbient_at place i j p
        change packetBit (Steane.replaceBits (syndromeXAmbient place) x b (place (syndromeXSite i j,finProdFinEquiv p))) =
          packetBit (b k)
        rw [← he,Steane.replaceBits_inside]
      · funext i j p
        change (ambientPacketBasis place y).1 (syndromeZSite i j) p = (ambientPacketBasis place x).1 (syndromeZSite i j) p
        apply syndromeXReplace_off
        intro r s he
        exact Sum.inr_ne_inl (Sum.inr.inj (syndromeSites.injective he))
  · funext r
    change (ambientPacketBasis place y).2 r = (ambientPacketBasis place x).2 r
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    apply Steane.replaceBits_outside
    rintro ⟨k,h⟩
    exact r.2 ⟨_,h⟩

private theorem hMat_character (a b : Bool) :
    hMat a b = (Real.sqrt 2 : ℂ)⁻¹ * PauliBinary.sign (packetBit a * packetBit b) := by
  cases a <;> cases b <;> simp [hMat,packetBit,PauliBinary.sign]

private theorem sign_sum {A : Type*} (s : Finset A) (a : A → ZMod 2) :
    PauliBinary.sign (∑ i ∈ s, a i) = ∏ i ∈ s, PauliBinary.sign (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [PauliBinary.sign]
  | insert j s hj ih => rw [Finset.sum_insert hj,Finset.prod_insert hj,PauliBinary.sign_add,ih]

private theorem syndromeXKernel {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (b : Qubits (SyndromeXSize v)) :
    let z := ((syndromeRegisterBasis (Report v)) (ambientPacketBasis place x).1).2.1
    let B := syndromeXWordEquiv v b
    (∏ k, hMat (x (syndromeXAmbient place k)) (b k)) =
      ∏ i : Fin 3, ∏ j : Fin 3, plusTrapScale (Positions v) * PauliBinary.sign (z i j ⬝ᵥ B i j) := by
  intro z B
  let f (g : SyndromeXCoordinate v) :=
    hMat (x (syndromeXAmbient place ((syndromeXIndex v).symm g))) (b ((syndromeXIndex v).symm g))
  have hreindex : (∏ k, hMat (x (syndromeXAmbient place k)) (b k)) =
      ∏ i : Fin 3, ∏ j : Fin 3, ∏ p : Positions v, f (i,j,p) := by
    calc
      _ = ∏ g, f g := (Equiv.prod_comp (syndromeXIndex v).symm
        (fun k => hMat (x (syndromeXAmbient place k)) (b k))).symm
      _ = ∏ i : Fin 3, ∏ u : Fin 3 × Positions v, f (i,u) := Fintype.prod_prod_type f
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        exact Fintype.prod_prod_type (fun u : Fin 3 × Positions v => f (i,u))
  rw [hreindex]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  unfold plusTrapScale dotProduct
  rw [sign_sum]
  have hScale : ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (Positions v)) =
      ∏ _ : Positions v, (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rw [hScale,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  change hMat (x (syndromeXAmbient place ((syndromeXIndex v).symm (i,j,p)))) (b ((syndromeXIndex v).symm (i,j,p))) = _
  rw [syndromeXAmbient_at,hMat_character]
  have hx : z i j p = packetBit (x (place (syndromeXSite i j,finProdFinEquiv p))) := ambientPacketBasis_used place x _ p
  rw [hx,show B i j p = _ from syndromeXWord_at v b i j p]

/-- The exact placed syndrome evaluator gives the native branch amplitude
on arbitrary entangled states, with the raw X/Z values specified by the
actual ambient output basis and the other coordinates retaining coherence. -/
theorem nativeSyndromeEval_run {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    let b := ambientPacketBasis place x
    let a := syndromeRegisterBasis (Report v) b.1
    runLayered (nativeSyndromeEval place).circ (ambientPacketState place φ) x =
      physicalSyndromeRead (runSyndromeCipher φ) (a.2.2,a.2.1) a.1 b.2 := by
  intro chart a
  let pre : Layered ambient := (packetCliffordEval (syndromeCNOTWord.map PacketGate.cnot) [] place).circ
  let post : Layered ambient := List.ofFn fun i => [Instr.h (syndromeXAmbient place i)]
  have hCircuit : (nativeSyndromeEval place).circ = pre ++ post := by
    unfold nativeSyndromeEval nativeSyndromeGateWord
    rw [packetCliffordEval_circuit,List.flatMap_append]
    congr 1
    · exact (packetCliffordEval_circuit _ _ place).symm
    · exact (packetCliffordEval_circuit _ _ place).symm.trans (syndromeXPlacedCircuit place)
  rw [hCircuit]
  change runLayered (pre ++ post) (ambientPacketState place φ) x = _
  have hRun : runLayered (pre ++ post) (ambientPacketState place φ) =
      runLayered post (runLayered pre (ambientPacketState place φ)) := List.foldl_append ..
  rw [hRun,show runLayered pre (ambientPacketState place φ) = _ from nativeSyndromeCnotEval_run place φ]
  unfold post
  rw [runPlacedHadamards]
  unfold physicalSyndromeRead
  rw [← Equiv.sum_comp (syndromeXWordEquiv v).symm]
  apply Finset.sum_congr rfl
  intro B _
  let b := (syndromeXWordEquiv v).symm B
  change (∏ k, hMat (x (syndromeXAmbient place k)) (b k)) * ambientPacketState place (runSyndromeCipher φ)
      (Steane.replaceBits (syndromeXAmbient place) x b) = _
  rw [syndromeXKernel]
  unfold ambientPacketState
  rw [syndromeXReplace_chart,Equiv.apply_symm_apply]

/-- The original X-then-Z wire list decodes to precisely the Z/X branch used
by the syndrome analysis. -/
theorem nativeSyndromeEval_rawPackets {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) :
    let q := syndromeRegisterBasis (Report v) (ambientPacketBasis place x).1
    syndromeRawPackets (HonestSourceEval.evalReport (nativeSyndromeEval place) (36*(3*7^v)) x) = (q.2.2,q.2.1) := by
  intro q
  let raw := HonestSourceEval.evalReport (nativeSyndromeEval place) (36*(3*7^v)) x
  have hCell (i : Fin (36*(3*7^v))) : raw i =
      let j := (finProdFinEquiv : Fin 36 × Fin (3*7^v) ≃ Fin (36*(3*7^v))).symm i
      x (place (syndromeReadSite j.1,j.2)) := by
    change (((nativeSyndromeEval place).outW[i.val]?).map x).getD false = _
    rw [nativeSyndromeEval_readout]
    let f (j : Fin (36*(3*7^v))) : Fin ambient :=
        let p := (finProdFinEquiv : Fin 36 × Fin (3*7^v) ≃ Fin (36*(3*7^v))).symm j
        place (syndromeReadSite p.1,p.2)
    change ((List.ofFn f)[i.val]?.map x).getD false = x (f i)
    have hi : i.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getElem?_eq_getElem hi,List.getElem_ofFn]
    rfl
  have hBit (i : Fin 36) (p : Positions v) :
      nativeRawPacket raw i p = (ambientPacketBasis place x).1 (syndromeReadSite i) p := by
    unfold nativeRawPacket
    rw [hCell,Equiv.symm_apply_apply,ambientPacketBasis_used]
    exact (by decide : ∀ b : Bool, (b.toNat : ZMod 2) = packetBit b) _
  change syndromeRawPackets raw = _
  apply Prod.ext <;> funext i j p
  · rw [show (syndromeRawPackets raw).1 i j p = _ from hBit (syndromeReadIndex (.inr (i,j))) p]
    change (ambientPacketBasis place x).1 (syndromeReadSite (syndromeReadIndex (.inr (i,j)))) p =
      (ambientPacketBasis place x).1 (syndromeZSite i j) p
    simp [syndromeReadSite]
  · rw [show (syndromeRawPackets raw).2 i j p = _ from hBit (syndromeReadIndex (.inl (i,j))) p]
    change (ambientPacketBasis place x).1 (syndromeReadSite (syndromeReadIndex (.inl (i,j)))) p =
      (ambientPacketBasis place x).1 (syndromeXSite i j) p
    simp [syndromeReadSite]

/-- A fixed syndrome report leaves the full coherent 42-packet output
and the original spectator assignment. -/
theorem nativeSyndromeEval_atReport {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ) (raw : SyndromeRegisters (Report v))
    (payload : RegisterBasis v 42) (r : AmbientPacketReference place) :
    let x := (ambientPacketBasis place).symm ((syndromeRegisterBasis (Report v)).symm (payload,raw.2,raw.1),r)
    runLayered (nativeSyndromeEval place).circ (ambientPacketState place φ) x =
      physicalSyndromeRead (runSyndromeCipher φ) raw payload r := by
  intro x
  simpa only [x,Equiv.apply_symm_apply,Prod.eta] using nativeSyndromeEval_run place φ x

end QSampVerif.TriorthogonalCCZ
