import Theorems.Lem_QSampVerif_RSPRetainedRoutingRuntime
import Theorems.Lem_QSampVerif_HNSourcePreparationMarginal

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram HonestSourceEval
open BoundedStackExecution Turing NativeProgramEncoding
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem split_replace {m n : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (u : Qubits n) :
    wireSubsetBasisEquiv e (Steane.replaceBits e x u) = (u, (wireSubsetBasisEquiv e x).2) := by
  apply Prod.ext
  · funext i
    exact Steane.replaceBits_inside _ _ _ _
  · funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun s => i.property s)

/-- A basis permutation independent of the retained coordinates preserves
every off-diagonal entry of their reduced density matrix. -/
theorem referenceMarginal_basisPerm {m n : ℕ} (e : Fin n ↪ Fin m) (p : Qubits m ≃ Qubits m)
    (h : ∀ x u, p (Steane.replaceBits e x u) = Steane.replaceBits e (p x) u) (ψ : QState m) :
    referenceMarginal e (Matrix.vecMulVec (ψ ∘ p) (star (ψ ∘ p))) =
      referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) := by
  let split := wireSubsetBasisEquiv e
  let Spectators := {j : Fin m // j ∉ Set.range e} → Bool
  let z : Qubits n := fun _ => false
  let q (s : Spectators) := (split (p (split.symm (z, s)))).2
  have hQ (v : Qubits n) (s : Spectators) : p (split.symm (v, s)) = split.symm (v, q s) := by
    have hSwap : Steane.replaceBits e (split.symm (z, s)) v = split.symm (v, s) := by
      apply split.injective
      rw [split.apply_symm_apply]
      simp only [split_replace, split.apply_symm_apply, split]
    rw [← hSwap, h]
    apply split.injective
    rw [split.apply_symm_apply]
    exact split_replace e _ v
  have hInjective : Function.Injective q := by
    intro s t hst
    have he := (hQ z s).trans ((congrArg (fun v => split.symm (z, v)) hst).trans (hQ z t).symm)
    exact congrArg Prod.snd (split.symm.injective (p.injective he))
  have hSurjective : Function.Surjective q := Finite.surjective_of_injective hInjective
  let π := Equiv.ofBijective q ⟨hInjective, hSurjective⟩
  ext u v
  let term (s : Spectators) := ψ (split.symm (u, s)) * star (ψ (split.symm (v, s)))
  change (∑ s : Spectators, ψ (p (split.symm (u, s))) * star (ψ (p (split.symm (v, s))))) = ∑ s, term s
  simp only [hQ]
  exact Equiv.sum_comp π term

private def xorPerm {m : ℕ} (mask : Qubits m) : Qubits m ≃ Qubits m :=
  Function.Involutive.toPerm (f := fun (x : Qubits m) i => xor (x i) (mask i)) (by
    intro x
    funext i
    change xor (xor (x i) (mask i)) (mask i) = x i
    cases x i <;> cases mask i <;> rfl)

private theorem bankXor_eq {m n : ℕ} (w : Fin n ↪ Fin m) (bits : Qubits n) (x : Qubits m) :
    Steane.replaceBits w x (fun i => xor (x (w i)) (bits i)) =
      xorPerm (Steane.replaceBits w (fun _ => false) bits) x := by
  funext j
  by_cases h : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := h
    change Steane.replaceBits w x _ (w i) = xor (x (w i)) (Steane.replaceBits w (fun _ => false) bits (w i))
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · change Steane.replaceBits w x _ j = xor (x j) (Steane.replaceBits w (fun _ => false) bits j)
    rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h, Bool.xor_false]

private theorem referenceMarginal_xorPerm {m n : ℕ} (e : Fin n ↪ Fin m) (mask : Qubits m)
    (hMask : ∀ i, mask (e i) = false) (ψ : QState m) :
    referenceMarginal e (Matrix.vecMulVec (ψ ∘ xorPerm mask) (star (ψ ∘ xorPerm mask))) =
      referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) :=
  referenceMarginal_basisPerm e (xorPerm mask) (fun x u => replace_xor_mask e x mask hMask u) ψ

variable {m n gates reports localWidth cap : ℕ} {L : Layout m n gates reports}

private theorem referenceMarginal_reportXor (L : Layout m n gates reports) (reply : Qubits reports)
    (ψ : QState m) :
    referenceMarginal (dataWire L) (Matrix.vecMulVec (ψ ∘ reportXorBasis L reply) (star (ψ ∘ reportXorBasis L reply))) =
      referenceMarginal (dataWire L) (Matrix.vecMulVec ψ (star ψ)) := by
  let mask := Steane.replaceBits (reportWire L) (fun _ => false) reply
  have hx : reportXorBasis L reply = xorPerm mask := funext (bankXor_eq (reportWire L) reply)
  have hMask (i : Fin n) : mask (dataWire L i) = false := by
    have h := congrFun (reportXorBasis_data L reply (fun _ => false)) i
    rw [hx] at h
    change xor false (mask (dataWire L i)) = false at h
    simpa only [Bool.false_xor] using h
  rw [hx]
  exact referenceMarginal_xorPerm _ mask hMask ψ

private theorem referenceMarginal_compilerPrep (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) :
    let prep := runLayered (W.preparation hCap p) ψ
    referenceMarginal (dataWire L) (Matrix.vecMulVec prep (star prep)) =
      referenceMarginal (dataWire L) (Matrix.vecMulVec ψ (star ψ)) := by
  let loader := W.loader hCap
  let before : Qubits m ≃ Qubits m :=
    (Function.Involutive.toPerm (f := NativeWireGather.gatherBasis (addressLoad loader))
      (NativeWireGather.gatherBasis_involution (addressLoad loader))).trans
      (Function.Involutive.toPerm (f := NativeWireGather.gatherBasis (gateLoad loader))
        (NativeWireGather.gatherBasis_involution (gateLoad loader)))
  let bits : Qubits localWidth := fun i => xor (a i) (b i)
  let mask := Steane.replaceBits W.localBank (fun _ => false) bits
  let flip := xorPerm mask
  let e := dataWire L
  have hFlip (x : Qubits m) :
      flip x = Steane.replaceBits W.localBank x (fun i => xor (x (W.localBank i)) (bits i)) :=
    (bankXor_eq W.localBank bits x).symm
  have hFix (x : Qubits m) : flip x ∘ W.localBank = a ↔ x ∘ W.localBank = b := by
    have hLocal (i : Fin localWidth) : flip x (W.localBank i) = xor (x (W.localBank i)) (xor (a i) (b i)) := by
      rw [hFlip, Steane.replaceBits_inside]
    constructor
    · intro hh
      funext i
      have hBit : flip x (W.localBank i) = a i := congrFun hh i
      rw [hLocal] at hBit
      change x (W.localBank i) = b i
      cases hx : x (W.localBank i) <;> cases ha : a i <;> cases hb : b i <;> simp_all
    · intro hh
      funext i
      change flip x (W.localBank i) = a i
      rw [hLocal, show x (W.localBank i) = b i from congrFun hh i]
      cases a i <;> cases b i <;> rfl
  have hPrepared : runLayered (W.preparation hCap p) ψ = ψ ∘ before.trans flip := by
    funext x
    rw [W.preparation_run hCap p a b hp ψ hψ]
    let z := before x
    change (if z ∘ W.localBank = b then ψ (Steane.replaceBits W.localBank z a) else 0) = ψ (flip z)
    by_cases h : z ∘ W.localBank = b
    · rw [if_pos h]
      have hSet : flip z = Steane.replaceBits W.localBank z a := by
        funext j
        by_cases hj : ∃ i, W.localBank i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [Steane.replaceBits_inside]
          exact congrFun ((hFix z).mpr h) i
        · rw [hFlip, Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]
      rw [hSet]
    · rw [if_neg h, hψ _ (fun hf => h ((hFix z).mp hf))]
  have hMask (i : Fin n) : mask (e i) = false := by
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate j (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width; omega) i) hj
  have hBefore (x : Qubits m) (v : Qubits n) :
      before (Steane.replaceBits e x v) = Steane.replaceBits e (before x) v := by
    have hh := HonestSourceEval.Loader.before_data loader (Nat.le_refl n) x v
    have hEmb : (Fin.castLEEmb (Nat.le_refl n)).trans (dataWire loader.eval) = e := by ext i; rfl
    dsimp only at hh
    rw [hEmb] at hh
    exact hh
  rw [hPrepared]
  apply referenceMarginal_basisPerm e (before.trans flip)
  intro x u
  change flip (before (Steane.replaceBits e x u)) = Steane.replaceBits e (flip (before x)) u
  rw [hBefore]
  exact replace_xor_mask e _ mask hMask u

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The physical routed report branch and the corresponding direct native
projection have identical reduced density on the entire shared data bank. -/
theorem rspRoutedTagBounds_reply_marginal {r : ℕ} [NeZero r] (stride : ℕ)
    (hCompiler : RoutedTagCompilerCorrect f) (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let packet := rspVerifierTagMessage r log
    let lay := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    let e := dataWire lay
    ∀ (ψ : QState (d.width A)),
      TagInterpreterReady W (fun _ => false) ψ →
      ∀ (report : Qubits (d.step A).outW.length),
        let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
        let selected : QState (d.width A) := fun y =>
          if E.outW.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0
        let real := project (d.step A).outW report
          (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ))
        referenceMarginal e (Matrix.vecMulVec real (star real)) =
          referenceMarginal e (Matrix.vecMulVec selected (star selected)) := by
  let A := M.toTM2ComputableAux
  let d := rspRoutedTagBounds M r log.attempts stride base
  let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
  let packet := rspVerifierTagMessage r log
  let lay := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let e := dataWire lay
  let w := d.header ++ packet
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time w
  let ws := List.ofFn (d.pipeline.inputWire A)
  let mask := xmask ws (padEnc w)
  have hPacket : packet.length ≤ d.packetLength := rspVerifierTagMessage_length_le r log hb hn
  obtain ⟨hTime, hCap⟩ := rspRoutedTagBounds_compiler_fits M r log.attempts stride base packet hPacket
  obtain ⟨b, hp, _⟩ := Padded.circuit_padded_correct M w d.pipeline.time d.pipeline.cap hTime hCap
  have hMask (i : Fin d.pipeline.data) : mask (e i) = false := by
    change xmask (List.ofFn (d.pipeline.inputWire A)) (padEnc w) (e i) = false
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate (Padded.inputWire A d.pipeline.cap d.pipeline.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width; omega) i) hj
  dsimp only
  intro ψ hReady report
  let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
  let selected : QState (d.width A) := fun y =>
    if E.outW.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0
  let real := project (d.step A).outW report
    (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ))
  let φ := loadX ws (padEnc w) ψ
  let loaded := loadX ws (padEnc w) selected
  let prepared := runLayered (W.preparation d.pipeline.fits p) loaded
  have hReal : real = prepared ∘ reportXorBasis lay reply :=
    rspRoutedTagBounds_reply_state M r stride hCompiler base log hStride hKeep hb hn ψ hReady report
  have hLoaded : loaded = fun y => if E.outW.map (y ∘ e) = List.ofFn reply then
      runLayered (Steane.embedCircuit e E.circ) φ y else 0 := by
    funext x
    have hData : xorPerm mask x ∘ e = x ∘ e := by
      funext i
      change xor (x (e i)) (mask (e i)) = x (e i)
      rw [hMask, Bool.xor_false]
    change (if E.outW.map (xorPerm mask x ∘ e) = List.ofFn reply then
      runLayered (Steane.embedCircuit e E.circ) ψ (xorPerm mask x) else 0) = _
    rw [hData, show runLayered (Steane.embedCircuit e E.circ) φ =
      loadX ws (padEnc w) (runLayered (Steane.embedCircuit e E.circ) ψ) from
        load_compiler_commutes_data e E.circ ws (padEnc w) hMask ψ]
    rfl
  have hLocal (x : Qubits (d.width A)) (hx : x ∘ W.localBank ≠ a) : φ x = 0 := by
    by_contra hnz
    exact hx (d.loaded_ready A w ψ hReady x hnz).1
  have hCompiledLocal (x : Qubits (d.width A)) (hx : x ∘ W.localBank ≠ a) : loaded x = 0 := by
    rw [hLoaded]
    change (if E.outW.map (x ∘ e) = List.ofFn reply then
      runLayered (Steane.embedCircuit e E.circ) φ x else 0) = 0
    split
    · exact W.embedded_preserves_local_basis E.circ a φ hLocal x hx
    · rfl
  change referenceMarginal e (Matrix.vecMulVec real (star real)) =
    referenceMarginal e (Matrix.vecMulVec selected (star selected))
  rw [hReal, referenceMarginal_reportXor lay reply]
  have hp' : runLayered p (basisAmplitudes a) = basisAmplitudes b := hp
  exact (referenceMarginal_compilerPrep W d.pipeline.fits p a b hp' loaded hCompiledLocal).trans
    (referenceMarginal_xorPerm e mask hMask selected)

end

end QSampVerif.HNTest.NativeMeasurement
