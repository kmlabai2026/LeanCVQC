import Theorems.Lem_QSampVerif_ProtocolCCZStaticPadPatch
import Theorems.Lem_QSampVerif_ProtocolCCZVerifierState

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode PauliBinary

/-- The static response checks use a common sizing and permutation context.
Gate-only rounds use the same field order and leave the reply unread. -/
def cczStaticReplyContext {v : ℕ} (π : Equiv.Perm (Positions v)) (raw : Str) : Str :=
  tup [unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]

theorem nativeCCZStaticCliffordReply_polytime {update : ∀ v, RegisterKeys v 42 → RegisterKeys v 42}
    (hUpdate : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ {v : ℕ} (keys : RegisterKeys v 42),
      f (tup [unary (3*7^v),nativePacketKeys keys]) = nativePacketKeys (update v keys)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42) (raw : Str),
        f (tup [cczStaticReplyContext π raw,nativePacketKeys keys]) = encOpt (some (nativePacketKeys (update v keys))) := by
  obtain ⟨updateKeys,hKeys,hk⟩ := hUpdate
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (0 : Fin 4)
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => true :: updateKeys (tup [width (pair 0 w),pair 1 w]),
    (StringTransducers.prepend_polytime [true]).comp (hKeys.comp ((hWidth.comp (hPair 0)).tup2 (hPair 1))),?_⟩
  intro v π keys raw
  let context := cczStaticReplyContext π raw
  let w := tup [context,nativePacketKeys keys]
  have h0 : pair 0 w = context := hp 0 ![context,nativePacketKeys keys]
  have h1 : pair 1 w = nativePacketKeys keys := hp 1 ![context,nativePacketKeys keys]
  have hWidthAt : width context = unary (3*7^v) := hw ![unary (3*7^v),unary (7^v),
    wireList (List.ofFn (flatTrapPermutation π)),raw]
  change true :: updateKeys (tup [width (pair 0 w),pair 1 w]) = _
  rw [h0,h1,hWidthAt,hk]
  rfl

open Classical in
theorem nativeCCZStaticSyndromeReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (raw : Str),
      f (tup [cczStaticReplyContext π raw,nativePacketKeys keys]) =
        if 36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
            (syndromeRawPackets (fun i => raw.getD i.val false)) then
          encOpt (some (nativePacketKeys (syndromeDataKeys (runSyndromeKeys keys)))) else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZSyndromePadPatch_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let context (j : Fin 4) := field j ∘ pair 0
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hField j).comp (hPair 0)
  refine ⟨fun w => check (tup [context 1 w,context 2 w,pair 1 w,context 3 w]),
    hCheck.comp (tuple_polytime [context 1,context 2,pair 1,context 3] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hContext 1
    · exact hContext 2
    · exact hPair 1
    · exact hContext 3
  intro v π keys raw
  let a : Fin 4 → Str := ![unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]
  let w := tup [tup (List.ofFn a),nativePacketKeys keys]
  have h0 : pair 0 w = tup (List.ofFn a) := hp 0 ![tup (List.ofFn a),nativePacketKeys keys]
  have h1 : pair 1 w = nativePacketKeys keys := hp 1 ![tup (List.ofFn a),nativePacketKeys keys]
  have hCtx (j : Fin 4) : context j w = a j := (congrArg (field j) h0).trans (hF j a)
  change check (tup [context 1 w,context 2 w,pair 1 w,context 3 w]) = _
  rw [hCtx,hCtx,h1,hCtx]
  exact hc π keys raw

/-- Encode a single successful authenticated H key as a one-row patch,
with the same acceptance flag as its literal Bell decoder. -/
theorem nativeOnePacketPatch_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ p : Option Str, f (encOpt p) = encOpt (p.map fun key => tup [key]) := by
  let pack (w : Str) := true :: selfDelim w
  have hPack : PolyTimeComputable pack := (StringTransducers.prepend_polytime [true]).comp StringTransducers.selfDelim_polytime
  obtain ⟨project,hProject,hp⟩ := tupField_polytime (1 : Fin 2)
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime (hPack.comp hProject)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => bind (tup [empty w,identity w]),hBind.comp (hEmpty.tup2 hIdentity),?_⟩
  intro p
  have hE : empty (encOpt p) = [] := by simp [empty,StringTransducers.rewriteBits]
  have hI : identity (encOpt p) = encOpt p := by simp [identity,StringTransducers.rewriteBits]
  change bind (tup [empty (encOpt p),identity (encOpt p)]) = _
  rw [hE,hI,hb]
  cases p with
  | none => rfl
  | some key =>
    change true :: selfDelim (project (tup [[],key])) = _
    rw [show project (tup [[],key]) = key from hp ![[],key]]
    simp [encOpt,tup]

/-- The compiler accepts the actual two Bell-read keys followed by the
key of the retained second resource endpoint. -/
theorem nativeCCZStaticHadamardReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 3) (raw : Str),
      f (tup [cczStaticReplyContext π raw,nativePacketKeys keys]) =
        if 2*(3*7^v) ≤ raw.length then
          encOpt ((decodeBell v π (keys 0) (keys 1) (nativeBellRawPair (pairs := 1)
            (fun j => raw.getD j.val false) 0)).map fun b =>
              tup [nativePacketKey (absorbLogicalFrame π (keys 2) b.1 b.2)]) else [false] := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZDecoderHadamardPatch_polytime
  obtain ⟨pack,hPack,hp⟩ := nativeOnePacketPatch_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose row hRow hR using (fun j : Fin 3 => tupField_polytime j)
  let context (j : Fin 4) := field j ∘ pair 0
  let key (j : Fin 3) := row j ∘ pair 1
  have hContext (j : Fin 4) : PolyTimeComputable (context j) := (hField j).comp (hPair 0)
  have hKey (j : Fin 3) : PolyTimeComputable (key j) := (hRow j).comp (hPair 1)
  let measured (w : Str) := tup [key 0 w,key 1 w]
  have hMeasured : PolyTimeComputable measured := (hKey 0).tup2 (hKey 1)
  refine ⟨fun w => pack (check (tup [context 1 w,context 2 w,measured w,key 2 w,context 3 w])),
    hPack.comp (hCheck.comp (tuple_polytime [context 1,context 2,measured,key 2,context 3] ?_)),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hContext 1
    · exact hContext 2
    · exact hMeasured
    · exact hKey 2
    · exact hContext 3
  intro v π keys raw
  let a : Fin 4 → Str := ![unary (3*7^v),unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),raw]
  let w := tup [tup (List.ofFn a),nativePacketKeys keys]
  have h0 : pair 0 w = tup (List.ofFn a) := hP 0 ![tup (List.ofFn a),nativePacketKeys keys]
  have h1 : pair 1 w = nativePacketKeys keys := hP 1 ![tup (List.ofFn a),nativePacketKeys keys]
  have hCtx (j : Fin 4) : context j w = a j := (congrArg (field j) h0).trans (hF j a)
  have hk (j : Fin 3) : key j w = nativePacketKey (keys j) :=
    (congrArg (row j) h1).trans (hR j (fun r => nativePacketKey (keys r)))
  change pack (check (tup [context 1 w,context 2 w,tup [key 0 w,key 1 w],key 2 w,context 3 w])) = _
  rw [hCtx,hCtx,hk,hk,hk,hCtx]
  change pack (check (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),
    nativePacketKeys ![keys 0,keys 1],nativePacketKey (keys 2),raw])) = _
  rw [hc]
  split
  · rw [hp,Option.map_map]
    rfl
  · exact hp none

end QSampVerif.TriorthogonalCCZ
