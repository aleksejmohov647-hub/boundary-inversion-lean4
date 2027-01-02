import CohomologicalRankJump
import RankJump
import Z4Transition

namespace CliffordOdd.TheoremMaximum

open CliffordOdd.CohomologicalRankJump

def w4 (k : Nat) (hk : k < workDim 4 := by decide) : WorkIdx 4 := ⟨k, hk⟩

def L4_sl (a : Fin 4) : Mat (workDim 4) := compressedL (slTwistCochain 4) a
def R4_sl (b : Fin 4) : Mat (workDim 4) := compressedR (slTwistCochain 4) b

@[reducible] def coreL15 (d : Nat) (_hd : d ≤ 15) (a : Fin 4) : Mat d :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      slTwistCochain 4
        ⟨1 <<< a.val, by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt⟩
        ⟨j.val + 1, by have := j.isLt; omega⟩
    else 0

theorem L4_sl_span (a : Fin 4) :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (L4_sl a) :=
  DyadicLieSpan.of_gen (CompressedGen.left a)

theorem R4_sl_span (b : Fin 4) :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (R4_sl b) :=
  DyadicLieSpan.of_gen (CompressedGen.right b)

theorem gauge_protected_so_escape (n : Nat) (hn : 4 ≤ n)
    (s : RankJump.SignGauge n) (hs : RankJump.IsValidGauge s) :
    ¬ RankJump.IsSkewMat (RankJump.matComm
      (RankJump.compressedL (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis0 hn))
      (RankJump.compressedR (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis2 hn))) :=
  RankJump.cubic_twist_escapes_so_for_all_n_ge_4 n hn s hs

theorem unitary_trace_witness_exists (n : Nat) (hn : 4 ≤ n) :
    ∃ U : Z4Transition.CWorkMat n,
      Z4Transition.IsSkewHermitian U ∧ 0 < (Z4Transition.cworkTrace U).im := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let C2 : Z4Transition.WorkMat n := Z4Transition.matComm
    (Z4Transition.matComm
      (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e0)
      (Z4Transition.compressedR (Z4Transition.cubicCochain e0 e1 e2) e2))
    (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e1)
  let S2 : Z4Transition.WorkMat n := Z4Transition.symDefect C2
  have hu : 2 < Z4Transition.workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    unfold Z4Transition.workDim
    omega
  have hv : 3 < Z4Transition.workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    unfold Z4Transition.workDim
    omega
  have htr_pos : 0 < Z4Transition.workTrace (Z4Transition.matMul S2 S2) :=
    Z4Transition.workTrace_sym_sq_pos (S := S2)
      (fun a b => Int.add_comm (C2 b a) (C2 a b))
      (u := ⟨2, hu⟩)
      (v := ⟨3, hv⟩)
      (by
        dsimp only [S2]
        rw [(Z4Transition.cubicCochain_symDefect_and_escapes_so n hn).1]
        decide)
  obtain ⟨hU_skew, hU_tr⟩ := Z4Transition.smulI_sq_in_u_and_nonzero_im_trace
    (fun a b => Int.add_comm (C2 b a) (C2 a b)) htr_pos
  exact ⟨_, hU_skew, hU_tr⟩

theorem L4_sl_eq_core15 (a : Fin 4) (i j : WorkIdx 4) :
    L4_sl a i j = coreL15 14 (by decide) a ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := rfl

-- === [THEOREM-MAXIMUM BLOCK 2 START] ===

theorem base4_skew_5_6 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 5) (w4 6) := by
  dsimp only [DyadicSkewReach]
  have hsub := DyadicLieSpan.add (L4_sl_span 0) (DyadicLieSpan.smul (-1) (R4_sl_span 0))
  have hm : matAdd (L4_sl 0) (matSmul (-1) (R4_sl 0)) = matSmul 2 (elemSkew (w4 5) (w4 6)) := by
    funext i j; revert i j; decide
  rw [hm] at hsub
  exact DyadicLieSpan.div2 hsub

theorem base4_sym_6_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 6) (w4 13)) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 3) base4_skew_5_6
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨3, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      elemSym ⟨6, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 3) (elemSkew (w4 5) (w4 6)) = elemSym (w4 6) (w4 13) := by
    funext i j
    have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢
    exact hij
  rwa [hm] at hc

theorem sym_of_sym_skew {n : Nat} {G : Mat (workDim n) → Prop} {u v w : WorkIdx n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hS : DyadicLieSpan G (elemSym u v)) (hA : DyadicLieSpan G (elemSkew v w)) :
    DyadicLieSpan G (elemSym u w) := by
  have hc := DyadicLieSpan.comm hS hA
  rwa [comm_elemSym_elemSkew u v w huv huw hvw] at hc

-- === [THEOREM-MAXIMUM BLOCK 2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 3 START] ===

theorem projective_pg_subcube_invariant (n m : Nat) (hmn : m + 1 ≤ n)
    (a : Fin m) (i : WorkIdx n) (hi : i.val < 2 ^ m - 1) :
    2 ^ m - 1 < workDim n ∧
    ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m ∧
    (((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val) ∧
    (i.val + 1 ≠ 2 ^ a.val → ((1 <<< a.val) ^^^ (i.val + 1)) - 1 < 2 ^ m - 1) := by
  have hlt_m : a.val < m := a.isLt
  have hpow_m : 2 ^ m ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hpow_n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 ^ (n - 1) + 2 ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_two]
    exact h2.symm
  have htwo : 2 ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n - 1)
  have hdim : 2 ^ m - 1 < workDim n := by
    dsimp only [workDim]; omega
  have hxor_lt : ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_m) (by omega)
  have hzero_iff : ((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    refine ⟨fun hz => ?_, fun heq => ?_⟩
    · have h1 := congrArg (2 ^ a.val ^^^ ·) hz
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h1
      exact h1
    · rw [heq, Nat.xor_self]
  refine ⟨hdim, hxor_lt, hzero_iff, fun hne => ?_⟩
  have hnz : ((1 <<< a.val) ^^^ (i.val + 1)) ≠ 0 := fun hz => hne (hzero_iff.mp hz)
  omega

theorem base4_sym_5_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 5) (w4 13)) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_sym_6_13
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨5, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 0) (elemSym (w4 6) (w4 13)) = elemSym (w4 5) (w4 13) := by
    funext i j
    have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢
    exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 7B-1 START: Ребро 3~13 (18 строк)] ===
theorem base4_skew_3_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 3) (w4 13) := by
  have hb := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_5_6
  have h14b : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hmb : matComm (L4_sl 1) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)) := by
    funext i j; have hij := h14b ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hmb] at hb
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm hb base4_sym_6_13
  have h14 : ∀ (i j : Fin 14),
      matComm (matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩))
        (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨3, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)))
      (elemSym (w4 6) (w4 13)) = elemSkew (w4 3) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 7B-3 START: Ребро 4~13] ===
theorem base4_skew_4_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 4) (w4 13) := by
  have hb := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_5_6
  have h14b : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hmb : matComm (L4_sl 1) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)) := by
    funext i j; have hij := h14b ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢
    exact hij
  rw [hmb] at hb
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm base4_sym_5_13 hb
  have h14 : ∀ (i j : Fin 14),
      matComm (elemSym ⟨5, by decide⟩ ⟨13, by decide⟩)
        (matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩)) i j =
      elemSkew ⟨4, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (elemSym (w4 5) (w4 13))
      (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5))) = elemSkew (w4 4) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢
    exact hij
  rwa [hm] at hc
-- === [THEOREM-MAXIMUM BLOCK 7B-3 END] ===

-- === [THEOREM-MAXIMUM BLOCK 4A-1 START] ===

theorem elemSym_comm {n : Nat} (u v : WorkIdx n) :
    elemSym u v = elemSym v u := by
  funext i j
  dsimp only [elemSym, matAdd]
  exact Int.add_comm _ _

theorem skew_symm {n : Nat} {G : Mat (workDim n) → Prop} {u v : WorkIdx n}
    (h : DyadicSkewReach G u v) : DyadicSkewReach G v u := by
  dsimp only [DyadicSkewReach] at h ⊢
  have hs := DyadicLieSpan.smul (-1) h
  have hm : matSmul (-1) (elemSkew u v) = elemSkew v u := by
    funext i j
    dsimp only [matSmul, elemSkew, matSub, elemE]
    split <;> split <;> omega
  rwa [hm] at hs

-- === [THEOREM-MAXIMUM BLOCK 4A-1 END] ===

-- Блок 4A: Диагональ (5, 13) и кососимметрическое ребро 5~13 (база n = 4)

-- Блок 4A: Ребра 1~13 и 2~13 для базы n = 4 (по схеме 27-3E-1B-1C)
-- === [THEOREM-MAXIMUM BLOCK 4A START] ===

theorem base4_skew_1_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 13) := by
  have hc1 := DyadicLieSpan.comm (L4_sl_span 2) base4_skew_5_6
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨1, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm1 : matComm (L4_sl 2) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 1) (w4 6)) (elemSym (w4 2) (w4 5)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base4_sym_6_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (matSub (elemSym ⟨1, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩))
        (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm2 : matComm (matSub (elemSym (w4 1) (w4 6)) (elemSym (w4 2) (w4 5)))
      (elemSym (w4 6) (w4 13)) = elemSkew (w4 1) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  rwa [hm2] at hc2

theorem base4_skew_2_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 2) (w4 13) := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_skew_1_13
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨2, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 0) (elemSkew (w4 1) (w4 13)) = elemSkew (w4 2) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 4A END] ===

-- Блок 4B: Полюсные цепочки для рёбер 11~12 и 9~10 (по верифицированной схеме 27-3E-1B-1D)

-- === [THEOREM-MAXIMUM BLOCK 4B START] ===

theorem base4_skew_11_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 11) (w4 12) := by
  have h1 := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_1_13
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨1, by decide⟩ ⟨11, by decide⟩) i j := by decide
  have hm1 : matComm (L4_sl 1) (elemSkew (w4 1) (w4 13)) = matSmul (-1) (elemSym (w4 1) (w4 11)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm1] at h1
  have h1_11 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 11)) := by
    have hneg := DyadicLieSpan.smul (-1) h1
    have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 1) (w4 11))) = elemSym (w4 1) (w4 11) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hinv] at hneg
  have h11_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 11) (w4 13)) := by
    have hc := DyadicLieSpan.comm h1_11 base4_skew_1_13
    rw [elemSym_comm (w4 1) (w4 11),
        comm_elemSym_elemSkew (w4 11) (w4 1) (w4 13) (by decide) (by decide) (by decide)] at hc
    exact hc
  have h2 := DyadicLieSpan.comm (L4_sl_span 0) h11_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨11, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨12, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm2 : matComm (L4_sl 0) (elemSym (w4 11) (w4 13)) = elemSym (w4 12) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm2] at h2
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L4_sl_span 1) h2
  have h14_3 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨12, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨11, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have hm3 : matComm (L4_sl 1) (elemSym (w4 12) (w4 13)) = elemSkew (w4 11) (w4 12) := by
    funext i j; have hij := h14_3 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rwa [hm3] at hc

-- === [THEOREM-MAXIMUM BLOCK 4B END] ===

-- Блок 5A: Симметрический элемент (12, 13) и кососимметрические рёбра 5~12, 6~12 (база n = 4)
-- === [THEOREM-MAXIMUM BLOCK 5A START] ===

theorem base4_sym_12_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 12) (w4 13)) := by
  have h1 := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_1_13
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨1, by decide⟩ ⟨11, by decide⟩) i j := by decide
  have hm1 : matComm (L4_sl 1) (elemSkew (w4 1) (w4 13)) = matSmul (-1) (elemSym (w4 1) (w4 11)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm1] at h1
  have h1_11 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 11)) := by
    have hneg := DyadicLieSpan.smul (-1) h1
    have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 1) (w4 11))) = elemSym (w4 1) (w4 11) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hinv] at hneg
  have h11_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 11) (w4 13)) := by
    have hc := DyadicLieSpan.comm h1_11 base4_skew_1_13
    rw [elemSym_comm (w4 1) (w4 11),
        comm_elemSym_elemSkew (w4 11) (w4 1) (w4 13) (by decide) (by decide) (by decide)] at hc; exact hc
  have h2 := DyadicLieSpan.comm (L4_sl_span 0) h11_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨11, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨12, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm2 : matComm (L4_sl 0) (elemSym (w4 11) (w4 13)) = elemSym (w4 12) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rwa [hm2] at h2

theorem base4_skew_5_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 5) (w4 12) := by
  have hp := DyadicLieSpan.comm
    (DyadicLieSpan.comm (L4_sl_span 1) (L4_sl_span 2))
    (DyadicLieSpan.comm (L4_sl_span 2) (L4_sl_span 3))
  have h14_p : ∀ (i j : Fin 14),
      matComm (matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (coreL15 14 (by decide) ⟨2, by decide⟩))
              (matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (coreL15 14 (by decide) ⟨3, by decide⟩)) i j =
      matAdd (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨6, by decide⟩) i j := by decide
  have hmp : matComm (matComm (L4_sl 1) (L4_sl 2)) (matComm (L4_sl 2) (L4_sl 3)) =
      matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)) := by
    funext i j; have hij := h14_p ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hmp] at hp
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm base4_skew_5_6 hp)
  have h14 : ∀ (i j : Fin 14),
      matSmul (-1) (matComm (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
        (matAdd (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨6, by decide⟩))) i j =
      elemSkew ⟨5, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have hm : matSmul (-1) (matComm (elemSkew (w4 5) (w4 6))
      (matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)))) = elemSkew (w4 5) (w4 12) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  rwa [hm] at hc

theorem base4_skew_6_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 6) (w4 12) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide) (slTwistCochain 4))
    (skew_symm base4_skew_5_6) base4_skew_5_12

-- === [THEOREM-MAXIMUM BLOCK 5A END] ===

-- Блок 5A-0A: Матричное тождество [S_{u,v}, S_{v,w}] = A_{u,w} на WorkIdx n
-- === [THEOREM-MAXIMUM BLOCK 5A-0A START] ===

theorem comm_elemSym_chain_work {n : Nat} (u v w : WorkIdx n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    matComm (elemSym u v) (elemSym v w) = elemSkew u w := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left (elemE u v) (elemE v u), matMul_add_right (elemE u v),
      matMul_add_right (elemE v u), matMul_add_left (elemE v w) (elemE w v),
      matMul_add_right (elemE v w), matMul_add_right (elemE w v),
      matMul_elemE_eq u v w, matMul_elemE_ne u v w v hvw,
      matMul_elemE_ne v u v w huv, matMul_elemE_ne v u w v huw,
      matMul_elemE_ne v w u v huw.symm, matMul_elemE_ne v w v u hvw.symm,
      matMul_elemE_ne w v u v huv.symm, matMul_elemE_eq w v u]
  funext i j; dsimp only [matAdd, matSub]; omega

-- === [THEOREM-MAXIMUM BLOCK 5A-0A END] ===

-- Блок 5A-0B: Вывод кососимметрического ребра [S_{u,v}, S_{v,w}] = A_{u,w} в оболочке Ли
-- === [THEOREM-MAXIMUM BLOCK 5A-0B START] ===

theorem skew_of_sym_sym {n : Nat} {G : Mat (workDim n) → Prop} {u v w : WorkIdx n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : DyadicLieSpan G (elemSym u v)) (h2 : DyadicLieSpan G (elemSym v w)) :
    DyadicSkewReach G u w := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm h1 h2
  rwa [comm_elemSym_chain_work u v w huv huw hvw] at hc

theorem base4_sym_4_6 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 4) (w4 6)) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 3) base4_skew_6_12
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨3, by decide⟩) (elemSkew ⟨6, by decide⟩ ⟨12, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨4, by decide⟩ ⟨6, by decide⟩) i j := by decide
  have hm : matComm (L4_sl 3) (elemSkew (w4 6) (w4 12)) =
      matSmul (-1) (elemSym (w4 4) (w4 6)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm] at hc
  have hneg := DyadicLieSpan.smul (-1) hc
  have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 4) (w4 6))) = elemSym (w4 4) (w4 6) := by
    funext i j; dsimp only [matSmul]; omega
  rwa [hinv] at hneg

-- === [THEOREM-MAXIMUM BLOCK 5B-1B START: Алгебраические мосты 0~12, 5~13, 6~13 (база n = 4)] ===

theorem base4_skew_0_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 0) (w4 12) := by
  -- Шаг 1: A_{13,2} = -A_{2,13} в оболочке (как в доказательстве skew_symm)
  have hA13_2 : DyadicLieSpan (CompressedGen (slTwistCochain 4))
      (elemSkew (w4 13) (w4 2)) := by
    have hs := DyadicLieSpan.smul (-1) base4_skew_2_13
    have hm : matSmul (-1) (elemSkew (w4 2) (w4 13)) = elemSkew (w4 13) (w4 2) := by
      funext i j
      dsimp only [matSmul, elemSkew, matSub, elemE]
      split <;> split <;> omega
    rwa [hm] at hs
  -- Шаг 2: [S_{12,13}, A_{13,2}] = S_{12,2} — чтение comm_elemSym_elemSkew справа налево
  have hc := DyadicLieSpan.comm base4_sym_12_13 hA13_2
  rw [comm_elemSym_elemSkew (w4 12) (w4 13) (w4 2) (by decide) (by decide) (by decide)] at hc
  -- hc : DyadicLieSpan G (elemSym 12 2)
  -- Шаг 3: симметрия elemSym
  rw [elemSym_comm (w4 12) (w4 2)] at hc
  -- hc : DyadicLieSpan G (elemSym 2 12)
  -- Шаг 4: мост [L4_sl 1, S_{2,12}] = A_{0,12}
  dsimp only [DyadicSkewReach]
  have hcomm := DyadicLieSpan.comm (L4_sl_span 1) hc
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨12, by decide⟩) i j =
      elemSkew ⟨0, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 1) (elemSym (w4 2) (w4 12)) = elemSkew (w4 0) (w4 12) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢
    exact hij
  rwa [hm] at hcomm

-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 8A START: Ребро 1~7 и диагональ H_{6,13}] ===

-- 8A-1. Ребро 1~7 из коммутатора Блока 5A вычитанием A_{12,6}
theorem base4_skew_1_7 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 7) := by
  have hp := DyadicLieSpan.comm
    (DyadicLieSpan.comm (L4_sl_span 1) (L4_sl_span 2))
    (DyadicLieSpan.comm (L4_sl_span 2) (L4_sl_span 3))
  have h14_p : ∀ (i j : Fin 14),
      matComm (matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (coreL15 14 (by decide) ⟨2, by decide⟩))
              (matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (coreL15 14 (by decide) ⟨3, by decide⟩)) i j =
      matAdd (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨6, by decide⟩) i j := by decide
  have hmp : matComm (matComm (L4_sl 1) (L4_sl 2)) (matComm (L4_sl 2) (L4_sl 3)) =
      matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)) := by
    funext i j; have hij := h14_p ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hmp] at hp
  have hsub := DyadicLieSpan.add hp (skew_symm (skew_symm base4_skew_6_12))
  have heq : matAdd (matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)))
      (elemSkew (w4 6) (w4 12)) = elemSkew (w4 1) (w4 7) := by
    funext i j; dsimp only [matAdd, elemSkew, matSub]; omega
  dsimp only [DyadicSkewReach]; rwa [heq] at hsub

-- === [THEOREM-MAXIMUM BLOCK 8A END] ===
-- ---------------------------------------------------------------------------
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 8B START: Ветви 9~6 и 10~6 на базе n = 4] ===

-- 8B-1. Симметрический элемент S_{9,13} через [L4_sl 3, A_{1,7}] = S_{9,7}
theorem base4_sym_9_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 9) (w4 13)) := by
  have h9_7 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 9) (w4 7)) := by
    have hc := DyadicLieSpan.comm (L4_sl_span 3) base4_skew_1_7
    have h14 : ∀ (i j : Fin 14),
        matComm (coreL15 14 (by decide) ⟨3, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) i j =
        elemSym ⟨9, by decide⟩ ⟨7, by decide⟩ i j := by decide
    have hm : matComm (L4_sl 3) (elemSkew (w4 1) (w4 7)) = elemSym (w4 9) (w4 7) := by
      funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
        w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
    rwa [hm] at hc
  have h9_1 := sym_of_sym_skew (by decide) (by decide) (by decide) h9_7 (skew_symm base4_skew_1_7)
  exact sym_of_sym_skew (by decide) (by decide) (by decide) h9_1 base4_skew_1_13

-- 8B-2. Ребро 9~6 через [S_{9,13}, S_{13,6}] = A_{9,6}
theorem base4_skew_9_6 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 9) (w4 6) :=
  skew_of_sym_sym (by decide) (by decide) (by decide) base4_sym_9_13
    (by rw [elemSym_comm]; exact base4_sym_6_13)

-- 8B-3. Ребро 10~6 через [L4_sl 0, S_{9,13}] = S_{10,13} и [S_{10,13}, S_{13,6}] = A_{10,6}
theorem base4_skew_10_6 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 10) (w4 6) := by
  have h10_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 10) (w4 13)) := by
    have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_sym_9_13
    have h14 : ∀ (i j : Fin 14),
        matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨9, by decide⟩ ⟨13, by decide⟩) i j =
        elemSym ⟨10, by decide⟩ ⟨13, by decide⟩ i j := by decide
    have hm : matComm (L4_sl 0) (elemSym (w4 9) (w4 13)) = elemSym (w4 10) (w4 13) := by
      funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
        w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
    rwa [hm] at hc
  exact skew_of_sym_sym (by decide) (by decide) (by decide) h10_13
    (by rw [elemSym_comm]; exact base4_sym_6_13)

-- === [THEOREM-MAXIMUM BLOCK 8B END] ===
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9A START: Изоляция A_{5,6} и пробойный мост 13~6 для n = 5] ===

def w5 (k : Nat) (hk : k < workDim 5 := by decide) : WorkIdx 5 := ⟨k, hk⟩
def L5_sl (a : Fin 5) : Mat (workDim 5) := compressedL (slTwistCochain 5) a
def R5_sl (b : Fin 5) : Mat (workDim 5) := compressedR (slTwistCochain 5) b

@[reducible] def coreL30 (a : Fin 5) : Mat 30 :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      slTwistCochain 5
        ⟨1 <<< a.val, by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt⟩
        ⟨j.val + 1, by have := j.isLt; omega⟩
    else 0

@[reducible] def coreR30 (b : Fin 5) : Mat 30 :=
  fun i j =>
    if ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1 then
      slTwistCochain 5
        ⟨j.val + 1, by have := j.isLt; omega⟩
        ⟨1 <<< b.val, by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide : 1 < 2) b.isLt⟩
    else 0

theorem L5_sl_span (a : Fin 5) :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (L5_sl a) :=
  DyadicLieSpan.of_gen (CompressedGen.left a)

theorem R5_sl_span (b : Fin 5) :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (R5_sl b) :=
  DyadicLieSpan.of_gen (CompressedGen.right b)

theorem base5_skew_triple_sum :
    DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))) := by
  have hsub := DyadicLieSpan.add (L5_sl_span 0) (DyadicLieSpan.smul (-1) (R5_sl_span 0))
  have h30 : ∀ (i j : Fin 30),
      matAdd (coreL30 ⟨0, by decide⟩) (matSmul (-1) (coreR30 ⟨0, by decide⟩)) i j =
      matSmul 2 (matAdd (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
        (matAdd (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩)
          (elemSkew ⟨21, by decide⟩ ⟨22, by decide⟩))) i j := by decide
  have hm : matAdd (L5_sl 0) (matSmul (-1) (R5_sl 0)) =
      matSmul 2 (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matAdd, matSmul, elemSkew, matSub, elemE, w5, L5_sl, R5_sl,
      coreL30, coreR30, compressedL, compressedR, basisCubeIdx, workToCubeIdx] at hij ⊢
    exact hij
  rw [hm] at hsub; exact DyadicLieSpan.div2 hsub

-- === [THEOREM-MAXIMUM BLOCK 9A END] ===
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9B START: Прямая изоляция ребра A_{13,14} (n = 5)] ===
set_option maxHeartbeats 1200000 in
theorem base5_skew_13_14 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 13) (w5 14) := by
  let T := matAdd (elemSkew (w5 5) (w5 6))
    (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))
  let T30 : Mat 30 := matAdd (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
    (matAdd (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) (elemSkew ⟨21, by decide⟩ ⟨22, by decide⟩))
  have h1 := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_triple_sum
  have hm1 : matComm (L5_sl 4) T = elemSym (w5 14) (w5 29) := by
    have h30 : ∀ (i j : Fin 30),
        matComm (coreL30 ⟨4, by decide⟩) T30 i j = elemSym ⟨14, by decide⟩ ⟨29, by decide⟩ i j := by decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [T, T30, matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm1] at h1
  have h2 := DyadicLieSpan.comm base5_skew_triple_sum h1
  have hm2 : matComm T (elemSym (w5 14) (w5 29)) = elemSym (w5 13) (w5 29) := by
    have h30 : ∀ (i j : Fin 30),
        matComm T30 (elemSym ⟨14, by decide⟩ ⟨29, by decide⟩) i j =
        elemSym ⟨13, by decide⟩ ⟨29, by decide⟩ i j := by decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [T, T30, matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w5] at hij ⊢; exact hij
  rw [hm2] at h2
  dsimp only [DyadicSkewReach]
  have h1_sym : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 29) (w5 14)) := by
    rw [elemSym_comm]; exact h1
  have h3 := DyadicLieSpan.comm h2 h1_sym
  rwa [comm_elemSym_chain_work (w5 13) (w5 29) (w5 14) (by decide) (by decide) (by decide)] at h3
-- === [THEOREM-MAXIMUM BLOCK 9B END] ===
-- ---------------------------------------------------------------------------
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9C START: Склейка PG(3,2) ↪ PG(4,2) и полная изоляция (n = 5)] ===
set_option maxHeartbeats 1200000 in
theorem base5_sym_14_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 14) (w5 29)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_triple_sum
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩)
        (matAdd (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
          (matAdd (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) (elemSkew ⟨21, by decide⟩ ⟨22, by decide⟩))) i j =
      elemSym ⟨14, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (L5_sl 4)
      (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))) =
      elemSym (w5 14) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rwa [hm] at hc

set_option maxHeartbeats 1200000 in
theorem base5_sym_13_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 13) (w5 29)) := by
  have hc := DyadicLieSpan.comm base5_skew_13_14 base5_sym_14_29
  have h30 : ∀ (i j : Fin 30),
      matComm (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) (elemSym ⟨14, by decide⟩ ⟨29, by decide⟩) i j =
      elemSym ⟨13, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (elemSkew (w5 13) (w5 14)) (elemSym (w5 14) (w5 29)) =
      elemSym (w5 13) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w5] at hij ⊢; exact hij
  rwa [hm] at hc

set_option maxHeartbeats 1200000 in
theorem base5_sym_22_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 22) (w5 29)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_triple_sum
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩)
        (matAdd (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
          (matAdd (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) (elemSkew ⟨21, by decide⟩ ⟨22, by decide⟩))) i j =
      elemSym ⟨22, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (L5_sl 3)
      (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22)))) =
      elemSym (w5 22) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rwa [hm] at hc

set_option maxHeartbeats 1200000 in
theorem base5_sym_6_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 6) (w5 13)) := by
  have hd3 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_13_14
  have hm_d3 : matComm (L5_sl 3) (elemSkew (w5 13) (w5 14)) =
      matSub (elemSym (w5 5) (w5 14)) (elemSym (w5 6) (w5 13)) := by
    have h30 : ∀ (i j : Fin 30),
        matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) i j =
        matSub (elemSym ⟨5, by decide⟩ ⟨14, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j := by
      decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm_d3] at hd3
  have hc := DyadicLieSpan.comm base5_sym_13_29 hd3
  have hm : matComm (elemSym (w5 13) (w5 29))
      (matSub (elemSym (w5 5) (w5 14)) (elemSym (w5 6) (w5 13))) =
      elemSkew (w5 6) (w5 29) := by
    have h30 : ∀ (i j : Fin 30),
        matComm (elemSym ⟨13, by decide⟩ ⟨29, by decide⟩)
          (matSub (elemSym ⟨5, by decide⟩ ⟨14, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩)) i j =
        elemSkew ⟨6, by decide⟩ ⟨29, by decide⟩ i j := by decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w5] at hij ⊢; exact hij
  rw [hm] at hc
  have hA6_29 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 6) (w5 29) := hc
  have hs13_6 := sym_of_sym_skew (by decide) (by decide) (by decide) base5_sym_13_29 (skew_symm hA6_29)
  rw [elemSym_comm]; exact hs13_6

theorem base5_skew_6_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 6) (w5 29) := by
  have hs6_14 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 6) (w5 14)) :=
    sym_of_sym_skew (by decide) (by decide) (by decide) base5_sym_6_13 base5_skew_13_14
  exact skew_of_sym_sym (by decide) (by decide) (by decide) hs6_14 base5_sym_14_29

theorem base5_skew_13_22 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 13) (w5 22) :=
  skew_of_sym_sym (by decide) (by decide) (by decide) base5_sym_13_29
    (by rw [elemSym_comm]; exact base5_sym_22_29)

set_option maxHeartbeats 1200000 in
theorem base5_skew_5_6 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 5) (w5 6) := by
  have hd3 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_13_14
  have hm_d3 : matComm (L5_sl 3) (elemSkew (w5 13) (w5 14)) =
      matSub (elemSym (w5 5) (w5 14)) (elemSym (w5 6) (w5 13)) := by
    have h30 : ∀ (i j : Fin 30),
        matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨13, by decide⟩ ⟨14, by decide⟩) i j =
        matSub (elemSym ⟨5, by decide⟩ ⟨14, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j := by
      decide
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm_d3] at hd3
  have hs6_14 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 6) (w5 14)) :=
    sym_of_sym_skew (by decide) (by decide) (by decide) base5_sym_6_13 base5_skew_13_14
  have hs5_14 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 14)) := by
    have hadd := DyadicLieSpan.add hd3 base5_sym_6_13
    have heq : matAdd (matSub (elemSym (w5 5) (w5 14)) (elemSym (w5 6) (w5 13)))
        (elemSym (w5 6) (w5 13)) = elemSym (w5 5) (w5 14) := by
      funext i j; dsimp only [matAdd, matSub]; omega
    rwa [heq] at hadd
  exact skew_of_sym_sym (by decide) (by decide) (by decide) hs5_14
    (by rw [elemSym_comm]; exact hs6_14)

theorem base5_skew_21_22 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 21) (w5 22) := by
  dsimp only [DyadicSkewReach]
  have hsub := DyadicLieSpan.add base5_skew_triple_sum
    (DyadicLieSpan.smul (-1) (DyadicLieSpan.add base5_skew_5_6 base5_skew_13_14))
  have heq : matAdd
      (matAdd (elemSkew (w5 5) (w5 6))
        (matAdd (elemSkew (w5 13) (w5 14)) (elemSkew (w5 21) (w5 22))))
      (matSmul (-1) (matAdd (elemSkew (w5 5) (w5 6)) (elemSkew (w5 13) (w5 14)))) =
      elemSkew (w5 21) (w5 22) := by
    funext i j; dsimp only [matAdd, matSmul]; omega
  rwa [heq] at hsub
-- === [THEOREM-MAXIMUM BLOCK 9C END] ===
-- --------------------------------------------------------------------------
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 10A START: Вспомогательные коммутаторы и редукция по каскаду] ===

private theorem matComm_elemDiag_elemSkew_disjoint {m : Nat} (a b c d : Fin m)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    matComm (elemDiag a b) (elemSkew c d) = fun _ _ => (0 : Int) := by
  dsimp only [matComm, elemDiag, elemSkew]
  rw [matMul_sub_left (elemE a a) (elemE b b) (matSub (elemE c d) (elemE d c)),
      matMul_sub_right (elemE a a) (elemE c d) (elemE d c),
      matMul_sub_right (elemE b b) (elemE c d) (elemE d c),
      matMul_sub_left (elemE c d) (elemE d c) (matSub (elemE a a) (elemE b b)),
      matMul_sub_right (elemE c d) (elemE a a) (elemE b b),
      matMul_sub_right (elemE d c) (elemE a a) (elemE b b),
      matMul_elemE_ne a a c d hac, matMul_elemE_ne a a d c had,
      matMul_elemE_ne b b c d hbc, matMul_elemE_ne b b d c hbd,
      matMul_elemE_ne c d a a had.symm, matMul_elemE_ne c d b b hbd.symm,
      matMul_elemE_ne d c a a hac.symm, matMul_elemE_ne d c b b hbc.symm]
  funext i j; dsimp only [matSub]; omega

private theorem matComm_elemSym_elemDiag_self {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemSym u v) (elemDiag u v) = matSmul (-2) (elemSkew u v) := by
  dsimp only [matComm, elemSym, elemDiag]
  rw [matMul_add_left (elemE u v) (elemE v u) (matSub (elemE u u) (elemE v v)),
      matMul_sub_right (elemE u v) (elemE u u) (elemE v v),
      matMul_sub_right (elemE v u) (elemE u u) (elemE v v),
      matMul_sub_left (elemE u u) (elemE v v) (matAdd (elemE u v) (elemE v u)),
      matMul_add_right (elemE u u) (elemE u v) (elemE v u),
      matMul_add_right (elemE v v) (elemE u v) (elemE v u),
      matMul_elemE_ne u v u u huv.symm, matMul_elemE_eq u v v,
      matMul_elemE_eq v u u, matMul_elemE_ne v u v v huv,
      matMul_elemE_eq u u v, matMul_elemE_ne u u v u huv,
      matMul_elemE_ne v v u v huv.symm, matMul_elemE_eq v v u]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemSkew]; omega

private theorem matComm_elemDiag_elemSkew_self2 {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemDiag u v) (elemSkew u v) = matSmul 2 (elemSym u v) := by
  dsimp only [matComm, elemDiag, elemSkew]
  rw [matMul_sub_left (elemE u u) (elemE v v) (matSub (elemE u v) (elemE v u)),
      matMul_sub_right (elemE u u) (elemE u v) (elemE v u),
      matMul_sub_right (elemE v v) (elemE u v) (elemE v u),
      matMul_sub_left (elemE u v) (elemE v u) (matSub (elemE u u) (elemE v v)),
      matMul_sub_right (elemE u v) (elemE u u) (elemE v v),
      matMul_sub_right (elemE v u) (elemE u u) (elemE v v),
      matMul_elemE_eq u u v, matMul_elemE_ne u u v u huv,
      matMul_elemE_ne v v u v huv.symm, matMul_elemE_eq v v u,
      matMul_elemE_ne u v u u huv.symm, matMul_elemE_eq u v v,
      matMul_elemE_eq v u u, matMul_elemE_ne v u v v huv]
  funext i j; dsimp only [matAdd, matSub, matSmul, elemSym]; omega

private theorem isolated_lower_skew_of_diag_pair (n : Nat) (_hn : 4 ≤ n)
    (u v : WorkIdx n) (huv : u ≠ v)
    (hH : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemDiag (embedLower u) (embedLower v)))
    (hpair : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1)))
      (matAdd (elemSkew (embedLower u) (embedLower v)) (elemSkew (embedUpper u) (embedUpper v)))) :
    DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v) ∧
    DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v) := by
  have huv_low : embedLower u ≠ embedLower v := fun h => huv (embedLower_inj h)
  have hc1 := DyadicLieSpan.comm hH hpair
  have hlin : matComm (elemDiag (embedLower u) (embedLower v))
      (matAdd (elemSkew (embedLower u) (embedLower v)) (elemSkew (embedUpper u) (embedUpper v))) =
      matAdd (matComm (elemDiag (embedLower u) (embedLower v)) (elemSkew (embedLower u) (embedLower v)))
             (matComm (elemDiag (embedLower u) (embedLower v)) (elemSkew (embedUpper u) (embedUpper v))) := by
    dsimp only [matComm]; rw [matMul_add_right, matMul_add_left]
    funext i j; dsimp only [matAdd, matSub]; omega
  rw [hlin, matComm_elemDiag_elemSkew_self2 (embedLower u) (embedLower v) huv_low,
      matComm_elemDiag_elemSkew_disjoint (embedLower u) (embedLower v) (embedUpper u) (embedUpper v)
        (embedLower_ne_embedUpper u u) (embedLower_ne_embedUpper u v)
        (embedLower_ne_embedUpper v u) (embedLower_ne_embedUpper v v)] at hc1
  have hadd0 : matAdd (matSmul 2 (elemSym (embedLower u) (embedLower v))) (fun _ _ => (0 : Int)) =
      matSmul 2 (elemSym (embedLower u) (embedLower v)) := by
    funext i j; dsimp only [matAdd]; omega
  rw [hadd0] at hc1
  have hsym_low : DyadicLieSpan (CompressedGen (slTwistCochain (n + 1))) (elemSym (embedLower u) (embedLower v)) :=
    DyadicLieSpan.div2 hc1
  have hc2 := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hsym_low hH)
  rw [matComm_elemSym_elemDiag_self (embedLower u) (embedLower v) huv_low] at hc2
  have hpos : matSmul (-1) (matSmul (-2) (elemSkew (embedLower u) (embedLower v))) =
      matSmul 2 (elemSkew (embedLower u) (embedLower v)) := by
    funext i j; dsimp only [matSmul]; omega
  rw [hpos] at hc2
  have hsk_low : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v) :=
    DyadicLieSpan.div2 hc2
  have hsub := DyadicLieSpan.add hpair (DyadicLieSpan.smul (-1) hsk_low)
  have heq_up : matAdd (matAdd (elemSkew (embedLower u) (embedLower v)) (elemSkew (embedUpper u) (embedUpper v)))
      (matSmul (-1) (elemSkew (embedLower u) (embedLower v))) =
      elemSkew (embedUpper u) (embedUpper v) := by
    funext i j; dsimp only [matAdd, matSmul]; omega
  rw [heq_up] at hsub
  exact ⟨hsk_low, hsub⟩
-- === [THEOREM-MAXIMUM BLOCK 10A END] ===
-- ---------------------------------------------------------------------------
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 10B-1 START: Ребро 1~8 и полная связность обеих компонент (7, 7) на базе n = 4] ===

theorem base4_skew_1_8 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 8) := by
  have hs10_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 10) (w4 13)) := by
    have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_sym_9_13
    have h14 : ∀ (i j : Fin 14),
        matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨9, by decide⟩ ⟨13, by decide⟩) i j =
        elemSym ⟨10, by decide⟩ ⟨13, by decide⟩ i j := by decide
    have hm : matComm (L4_sl 0) (elemSym (w4 9) (w4 13)) = elemSym (w4 10) (w4 13) := by
      funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
        w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
    rwa [hm] at hc
  have hs1_10 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 10)) := by
    have h1 := sym_of_sym_skew (by decide) (by decide) (by decide) hs10_13 (skew_symm base4_skew_1_13)
    rw [elemSym_comm]; exact h1
  have hc := DyadicLieSpan.comm (L4_sl_span 1) hs1_10
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨1, by decide⟩ ⟨10, by decide⟩) i j =
      matSmul (-1) (elemSkew ⟨1, by decide⟩ ⟨8, by decide⟩) i j := by decide
  have hm : matComm (L4_sl 1) (elemSym (w4 1) (w4 10)) = matSmul (-1) (elemSkew (w4 1) (w4 8)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm] at hc
  have hneg := DyadicLieSpan.smul (-1) hc
  have hinv : matSmul (-1) (matSmul (-1) (elemSkew (w4 1) (w4 8))) = elemSkew (w4 1) (w4 8) := by
    funext i j; dsimp only [matSmul]; omega
  dsimp only [DyadicSkewReach]; rwa [hinv] at hneg

theorem base4_split_7_7_connectivity :
    (∀ u ∈ [w4 0, w4 5, w4 6, w4 9, w4 10, w4 11, w4 12],
      DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 12)) ∧
    (∀ u ∈ [w4 1, w4 2, w4 3, w4 4, w4 7, w4 8, w4 13],
      DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 13)) := by
  have hne := compressedGen_nonempty (by decide : 1 ≤ 4) (slTwistCochain 4)
  refine ⟨?_, ?_⟩
  · intro u hu; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base4_skew_0_12
    · exact base4_skew_5_12
    · exact base4_skew_6_12
    · exact dyadic_reach_trans hne base4_skew_9_6 base4_skew_6_12
    · exact dyadic_reach_trans hne base4_skew_10_6 base4_skew_6_12
    · exact base4_skew_11_12
    · exact dyadic_reach_refl hne (w4 12)
  · intro u hu; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base4_skew_1_13
    · exact base4_skew_2_13
    · exact base4_skew_3_13
    · exact base4_skew_4_13
    · exact dyadic_reach_trans hne (skew_symm base4_skew_1_7) base4_skew_1_13
    · exact dyadic_reach_trans hne (skew_symm base4_skew_1_8) base4_skew_1_13
    · exact dyadic_reach_refl hne (w4 13)

-- === [THEOREM-MAXIMUM BLOCK 10B-1 END] ===
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9D-1 START: Комбинатор присоединения листа через L5_sl a (n = 5)] ===

private theorem base5_attach_leaf (a : Fin 5) (u v u' z : Fin 30) (sgn : Int)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hu'v : (⟨u'.val, u'.isLt⟩ : WorkIdx 5) ≠ ⟨v.val, v.isLt⟩)
    (hu'z : (⟨u'.val, u'.isLt⟩ : WorkIdx 5) ≠ ⟨z.val, z.isLt⟩)
    (hvz : (⟨v.val, v.isLt⟩ : WorkIdx 5) ≠ ⟨z.val, z.isLt⟩)
    (hcomm : ∀ (i j : Fin 30),
      matComm (coreL30 a) (elemSkew u v) i j = matSmul sgn (elemSym u' v) i j)
    (hreach : DyadicSkewReach (CompressedGen (slTwistCochain 5)) ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩)
    (hSvz : DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (elemSym (⟨v.val, v.isLt⟩ : WorkIdx 5) ⟨z.val, z.isLt⟩)) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) ⟨u'.val, u'.isLt⟩ ⟨z.val, z.isLt⟩ := by
  let wu : WorkIdx 5 := ⟨u.val, u.isLt⟩
  let wv : WorkIdx 5 := ⟨v.val, v.isLt⟩
  let wu' : WorkIdx 5 := ⟨u'.val, u'.isLt⟩
  let wz : WorkIdx 5 := ⟨z.val, z.isLt⟩
  have h1 := DyadicLieSpan.comm (L5_sl_span a) hreach
  have hm1 : matComm (L5_sl a) (elemSkew wu wv) = matSmul sgn (elemSym wu' wv) := by
    funext i j; have hij := hcomm ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      wu, wv, wu', L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm1] at h1
  have hSu'v : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym wu' wv) := by
    rcases hsgn with rfl | rfl
    · have hid : matSmul 1 (elemSym wu' wv) = elemSym wu' wv := by
        funext i j; dsimp only [matSmul]; exact Int.one_mul _
      rwa [hid] at h1
    · have hneg := DyadicLieSpan.smul (-1) h1
      have hid : matSmul (-1) (matSmul (-1) (elemSym wu' wv)) = elemSym wu' wv := by
        funext i j; dsimp only [matSmul]
        rw [← Int.mul_assoc]; change (1 : Int) * _ = _; exact Int.one_mul _
      rwa [hid] at hneg
  exact skew_of_sym_sym hu'v hu'z hvz hSu'v hSvz

-- === [THEOREM-MAXIMUM BLOCK 9D-1 END] ===
-- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9D-2 START: Прямой сдвиг [L5_sl 0, A_{6,29}] = A_{5,29} (n = 5)] ===

theorem base5_skew_5_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 5) (w5 29) := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L5_sl_span 0) base5_skew_6_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨6, by decide⟩ ⟨29, by decide⟩) i j =
      elemSkew ⟨5, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (L5_sl 0) (elemSkew (w5 6) (w5 29)) = elemSkew (w5 5) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 9D-2 END] ===
 -- ---------------------------------------------------------------------------
-- === [THEOREM-MAXIMUM BLOCK 9D-34A START: Диагональ и сканер переходов звезды 29 для n = 5] ===

theorem base5_diag_of_sym_skew (u v : WorkIdx 5) (huv : u ≠ v)
    (hS : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u v))
    (hA : DyadicSkewReach (CompressedGen (slTwistCochain 5)) u v) :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemDiag u v) := by
  dsimp only [DyadicSkewReach] at hA
  have hc := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hS hA)
  rw [comm_elemSym_elemSkew_diag u v huv] at hc
  have hpos : matSmul (-1) (matSmul (-2) (elemDiag u v)) = matSmul 2 (elemDiag u v) := by
    funext i j; dsimp only [matSmul]; omega
  rw [hpos] at hc
  exact DyadicLieSpan.div2 hc

-- === [THEOREM-MAXIMUM BLOCK 9D-34B REV-2: живое ядро (каналы L3 и L0). START] ===

set_option maxHeartbeats 1200000 in
theorem base5_sym_5_21 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 21)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_5_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨13, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨5, by decide⟩ ⟨21, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 3) (elemSkew (w5 5) (w5 29)) =
      matSub (elemSym (w5 13) (w5 29)) (elemSym (w5 5) (w5 21)) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm] at hc
  have hadd := DyadicLieSpan.add base5_sym_13_29 (DyadicLieSpan.smul (-1) hc)
  have heq : matAdd (elemSym (w5 13) (w5 29))
      (matSmul (-1) (matSub (elemSym (w5 13) (w5 29)) (elemSym (w5 5) (w5 21)))) =
      elemSym (w5 5) (w5 21) := by
    funext i j; dsimp only [matAdd, matSmul, matSub]; omega
  rwa [heq] at hadd

theorem base5_sym_5_22 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 22)) :=
  sym_of_sym_skew (u := w5 5) (v := w5 21) (w := w5 22)
    (by decide) (by decide) (by decide)
    base5_sym_5_21
    (show DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (elemSkew (w5 21) (w5 22)) from base5_skew_21_22)

set_option maxHeartbeats 1200000 in
theorem base5_sym_21_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 21) (w5 29)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 0) base5_sym_22_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨22, by decide⟩ ⟨29, by decide⟩) i j =
      elemSym ⟨21, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hm : matComm (L5_sl 0) (elemSym (w5 22) (w5 29)) =
      elemSym (w5 21) (w5 29) := by
    funext i j; have hij := h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w5, L5_sl, coreL30, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢; exact hij
  rw [hm] at hc
  exact hc

-- === [THEOREM-MAXIMUM BLOCK 9D-34B REV-2 END] ===
-- === [THEOREM-MAXIMUM BLOCK 9D-36 REV-12 START: звезда 29 и пробой вершин 3, 4, 27] ===

private theorem matComm_sub_left_work {m : Nat} (A B C : Mat m) :
    matComm (matSub A B) C = matSub (matComm A C) (matComm B C) := by
  dsimp only [matComm]
  rw [matMul_sub_left A B C, matMul_sub_right C A B]
  funext i j; dsimp only [matSub]; omega

private theorem matComm_elemSym_disjoint_work {m : Nat} (a b c d : Fin m)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    matComm (elemSym a b) (elemSym c d) = fun _ _ => (0 : Int) := by
  dsimp only [matComm, elemSym]
  rw [matMul_add_left (elemE a b) (elemE b a), matMul_add_right (elemE a b),
      matMul_add_right (elemE b a), matMul_add_left (elemE c d) (elemE d c),
      matMul_add_right (elemE c d), matMul_add_right (elemE d c),
      matMul_elemE_ne a b c d hbc, matMul_elemE_ne a b d c hbd,
      matMul_elemE_ne b a c d hac, matMul_elemE_ne b a d c had,
      matMul_elemE_ne c d a b had.symm, matMul_elemE_ne c d b a hbd.symm,
      matMul_elemE_ne d c a b hac.symm, matMul_elemE_ne d c b a hbc.symm]
  funext i j; dsimp only [matAdd, matSub]; omega

set_option maxHeartbeats 1200000 in
theorem base5_sym_3_29_couple :
    DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matSub (elemSym (w5 3) (w5 29)) (elemSym (w5 5) (w5 27))) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 1) base5_skew_5_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨5, by decide⟩ ⟨27, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 1) (elemSkew (w5 5) (w5 29)) =
      matSub (elemSym (w5 3) (w5 29)) (elemSym (w5 5) (w5 27)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rwa [hm] at hc

theorem base5_skew_3_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 13) := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm base5_sym_3_29_couple base5_sym_13_29
  have hm : matComm (matSub (elemSym (w5 3) (w5 29)) (elemSym (w5 5) (w5 27)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 3) (w5 13) := by
    rw [matComm_sub_left_work,
        elemSym_comm (w5 13) (w5 29),
        comm_elemSym_chain_work (w5 3) (w5 29) (w5 13) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 5) (w5 27) (w5 29) (w5 13)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm] at hc

theorem base5_sym_3_29 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 3) (w5 29)) := by
  rw [elemSym_comm]
  exact sym_of_sym_skew (u := w5 29) (v := w5 13) (w := w5 3)
    (by decide) (by decide) (by decide)
    (by rw [elemSym_comm]; exact base5_sym_13_29)
    (skew_symm base5_skew_3_13)

theorem base5_sym_5_27 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 27)) := by
  have hadd := DyadicLieSpan.add base5_sym_3_29 (DyadicLieSpan.smul (-1) base5_sym_3_29_couple)
  have heq : matAdd (elemSym (w5 3) (w5 29))
      (matSmul (-1) (matSub (elemSym (w5 3) (w5 29)) (elemSym (w5 5) (w5 27)))) =
      elemSym (w5 5) (w5 27) := by
    funext i j; dsimp only [matAdd, matSmul, matSub]; omega
  rwa [heq] at hadd

theorem base5_sym_3_5 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 3) (w5 5)) :=
  sym_of_sym_skew (u := w5 3) (v := w5 29) (w := w5 5)
    (by decide) (by decide) (by decide)
    base5_sym_3_29 (skew_symm base5_skew_5_29)

theorem base5_skew_3_27 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 27) :=
  skew_of_sym_sym (u := w5 3) (v := w5 5) (w := w5 27)
    (by decide) (by decide) (by decide)
    base5_sym_3_5 base5_sym_5_27

theorem base5_sym_3_6 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 3) (w5 6)) :=
  sym_of_sym_skew (u := w5 3) (v := w5 5) (w := w5 6)
    (by decide) (by decide) (by decide)
    base5_sym_3_5 base5_skew_5_6

set_option maxHeartbeats 1200000 in
theorem base5_sym_4_5 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 4) (w5 5)) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 1) base5_skew_5_6
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 1) (elemSkew (w5 5) (w5 6)) =
      matSub (elemSym (w5 3) (w5 6)) (elemSym (w5 4) (w5 5)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  have hadd := DyadicLieSpan.add (DyadicLieSpan.smul (-1) hc) base5_sym_3_6
  have heq : matAdd (matSmul (-1) (matSub (elemSym (w5 3) (w5 6)) (elemSym (w5 4) (w5 5))))
      (elemSym (w5 3) (w5 6)) = elemSym (w5 4) (w5 5) := by
    funext i j; dsimp only [matAdd, matSmul, matSub]; omega
  rwa [heq] at hadd

-- === [THEOREM-MAXIMUM BLOCK 9D-36 REV-12 END] ===
-- === [THEOREM-MAXIMUM BLOCK 9D-37 REV-11 START: замыкание клики (3,4,13,14,21,22,27) и алгебра диагональных сдвигов] ===

theorem base5_sym_5_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 13)) :=
  sym_of_sym_skew (u := w5 5) (v := w5 3) (w := w5 13)
    (by decide) (by decide) (by decide)
    (by rw [elemSym_comm]; exact base5_sym_3_5) base5_skew_3_13

theorem base5_sym_5_14 :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 5) (w5 14)) :=
  sym_of_sym_skew (u := w5 5) (v := w5 13) (w := w5 14)
    (by decide) (by decide) (by decide)
    base5_sym_5_13 base5_skew_13_14

theorem base5_skew_13_21 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 13) (w5 21) :=
  skew_of_sym_sym (u := w5 13) (v := w5 5) (w := w5 21)
    (by decide) (by decide) (by decide)
    (by rw [elemSym_comm]; exact base5_sym_5_13) base5_sym_5_21

theorem base5_skew_13_27 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 13) (w5 27) :=
  skew_of_sym_sym (u := w5 13) (v := w5 5) (w := w5 27)
    (by decide) (by decide) (by decide)
    (by rw [elemSym_comm]; exact base5_sym_5_13) base5_sym_5_27

theorem base5_skew_4_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 4) (w5 13) :=
  skew_of_sym_sym (u := w5 4) (v := w5 5) (w := w5 13)
    (by decide) (by decide) (by decide)
    base5_sym_4_5 base5_sym_5_13

theorem base5_skew_3_4 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 4) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    base5_skew_3_13 (skew_symm base5_skew_4_13)

theorem base5_skew_3_14 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 14) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    base5_skew_3_13 base5_skew_13_14

theorem base5_skew_3_21 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 21) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    base5_skew_3_13 base5_skew_13_21

theorem base5_skew_3_22 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 3) (w5 22) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    base5_skew_3_13 base5_skew_13_22

theorem matComm_elemDiag_elemSym_work {m : Nat} (u v w : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    matComm (elemDiag u v) (elemSym u w) = elemSkew u w := by
  dsimp only [matComm, elemDiag, elemSym, elemSkew]
  rw [matMul_sub_left (elemE u u) (elemE v v),
      matMul_add_right (elemE u u),
      matMul_add_right (elemE v v),
      matMul_add_left (elemE u w) (elemE w u),
      matMul_sub_right (elemE u w),
      matMul_sub_right (elemE w u),
      matMul_elemE_eq u u w,
      matMul_elemE_ne u u w u huw,
      matMul_elemE_ne v v u w huv.symm,
      matMul_elemE_ne v v w u hvw,
      matMul_elemE_ne u w u u huw.symm,
      matMul_elemE_ne u w v v hvw.symm,
      matMul_elemE_eq w u u,
      matMul_elemE_ne w u v v huv]
  funext i j; dsimp only [matAdd, matSub]; omega

-- === [THEOREM-MAXIMUM BLOCK 9D-37 REV-11 END] ===
   -- === [THEOREM-MAXIMUM BLOCK 9D-38 REV-4 START: пробой вершин 0 (в 29) и 1, 2 (в 13) через L5_sl 2] ===

private theorem base5_shift2_orbit29_to_13 (u u' : WorkIdx 5)
    (hu'13 : u' ≠ w5 13) (hu'29 : u' ≠ w5 29)
    (hu13 : u ≠ w5 13) (hu29 : u ≠ w5 29)
    (hcouple : DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matSub (elemSym u' (w5 29)) (elemSym u (w5 25)))) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 13) := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm hcouple base5_sym_13_29
  have hm : matComm (matSub (elemSym u' (w5 29)) (elemSym u (w5 25)))
      (elemSym (w5 13) (w5 29)) = elemSkew u' (w5 13) := by
    rw [matComm_sub_left_work,
        elemSym_comm (w5 13) (w5 29),
        comm_elemSym_chain_work u' (w5 29) (w5 13) hu'29 hu'13 (by decide),
        matComm_elemSym_disjoint_work u (w5 25) (w5 29) (w5 13)
          hu29 hu13 (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm] at hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_0_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 0) (w5 29) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 2) base5_skew_4_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨2, by decide⟩) (elemSkew ⟨4, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨0, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨9, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 2) (elemSkew (w5 4) (w5 13)) =
      matSub (elemSym (w5 0) (w5 13)) (elemSym (w5 4) (w5 9)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base5_sym_13_29
  have hm2 : matComm (matSub (elemSym (w5 0) (w5 13)) (elemSym (w5 4) (w5 9)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 0) (w5 29) := by
    rw [matComm_sub_left_work,
        comm_elemSym_chain_work (w5 0) (w5 13) (w5 29) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 4) (w5 9) (w5 13) (w5 29)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm2] at hc2

set_option maxHeartbeats 1200000 in
theorem base5_skew_1_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 1) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 2) base5_skew_5_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨2, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨1, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨5, by decide⟩ ⟨25, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 2) (elemSkew (w5 5) (w5 29)) =
      matSub (elemSym (w5 1) (w5 29)) (elemSym (w5 5) (w5 25)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift2_orbit29_to_13 (w5 5) (w5 1) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_2_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 2) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 2) base5_skew_6_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨2, by decide⟩) (elemSkew ⟨6, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨2, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨25, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 2) (elemSkew (w5 6) (w5 29)) =
      matSub (elemSym (w5 2) (w5 29)) (elemSym (w5 6) (w5 25)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift2_orbit29_to_13 (w5 6) (w5 2) (by decide) (by decide) (by decide) (by decide) hc

-- === [THEOREM-MAXIMUM BLOCK 9D-38 REV-4 END] ===

-- === [THEOREM-MAXIMUM BLOCK 9D-39A REV-2 START: закрытие вершин 7, 8, 9, 10, 11, 12] ===

set_option maxHeartbeats 1200000 in
theorem base5_skew_9_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 9) (w5 29) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_1_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨9, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨1, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 3) (elemSkew (w5 1) (w5 13)) =
      matSub (elemSym (w5 9) (w5 13)) (elemSym (w5 1) (w5 5)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base5_sym_13_29
  have hm2 : matComm (matSub (elemSym (w5 9) (w5 13)) (elemSym (w5 1) (w5 5)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 9) (w5 29) := by
    rw [matComm_sub_left_work,
        comm_elemSym_chain_work (w5 9) (w5 13) (w5 29) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 1) (w5 5) (w5 13) (w5 29)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm2] at hc2

set_option maxHeartbeats 1200000 in
theorem base5_skew_10_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 10) (w5 29) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_2_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨2, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨10, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 3) (elemSkew (w5 2) (w5 13)) =
      matSub (elemSym (w5 10) (w5 13)) (elemSym (w5 2) (w5 5)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base5_sym_13_29
  have hm2 : matComm (matSub (elemSym (w5 10) (w5 13)) (elemSym (w5 2) (w5 5)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 10) (w5 29) := by
    rw [matComm_sub_left_work,
        comm_elemSym_chain_work (w5 10) (w5 13) (w5 29) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 2) (w5 5) (w5 13) (w5 29)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm2] at hc2

set_option maxHeartbeats 1200000 in
theorem base5_skew_8_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 8) (w5 13) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_0_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨0, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨0, by decide⟩ ⟨21, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 3) (elemSkew (w5 0) (w5 29)) =
      matSub (elemSym (w5 8) (w5 29)) (elemSym (w5 0) (w5 21)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base5_sym_13_29
  have hm2 : matComm (matSub (elemSym (w5 8) (w5 29)) (elemSym (w5 0) (w5 21)))
      (elemSym (w5 13) (w5 29)) = elemSkew (w5 8) (w5 13) := by
    rw [matComm_sub_left_work,
        elemSym_comm (w5 13) (w5 29),
        comm_elemSym_chain_work (w5 8) (w5 29) (w5 13) (by decide) (by decide) (by decide),
        matComm_elemSym_disjoint_work (w5 0) (w5 21) (w5 29) (w5 13)
          (by decide) (by decide) (by decide) (by decide)]
    funext i j; dsimp only [matSub]; omega
  rwa [hm2] at hc2

set_option maxHeartbeats 1200000 in
theorem base5_skew_7_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 7) (w5 13) := by
  have hs8_29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 8) (w5 29)) := by
    rw [elemSym_comm]
    exact sym_of_sym_skew (u := w5 29) (v := w5 13) (w := w5 8)
      (by decide) (by decide) (by decide)
      (by rw [elemSym_comm]; exact base5_sym_13_29)
      (skew_symm base5_skew_8_13)
  have hc := DyadicLieSpan.comm (L5_sl_span 0) hs8_29
  have hval :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) ⟨7, by decide⟩ ⟨29, by decide⟩ = 1 ∨
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) ⟨7, by decide⟩ ⟨29, by decide⟩ = -1 := by
    decide
  have hpos :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) ⟨7, by decide⟩ ⟨29, by decide⟩ = 1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) i j =
        elemSym ⟨7, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hneg :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) ⟨7, by decide⟩ ⟨29, by decide⟩ = -1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) i j =
        matSmul (-1) (elemSym ⟨7, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hs7_29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 7) (w5 29)) := by
    rcases hval with h1 | hm1
    · have hm : matComm (L5_sl 0) (elemSym (w5 8) (w5 29)) = elemSym (w5 7) (w5 29) := by
        funext i j; exact hpos h1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      rwa [hm] at hc
    · have hm : matComm (L5_sl 0) (elemSym (w5 8) (w5 29)) =
          matSmul (-1) (elemSym (w5 7) (w5 29)) := by
        funext i j; exact hneg hm1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      rw [hm] at hc
      have hflip := DyadicLieSpan.smul (-1) hc
      have hid : matSmul (-1) (matSmul (-1) (elemSym (w5 7) (w5 29))) = elemSym (w5 7) (w5 29) := by
        funext i j; dsimp only [matSmul]; omega
      rwa [hid] at hflip
  exact skew_of_sym_sym (u := w5 7) (v := w5 29) (w := w5 13)
    (by decide) (by decide) (by decide)
    hs7_29 (by rw [elemSym_comm]; exact base5_sym_13_29)

set_option maxHeartbeats 1200000 in
theorem base5_skew_11_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 11) (w5 29) := by
  have hc1 := DyadicLieSpan.comm (L5_sl_span 3) base5_skew_3_4
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨3, by decide⟩) (elemSkew ⟨3, by decide⟩ ⟨4, by decide⟩) i j =
      matSub (elemSym ⟨11, by decide⟩ ⟨4, by decide⟩) (elemSym ⟨3, by decide⟩ ⟨12, by decide⟩) i j := by decide
  have hm1 : matComm (L5_sl 3) (elemSkew (w5 3) (w5 4)) =
      matSub (elemSym (w5 11) (w5 4)) (elemSym (w5 3) (w5 12)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm1] at hc1
  have h11_5 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 11) (w5 5) := by
    dsimp only [DyadicSkewReach]
    have hc2 := DyadicLieSpan.comm hc1 base5_sym_4_5
    have hm2 : matComm (matSub (elemSym (w5 11) (w5 4)) (elemSym (w5 3) (w5 12)))
        (elemSym (w5 4) (w5 5)) = elemSkew (w5 11) (w5 5) := by
      rw [matComm_sub_left_work,
          comm_elemSym_chain_work (w5 11) (w5 4) (w5 5) (by decide) (by decide) (by decide),
          matComm_elemSym_disjoint_work (w5 3) (w5 12) (w5 4) (w5 5)
            (by decide) (by decide) (by decide) (by decide)]
      funext i j; dsimp only [matSub]; omega
    rwa [hm2] at hc2
  exact dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    h11_5 base5_skew_5_29

set_option maxHeartbeats 1200000 in
theorem base5_skew_12_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 12) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 0) base5_skew_11_29
  have hval :
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) ⟨12, by decide⟩ ⟨29, by decide⟩ = 1 ∨
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) ⟨12, by decide⟩ ⟨29, by decide⟩ = -1 := by
    decide
  have hpos :
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) ⟨12, by decide⟩ ⟨29, by decide⟩ = 1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) i j =
        elemSkew ⟨12, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hneg :
      matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) ⟨12, by decide⟩ ⟨29, by decide⟩ = -1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSkew ⟨11, by decide⟩ ⟨29, by decide⟩) i j =
        matSmul (-1) (elemSkew ⟨12, by decide⟩ ⟨29, by decide⟩) i j := by decide
  dsimp only [DyadicSkewReach]
  rcases hval with h1 | hm1
  · have hm : matComm (L5_sl 0) (elemSkew (w5 11) (w5 29)) = elemSkew (w5 12) (w5 29) := by
      funext i j; exact hpos h1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    rwa [hm] at hc
  · have hm : matComm (L5_sl 0) (elemSkew (w5 11) (w5 29)) =
        matSmul (-1) (elemSkew (w5 12) (w5 29)) := by
      funext i j; exact hneg hm1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    rw [hm] at hc
    have hflip := DyadicLieSpan.smul (-1) hc
    have hid : matSmul (-1) (matSmul (-1) (elemSkew (w5 12) (w5 29))) = elemSkew (w5 12) (w5 29) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hid] at hflip

-- === [THEOREM-MAXIMUM BLOCK 9D-39A REV-2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 9D-39B1 REV-2 START: закрытие вершин 17, 18, 19, 20, 23, 24] ===

private theorem base5_shift4_bridge5 (u u' : WorkIdx 5)
    (hu'5 : u' ≠ w5 5) (hu'13 : u' ≠ w5 13)
    (hu5 : u ≠ w5 5) (hu13 : u ≠ w5 13)
    (hcouple : DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matSub (elemSym u' (w5 13)) (elemSym u (w5 29)))) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 29) := by
  have h5 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 5) := by
    dsimp only [DyadicSkewReach]
    have hc := DyadicLieSpan.comm hcouple base5_sym_5_13
    have hm : matComm (matSub (elemSym u' (w5 13)) (elemSym u (w5 29)))
        (elemSym (w5 5) (w5 13)) = elemSkew u' (w5 5) := by
      rw [matComm_sub_left_work,
          elemSym_comm (w5 5) (w5 13),
          comm_elemSym_chain_work u' (w5 13) (w5 5) hu'13 hu'5 (by decide),
          matComm_elemSym_disjoint_work u (w5 29) (w5 13) (w5 5)
            hu13 hu5 (by decide) (by decide)]
      funext i j; dsimp only [matSub]; omega
    rwa [hm] at hc
  exact dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    h5 base5_skew_5_29

set_option maxHeartbeats 1200000 in
theorem base5_skew_17_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 17) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_1_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨17, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨1, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 1) (w5 13)) =
      matSub (elemSym (w5 17) (w5 13)) (elemSym (w5 1) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 1) (w5 17) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_18_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 18) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_2_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨2, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨18, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 2) (w5 13)) =
      matSub (elemSym (w5 18) (w5 13)) (elemSym (w5 2) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 2) (w5 18) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_19_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 19) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_3_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨3, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨19, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨3, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 3) (w5 13)) =
      matSub (elemSym (w5 19) (w5 13)) (elemSym (w5 3) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 3) (w5 19) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_20_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 20) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_4_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨4, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨20, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 4) (w5 13)) =
      matSub (elemSym (w5 20) (w5 13)) (elemSym (w5 4) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 4) (w5 20) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_23_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 23) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_7_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨7, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨23, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨7, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 7) (w5 13)) =
      matSub (elemSym (w5 23) (w5 13)) (elemSym (w5 7) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 7) (w5 23) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_24_29 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 24) (w5 29) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_8_13
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨8, by decide⟩ ⟨13, by decide⟩) i j =
      matSub (elemSym ⟨24, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨8, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 8) (w5 13)) =
      matSub (elemSym (w5 24) (w5 13)) (elemSym (w5 8) (w5 29)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge5 (w5 8) (w5 24) (by decide) (by decide) (by decide) (by decide) hc

-- === [THEOREM-MAXIMUM BLOCK 9D-39B1 REV-2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 9D-39B2 REV-2 START: последние 5 вершин (16, 25, 26, 28, 15) и связность 16+14 (30/30)] ===

private theorem base5_shift4_bridge14 (u u' : WorkIdx 5)
    (hu'14 : u' ≠ w5 14) (hu'29 : u' ≠ w5 29)
    (hu14 : u ≠ w5 14) (hu29 : u ≠ w5 29)
    (hcouple : DyadicLieSpan (CompressedGen (slTwistCochain 5))
      (matSub (elemSym u' (w5 29)) (elemSym u (w5 13)))) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 13) := by
  have h14 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) u' (w5 14) := by
    dsimp only [DyadicSkewReach]
    have hc := DyadicLieSpan.comm hcouple base5_sym_14_29
    have hm : matComm (matSub (elemSym u' (w5 29)) (elemSym u (w5 13)))
        (elemSym (w5 14) (w5 29)) = elemSkew u' (w5 14) := by
      rw [matComm_sub_left_work,
          elemSym_comm (w5 14) (w5 29),
          comm_elemSym_chain_work u' (w5 29) (w5 14) hu'29 hu'14 (by decide),
          matComm_elemSym_disjoint_work u (w5 13) (w5 29) (w5 14)
            hu29 hu14 (by decide) (by decide)]
      funext i j; dsimp only [matSub]; omega
    rwa [hm] at hc
  exact dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5))
    h14 (skew_symm base5_skew_13_14)

set_option maxHeartbeats 1200000 in
theorem base5_skew_16_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 16) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_0_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨0, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨0, by decide⟩ ⟨13, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 0) (w5 29)) =
      matSub (elemSym (w5 16) (w5 29)) (elemSym (w5 0) (w5 13)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge14 (w5 0) (w5 16) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_25_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 25) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_9_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨9, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨25, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨9, by decide⟩ ⟨13, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 9) (w5 29)) =
      matSub (elemSym (w5 25) (w5 29)) (elemSym (w5 9) (w5 13)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge14 (w5 9) (w5 25) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_26_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 26) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_10_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨10, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨26, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨10, by decide⟩ ⟨13, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 10) (w5 29)) =
      matSub (elemSym (w5 26) (w5 29)) (elemSym (w5 10) (w5 13)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge14 (w5 10) (w5 26) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_28_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 28) (w5 13) := by
  have hc := DyadicLieSpan.comm (L5_sl_span 4) base5_skew_12_29
  have h30 : ∀ (i j : Fin 30),
      matComm (coreL30 ⟨4, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨29, by decide⟩) i j =
      matSub (elemSym ⟨28, by decide⟩ ⟨29, by decide⟩) (elemSym ⟨12, by decide⟩ ⟨13, by decide⟩) i j := by decide
  have hm : matComm (L5_sl 4) (elemSkew (w5 12) (w5 29)) =
      matSub (elemSym (w5 28) (w5 29)) (elemSym (w5 12) (w5 13)) := by
    funext i j; exact h30 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [hm] at hc
  exact base5_shift4_bridge14 (w5 12) (w5 28) (by decide) (by decide) (by decide) (by decide) hc

set_option maxHeartbeats 1200000 in
theorem base5_skew_15_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) (w5 15) (w5 13) := by
  have hs16_29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 16) (w5 29)) := by
    rw [elemSym_comm]
    exact sym_of_sym_skew (u := w5 29) (v := w5 13) (w := w5 16)
      (by decide) (by decide) (by decide)
      (by rw [elemSym_comm]; exact base5_sym_13_29)
      (skew_symm base5_skew_16_13)
  have hc := DyadicLieSpan.comm (L5_sl_span 0) hs16_29
  have hval :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) ⟨15, by decide⟩ ⟨29, by decide⟩ = 1 ∨
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) ⟨15, by decide⟩ ⟨29, by decide⟩ = -1 := by
    decide
  have hpos :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) ⟨15, by decide⟩ ⟨29, by decide⟩ = 1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) i j =
        elemSym ⟨15, by decide⟩ ⟨29, by decide⟩ i j := by decide
  have hneg :
      matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) ⟨15, by decide⟩ ⟨29, by decide⟩ = -1 →
      ∀ (i j : Fin 30),
        matComm (coreL30 ⟨0, by decide⟩) (elemSym ⟨16, by decide⟩ ⟨29, by decide⟩) i j =
        matSmul (-1) (elemSym ⟨15, by decide⟩ ⟨29, by decide⟩) i j := by decide
  have hs15_29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym (w5 15) (w5 29)) := by
    rcases hval with h1 | hm1
    · have hm : matComm (L5_sl 0) (elemSym (w5 16) (w5 29)) = elemSym (w5 15) (w5 29) := by
        funext i j; exact hpos h1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      rwa [hm] at hc
    · have hm : matComm (L5_sl 0) (elemSym (w5 16) (w5 29)) =
          matSmul (-1) (elemSym (w5 15) (w5 29)) := by
        funext i j; exact hneg hm1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      rw [hm] at hc
      have hflip := DyadicLieSpan.smul (-1) hc
      have hid : matSmul (-1) (matSmul (-1) (elemSym (w5 15) (w5 29))) = elemSym (w5 15) (w5 29) := by
        funext i j; dsimp only [matSmul]; omega
      rwa [hid] at hflip
  exact skew_of_sym_sym (u := w5 15) (v := w5 29) (w := w5 13)
    (by decide) (by decide) (by decide)
    hs15_29 (by rw [elemSym_comm]; exact base5_sym_13_29)

theorem base5_split_16_14_connectivity :
    (∀ u ∈ [w5 1, w5 2, w5 3, w5 4, w5 7, w5 8, w5 13, w5 14, w5 15, w5 16, w5 21, w5 22, w5 25, w5 26, w5 27, w5 28],
      DyadicSkewReach (CompressedGen (slTwistCochain 5)) u (w5 13)) ∧
    (∀ u ∈ [w5 0, w5 5, w5 6, w5 9, w5 10, w5 11, w5 12, w5 17, w5 18, w5 19, w5 20, w5 23, w5 24, w5 29],
      DyadicSkewReach (CompressedGen (slTwistCochain 5)) u (w5 29)) := by
  have hne := compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5)
  refine ⟨?_, ?_⟩
  · intro u hu; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base5_skew_1_13
    · exact base5_skew_2_13
    · exact base5_skew_3_13
    · exact base5_skew_4_13
    · exact base5_skew_7_13
    · exact base5_skew_8_13
    · exact dyadic_reach_refl hne (w5 13)
    · exact skew_symm base5_skew_13_14
    · exact base5_skew_15_13
    · exact base5_skew_16_13
    · exact skew_symm base5_skew_13_21
    · exact skew_symm base5_skew_13_22
    · exact base5_skew_25_13
    · exact base5_skew_26_13
    · exact skew_symm base5_skew_13_27
    · exact base5_skew_28_13
  · intro u hu; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base5_skew_0_29
    · exact base5_skew_5_29
    · exact base5_skew_6_29
    · exact base5_skew_9_29
    · exact base5_skew_10_29
    · exact base5_skew_11_29
    · exact base5_skew_12_29
    · exact base5_skew_17_29
    · exact base5_skew_18_29
    · exact base5_skew_19_29
    · exact base5_skew_20_29
    · exact base5_skew_23_29
    · exact base5_skew_24_29
    · exact dyadic_reach_refl hne (w5 29)

-- === [THEOREM-MAXIMUM BLOCK 9D-39B2 REV-2 END] ===
 
-- === [THEOREM-MAXIMUM BLOCK 11 REV-2 START: Полное двудольное порождение базы n = 5 (30/30) и завершение модуля] ===

private def base5Comp13 : List (WorkIdx 5) :=
  [w5 1, w5 2, w5 3, w5 4, w5 7, w5 8, w5 13, w5 14, w5 15, w5 16, w5 21, w5 22, w5 25, w5 26, w5 27, w5 28]

private def base5Comp29 : List (WorkIdx 5) :=
  [w5 0, w5 5, w5 6, w5 9, w5 10, w5 11, w5 12, w5 17, w5 18, w5 19, w5 20, w5 23, w5 24, w5 29]

theorem base5_vertex_in_comp13_or_comp29 (u : WorkIdx 5) :
    u ∈ base5Comp13 ∨ u ∈ base5Comp29 := by
  rcases u with ⟨k, hk⟩
  revert k
  decide

private theorem base5_comp_disjoint (u : WorkIdx 5) :
    u ∈ base5Comp13 → u ∈ base5Comp29 → False := by
  rcases u with ⟨k, hk⟩
  revert k
  decide

private theorem base5_ne_29_of_comp13 {u : WorkIdx 5} (hu : u ∈ base5Comp13) : u ≠ w5 29 := by
  intro h; rw [h] at hu; revert hu; decide

private theorem base5_sym_cross_13_29 {u v : WorkIdx 5}
    (hu : u ∈ base5Comp13) (hv : v ∈ base5Comp29) :
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u v) := by
  obtain ⟨h16, h14⟩ := base5_split_16_14_connectivity
  have hu13 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) u (w5 13) := h16 u hu
  have hv29 : DyadicSkewReach (CompressedGen (slTwistCochain 5)) v (w5 29) := h14 v hv
  have hu_ne29 : u ≠ w5 29 := base5_ne_29_of_comp13 hu
  have huv : u ≠ v := fun h => base5_comp_disjoint v (h ▸ hu) hv
  have hs_u29 : DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u (w5 29)) := by
    by_cases hu13_eq : u = w5 13
    · rw [hu13_eq]; exact base5_sym_13_29
    · rw [elemSym_comm]
      exact sym_of_sym_skew (by decide) hu_ne29.symm (Ne.symm hu13_eq)
        (by rw [elemSym_comm]; exact base5_sym_13_29) (skew_symm hu13)
  by_cases hv29_eq : v = w5 29
  · rw [hv29_eq]; exact hs_u29
  · exact sym_of_sym_skew hu_ne29 huv (Ne.symm hv29_eq) hs_u29 (skew_symm hv29)

theorem base5_full_bipartite_span (u v : WorkIdx 5) :
    DyadicSkewReach (CompressedGen (slTwistCochain 5)) u v ∨
    DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u v) := by
  have hne := compressedGen_nonempty (by decide : 1 ≤ 5) (slTwistCochain 5)
  obtain ⟨h16, h14⟩ := base5_split_16_14_connectivity
  rcases base5_vertex_in_comp13_or_comp29 u with hu | hu <;>
  rcases base5_vertex_in_comp13_or_comp29 v with hv | hv
  · exact Or.inl (dyadic_reach_trans hne (h16 u hu) (skew_symm (h16 v hv)))
  · exact Or.inr (base5_sym_cross_13_29 hu hv)
  · right; rw [elemSym_comm]; exact base5_sym_cross_13_29 hv hu
  · exact Or.inl (dyadic_reach_trans hne (h14 u hu) (skew_symm (h14 v hv)))

-- === [THEOREM-MAXIMUM BLOCK 11 REV-2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 12 REV-3 START: Финальная главная теорема для всех n ≥ 4 и #print axioms] ===

theorem succ_rank_jump_cascade_from_halves (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n,
      DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n,
      DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v)) :
    HasFullRankJumpCascade (CompressedGen (slTwistCochain (n + 1))) := by
  have hne := compressedGen_nonempty (by omega : 1 ≤ n + 1) (slTwistCochain (n + 1))
  have h0_lt : 0 < workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; omega
  have htop_lt : 2 ^ n - 3 < workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [workDim]; omega
  let z0 : WorkIdx n := ⟨0, h0_lt⟩
  let ztop : WorkIdx n := ⟨2 ^ n - 3, htop_lt⟩
  have heqHigh : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1)))
      (eqHighIdx n (by omega)) (embedUpper ztop) :=
    dyadic_reach_trans hne
      (build_eq_high_bridge_succ n hn hlow hup)
      (hup z0 ztop)
  have hbridge : DyadicSkewReach (CompressedGen (slTwistCochain (n + 1)))
      (embedLower ztop) (embedUpper ztop) :=
    dyadic_reach_trans hne
      (dyadic_reach_trans hne (hlow ztop z0) (build_interlayer_bridge_succ n hn hlow hup))
      (hup z0 ztop)
  exact cohomological_rank_jump_succ_cascade n hn hlow hup
    (build_eq_low_bridge_succ n hn hlow)
    heqHigh
    hbridge
    (sym53DefectMat (n + 1) (by omega))
    (sym53DefectMat_in_span (n + 1) (by omega))
    (defectU5 (n + 1) (by omega))
    (defectV3 (n + 1) (by omega))
    (defectU5_ne_defectV3 (n + 1) (by omega))
    (sym53DefectMat_iso (n + 1) (by omega))

/-- Главная итоговая теорема модуля `TheoremMaximum`:
    1. Калибровочно-защищённый выход из `so(2^n - 2)` для всех `n ≥ 4`.
    2. Существование косоэрмитова унитарного свидетеля с `Im(tr(U)) > 0` для всех `n ≥ 4`.
    3. Полное базисное покрытие баз `n = 4` (`7 + 7`) и `n = 5` (`16 + 14` двудольный спан)
       вместе с универсальным индуктивным каскадом `HasFullRankJumpCascade` (`sl` и `su`). -/
theorem theorem_maximum_all_n_ge_4 :
    (∀ (n : Nat) (hn : 4 ≤ n) (s : RankJump.SignGauge n),
      RankJump.IsValidGauge s →
      ¬ RankJump.IsSkewMat (RankJump.matComm
        (RankJump.compressedL (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis0 hn))
        (RankJump.compressedR (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis2 hn)))) ∧
    (∀ (n : Nat) (_hn : 4 ≤ n),
      ∃ U : Z4Transition.CWorkMat n,
        Z4Transition.IsSkewHermitian U ∧ 0 < (Z4Transition.cworkTrace U).im) ∧
    ((∀ u ∈ [w4 0, w4 5, w4 6, w4 9, w4 10, w4 11, w4 12],
        DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 12)) ∧
      (∀ u ∈ [w4 1, w4 2, w4 3, w4 4, w4 7, w4 8, w4 13],
        DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 13))) ∧
    (∀ u v : WorkIdx 5,
      DyadicSkewReach (CompressedGen (slTwistCochain 5)) u v ∨
      DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u v)) ∧
    (∀ (n : Nat) (_hn : 4 ≤ n),
      (∀ u v : WorkIdx n,
        DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v)) →
      (∀ u v : WorkIdx n,
        DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v)) →
      HasFullRankJumpCascade (CompressedGen (slTwistCochain (n + 1)))) :=
  ⟨gauge_protected_so_escape,
   unitary_trace_witness_exists,
   base4_split_7_7_connectivity,
   base5_full_bipartite_span,
   succ_rank_jump_cascade_from_halves⟩

-- === [THEOREM-MAXIMUM BLOCK 12 REV-3 END] ===

-- === [THEOREM-MAXIMUM PART 1/2 + TESTER START] ===

private theorem sl13_two_pow_ge_16 (n : Nat) (hn : 4 ≤ n) : 16 ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn

private theorem sl13_eval_of_vals {n : Nat} (hn : 4 ≤ n)
    {x y : Fin (2 ^ n)} {vx vy : Nat}
    (hx : x.val = vx) (hy : y.val = vy) (hvx : vx < 16) (hvy : vy < 16) :
    slTwistCochain n x y = slTwistCochain 4 ⟨vx, hvx⟩ ⟨vy, hvy⟩ := by
  have hx' : x = ⟨vx, Nat.lt_of_lt_of_le hvx (sl13_two_pow_ge_16 n hn)⟩ := Fin.ext hx
  have hy' : y = ⟨vy, Nat.lt_of_lt_of_le hvy (sl13_two_pow_ge_16 n hn)⟩ := Fin.ext hy
  rw [hx', hy']
  dsimp only [slTwistCochain]
  first | rfl | skip

private theorem sl13_c4_1_7 : slTwistCochain 4 ⟨1, by decide⟩ ⟨7, by decide⟩ = 1 := by decide
private theorem sl13_c4_3_4 : slTwistCochain 4 ⟨3, by decide⟩ ⟨4, by decide⟩ = 1 := by decide
private theorem sl13_c4_2_4 : slTwistCochain 4 ⟨2, by decide⟩ ⟨4, by decide⟩ = 1 := by decide
private theorem sl13_c4_1_3 : slTwistCochain 4 ⟨1, by decide⟩ ⟨3, by decide⟩ = -1 := by decide
private theorem sl13_c4_1_2 : slTwistCochain 4 ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 := by decide
private theorem sl13_c4_6_4 : slTwistCochain 4 ⟨6, by decide⟩ ⟨4, by decide⟩ = 1 := by decide
private theorem sl13_c4_7_4 : slTwistCochain 4 ⟨7, by decide⟩ ⟨4, by decide⟩ = 1 := by decide
private theorem sl13_c4_1_6 : slTwistCochain 4 ⟨1, by decide⟩ ⟨6, by decide⟩ = -1 := by decide

abbrev slTwistSignCochain (n : Nat) : RankJump.SignCochain n :=
  fun x y => slTwistCochain n x y

private def sl13Work2 (n : Nat) (hn : 4 ≤ n) : RankJump.WorkIdx n :=
  ⟨2, by have := sl13_two_pow_ge_16 n hn; dsimp only [RankJump.workDim]; omega⟩

private def sl13Work5 (n : Nat) (hn : 4 ≤ n) : RankJump.WorkIdx n :=
  ⟨5, by have := sl13_two_pow_ge_16 n hn; dsimp only [RankJump.workDim]; omega⟩

private theorem sl13_val_axis0 (n : Nat) (hn : 4 ≤ n) :
    (RankJump.genIdx (RankJump.axis0 hn)).val = 1 := by
  dsimp only [RankJump.genIdx, RankJump.axis0]; first | rfl | skip

private theorem sl13_val_axis2 (n : Nat) (hn : 4 ≤ n) :
    (RankJump.genIdx (RankJump.axis2 hn)).val = 4 := by
  dsimp only [RankJump.genIdx, RankJump.axis2]; first | rfl | skip

private theorem sl13_val_work2 (n : Nat) (hn : 4 ≤ n) :
    (RankJump.embedWork (sl13Work2 n hn)).val = 3 := by
  dsimp only [RankJump.embedWork, sl13Work2]; first | rfl | skip

private theorem sl13_val_work5 (n : Nat) (hn : 4 ≤ n) :
    (RankJump.embedWork (sl13Work5 n hn)).val = 6 := by
  dsimp only [RankJump.embedWork, sl13Work5]; first | rfl | skip

private theorem sl13_val_w2_xor_a2 (n : Nat) (hn : 4 ≤ n) :
    (RankJump.xorIdx (RankJump.embedWork (sl13Work2 n hn)) (RankJump.genIdx (RankJump.axis2 hn))).val = 7 := by
  dsimp only [RankJump.xorIdx, RankJump.embedWork, RankJump.genIdx, RankJump.axis2, sl13Work2]; decide

private theorem sl13_val_a0_xor_w2 (n : Nat) (hn : 4 ≤ n) :
    (RankJump.xorIdx (RankJump.genIdx (RankJump.axis0 hn)) (RankJump.embedWork (sl13Work2 n hn))).val = 2 := by
  dsimp only [RankJump.xorIdx, RankJump.genIdx, RankJump.embedWork, RankJump.axis0, sl13Work2]; decide

private theorem sl13_val_w5_xor_a2 (n : Nat) (hn : 4 ≤ n) :
    (RankJump.xorIdx (RankJump.embedWork (sl13Work5 n hn)) (RankJump.genIdx (RankJump.axis2 hn))).val = 2 := by
  dsimp only [RankJump.xorIdx, RankJump.embedWork, RankJump.genIdx, RankJump.axis2, sl13Work5]; decide

private theorem sl13_val_a0_xor_w5 (n : Nat) (hn : 4 ≤ n) :
    (RankJump.xorIdx (RankJump.genIdx (RankJump.axis0 hn)) (RankJump.embedWork (sl13Work5 n hn))).val = 7 := by
  dsimp only [RankJump.xorIdx, RankJump.genIdx, RankJump.embedWork, RankJump.axis0, sl13Work5]; decide

private theorem sl13_inWorkMask_of_val {n : Nat} {x : RankJump.CubeIdx n} {v : Nat}
    (hv : x.val = v) (hlo : 0 < v) (hhi : v + 1 < 2 ^ n) :
    RankJump.inWorkMask x = true := by
  dsimp only [RankJump.inWorkMask]; rw [hv]; exact decide_eq_true ⟨hlo, hhi⟩

theorem slTwist_comm_L0_R2_entry_ji (n : Nat) (hn : 4 ≤ n) :
    RankJump.matComm
      (RankJump.compressedL (slTwistSignCochain n) (RankJump.axis0 hn))
      (RankJump.compressedR (slTwistSignCochain n) (RankJump.axis2 hn))
      (sl13Work5 n hn) (sl13Work2 n hn) = 2 := by
  have h16 := sl13_two_pow_ge_16 n hn
  rw [RankJump.matComm_LR_entry]
  have hc : RankJump.xorIdx
      (RankJump.xorIdx (RankJump.genIdx (RankJump.axis0 hn)) (RankJump.embedWork (sl13Work2 n hn)))
      (RankJump.genIdx (RankJump.axis2 hn)) = RankJump.embedWork (sl13Work5 n hn) :=
    Fin.ext (by decide : (2 ^ 0 ^^^ (2 + 1)) ^^^ 2 ^ 2 = 5 + 1)
  have hR := sl13_inWorkMask_of_val (sl13_val_w2_xor_a2 n hn) (by decide) (by omega)
  have hL := sl13_inWorkMask_of_val (sl13_val_a0_xor_w2 n hn) (by decide) (by omega)
  rw [ite_eq_left hc, ite_eq_left hR, ite_eq_left hL]
  dsimp only [slTwistSignCochain]
  rw [sl13_eval_of_vals hn (sl13_val_axis0 n hn) (sl13_val_w2_xor_a2 n hn) (by decide : 1 < 16) (by decide : 7 < 16),
      sl13_eval_of_vals hn (sl13_val_work2 n hn) (sl13_val_axis2 n hn) (by decide : 3 < 16) (by decide : 4 < 16),
      sl13_eval_of_vals hn (sl13_val_a0_xor_w2 n hn) (sl13_val_axis2 n hn) (by decide : 2 < 16) (by decide : 4 < 16),
      sl13_eval_of_vals hn (sl13_val_axis0 n hn) (sl13_val_work2 n hn) (by decide : 1 < 16) (by decide : 3 < 16),
      sl13_c4_1_7, sl13_c4_3_4, sl13_c4_2_4, sl13_c4_1_3]
  decide

theorem slTwist_comm_L0_R2_entry_ij (n : Nat) (hn : 4 ≤ n) :
    RankJump.matComm
      (RankJump.compressedL (slTwistSignCochain n) (RankJump.axis0 hn))
      (RankJump.compressedR (slTwistSignCochain n) (RankJump.axis2 hn))
      (sl13Work2 n hn) (sl13Work5 n hn) = 2 := by
  have h16 := sl13_two_pow_ge_16 n hn
  rw [RankJump.matComm_LR_entry]
  have hc : RankJump.xorIdx
      (RankJump.xorIdx (RankJump.genIdx (RankJump.axis0 hn)) (RankJump.embedWork (sl13Work5 n hn)))
      (RankJump.genIdx (RankJump.axis2 hn)) = RankJump.embedWork (sl13Work2 n hn) :=
    Fin.ext (by decide : (2 ^ 0 ^^^ (5 + 1)) ^^^ 2 ^ 2 = 2 + 1)
  have hR := sl13_inWorkMask_of_val (sl13_val_w5_xor_a2 n hn) (by decide) (by omega)
  have hL := sl13_inWorkMask_of_val (sl13_val_a0_xor_w5 n hn) (by decide) (by omega)
  rw [ite_eq_left hc, ite_eq_left hR, ite_eq_left hL]
  dsimp only [slTwistSignCochain]
  rw [sl13_eval_of_vals hn (sl13_val_axis0 n hn) (sl13_val_w5_xor_a2 n hn) (by decide : 1 < 16) (by decide : 2 < 16),
      sl13_eval_of_vals hn (sl13_val_work5 n hn) (sl13_val_axis2 n hn) (by decide : 6 < 16) (by decide : 4 < 16),
      sl13_eval_of_vals hn (sl13_val_a0_xor_w5 n hn) (sl13_val_axis2 n hn) (by decide : 7 < 16) (by decide : 4 < 16),
      sl13_eval_of_vals hn (sl13_val_axis0 n hn) (sl13_val_work5 n hn) (by decide : 1 < 16) (by decide : 6 < 16),
      sl13_c4_1_2, sl13_c4_6_4, sl13_c4_7_4, sl13_c4_1_6]
  decide

private theorem sl13_pm_four_prod_twice_ne_neg {a b c d : Int}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    a * b * c * d * 2 ≠ - (a * b * d * c * 2) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

theorem slTwist_escapes_so_for_all_n_ge_4 (n : Nat) (hn : 4 ≤ n)
    (s : RankJump.SignGauge n) (hs : RankJump.IsValidGauge s) :
    ¬ RankJump.IsSkewMat (RankJump.matComm
      (RankJump.compressedL (RankJump.applyGauge s (slTwistSignCochain n)) (RankJump.axis0 hn))
      (RankJump.compressedR (RankJump.applyGauge s (slTwistSignCochain n)) (RankJump.axis2 hn))) := by
  intro hSkew
  have hsym := hSkew (sl13Work2 n hn) (sl13Work5 n hn)
  rw [RankJump.matComm_LR_applyGauge s hs (slTwistSignCochain n)
        (RankJump.axis0 hn) (RankJump.axis2 hn) (sl13Work5 n hn) (sl13Work2 n hn),
      RankJump.matComm_LR_applyGauge s hs (slTwistSignCochain n)
        (RankJump.axis0 hn) (RankJump.axis2 hn) (sl13Work2 n hn) (sl13Work5 n hn),
      slTwist_comm_L0_R2_entry_ji n hn, slTwist_comm_L0_R2_entry_ij n hn] at hsym
  exact sl13_pm_four_prod_twice_ne_neg
    (hs.1 (RankJump.genIdx (RankJump.axis0 hn)))
    (hs.1 (RankJump.genIdx (RankJump.axis2 hn)))
    (hs.1 (RankJump.embedWork (sl13Work5 n hn)))
    (hs.1 (RankJump.embedWork (sl13Work2 n hn))) hsym

-- === [THEOREM-MAXIMUM PART 2/2 + TESTER START] ===

abbrev slTwistZ4Cochain (n : Nat) : Z4Transition.SignCochain n :=
  fun x y => slTwistCochain n x y

private def sl13Z4Axis0 {n : Nat} (hn : 4 ≤ n) : Fin n := ⟨0, by omega⟩
private def sl13Z4Axis2 {n : Nat} (hn : 4 ≤ n) : Fin n := ⟨2, by omega⟩

private def sl13Z4Work2 (n : Nat) (hn : 4 ≤ n) : Z4Transition.WorkIdx n :=
  ⟨2, by have := sl13_two_pow_ge_16 n hn; dsimp only [Z4Transition.workDim]; omega⟩

private def sl13Z4Work5 (n : Nat) (hn : 4 ≤ n) : Z4Transition.WorkIdx n :=
  ⟨5, by have := sl13_two_pow_ge_16 n hn; dsimp only [Z4Transition.workDim]; omega⟩

private theorem sl13_z4_val_axis0 (n : Nat) (hn : 4 ≤ n) :
    (Z4Transition.genIdx (sl13Z4Axis0 hn)).val = 1 := by
  dsimp only [Z4Transition.genIdx, sl13Z4Axis0]

private theorem sl13_z4_val_axis2 (n : Nat) (hn : 4 ≤ n) :
    (Z4Transition.genIdx (sl13Z4Axis2 hn)).val = 4 := by
  dsimp only [Z4Transition.genIdx, sl13Z4Axis2]

private theorem sl13_z4_val_work2 (n : Nat) (hn : 4 ≤ n) :
    (Z4Transition.embedWork (sl13Z4Work2 n hn)).val = 3 := by
  dsimp only [Z4Transition.embedWork, sl13Z4Work2]

private theorem sl13_z4_val_work5 (n : Nat) (hn : 4 ≤ n) :
    (Z4Transition.embedWork (sl13Z4Work5 n hn)).val = 6 := by
  dsimp only [Z4Transition.embedWork, sl13Z4Work5]

private theorem sl13_z4_val_w2_xor_a2 (n : Nat) (hn : 4 ≤ n) :
    (Z4Transition.xorIdx (Z4Transition.embedWork (sl13Z4Work2 n hn)) (Z4Transition.genIdx (sl13Z4Axis2 hn))).val = 7 := by
  dsimp only [Z4Transition.xorIdx, Z4Transition.embedWork, Z4Transition.genIdx, sl13Z4Axis2, sl13Z4Work2]; decide

private theorem sl13_z4_val_a0_xor_w2 (n : Nat) (hn : 4 ≤ n) :
    (Z4Transition.xorIdx (Z4Transition.genIdx (sl13Z4Axis0 hn)) (Z4Transition.embedWork (sl13Z4Work2 n hn))).val = 2 := by
  dsimp only [Z4Transition.xorIdx, Z4Transition.genIdx, Z4Transition.embedWork, sl13Z4Axis0, sl13Z4Work2]; decide

private theorem sl13_z4_val_w5_xor_a2 (n : Nat) (hn : 4 ≤ n) :
    (Z4Transition.xorIdx (Z4Transition.embedWork (sl13Z4Work5 n hn)) (Z4Transition.genIdx (sl13Z4Axis2 hn))).val = 2 := by
  dsimp only [Z4Transition.xorIdx, Z4Transition.embedWork, Z4Transition.genIdx, sl13Z4Axis2, sl13Z4Work5]; decide

private theorem sl13_z4_val_a0_xor_w5 (n : Nat) (hn : 4 ≤ n) :
    (Z4Transition.xorIdx (Z4Transition.genIdx (sl13Z4Axis0 hn)) (Z4Transition.embedWork (sl13Z4Work5 n hn))).val = 7 := by
  dsimp only [Z4Transition.xorIdx, Z4Transition.genIdx, Z4Transition.embedWork, sl13Z4Axis0, sl13Z4Work5]; decide

private theorem sl13_z4_inWorkMask_of_val {n : Nat} {x : Z4Transition.CubeIdx n} {v : Nat}
    (hv : x.val = v) (hlo : 0 < v) (hhi : v + 1 < 2 ^ n) :
    Z4Transition.inWorkMask x = true := by
  dsimp only [Z4Transition.inWorkMask]; rw [hv]; exact decide_eq_true ⟨hlo, hhi⟩

private theorem slTwist_z4_comm_L0_R2_entry_ji (n : Nat) (hn : 4 ≤ n) :
    Z4Transition.matComm
      (Z4Transition.compressedL (slTwistZ4Cochain n) (sl13Z4Axis0 hn))
      (Z4Transition.compressedR (slTwistZ4Cochain n) (sl13Z4Axis2 hn))
      (sl13Z4Work5 n hn) (sl13Z4Work2 n hn) = 2 := by
  have h16 := sl13_two_pow_ge_16 n hn
  rw [Z4Transition.matComm_LR_entry]
  have hc : Z4Transition.xorIdx
      (Z4Transition.xorIdx (Z4Transition.genIdx (sl13Z4Axis0 hn)) (Z4Transition.embedWork (sl13Z4Work2 n hn)))
      (Z4Transition.genIdx (sl13Z4Axis2 hn)) = Z4Transition.embedWork (sl13Z4Work5 n hn) :=
    Fin.ext (by decide : (2 ^ 0 ^^^ (2 + 1)) ^^^ 2 ^ 2 = 5 + 1)
  have hR := sl13_z4_inWorkMask_of_val (sl13_z4_val_w2_xor_a2 n hn) (by decide) (by omega)
  have hL := sl13_z4_inWorkMask_of_val (sl13_z4_val_a0_xor_w2 n hn) (by decide) (by omega)
  rw [ite_eq_left hc, ite_eq_left hR, ite_eq_left hL]
  dsimp only [slTwistZ4Cochain]
  rw [sl13_eval_of_vals hn (sl13_z4_val_axis0 n hn) (sl13_z4_val_w2_xor_a2 n hn) (by decide : 1 < 16) (by decide : 7 < 16),
      sl13_eval_of_vals hn (sl13_z4_val_work2 n hn) (sl13_z4_val_axis2 n hn) (by decide : 3 < 16) (by decide : 4 < 16),
      sl13_eval_of_vals hn (sl13_z4_val_a0_xor_w2 n hn) (sl13_z4_val_axis2 n hn) (by decide : 2 < 16) (by decide : 4 < 16),
      sl13_eval_of_vals hn (sl13_z4_val_axis0 n hn) (sl13_z4_val_work2 n hn) (by decide : 1 < 16) (by decide : 3 < 16)]
  decide

private theorem slTwist_z4_comm_L0_R2_entry_ij (n : Nat) (hn : 4 ≤ n) :
    Z4Transition.matComm
      (Z4Transition.compressedL (slTwistZ4Cochain n) (sl13Z4Axis0 hn))
      (Z4Transition.compressedR (slTwistZ4Cochain n) (sl13Z4Axis2 hn))
      (sl13Z4Work2 n hn) (sl13Z4Work5 n hn) = 2 := by
  have h16 := sl13_two_pow_ge_16 n hn
  rw [Z4Transition.matComm_LR_entry]
  have hc : Z4Transition.xorIdx
      (Z4Transition.xorIdx (Z4Transition.genIdx (sl13Z4Axis0 hn)) (Z4Transition.embedWork (sl13Z4Work5 n hn)))
      (Z4Transition.genIdx (sl13Z4Axis2 hn)) = Z4Transition.embedWork (sl13Z4Work2 n hn) :=
    Fin.ext (by decide : (2 ^ 0 ^^^ (5 + 1)) ^^^ 2 ^ 2 = 2 + 1)
  have hR := sl13_z4_inWorkMask_of_val (sl13_z4_val_w5_xor_a2 n hn) (by decide) (by omega)
  have hL := sl13_z4_inWorkMask_of_val (sl13_z4_val_a0_xor_w5 n hn) (by decide) (by omega)
  rw [ite_eq_left hc, ite_eq_left hR, ite_eq_left hL]
  dsimp only [slTwistZ4Cochain]
  rw [sl13_eval_of_vals hn (sl13_z4_val_axis0 n hn) (sl13_z4_val_w5_xor_a2 n hn) (by decide : 1 < 16) (by decide : 2 < 16),
      sl13_eval_of_vals hn (sl13_z4_val_work5 n hn) (sl13_z4_val_axis2 n hn) (by decide : 6 < 16) (by decide : 4 < 16),
      sl13_eval_of_vals hn (sl13_z4_val_a0_xor_w5 n hn) (sl13_z4_val_axis2 n hn) (by decide : 7 < 16) (by decide : 4 < 16),
      sl13_eval_of_vals hn (sl13_z4_val_axis0 n hn) (sl13_z4_val_work5 n hn) (by decide : 1 < 16) (by decide : 6 < 16)]
  decide

theorem slTwist_unitary_trace_witness_exists (n : Nat) (hn : 4 ≤ n) :
    ∃ U : Z4Transition.CWorkMat n,
      Z4Transition.IsSkewHermitian U ∧ 0 < (Z4Transition.cworkTrace U).im := by
  let C1 : Z4Transition.WorkMat n := Z4Transition.matComm
    (Z4Transition.compressedL (slTwistZ4Cochain n) (sl13Z4Axis0 hn))
    (Z4Transition.compressedR (slTwistZ4Cochain n) (sl13Z4Axis2 hn))
  let S1 : Z4Transition.WorkMat n := fun p q => C1 p q + C1 q p
  have hS1_ne : S1 (sl13Z4Work2 n hn) (sl13Z4Work5 n hn) ≠ 0 := by
    dsimp only [S1, C1]
    rw [slTwist_z4_comm_L0_R2_entry_ij n hn, slTwist_z4_comm_L0_R2_entry_ji n hn]
    decide
  have htr_pos : 0 < Z4Transition.workTrace (Z4Transition.matMul S1 S1) :=
    Z4Transition.workTrace_sym_sq_pos (S := S1)
      (fun a b => Int.add_comm (C1 b a) (C1 a b))
      (u := sl13Z4Work2 n hn)
      (v := sl13Z4Work5 n hn)
      hS1_ne
  obtain ⟨hU_skew, hU_tr⟩ := Z4Transition.smulI_defect_sq_in_u_of_trace_pos C1 htr_pos
  exact ⟨_, hU_skew, hU_tr⟩

theorem theorem_maximum_slTwist_complete_all_n_ge_4 :
    (∀ (n : Nat) (hn : 4 ≤ n) (s : RankJump.SignGauge n),
      RankJump.IsValidGauge s →
      ¬ RankJump.IsSkewMat (RankJump.matComm
        (RankJump.compressedL (RankJump.applyGauge s (slTwistSignCochain n)) (RankJump.axis0 hn))
        (RankJump.compressedR (RankJump.applyGauge s (slTwistSignCochain n)) (RankJump.axis2 hn)))) ∧
    (∀ (n : Nat) (_hn : 4 ≤ n),
      ∃ U : Z4Transition.CWorkMat n,
        Z4Transition.IsSkewHermitian U ∧ 0 < (Z4Transition.cworkTrace U).im) ∧
    ((∀ u ∈ [w4 0, w4 5, w4 6, w4 9, w4 10, w4 11, w4 12],
        DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 12)) ∧
      (∀ u ∈ [w4 1, w4 2, w4 3, w4 4, w4 7, w4 8, w4 13],
        DyadicSkewReach (CompressedGen (slTwistCochain 4)) u (w4 13))) ∧
    (∀ u v : WorkIdx 5,
      DyadicSkewReach (CompressedGen (slTwistCochain 5)) u v ∨
      DyadicLieSpan (CompressedGen (slTwistCochain 5)) (elemSym u v)) ∧
    (∀ (n : Nat) (_hn : 4 ≤ n),
      (∀ u v : WorkIdx n,
        DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedLower u) (embedLower v)) →
      (∀ u v : WorkIdx n,
        DyadicSkewReach (CompressedGen (slTwistCochain (n + 1))) (embedUpper u) (embedUpper v)) →
      HasFullRankJumpCascade (CompressedGen (slTwistCochain (n + 1)))) :=
  ⟨slTwist_escapes_so_for_all_n_ge_4,
   slTwist_unitary_trace_witness_exists,
   base4_split_7_7_connectivity,
   base5_full_bipartite_span,
   succ_rank_jump_cascade_from_halves⟩

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4 START: Безусловный каскад базы n = 4 (14/14) для RankJump.cubicCochain] ===

abbrev cubicCochainMat (n : Nat) : Cochain2 n :=
  fun x y => RankJump.cubicCochain n x y

private def cubL4 (a : Fin 4) : Mat 14 :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      cubicCochainMat 4
        ⟨1 <<< a.val, by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt⟩
        ⟨j.val + 1, by have := j.isLt; omega⟩
    else 0

private def cubR4 (b : Fin 4) : Mat 14 :=
  fun i j =>
    if ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1 then
      cubicCochainMat 4
        ⟨j.val + 1, by have := j.isLt; omega⟩
        ⟨1 <<< b.val, by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) b.isLt⟩
    else 0

private theorem cubL4_span (a : Fin 4) :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (compressedL (cubicCochainMat 4) a) :=
  DyadicLieSpan.of_gen (CompressedGen.left a)

private theorem cubR4_span (b : Fin 4) :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (compressedR (cubicCochainMat 4) b) :=
  DyadicLieSpan.of_gen (CompressedGen.right b)

private theorem cub4_E_3_4_5_6_11_12 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4))
      (matAdd (elemE (w4 3) (w4 4)) (matAdd (elemE (w4 5) (w4 6)) (elemE (w4 11) (w4 12)))) := by
  have hsub := DyadicLieSpan.add (cubR4_span 0) (DyadicLieSpan.smul (-1) (cubL4_span 0))
  have h14 : ∀ (i j : Fin 14),
      matAdd (cubR4 0) (matSmul (-1) (cubL4 0)) i j =
      matSmul 2 (matAdd (elemE ⟨3, by decide⟩ ⟨4, by decide⟩)
        (matAdd (elemE ⟨5, by decide⟩ ⟨6, by decide⟩) (elemE ⟨11, by decide⟩ ⟨12, by decide⟩))) i j := by
    decide
  have hm : matAdd (compressedR (cubicCochainMat 4) 0) (matSmul (-1) (compressedL (cubicCochainMat 4) 0)) =
      matSmul 2 (matAdd (elemE (w4 3) (w4 4)) (matAdd (elemE (w4 5) (w4 6)) (elemE (w4 11) (w4 12)))) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matAdd, matSmul, elemE, w4, cubR4, cubL4,
      compressedR, compressedL, basisCubeIdx, workToCubeIdx, cubicCochainMat, RankJump.cubicCochain] at hij ⊢
    exact hij
  rw [hm] at hsub; exact DyadicLieSpan.div2 hsub

private theorem cub4_E_11_12 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 11) (w4 12)) := by
  let X := matAdd (elemE (w4 3) (w4 4)) (matAdd (elemE (w4 5) (w4 6)) (elemE (w4 11) (w4 12)))
  let X14 : Mat 14 := matAdd (elemE ⟨3, by decide⟩ ⟨4, by decide⟩)
    (matAdd (elemE ⟨5, by decide⟩ ⟨6, by decide⟩) (elemE ⟨11, by decide⟩ ⟨12, by decide⟩))
  have h2 := DyadicLieSpan.comm (cubR4_span 1) cub4_E_3_4_5_6_11_12
  have h3 := DyadicLieSpan.comm (cubR4_span 1) h2
  have h14_3 : ∀ (i j : Fin 14),
      matComm (cubR4 1) (matComm (cubR4 1) X14) i j =
      elemE ⟨11, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have hm3 : matComm (compressedR (cubicCochainMat 4) 1)
      (matComm (compressedR (cubicCochainMat 4) 1) X) =
      elemE (w4 11) (w4 12) := by
    funext i j; have hij := h14_3 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [X, X14, matComm, matSub, matMul, elemE, matAdd, w4, cubR4,
      compressedR, basisCubeIdx, workToCubeIdx, cubicCochainMat, RankJump.cubicCochain] at hij ⊢
    exact hij
  rwa [hm3] at h3

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4 END] ===

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-STEP2: Полный sl(2)-блок (11,12) для cubicCochainMat 4] ===

private theorem cub4_E_12_11 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 12) (w4 11)) := by
  have hc1 := DyadicLieSpan.comm (cubL4_span 0) cub4_E_11_12
  have hc2 := DyadicLieSpan.comm (cubL4_span 0) hc1
  have hm2E : DyadicLieSpan (CompressedGen (cubicCochainMat 4))
      (matSmul 2 (matSmul (-1) (elemE (w4 12) (w4 11)))) := by
    have hsum := DyadicLieSpan.add hc2 (DyadicLieSpan.smul 2 cub4_E_11_12)
    have h14 : ∀ (i j : Fin 14),
        matAdd (matComm (cubL4 0) (matComm (cubL4 0) (elemE ⟨11, by decide⟩ ⟨12, by decide⟩)))
          (matSmul 2 (elemE ⟨11, by decide⟩ ⟨12, by decide⟩)) i j =
        matSmul 2 (matSmul (-1) (elemE ⟨12, by decide⟩ ⟨11, by decide⟩)) i j := by
      decide
    have hm : matAdd (matComm (compressedL (cubicCochainMat 4) 0)
          (matComm (compressedL (cubicCochainMat 4) 0) (elemE (w4 11) (w4 12))))
        (matSmul 2 (elemE (w4 11) (w4 12))) =
        matSmul 2 (matSmul (-1) (elemE (w4 12) (w4 11))) := by
      funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      dsimp only [matAdd, matComm, matSub, matMul, matSmul, elemE, w4, cubL4,
        compressedL, basisCubeIdx, workToCubeIdx, cubicCochainMat, RankJump.cubicCochain] at hij ⊢
      exact hij
    rwa [hm] at hsum
  have hneg := DyadicLieSpan.div2 hm2E
  have hflip := DyadicLieSpan.smul (-1) hneg
  have hid : matSmul (-1) (matSmul (-1) (elemE (w4 12) (w4 11))) = elemE (w4 12) (w4 11) := by
    funext i j; dsimp only [matSmul]; omega
  rwa [hid] at hflip

private theorem cub4_skew_11_12 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 11) (w4 12) := by
  have hsub := DyadicLieSpan.add cub4_E_11_12 (DyadicLieSpan.smul (-1) cub4_E_12_11)
  have heq : matAdd (elemE (w4 11) (w4 12)) (matSmul (-1) (elemE (w4 12) (w4 11))) =
      elemSkew (w4 11) (w4 12) := by
    funext i j; dsimp only [matAdd, matSmul, elemSkew, matSub]; omega
  dsimp only [DyadicSkewReach]; rwa [heq] at hsub

private theorem cub4_sym_11_12 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemSym (w4 11) (w4 12)) := by
  dsimp only [elemSym]
  exact DyadicLieSpan.add cub4_E_11_12 cub4_E_12_11

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-STEP3: Пробойный мост 12~13 и сканер оставшихся вершин] ===

private theorem cub4_transport_left (a : Fin 4) (u u' v : Fin 14) (sgn : Int)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (h14 : ∀ (i j : Fin 14),
      matComm (cubL4 a) (elemE u v) i j = matSmul sgn (elemE u' v) i j)
    (hE : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 u.val u.isLt) (w4 v.val v.isLt))) :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 u'.val u'.isLt) (w4 v.val v.isLt)) := by
  have hc := DyadicLieSpan.comm (cubL4_span a) hE
  have hm : matComm (compressedL (cubicCochainMat 4) a)
      (elemE (w4 u.val u.isLt) (w4 v.val v.isLt)) =
      matSmul sgn (elemE (w4 u'.val u'.isLt) (w4 v.val v.isLt)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemE, w4, cubL4,
      compressedL, basisCubeIdx, workToCubeIdx, cubicCochainMat, RankJump.cubicCochain] at hij ⊢
    exact hij
  rw [hm] at hc
  rcases hsgn with rfl | rfl
  · have hid : matSmul 1 (elemE (w4 u'.val u'.isLt) (w4 v.val v.isLt)) =
        elemE (w4 u'.val u'.isLt) (w4 v.val v.isLt) := by
      funext i j; dsimp only [matSmul]; exact Int.one_mul _
    rwa [hid] at hc
  · have hneg := DyadicLieSpan.smul (-1) hc
    have hid : matSmul (-1) (matSmul (-1) (elemE (w4 u'.val u'.isLt) (w4 v.val v.isLt))) =
        elemE (w4 u'.val u'.isLt) (w4 v.val v.isLt) := by
      funext i j; dsimp only [matSmul]
      rw [← Int.mul_assoc]; change (1 : Int) * _ = _; exact Int.one_mul _
    rwa [hid] at hneg

private theorem cub4_transport_right (a : Fin 4) (u v v' : Fin 14) (sgn : Int)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (h14 : ∀ (i j : Fin 14),
      matComm (cubL4 a) (elemE u v) i j = matSmul sgn (elemE u v') i j)
    (hE : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 u.val u.isLt) (w4 v.val v.isLt))) :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 u.val u.isLt) (w4 v'.val v'.isLt)) := by
  have hc := DyadicLieSpan.comm (cubL4_span a) hE
  have hm : matComm (compressedL (cubicCochainMat 4) a)
      (elemE (w4 u.val u.isLt) (w4 v.val v.isLt)) =
      matSmul sgn (elemE (w4 u.val u.isLt) (w4 v'.val v'.isLt)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemE, w4, cubL4,
      compressedL, basisCubeIdx, workToCubeIdx, cubicCochainMat, RankJump.cubicCochain] at hij ⊢
    exact hij
  rw [hm] at hc
  rcases hsgn with rfl | rfl
  · have hid : matSmul 1 (elemE (w4 u.val u.isLt) (w4 v'.val v'.isLt)) =
        elemE (w4 u.val u.isLt) (w4 v'.val v'.isLt) := by
      funext i j; dsimp only [matSmul]; exact Int.one_mul _
    rwa [hid] at hc
  · have hneg := DyadicLieSpan.smul (-1) hc
    have hid : matSmul (-1) (matSmul (-1) (elemE (w4 u.val u.isLt) (w4 v'.val v'.isLt))) =
        elemE (w4 u.val u.isLt) (w4 v'.val v'.isLt) := by
      funext i j; dsimp only [matSmul]
      rw [← Int.mul_assoc]; change (1 : Int) * _ = _; exact Int.one_mul _
    rwa [hid] at hneg

private theorem cub4_E_13_12 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 13) (w4 12)) :=
  cub4_transport_left ⟨1, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨12, by decide⟩ 1
    (Or.inl rfl) (by decide) cub4_E_11_12

private theorem cub4_E_12_13 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 12) (w4 13)) :=
  cub4_transport_right ⟨1, by decide⟩ ⟨12, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ (-1)
    (Or.inr rfl) (by decide) cub4_E_12_11

private theorem cub4_skew_12_13 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 12) (w4 13) := by
  have hsub := DyadicLieSpan.add cub4_E_12_13 (DyadicLieSpan.smul (-1) cub4_E_13_12)
  have heq : matAdd (elemE (w4 12) (w4 13)) (matSmul (-1) (elemE (w4 13) (w4 12))) =
      elemSkew (w4 12) (w4 13) := by
    funext i j; dsimp only [matAdd, matSmul, elemSkew, matSub]; omega
  dsimp only [DyadicSkewReach]; rwa [heq] at hsub

private def matEq14 (A B : Mat 14) : Bool :=
  (List.finRange 14).all fun i => (List.finRange 14).all fun j => A i j == B i j

private def scanCub4Pairs : List String :=
  (List.finRange 4).flatMap fun a =>
    [("L", cubL4 a), ("R", cubR4 a)].flatMap fun (tag, M) =>
      [11, 12, 13].flatMap fun u0 =>
        [11, 12, 13].flatMap fun v0 =>
          if hu : u0 < 14 then
            if hv : v0 < 14 then
              if u0 != v0 then
                let u : Fin 14 := ⟨u0, hu⟩
                let v : Fin 14 := ⟨v0, hv⟩
                let lefts := (List.finRange 14).filterMap fun u' =>
                  if u' != u && u' != v && matEq14 (matComm M (elemE u v)) (matSmul 1 (elemE u' v)) then
                    some s!"{tag}{a.val}:E({u0},{v0})->+E({u'.val},{v0})"
                  else if u' != u && u' != v && matEq14 (matComm M (elemE u v)) (matSmul (-1) (elemE u' v)) then
                    some s!"{tag}{a.val}:E({u0},{v0})->-E({u'.val},{v0})"
                  else none
                let rights := (List.finRange 14).filterMap fun v' =>
                  if v' != u && v' != v && matEq14 (matComm M (elemE u v)) (matSmul 1 (elemE u v')) then
                    some s!"{tag}{a.val}:E({u0},{v0})->+E({u0},{v'.val})"
                  else if v' != u && v' != v && matEq14 (matComm M (elemE u v)) (matSmul (-1) (elemE u v')) then
                    some s!"{tag}{a.val}:E({u0},{v0})->-E({u0},{v'.val})"
                  else none
                lefts ++ rights
              else []
            else []
          else []

#eval IO.println s!"TEST_CUB4_STEP3_READY_TRANSITIONS: {scanCub4Pairs}"
#print axioms theorem_maximum_slTwist_complete_all_n_ge_4

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A1 START] ===

private theorem cub4_E_trans {u v w : Fin 14} (huw : u ≠ w)
    (h1 : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 u.val u.isLt) (w4 v.val v.isLt)))
    (h2 : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 v.val v.isLt) (w4 w.val w.isLt))) :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 u.val u.isLt) (w4 w.val w.isLt)) := by
  have hc := DyadicLieSpan.comm h1 h2
  have hm : matComm (elemE (w4 u.val u.isLt) (w4 v.val v.isLt))
      (elemE (w4 v.val v.isLt) (w4 w.val w.isLt)) =
      elemE (w4 u.val u.isLt) (w4 w.val w.isLt) := by
    dsimp only [matComm]
    rw [matMul_elemE_eq (w4 u.val u.isLt) (w4 v.val v.isLt) (w4 w.val w.isLt),
        matMul_elemE_ne (w4 v.val v.isLt) (w4 w.val w.isLt) (w4 u.val u.isLt) (w4 v.val v.isLt) huw.symm]
    funext i j; dsimp only [matSub]; omega
  rwa [hm] at hc

private theorem cub4_E_11_13 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 11) (w4 13)) :=
  cub4_E_trans (u := ⟨11, by decide⟩) (v := ⟨12, by decide⟩) (w := ⟨13, by decide⟩)
    (by decide) cub4_E_11_12 cub4_E_12_13

private theorem cub4_E_13_11 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 13) (w4 11)) :=
  cub4_E_trans (u := ⟨13, by decide⟩) (v := ⟨12, by decide⟩) (w := ⟨11, by decide⟩)
    (by decide) cub4_E_13_12 cub4_E_12_11

private theorem cub4_attach_fwd (a : Fin 4) (u v w u' : Fin 14) (sgn : Int)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (h14 : ∀ (i j : Fin 14),
      matComm (matComm (cubL4 a) (elemE u v)) (elemE v w) i j = matSmul sgn (elemE u' w) i j)
    (huv : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 u.val u.isLt) (w4 v.val v.isLt)))
    (hvw : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 v.val v.isLt) (w4 w.val w.isLt))) :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 u'.val u'.isLt) (w4 w.val w.isLt)) := by
  have hc := DyadicLieSpan.comm (DyadicLieSpan.comm (cubL4_span a) huv) hvw
  have hm : matComm (matComm (compressedL (cubicCochainMat 4) a)
      (elemE (w4 u.val u.isLt) (w4 v.val v.isLt)))
      (elemE (w4 v.val v.isLt) (w4 w.val w.isLt)) =
      matSmul sgn (elemE (w4 u'.val u'.isLt) (w4 w.val w.isLt)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemE, w4, cubL4,
      compressedL, basisCubeIdx, workToCubeIdx, cubicCochainMat, RankJump.cubicCochain] at hij ⊢
    exact hij
  rw [hm] at hc
  rcases hsgn with rfl | rfl
  · have hid : matSmul 1 (elemE (w4 u'.val u'.isLt) (w4 w.val w.isLt)) =
        elemE (w4 u'.val u'.isLt) (w4 w.val w.isLt) := by
      funext i j; dsimp only [matSmul]; exact Int.one_mul _
    rwa [hid] at hc
  · have hneg := DyadicLieSpan.smul (-1) hc
    have hid : matSmul (-1) (matSmul (-1) (elemE (w4 u'.val u'.isLt) (w4 w.val w.isLt))) =
        elemE (w4 u'.val u'.isLt) (w4 w.val w.isLt) := by
      funext i j; dsimp only [matSmul]
      rw [← Int.mul_assoc]; change (1 : Int) * _ = _; exact Int.one_mul _
    rwa [hid] at hneg

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A1 END] ===
-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A2-1 START] ===

private theorem cub4_attach_rev (a : Fin 4) (u v w u' : Fin 14) (sgn : Int)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (h14 : ∀ (i j : Fin 14),
      matComm (elemE w v) (matComm (cubL4 a) (elemE v u)) i j = matSmul sgn (elemE w u') i j)
    (hwv : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 w.val w.isLt) (w4 v.val v.isLt)))
    (hvu : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 v.val v.isLt) (w4 u.val u.isLt))) :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 w.val w.isLt) (w4 u'.val u'.isLt)) := by
  have hc := DyadicLieSpan.comm hwv (DyadicLieSpan.comm (cubL4_span a) hvu)
  have hm : matComm (elemE (w4 w.val w.isLt) (w4 v.val v.isLt))
      (matComm (compressedL (cubicCochainMat 4) a)
        (elemE (w4 v.val v.isLt) (w4 u.val u.isLt))) =
      matSmul sgn (elemE (w4 w.val w.isLt) (w4 u'.val u'.isLt)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemE, w4, cubL4,
      compressedL, basisCubeIdx, workToCubeIdx, cubicCochainMat, RankJump.cubicCochain] at hij ⊢
    exact hij
  rw [hm] at hc
  rcases hsgn with rfl | rfl
  · have hid : matSmul 1 (elemE (w4 w.val w.isLt) (w4 u'.val u'.isLt)) =
        elemE (w4 w.val w.isLt) (w4 u'.val u'.isLt) := by
      funext i j; dsimp only [matSmul]; exact Int.one_mul _
    rwa [hid] at hc
  · have hneg := DyadicLieSpan.smul (-1) hc
    have hid : matSmul (-1) (matSmul (-1) (elemE (w4 w.val w.isLt) (w4 u'.val u'.isLt))) =
        elemE (w4 w.val w.isLt) (w4 u'.val u'.isLt) := by
      funext i j; dsimp only [matSmul]
      rw [← Int.mul_assoc]; change (1 : Int) * _ = _; exact Int.one_mul _
    rwa [hid] at hneg

private theorem cub4_skew_of_E_pair {u v : Fin 14}
    (huv : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 u.val u.isLt) (w4 v.val v.isLt)))
    (hvu : DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 v.val v.isLt) (w4 u.val u.isLt))) :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 u.val u.isLt) (w4 v.val v.isLt) := by
  have hsub := DyadicLieSpan.add huv (DyadicLieSpan.smul (-1) hvu)
  have heq : matAdd (elemE (w4 u.val u.isLt) (w4 v.val v.isLt))
      (matSmul (-1) (elemE (w4 v.val v.isLt) (w4 u.val u.isLt))) =
      elemSkew (w4 u.val u.isLt) (w4 v.val v.isLt) := by
    funext i j; dsimp only [matAdd, matSmul, elemSkew, matSub]; omega
  dsimp only [DyadicSkewReach]; rwa [heq] at hsub

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A2-1 END] ===

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A2-2 START] ===

private theorem cub4_skew_7_12 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 7) (w4 12) :=
  cub4_skew_of_E_pair
    (cub4_attach_fwd ⟨2, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨12, by decide⟩ ⟨7, by decide⟩
      1 (Or.inl rfl) (by decide) cub4_E_11_13 cub4_E_13_12)
    (cub4_attach_rev ⟨2, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨12, by decide⟩ ⟨7, by decide⟩
      (-1) (Or.inr rfl) (by decide) cub4_E_12_13 cub4_E_13_11)

private theorem cub4_skew_8_13 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 8) (w4 13) :=
  cub4_skew_of_E_pair
    (cub4_attach_fwd ⟨2, by decide⟩ ⟨12, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨8, by decide⟩
      1 (Or.inl rfl) (by decide) cub4_E_12_11 cub4_E_11_13)
    (cub4_attach_rev ⟨2, by decide⟩ ⟨12, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨8, by decide⟩
      (-1) (Or.inr rfl) (by decide) cub4_E_13_11 cub4_E_11_12)

private theorem cub4_E_9_12 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 9) (w4 12)) :=
  cub4_attach_fwd ⟨2, by decide⟩ ⟨13, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨9, by decide⟩
    1 (Or.inl rfl) (by decide) cub4_E_13_11 cub4_E_11_12

private theorem cub4_E_12_9 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 12) (w4 9)) :=
  cub4_attach_rev ⟨2, by decide⟩ ⟨13, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨9, by decide⟩
    (-1) (Or.inr rfl) (by decide) cub4_E_12_11 cub4_E_11_13

private theorem cub4_skew_9_12 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 9) (w4 12) :=
    cub4_skew_of_E_pair (u := ⟨9, by decide⟩) (v := ⟨12, by decide⟩) cub4_E_9_12 cub4_E_12_9

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A2-2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A2-3 START] ===

private theorem cub4_skew_3_12 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 3) (w4 12) :=
  cub4_skew_of_E_pair (u := ⟨3, by decide⟩) (v := ⟨12, by decide⟩)
    (cub4_attach_fwd ⟨3, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨12, by decide⟩ ⟨3, by decide⟩
      1 (Or.inl rfl) (by decide) cub4_E_11_13 cub4_E_13_12)
    (cub4_attach_rev ⟨3, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨12, by decide⟩ ⟨3, by decide⟩
      (-1) (Or.inr rfl) (by decide) cub4_E_12_13 cub4_E_13_11)

private theorem cub4_skew_4_13 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 4) (w4 13) :=
  cub4_skew_of_E_pair (u := ⟨4, by decide⟩) (v := ⟨13, by decide⟩)
    (cub4_attach_fwd ⟨3, by decide⟩ ⟨12, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨4, by decide⟩
      1 (Or.inl rfl) (by decide) cub4_E_12_11 cub4_E_11_13)
    (cub4_attach_rev ⟨3, by decide⟩ ⟨12, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨4, by decide⟩
      (-1) (Or.inr rfl) (by decide) cub4_E_13_11 cub4_E_11_12)

private theorem cub4_E_5_12 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 5) (w4 12)) :=
  cub4_attach_fwd ⟨3, by decide⟩ ⟨13, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨5, by decide⟩
    1 (Or.inl rfl) (by decide) cub4_E_13_11 cub4_E_11_12

private theorem cub4_E_12_5 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 12) (w4 5)) :=
  cub4_attach_rev ⟨3, by decide⟩ ⟨13, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨5, by decide⟩
    (-1) (Or.inr rfl) (by decide) cub4_E_12_11 cub4_E_11_13

private theorem cub4_skew_5_12 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 5) (w4 12) :=
  cub4_skew_of_E_pair (u := ⟨5, by decide⟩) (v := ⟨12, by decide⟩) cub4_E_5_12 cub4_E_12_5

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A2-3 END] ===

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A2-4 START] ===

private theorem cub4_E_1_13 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 1) (w4 13)) :=
  cub4_attach_fwd ⟨3, by decide⟩ ⟨9, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ ⟨1, by decide⟩
    1 (Or.inl rfl) (by decide) cub4_E_9_12 cub4_E_12_13

private theorem cub4_E_13_1 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 13) (w4 1)) :=
  cub4_attach_rev ⟨3, by decide⟩ ⟨9, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ ⟨1, by decide⟩
    (-1) (Or.inr rfl) (by decide) cub4_E_13_12 cub4_E_12_9

private theorem cub4_skew_1_13 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 1) (w4 13) :=
  cub4_skew_of_E_pair (u := ⟨1, by decide⟩) (v := ⟨13, by decide⟩) cub4_E_1_13 cub4_E_13_1

private theorem cub4_skew_6_13 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 6) (w4 13) :=
  cub4_skew_of_E_pair (u := ⟨6, by decide⟩) (v := ⟨13, by decide⟩)
    (cub4_attach_fwd ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ ⟨6, by decide⟩
      1 (Or.inl rfl) (by decide) cub4_E_5_12 cub4_E_12_13)
    (cub4_attach_rev ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ ⟨6, by decide⟩
      1 (Or.inl rfl) (by decide) cub4_E_13_12 cub4_E_12_5)

private theorem cub4_E_10_13 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 10) (w4 13)) :=
  cub4_attach_fwd ⟨0, by decide⟩ ⟨9, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ ⟨10, by decide⟩
    1 (Or.inl rfl) (by decide) cub4_E_9_12 cub4_E_12_13

private theorem cub4_E_13_10 :
    DyadicLieSpan (CompressedGen (cubicCochainMat 4)) (elemE (w4 13) (w4 10)) :=
  cub4_attach_rev ⟨0, by decide⟩ ⟨9, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ ⟨10, by decide⟩
    (-1) (Or.inr rfl) (by decide) cub4_E_13_12 cub4_E_12_9

private theorem cub4_skew_10_13 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 10) (w4 13) :=
  cub4_skew_of_E_pair (u := ⟨10, by decide⟩) (v := ⟨13, by decide⟩) cub4_E_10_13 cub4_E_13_10

private theorem cub4_skew_2_12 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 2) (w4 12) :=
  cub4_skew_of_E_pair (u := ⟨2, by decide⟩) (v := ⟨12, by decide⟩)
    (cub4_attach_fwd ⟨3, by decide⟩ ⟨10, by decide⟩ ⟨13, by decide⟩ ⟨12, by decide⟩ ⟨2, by decide⟩
      1 (Or.inl rfl) (by decide) cub4_E_10_13 cub4_E_13_12)
    (cub4_attach_rev ⟨3, by decide⟩ ⟨10, by decide⟩ ⟨13, by decide⟩ ⟨12, by decide⟩ ⟨2, by decide⟩
      (-1) (Or.inr rfl) (by decide) cub4_E_12_13 cub4_E_13_10)

private theorem cub4_skew_0_12 :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) (w4 0) (w4 12) :=
  cub4_skew_of_E_pair (u := ⟨0, by decide⟩) (v := ⟨12, by decide⟩)
    (cub4_attach_fwd ⟨3, by decide⟩ ⟨8, by decide⟩ ⟨13, by decide⟩ ⟨12, by decide⟩ ⟨0, by decide⟩
      1 (Or.inl rfl) (by decide)
      (cub4_attach_fwd ⟨2, by decide⟩ ⟨12, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨8, by decide⟩
        1 (Or.inl rfl) (by decide) cub4_E_12_11 cub4_E_11_13)
      cub4_E_13_12)
    (cub4_attach_rev ⟨3, by decide⟩ ⟨8, by decide⟩ ⟨13, by decide⟩ ⟨12, by decide⟩ ⟨0, by decide⟩
      (-1) (Or.inr rfl) (by decide)
      cub4_E_12_13
      (cub4_attach_rev ⟨2, by decide⟩ ⟨12, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ ⟨8, by decide⟩
        (-1) (Or.inr rfl) (by decide) cub4_E_13_11 cub4_E_11_12))

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A2-4 END] ===
-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A3 START] ===

theorem cub4_reach_to_12 (u : WorkIdx 4) :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) u (w4 12) := by
  have hne := compressedGen_nonempty (by decide : 1 ≤ 4) (cubicCochainMat 4)
  rcases u with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact cub4_skew_0_12
  | 1, _ => exact dyadic_reach_trans hne cub4_skew_1_13 (skew_symm cub4_skew_12_13)
  | 2, _ => exact cub4_skew_2_12
  | 3, _ => exact cub4_skew_3_12
  | 4, _ => exact dyadic_reach_trans hne cub4_skew_4_13 (skew_symm cub4_skew_12_13)
  | 5, _ => exact cub4_skew_5_12
  | 6, _ => exact dyadic_reach_trans hne cub4_skew_6_13 (skew_symm cub4_skew_12_13)
  | 7, _ => exact cub4_skew_7_12
  | 8, _ => exact dyadic_reach_trans hne cub4_skew_8_13 (skew_symm cub4_skew_12_13)
  | 9, _ => exact cub4_skew_9_12
  | 10, _ => exact dyadic_reach_trans hne cub4_skew_10_13 (skew_symm cub4_skew_12_13)
  | 11, _ => exact cub4_skew_11_12
  | 12, _ => exact dyadic_reach_refl hne (w4 12)
  | 13, _ => exact skew_symm cub4_skew_12_13

theorem cub4_full_skew_reach (u v : WorkIdx 4) :
    DyadicSkewReach (CompressedGen (cubicCochainMat 4)) u v :=
  dyadic_reach_trans (compressedGen_nonempty (by decide : 1 ≤ 4) (cubicCochainMat 4))
    (cub4_reach_to_12 u) (skew_symm (cub4_reach_to_12 v))

theorem cub4_full_cascade :
    HasFullRankJumpCascade (CompressedGen (cubicCochainMat 4)) := by
  obtain ⟨hE, hH⟩ := cartan_full_expansion cub4_full_skew_reach (w4 11) (w4 12) (by decide) cub4_sym_11_12
  have hchev : HasFullChevalleySpan (CompressedGen (cubicCochainMat 4)) :=
    ⟨hE, hH, fun _ hX => trace_zero_of_compressed_span (cubicCochainMat 4) hX⟩
  exact ⟨hchev, unitary_cascade_of_chevalley hchev⟩

#print axioms cub4_full_cascade

-- === [THEOREM-MAXIMUM BLOCK 14-CUBIC-BASE4-A3 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B1 START] ===

private theorem cub_sixteen_le_two_pow {n : Nat} (hn : 4 ≤ n) : 16 ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn

private theorem cub_two_pow_mod_two {n : Nat} (hn : 1 ≤ n) : (2 ^ n) % 2 = 0 := by
  calc (2 ^ n) % 2 = (2 ^ ((n - 1) + 1)) % 2 := by rw [Nat.sub_add_cancel hn]
    _ = (2 * 2 ^ (n - 1)) % 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 0 := Nat.mul_mod_right 2 (2 ^ (n - 1))

private theorem cub_two_pow_eq_eight_mul {n : Nat} (hn : 3 ≤ n) : 2 ^ n = 8 * 2 ^ (n - 3) := by
  calc 2 ^ n = 2 ^ ((n - 3) + 3) := by rw [Nat.sub_add_cancel hn]
    _ = 8 * 2 ^ (n - 3) := by rw [Nat.pow_add, (by decide : 2 ^ 3 = 8), Nat.mul_comm]

private theorem cub_two_pow_div4_mod_two {n : Nat} (hn : 3 ≤ n) : ((2 ^ n) / 4) % 2 = 0 := by
  rw [cub_two_pow_eq_eight_mul hn]; omega

private theorem cubicCochainMat_upper_right {n : Nat} (hn : 4 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    cubicCochainMat (n + 1) ⟨x, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩
      ⟨y + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ =
    cubicCochainMat n ⟨x, hx⟩ ⟨y, hy⟩ := by
  dsimp only [cubicCochainMat, RankJump.cubicCochain]
  have h8 := cub_two_pow_eq_eight_mul (by omega : 3 ≤ n)
  have hm1 : (y + 2 ^ n) % 2 = y % 2 := by rw [h8]; omega
  have hm2 : ((y + 2 ^ n) / 4) % 2 = (y / 4) % 2 := by rw [h8]; omega
  rw [hm1, hm2]

private theorem cubicCochainMat_upper_left {n : Nat} (hn : 4 ≤ n) (x y : Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    cubicCochainMat (n + 1) ⟨x + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩
      ⟨y, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ =
    cubicCochainMat n ⟨x, hx⟩ ⟨y, hy⟩ := by
  dsimp only [cubicCochainMat, RankJump.cubicCochain]
  have h8 := cub_two_pow_eq_eight_mul (by omega : 3 ≤ n)
  have hm1 : (x + 2 ^ n) % 2 = x % 2 := by rw [h8]; omega
  rw [hm1]

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B1 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B2 START] ===

private theorem cub_compressedL_lower_eq {n : Nat} (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (cubicCochainMat (n + 1)) a' (embedLower i) (embedLower j) =
      compressedL (cubicCochainMat n) a i j := rfl

private theorem cub_compressedR_lower_eq {n : Nat} (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (cubicCochainMat (n + 1)) b' (embedLower i) (embedLower j) =
      compressedR (cubicCochainMat n) b i j := rfl

private theorem cub_compressedL_upper_eq {n : Nat} (hn : 4 ≤ n) (a : Fin n) (i j : WorkIdx n) :
    let a' : Fin (n + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
    compressedL (cubicCochainMat (n + 1)) a' (embedUpper i) (embedUpper j) =
      compressedL (cubicCochainMat n) a i j := by
  intro a'; dsimp only [compressedL, embedUpper, basisCubeIdx, workToCubeIdx]
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have hea : 1 <<< a.val < 2 ^ n := (basisCubeIdx a).isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (1 <<< a.val) ^^^ (j.val + 2 ^ n + 1) = ((1 <<< a.val) ^^^ (j.val + 1)) + 2 ^ n := by
    rw [hadd]; exact xor_add_two_pow_of_lt a.isLt hj
  by_cases hcond : ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) = i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor, hcond]; omega
    rw [ite_eq_left hcond', ite_eq_left hcond]
    have hidx : (⟨j.val + 2 ^ n + 1, by have h := j.isLt; dsimp only [workDim] at h; have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ := Fin.ext hadd
    exact (congrArg (cubicCochainMat (n + 1) ⟨1 <<< a'.val, (basisCubeIdx a').isLt⟩) hidx).trans
      (cubicCochainMat_upper_right hn (1 <<< a.val) (j.val + 1) hea hj)
  · have hcond' : ((1 <<< a'.val) ^^^ (j.val + 2 ^ n + 1)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [a']; rw [hxor]; omega
    rw [ite_eq_right hcond', ite_eq_right hcond]

private theorem cub_compressedR_upper_eq {n : Nat} (hn : 4 ≤ n) (b : Fin n) (i j : WorkIdx n) :
    let b' : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
    compressedR (cubicCochainMat (n + 1)) b' (embedUpper i) (embedUpper j) =
      compressedR (cubicCochainMat n) b i j := by
  intro b'; dsimp only [compressedR, embedUpper, basisCubeIdx, workToCubeIdx]
  have hj : j.val + 1 < 2 ^ n := by have h := j.isLt; dsimp only [workDim] at h; omega
  have heb : 1 <<< b.val < 2 ^ n := (basisCubeIdx b).isLt
  have hadd : j.val + 2 ^ n + 1 = (j.val + 1) + 2 ^ n := by omega
  have hxor : (j.val + 2 ^ n + 1) ^^^ (1 <<< b.val) = ((j.val + 1) ^^^ (1 <<< b.val)) + 2 ^ n := by
    rw [Nat.xor_comm, hadd, xor_add_two_pow_of_lt b.isLt hj, Nat.xor_comm]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< b.val)) = i.val + 1
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) = i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor, hcond]; omega
    rw [ite_eq_left hcond', ite_eq_left hcond]
    have hidx : (⟨j.val + 2 ^ n + 1, by have h := j.isLt; dsimp only [workDim] at h; have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ : CubeIdx (n + 1)) =
      ⟨(j.val + 1) + 2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ := Fin.ext hadd
    exact (congrArg (fun x => cubicCochainMat (n + 1) x ⟨1 <<< b'.val, (basisCubeIdx b').isLt⟩) hidx).trans
      (cubicCochainMat_upper_left hn (j.val + 1) (1 <<< b.val) hj heb)
  · have hcond' : ((j.val + 2 ^ n + 1) ^^^ (1 <<< b'.val)) ≠ i.val + 2 ^ n + 1 := by
      dsimp only [b']; rw [hxor]; omega
    rw [ite_eq_right hcond', ite_eq_right hcond]

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B2 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B3 START] ===

private theorem cub_compressedL_top_eq_sl (n : Nat) (hn : 4 ≤ n) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    compressedL (cubicCochainMat (n + 1)) top = compressedL (slTwistCochain (n + 1)) top := by
  intro top; funext i j
  rw [sl_compressedL_top_apply (by omega : 1 ≤ n)]
  dsimp only [compressedL, top, basisCubeIdx, workToCubeIdx]
  have hsh : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases hcond : ((1 <<< n) ^^^ (j.val + 1)) = i.val + 1
  · have hcond' : ((2 ^ n) ^^^ (j.val + 1)) = i.val + 1 := by rwa [← hsh]
    rw [ite_eq_left hcond, ite_eq_left hcond']
    dsimp only [cubicCochainMat, RankJump.cubicCochain]
    have hmod0 : (1 <<< n) % 2 = 0 := by rw [hsh]; exact cub_two_pow_mod_two (by omega : 1 ≤ n)
    rw [hmod0, Nat.zero_mul, Nat.zero_mul]; rfl
  · have hcond' : ((2 ^ n) ^^^ (j.val + 1)) ≠ i.val + 1 := by rwa [← hsh]
    rw [ite_eq_right hcond, ite_eq_right hcond']

private theorem cubicCochainMat_one_sub_one {n : Nat} (hn : 4 ≤ n) :
    cubicCochainMat (n + 1) ⟨1, by have := cub_sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩
      ⟨2 ^ n - 1, by have := cub_sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩ = -1 := by
  dsimp only [cubicCochainMat, RankJump.cubicCochain]
  have h8 := cub_two_pow_eq_eight_mul (by omega : 3 ≤ n)
  have hpos : 1 ≤ 2 ^ (n - 3) := Nat.one_le_two_pow
  have hm1 : (2 ^ n - 1) % 2 = 1 := by rw [h8]; omega
  have hm2 : ((2 ^ n - 1) / 4) % 2 = 1 := by rw [h8]; omega
  rw [hm1, hm2]; rfl

private theorem cubicCochainMat_one_sub_two {n : Nat} (hn : 4 ≤ n) :
    cubicCochainMat (n + 1) ⟨1, by have := cub_sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩
      ⟨2 ^ n - 2, by have := cub_sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩ = 1 := by
  dsimp only [cubicCochainMat, RankJump.cubicCochain]
  have h8 := cub_two_pow_eq_eight_mul (by omega : 3 ≤ n)
  have hm1 : (2 ^ n - 2) % 2 = 0 := by rw [h8]; omega
  rw [hm1, Nat.mul_zero, Nat.zero_mul]; rfl

private theorem cubicCochainMat_one_two_pow {n : Nat} (hn : 4 ≤ n) :
    cubicCochainMat (n + 1) ⟨1, by have := cub_sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩
      ⟨2 ^ n, by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega⟩ = 1 := by
  dsimp only [cubicCochainMat, RankJump.cubicCochain]
  rw [cub_two_pow_mod_two (by omega : 1 ≤ n), Nat.mul_zero, Nat.zero_mul]; rfl

private theorem cubicCochainMat_one_two_pow_add_one {n : Nat} (hn : 4 ≤ n) :
    cubicCochainMat (n + 1) ⟨1, by have := cub_sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩
      ⟨2 ^ n + 1, by have := cub_sixteen_le_two_pow hn; rw [Nat.pow_succ]; omega⟩ = 1 := by
  dsimp only [cubicCochainMat, RankJump.cubicCochain]
  have h8 := cub_two_pow_eq_eight_mul (by omega : 3 ≤ n)
  have hm2 : ((2 ^ n + 1) / 4) % 2 = 0 := by rw [h8]; omega
  rw [hm2, Nat.mul_zero]; rfl

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B3 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B4 START] ===

private def cubDefU5 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨5, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

private def cubDefV2 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨2, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

private theorem cubDefU5_ne_V2 (n : Nat) (hn : 4 ≤ n) : cubDefU5 n hn ≠ cubDefV2 n hn := by
  intro h; have hv := congrArg Fin.val h; dsimp only [cubDefU5, cubDefV2] at hv; omega

private def cubSym52Raw (n : Nat) (hn : 4 ≤ n) : Mat (workDim n) :=
  let L0 := compressedL (cubicCochainMat n) ⟨0, by omega⟩
  let R0 := compressedR (cubicCochainMat n) ⟨0, by omega⟩
  let R2 := compressedR (cubicCochainMat n) ⟨2, by omega⟩
  matComm R0 (matComm L0 R2)

private theorem cubSym52Raw_in_span (n : Nat) (hn : 4 ≤ n) :
    DyadicLieSpan (CompressedGen (cubicCochainMat n)) (cubSym52Raw n hn) :=
  DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.right ⟨0, by omega⟩))
    (DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left ⟨0, by omega⟩))
                        (DyadicLieSpan.of_gen (CompressedGen.right ⟨2, by omega⟩)))

private theorem cub_mod8_eq (z : Nat) :
    z % 2 = (z &&& 7) % 2 ∧ (z / 4) % 2 = ((z &&& 7) / 4) % 2 := by
  have h7 : z &&& 7 = z % 8 := by
    have h1 : (7 : Nat) = 2 ^ 3 - 1 := rfl
    rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  rw [h7]; omega

private theorem cubicCochainMat_mod8 {n : Nat} (x y : CubeIdx n) :
    cubicCochainMat n x y =
      if ((x.val &&& 7) % 2) * ((y.val &&& 7) % 2) * (((y.val &&& 7) / 4) % 2) = 1 then -1 else 1 := by
  dsimp only [cubicCochainMat, RankJump.cubicCochain]
  rw [(cub_mod8_eq x.val).1, (cub_mod8_eq y.val).1, (cub_mod8_eq y.val).2]

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B4 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B5 START] ===

private def cubL0Model7 : Mat 7 := fun i j =>
  if ((1 <<< 0) ^^^ (j.val + 1)) = i.val + 1 then
    if (((1 <<< 0) &&& 7) % 2) * (((j.val + 1) &&& 7) % 2) * ((((j.val + 1) &&& 7) / 4) % 2) = 1 then -1 else 1
  else 0

private def cubR1Model7 : Mat 7 := fun i j =>
  if ((j.val + 1) ^^^ (1 <<< 1)) = i.val + 1 then
    if (((j.val + 1) &&& 7) % 2) * (((1 <<< 1) &&& 7) % 2) * ((((1 <<< 1) &&& 7) / 4) % 2) = 1 then -1 else 1
  else 0

private def cubR2Model7 : Mat 7 := fun i j =>
  if ((j.val + 1) ^^^ (1 <<< 2)) = i.val + 1 then
    if (((j.val + 1) &&& 7) % 2) * (((1 <<< 2) &&& 7) % 2) * ((((1 <<< 2) &&& 7) / 4) % 2) = 1 then -1 else 1
  else 0

private def cubSym52Raw7 : Mat 7 :=
  matComm cubR1Model7 (matComm cubR1Model7 (matComm cubL0Model7 cubR2Model7))

private def showMat7 (M : Mat 7) : List String :=
  (List.finRange 7).flatMap fun i =>
    (List.finRange 7).filterMap fun j =>
      if M i j != 0 then some s!"({i.val},{j.val})={M i j}" else none

#eval IO.println s!"TEST_CUB_MODEL7_RAW: {showMat7 cubSym52Raw7}"

private theorem cub_xor_lt8 {a x : Nat} (ha : a < 3) (hx : x < 8) : ((1 <<< a) ^^^ x) < 8 := by
  have h1 : 1 <<< a < 2 ^ 3 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) ha
  have h2 : ((1 <<< a) ^^^ x) < 2 ^ 3 := Nat.xor_lt_two_pow h1 (by omega : x < 2 ^ 3)
  omega

private theorem cub_lt8_of_xor {a x : Nat} (ha : a < 3) (hxor : ((1 <<< a) ^^^ x) < 8) : x < 8 := by
  have hinv : (1 <<< a) ^^^ ((1 <<< a) ^^^ x) = x := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [← hinv]; exact cub_xor_lt8 ha hxor

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B5 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B6 START] ===

private theorem cubSym52Raw7_cross_spec (i j : Fin 7)
    (h : i = ⟨2, by decide⟩ ∨ i = ⟨5, by decide⟩ ∨ j = ⟨2, by decide⟩ ∨ j = ⟨5, by decide⟩) :
    cubSym52Raw7 i j = matSmul 2 (elemSkew ⟨2, by decide⟩ ⟨5, by decide⟩) i j := by
  rcases h with rfl | rfl | rfl | rfl
  · revert j; decide
  · revert j; decide
  · revert i; decide
  · revert i; decide

private theorem cub_L_block7_row_zero {n : Nat} (a : Fin n) (ha : a.val < 3)
    (i k : WorkIdx n) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    compressedL (cubicCochainMat n) a i k = 0 := by
  dsimp only [compressedL]; apply ite_eq_right; intro hxor
  have hlt8 : (1 <<< a.val) ^^^ (k.val + 1) < 8 := by rw [hxor]; omega
  have hk8 : k.val + 1 < 8 := cub_lt8_of_xor ha hlt8
  omega

private theorem cub_R_block7_row_zero {n : Nat} (b : Fin n) (hb : b.val < 3)
    (i k : WorkIdx n) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    compressedR (cubicCochainMat n) b i k = 0 := by
  dsimp only [compressedR]; apply ite_eq_right; intro hxor
  rw [Nat.xor_comm] at hxor
  have hlt8 : (1 <<< b.val) ^^^ (k.val + 1) < 8 := by rw [hxor]; omega
  have hk8 : k.val + 1 < 8 := cub_lt8_of_xor hb hlt8
  omega

private theorem cub_L_block7_col_zero {n : Nat} (a : Fin n) (ha : a.val < 3)
    (k j : WorkIdx n) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    compressedL (cubicCochainMat n) a k j = 0 := by
  dsimp only [compressedL]; apply ite_eq_right; intro hxor
  have hlt8 : (1 <<< a.val) ^^^ (j.val + 1) < 8 := cub_xor_lt8 ha (by omega : j.val + 1 < 8)
  rw [hxor] at hlt8; omega

private theorem cub_R_block7_col_zero {n : Nat} (b : Fin n) (hb : b.val < 3)
    (k j : WorkIdx n) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    compressedR (cubicCochainMat n) b k j = 0 := by
  dsimp only [compressedR]; apply ite_eq_right; intro hxor
  rw [Nat.xor_comm] at hxor
  have hlt8 : (1 <<< b.val) ^^^ (j.val + 1) < 8 := cub_xor_lt8 hb (by omega : j.val + 1 < 8)
  rw [hxor] at hlt8; omega

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B6 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B7 START] ===

private def cubSym26Raw7 : Mat 7 :=
  matComm cubR1Model7 (matComm cubR1Model7 (matComm cubL0Model7 cubSym52Raw7))

private theorem cubSym26Raw7_cross_spec (i j : Fin 7)
    (h : i = ⟨2, by decide⟩ ∨ i = ⟨6, by decide⟩ ∨ j = ⟨2, by decide⟩ ∨ j = ⟨6, by decide⟩) :
    matSub cubSym26Raw7 (matSmul 10 (elemSkew ⟨2, by decide⟩ ⟨6, by decide⟩)) i j =
      matSmul 2 (elemSym ⟨2, by decide⟩ ⟨6, by decide⟩) i j := by
  rcases h with rfl | rfl | rfl | rfl
  · revert j; decide
  · revert j; decide
  · revert i; decide
  · revert i; decide

private theorem cub_foldl_trunc_seven {m : Nat} (hm : 7 ≤ m) (f : Fin m → Int)
    (hz : ∀ k : Fin m, 7 ≤ k.val → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ := by
  let spec : Nat → Int
    | 0 => 0
    | 1 => f ⟨0, by omega⟩
    | 2 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩
    | 3 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩
    | 4 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩
    | 5 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩
    | 6 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩
    | _ + 7 => f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = spec lim := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      cases d with
      | zero => exact Int.zero_add _
      | succ d1 =>
        cases d1 with
        | zero => rfl
        | succ d2 =>
          cases d2 with
          | zero => rfl
          | succ d3 =>
            cases d3 with
            | zero => rfl
            | succ d4 =>
              cases d4 with
              | zero => rfl
              | succ d5 =>
                cases d5 with
                | zero => rfl
                | succ d6 =>
                  cases d6 with
                  | zero => rfl
                  | succ d7 =>
                    rw [hz ⟨d7 + 7, hl⟩ (Nat.le_add_left 7 d7), Int.add_zero]
  have hm7 : m = (m - 7) + 7 := by omega
  exact (gen m (Nat.le_refl m)).trans (congrArg spec hm7)

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B7 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B8 START] ===

private theorem cub_matMul_block7_row_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hBz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → B i k = 0)
    (i k : Fin m) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    matMul A B i k = 0 := by
  dsimp only [matMul]; apply RankJump.foldl_all_zero; intro r
  by_cases hr : r.val < 7
  · rw [hBz r k hr hk, Int.mul_zero]
  · rw [hAz i r hi (by omega), Int.zero_mul]

private theorem cub_matMul_block7_col_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → A k j = 0)
    (hBz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → B k j = 0)
    (k j : Fin m) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    matMul A B k j = 0 := by
  dsimp only [matMul]; apply RankJump.foldl_all_zero; intro r
  by_cases hr : r.val < 7
  · rw [hAz k r hk hr, Int.zero_mul]
  · rw [hBz r j (by omega) hj, Int.mul_zero]

private theorem cub_matComm_block7_row_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hBz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → B i k = 0)
    (i k : Fin m) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    matComm A B i k = 0 := by
  dsimp only [matComm, matSub]
  rw [cub_matMul_block7_row_zero A B hAz hBz i k hi hk,
      cub_matMul_block7_row_zero B A hBz hAz i k hi hk, Int.sub_self]

private theorem cub_matComm_block7_col_zero {m : Nat} (A B : Mat m)
    (hAz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → A k j = 0)
    (hBz : ∀ k j : Fin m, 7 ≤ k.val → j.val < 7 → B k j = 0)
    (k j : Fin m) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    matComm A B k j = 0 := by
  dsimp only [matComm, matSub]
  rw [cub_matMul_block7_col_zero A B hAz hBz k j hk hj,
      cub_matMul_block7_col_zero B A hBz hAz k j hk hj, Int.sub_self]

private theorem cub_matMul_block7_restrict {m : Nat} (hm : 7 ≤ m) (A B : Mat m) (A7 B7 : Mat 7)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hA7 : ∀ i j : Fin 7, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = A7 i j)
    (hB7 : ∀ i j : Fin 7, B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = B7 i j)
    (i j : Fin 7) :
    matMul A B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = matMul A7 B7 i j := by
  dsimp only [matMul]
  rw [cub_foldl_trunc_seven hm _ (fun k hk => by rw [hAz _ k i.isLt hk, Int.zero_mul])]
  rw [cub_foldl_trunc_seven (Nat.le_refl 7) _ (fun k hk => absurd k.isLt (by omega))]
  rw [hA7 i ⟨0, by decide⟩, hB7 ⟨0, by decide⟩ j, hA7 i ⟨1, by decide⟩, hB7 ⟨1, by decide⟩ j,
      hA7 i ⟨2, by decide⟩, hB7 ⟨2, by decide⟩ j, hA7 i ⟨3, by decide⟩, hB7 ⟨3, by decide⟩ j,
      hA7 i ⟨4, by decide⟩, hB7 ⟨4, by decide⟩ j, hA7 i ⟨5, by decide⟩, hB7 ⟨5, by decide⟩ j,
      hA7 i ⟨6, by decide⟩, hB7 ⟨6, by decide⟩ j]

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B8 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B10 START] ===

private def cubDefU2 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨2, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

private def cubDefV6 (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨6, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩

private theorem cubDefU2_ne_V6 (n : Nat) (hn : 4 ≤ n) : cubDefU2 n hn ≠ cubDefV6 n hn := by
  intro h; have hv := congrArg Fin.val h; dsimp only [cubDefU2, cubDefV6] at hv; omega

private def cubSym26Mat (n : Nat) (hn : 4 ≤ n) : Mat (workDim n) :=
  let L0 := compressedL (cubicCochainMat n) ⟨0, by omega⟩
  let R1 := compressedR (cubicCochainMat n) ⟨1, by omega⟩
  let R2 := compressedR (cubicCochainMat n) ⟨2, by omega⟩
  let M52 := matComm R1 (matComm R1 (matComm L0 R2))
  let M26 := matComm R1 (matComm R1 (matComm L0 M52))
  matSub M26 (matSmul 10 (elemSkew (cubDefU2 n hn) (cubDefV6 n hn)))

private theorem cubSym26Mat_row_zero (n : Nat) (hn : 4 ≤ n)
    (i k : WorkIdx n) (hi : i.val < 7) (hk : 7 ≤ k.val) :
    cubSym26Mat n hn i k = 0 := by
  dsimp only [cubSym26Mat]
  have hL0 := cub_L_block7_row_zero (⟨0, by omega⟩ : Fin n) (by dsimp only; omega)
  have hR1 := cub_R_block7_row_zero (⟨1, by omega⟩ : Fin n) (by dsimp only; omega)
  have hR2 := cub_R_block7_row_zero (⟨2, by omega⟩ : Fin n) (by dsimp only; omega)
  have h52 := cub_matComm_block7_row_zero _ _ hR1 (cub_matComm_block7_row_zero _ _ hR1 (cub_matComm_block7_row_zero _ _ hL0 hR2))
  have h26 := cub_matComm_block7_row_zero _ _ hR1 (cub_matComm_block7_row_zero _ _ hR1 (cub_matComm_block7_row_zero _ _ hL0 h52))
  dsimp only [matSub, matSmul, elemSkew, elemE, cubDefU2, cubDefV6]
  rw [h26 i k hi hk,
      ite_eq_right (fun h => by have hv := congrArg Fin.val h.2; dsimp at hv; omega),
      ite_eq_right (fun h => by have hv := congrArg Fin.val h.2; dsimp at hv; omega)]; omega

private theorem cubSym26Mat_col_zero (n : Nat) (hn : 4 ≤ n)
    (k j : WorkIdx n) (hk : 7 ≤ k.val) (hj : j.val < 7) :
    cubSym26Mat n hn k j = 0 := by
  dsimp only [cubSym26Mat]
  have hL0 := cub_L_block7_col_zero (⟨0, by omega⟩ : Fin n) (by dsimp only; omega)
  have hR1 := cub_R_block7_col_zero (⟨1, by omega⟩ : Fin n) (by dsimp only; omega)
  have hR2 := cub_R_block7_col_zero (⟨2, by omega⟩ : Fin n) (by dsimp only; omega)
  have h52 := cub_matComm_block7_col_zero _ _ hR1 (cub_matComm_block7_col_zero _ _ hR1 (cub_matComm_block7_col_zero _ _ hL0 hR2))
  have h26 := cub_matComm_block7_col_zero _ _ hR1 (cub_matComm_block7_col_zero _ _ hR1 (cub_matComm_block7_col_zero _ _ hL0 h52))
  dsimp only [matSub, matSmul, elemSkew, elemE, cubDefU2, cubDefV6]
  rw [h26 k j hk hj,
      ite_eq_right (fun h => by have hv := congrArg Fin.val h.1; dsimp at hv; omega),
      ite_eq_right (fun h => by have hv := congrArg Fin.val h.1; dsimp at hv; omega)]; omega

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B10 END] ===

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B11 START] ===

private theorem cub_matComm_block7_restrict {m : Nat} (hm : 7 ≤ m) (A B : Mat m) (A7 B7 : Mat 7)
    (hAz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → A i k = 0)
    (hBz : ∀ i k : Fin m, i.val < 7 → 7 ≤ k.val → B i k = 0)
    (hA7 : ∀ i j : Fin 7, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = A7 i j)
    (hB7 : ∀ i j : Fin 7, B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = B7 i j)
    (i j : Fin 7) :
    matComm A B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = matComm A7 B7 i j := by
  dsimp only [matComm, matSub]
  rw [cub_matMul_block7_restrict hm A B A7 B7 hAz hA7 hB7 i j,
      cub_matMul_block7_restrict hm B A B7 A7 hBz hB7 hA7 i j]

private theorem cub_compressedL0_block7_val {n : Nat} (hn : 4 ≤ n) (i j : Fin 7) :
    let hm : 7 ≤ workDim n := by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega
    compressedL (cubicCochainMat n) ⟨0, by omega⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = cubL0Model7 i j := by
  intro hm; dsimp only [compressedL, cubL0Model7, basisCubeIdx, workToCubeIdx]
  by_cases hcond : ((1 <<< 0) ^^^ (j.val + 1)) = i.val + 1
  · rw [ite_eq_left hcond, ite_eq_left hcond, cubicCochainMat_mod8]
  · rw [ite_eq_right hcond, ite_eq_right hcond]

private theorem cub_compressedR1_block7_val {n : Nat} (hn : 4 ≤ n) (i j : Fin 7) :
    let hm : 7 ≤ workDim n := by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega
    compressedR (cubicCochainMat n) ⟨1, by omega⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = cubR1Model7 i j := by
  intro hm; dsimp only [compressedR, cubR1Model7, basisCubeIdx, workToCubeIdx]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< 1)) = i.val + 1
  · rw [ite_eq_left hcond, ite_eq_left hcond, cubicCochainMat_mod8]
  · rw [ite_eq_right hcond, ite_eq_right hcond]

private theorem cub_compressedR2_block7_val {n : Nat} (hn : 4 ≤ n) (i j : Fin 7) :
    let hm : 7 ≤ workDim n := by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega
    compressedR (cubicCochainMat n) ⟨2, by omega⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = cubR2Model7 i j := by
  intro hm; dsimp only [compressedR, cubR2Model7, basisCubeIdx, workToCubeIdx]
  by_cases hcond : ((j.val + 1) ^^^ (1 <<< 2)) = i.val + 1
  · rw [ite_eq_left hcond, ite_eq_left hcond, cubicCochainMat_mod8]
  · rw [ite_eq_right hcond, ite_eq_right hcond]

private theorem cubSym26Mat_block7_val (n : Nat) (hn : 4 ≤ n) (i j : Fin 7) :
    let hm : 7 ≤ workDim n := by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega
    cubSym26Mat n hn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
      matSub cubSym26Raw7 (matSmul 10 (elemSkew ⟨2, by decide⟩ ⟨6, by decide⟩)) i j := by
  intro hm
  let L0 := compressedL (cubicCochainMat n) ⟨0, by omega⟩
  let R1 := compressedR (cubicCochainMat n) ⟨1, by omega⟩
  let R2 := compressedR (cubicCochainMat n) ⟨2, by omega⟩
  let M02 := matComm L0 R2
  let M102 := matComm R1 M02
  let M52 := matComm R1 M102
  let M052 := matComm L0 M52
  let M1052 := matComm R1 M052
  let M26 := matComm R1 M1052
  let A02 := matComm cubL0Model7 cubR2Model7
  let A102 := matComm cubR1Model7 A02
  let A52 := matComm cubR1Model7 A102
  let A052 := matComm cubL0Model7 A52
  let A1052 := matComm cubR1Model7 A052
  have hL0 := cub_compressedL0_block7_val hn
  have hR1 := cub_compressedR1_block7_val hn
  have hR2 := cub_compressedR2_block7_val hn
  have hL0z := cub_L_block7_row_zero (⟨0, by omega⟩ : Fin n) (by dsimp only; omega)
  have hR1z := cub_R_block7_row_zero (⟨1, by omega⟩ : Fin n) (by dsimp only; omega)
  have hR2z := cub_R_block7_row_zero (⟨2, by omega⟩ : Fin n) (by dsimp only; omega)
  have h02 := cub_matComm_block7_restrict hm L0 R2 cubL0Model7 cubR2Model7 hL0z hR2z hL0 hR2
  have h02z := cub_matComm_block7_row_zero L0 R2 hL0z hR2z
  have h102 := cub_matComm_block7_restrict hm R1 M02 cubR1Model7 A02 hR1z h02z hR1 h02
  have h102z := cub_matComm_block7_row_zero R1 M02 hR1z h02z
  have h52 := cub_matComm_block7_restrict hm R1 M102 cubR1Model7 A102 hR1z h102z hR1 h102
  have h52z := cub_matComm_block7_row_zero R1 M102 hR1z h102z
  have h052 := cub_matComm_block7_restrict hm L0 M52 cubL0Model7 A52 hL0z h52z hL0 h52
  have h052z := cub_matComm_block7_row_zero L0 M52 hL0z h52z
  have h1052 := cub_matComm_block7_restrict hm R1 M052 cubR1Model7 A052 hR1z h052z hR1 h052
  have h1052z := cub_matComm_block7_row_zero R1 M052 hR1z h052z
  have h26 := cub_matComm_block7_restrict hm R1 M1052 cubR1Model7 A1052 hR1z h1052z hR1 h1052
  change matSub M26 (matSmul 10 (elemSkew (cubDefU2 n hn) (cubDefV6 n hn)))
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
    matSub (matComm cubR1Model7 A1052) (matSmul 10 (elemSkew ⟨2, by decide⟩ ⟨6, by decide⟩)) i j
  dsimp only [M26, matSub, matSmul]; rw [h26 i j]
  dsimp only [elemSkew, matSub, elemE, cubDefU2, cubDefV6]; simp only [Fin.ext_iff]

private theorem cubSym26Mat_iso (n : Nat) (hn : 4 ≤ n) (a b : WorkIdx n)
    (h : a = cubDefU2 n hn ∨ a = cubDefV6 n hn ∨ b = cubDefU2 n hn ∨ b = cubDefV6 n hn) :
    cubSym26Mat n hn a b = matSmul 2 (elemSym (cubDefU2 n hn) (cubDefV6 n hn)) a b := by
  have happly : ∀ {m : Nat} (u v i j : Fin m),
      matSmul 2 (elemSym u v) i j =
        (if i.val = u.val ∧ j.val = v.val then 2 else 0) + (if i.val = v.val ∧ j.val = u.val then 2 else 0) := by
    intro m u v i j; dsimp only [matSmul, elemSym, matAdd, elemE]; simp only [Fin.ext_iff]; split <;> split <;> omega
  rcases h with rfl | rfl | rfl | rfl
  · by_cases hb : b.val < 7
    · have h1 := (cubSym26Mat_block7_val n hn ⟨2, by decide⟩ ⟨b.val, hb⟩).trans
        (cubSym26Raw7_cross_spec ⟨2, by decide⟩ ⟨b.val, hb⟩ (Or.inl rfl))
      rw [happly] at h1; rw [happly]; exact h1
    · rw [cubSym26Mat_row_zero n hn _ b (by dsimp only [cubDefU2]; omega) (by omega),
          happly, ite_eq_right (by dsimp only [cubDefU2, cubDefV6]; omega),
          ite_eq_right (by dsimp only [cubDefU2, cubDefV6]; omega)]; rfl
  · by_cases hb : b.val < 7
    · have h1 := (cubSym26Mat_block7_val n hn ⟨6, by decide⟩ ⟨b.val, hb⟩).trans
        (cubSym26Raw7_cross_spec ⟨6, by decide⟩ ⟨b.val, hb⟩ (Or.inr (Or.inl rfl)))
      rw [happly] at h1; rw [happly]; exact h1
    · rw [cubSym26Mat_row_zero n hn _ b (by dsimp only [cubDefV6]; omega) (by omega),
          happly, ite_eq_right (by dsimp only [cubDefU2, cubDefV6]; omega),
          ite_eq_right (by dsimp only [cubDefU2, cubDefV6]; omega)]; rfl
  · by_cases ha : a.val < 7
    · have h1 := (cubSym26Mat_block7_val n hn ⟨a.val, ha⟩ ⟨2, by decide⟩).trans
        (cubSym26Raw7_cross_spec ⟨a.val, ha⟩ ⟨2, by decide⟩ (Or.inr (Or.inr (Or.inl rfl))))
      rw [happly] at h1; rw [happly]; exact h1
    · rw [cubSym26Mat_col_zero n hn a _ (by omega) (by dsimp only [cubDefU2]; omega),
          happly, ite_eq_right (by dsimp only [cubDefU2, cubDefV6]; omega),
          ite_eq_right (by dsimp only [cubDefU2, cubDefV6]; omega)]; rfl
  · by_cases ha : a.val < 7
    · have h1 := (cubSym26Mat_block7_val n hn ⟨a.val, ha⟩ ⟨6, by decide⟩).trans
        (cubSym26Raw7_cross_spec ⟨a.val, ha⟩ ⟨6, by decide⟩ (Or.inr (Or.inr (Or.inr rfl))))
      rw [happly] at h1; rw [happly]; exact h1
    · rw [cubSym26Mat_col_zero n hn a _ (by omega) (by dsimp only [cubDefV6]; omega),
          happly, ite_eq_right (by dsimp only [cubDefU2, cubDefV6]; omega),
          ite_eq_right (by dsimp only [cubDefU2, cubDefV6]; omega)]; rfl

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B11 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B12 START] ===

private theorem cubSym26Mat_in_span (n : Nat) (hn : 4 ≤ n)
    (hconn : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (cubicCochainMat n)) u v) :
    DyadicLieSpan (CompressedGen (cubicCochainMat n)) (cubSym26Mat n hn) := by
  have hL0 : DyadicLieSpan (CompressedGen (cubicCochainMat n))
      (compressedL (cubicCochainMat n) ⟨0, by omega⟩) :=
    DyadicLieSpan.of_gen (CompressedGen.left (⟨0, by omega⟩ : Fin n))
  have hR1 : DyadicLieSpan (CompressedGen (cubicCochainMat n))
      (compressedR (cubicCochainMat n) ⟨1, by omega⟩) :=
    DyadicLieSpan.of_gen (CompressedGen.right (⟨1, by omega⟩ : Fin n))
  have hR2 : DyadicLieSpan (CompressedGen (cubicCochainMat n))
      (compressedR (cubicCochainMat n) ⟨2, by omega⟩) :=
    DyadicLieSpan.of_gen (CompressedGen.right (⟨2, by omega⟩ : Fin n))
  have hM26 := DyadicLieSpan.comm hR1 (DyadicLieSpan.comm hR1
    (DyadicLieSpan.comm hL0 (DyadicLieSpan.comm hR1 (DyadicLieSpan.comm hR1 (DyadicLieSpan.comm hL0 hR2)))))
  have hsub := DyadicLieSpan.add hM26 (DyadicLieSpan.smul (-10) (hconn (cubDefU2 n hn) (cubDefV6 n hn)))
  have heq : matAdd (matComm (compressedR (cubicCochainMat n) ⟨1, by omega⟩)
      (matComm (compressedR (cubicCochainMat n) ⟨1, by omega⟩)
        (matComm (compressedL (cubicCochainMat n) ⟨0, by omega⟩)
          (matComm (compressedR (cubicCochainMat n) ⟨1, by omega⟩)
            (matComm (compressedR (cubicCochainMat n) ⟨1, by omega⟩)
              (matComm (compressedL (cubicCochainMat n) ⟨0, by omega⟩)
                (compressedR (cubicCochainMat n) ⟨2, by omega⟩)))))))
      (matSmul (-10) (elemSkew (cubDefU2 n hn) (cubDefV6 n hn))) = cubSym26Mat n hn := by
    funext i j; dsimp only [cubSym26Mat, matAdd, matSub, matSmul]; omega
  rwa [heq] at hsub

private theorem cub_foldl_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + c * f k) 0 = c * Fin.foldl m (fun acc k => acc + f k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + c * f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; simp [Fin.foldl_zero]
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_add]
  exact gen m (Nat.le_refl m)

private theorem cubSym26Mat_comm_skew (n : Nat) (hn : 4 ≤ n) :
    matComm (cubSym26Mat n hn) (elemSkew (cubDefU2 n hn) (cubDefV6 n hn)) =
      matSmul (-2) (matSmul 2 (elemDiag (cubDefU2 n hn) (cubDefV6 n hn))) := by
  let u := cubDefU2 n hn
  let v := cubDefV6 n hn
  have huv : u ≠ v := cubDefU2_ne_V6 n hn
  have h1 : matMul (cubSym26Mat n hn) (elemSkew u v) =
      matMul (matSmul 2 (elemSym u v)) (elemSkew u v) := by
    funext i j; dsimp only [matMul]; congr 1; funext acc k
    by_cases hk : k = u ∨ k = v
    · have hiso := cubSym26Mat_iso n hn i k (Or.inr (Or.inr hk))
      dsimp only [u, v] at hiso ⊢; rw [hiso]
    · have hsk : elemSkew u v k j = 0 := by
        dsimp only [elemSkew, matSub, elemE]
        rw [ite_eq_right (fun h => hk (Or.inl h.1)), ite_eq_right (fun h => hk (Or.inr h.1))]; rfl
      rw [hsk, Int.mul_zero, Int.mul_zero]
  have h2 : matMul (elemSkew u v) (cubSym26Mat n hn) =
      matMul (elemSkew u v) (matSmul 2 (elemSym u v)) := by
    funext i j; dsimp only [matMul]; congr 1; funext acc k
    by_cases hk : k = u ∨ k = v
    · rcases hk with hku | hkv
      · have hiso := cubSym26Mat_iso n hn k j (Or.inl hku)
        dsimp only [u, v] at hiso ⊢; rw [hiso]
      · have hiso := cubSym26Mat_iso n hn k j (Or.inr (Or.inl hkv))
        dsimp only [u, v] at hiso ⊢; rw [hiso]
    · have hsk : elemSkew u v i k = 0 := by
        dsimp only [elemSkew, matSub, elemE]
        rw [ite_eq_right (fun h => hk (Or.inr h.2)), ite_eq_right (fun h => hk (Or.inl h.2))]; rfl
      rw [hsk, Int.zero_mul, Int.zero_mul]
  change matSub (matMul (cubSym26Mat n hn) (elemSkew u v))
    (matMul (elemSkew u v) (cubSym26Mat n hn)) = matSmul (-2) (matSmul 2 (elemDiag u v))
  rw [h1, h2]
  have hcomm2 : matComm (matSmul 2 (elemSym u v)) (elemSkew u v) =
      matSmul 2 (matComm (elemSym u v) (elemSkew u v)) := by
    funext i j; dsimp only [matComm, matSub, matMul, matSmul]
    have hmul_l : (fun acc k => acc + (2 * elemSym u v i k) * elemSkew u v k j) =
        (fun acc k => acc + 2 * (elemSym u v i k * elemSkew u v k j)) := by
      funext acc k; rw [Int.mul_assoc]
    have hmul_r : (fun acc k => acc + elemSkew u v i k * (2 * elemSym u v k j)) =
        (fun acc k => acc + 2 * (elemSkew u v i k * elemSym u v k j)) := by
      funext acc k; rw [← Int.mul_assoc, Int.mul_comm (elemSkew u v i k) 2, Int.mul_assoc]
    rw [hmul_l, hmul_r, cub_foldl_mul_left, cub_foldl_mul_left]; omega
  change matComm (matSmul 2 (elemSym u v)) (elemSkew u v) = matSmul (-2) (matSmul 2 (elemDiag u v))
  rw [hcomm2, comm_elemSym_elemSkew_diag u v huv]
  funext i j; dsimp only [matSmul]; omega

theorem cub_cascade_of_skew_reach (n : Nat) (hn : 4 ≤ n)
    (hconn : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (cubicCochainMat n)) u v) :
    HasFullRankJumpCascade (CompressedGen (cubicCochainMat n)) := by
  have hc := DyadicLieSpan.comm (cubSym26Mat_in_span n hn hconn) (hconn (cubDefU2 n hn) (cubDefV6 n hn))
  rw [cubSym26Mat_comm_skew n hn] at hc
  have hc2 := DyadicLieSpan.smul (-1) hc
  have hpos : matSmul (-1) (matSmul (-2) (matSmul 2 (elemDiag (cubDefU2 n hn) (cubDefV6 n hn)))) =
      matSmul 2 (matSmul 2 (elemDiag (cubDefU2 n hn) (cubDefV6 n hn))) := by
    funext i j; dsimp only [matSmul]; omega
  rw [hpos] at hc2
  have hH₀ := DyadicLieSpan.div2 (DyadicLieSpan.div2 hc2)
  have hsym2 := DyadicLieSpan.comm hH₀ (hconn (cubDefU2 n hn) (cubDefV6 n hn))
  rw [matComm_elemDiag_elemSkew_self2 (cubDefU2 n hn) (cubDefV6 n hn) (cubDefU2_ne_V6 n hn)] at hsym2
  obtain ⟨hE, hH⟩ := cartan_full_expansion hconn (cubDefU2 n hn) (cubDefV6 n hn)
    (cubDefU2_ne_V6 n hn) (DyadicLieSpan.div2 hsym2)
  have hchev : HasFullChevalleySpan (CompressedGen (cubicCochainMat n)) :=
    ⟨hE, hH, fun _ hX => trace_zero_of_compressed_span (cubicCochainMat n) hX⟩
  exact ⟨hchev, unitary_cascade_of_chevalley hchev⟩

#print axioms cubSym26Mat_iso
#print axioms cub_cascade_of_skew_reach

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B12 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-1 START: Межслойный и экваториальные мосты для cubicCochainMat] ===

private theorem cub_compressedL_top_comm_elemSkew_lower {n : Nat} (hn : 4 ≤ n) (u v : WorkIdx n) :
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    matComm (compressedL (cubicCochainMat (n + 1)) top) (elemSkew (embedLower u) (embedLower v)) =
      matSub (elemSym (embedUpper u) (embedLower v)) (elemSym (embedUpper v) (embedLower u)) := by
  intro top
  rw [cub_compressedL_top_eq_sl n hn]
  exact sl_compressedL_top_comm_elemSkew_lower hn u v

private theorem cub_extract_interlayer_sym_of_skew {n : Nat} (hn : 4 ≤ n) (u v w : WorkIdx n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hlow_uv : DyadicSkewReach (CompressedGen (cubicCochainMat (n + 1))) (embedLower u) (embedLower v))
    (hup_uw : DyadicSkewReach (CompressedGen (cubicCochainMat (n + 1))) (embedUpper u) (embedUpper w)) :
    DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1))) (elemSym (embedUpper w) (embedLower v)) := by
  let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hc1 := DyadicLieSpan.comm (DyadicLieSpan.of_gen (CompressedGen.left top)) hlow_uv
  rw [cub_compressedL_top_comm_elemSkew_lower hn u v] at hc1
  have hc2 := DyadicLieSpan.comm hc1 hup_uw
  have hsub_left : ∀ (A B C : Mat (workDim (n + 1))),
      matComm (matSub A B) C = matSub (matComm A C) (matComm B C) := by
    intro A B C; dsimp only [matComm]; rw [matMul_sub_left, matMul_sub_right]
    funext i j; dsimp only [matSub]; omega
  have hdisj : ∀ (a b c d : WorkIdx (n + 1)), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      matComm (elemSym a b) (elemSkew c d) = fun _ _ => (0 : Int) := by
    intro a b c d hac had hbc hbd
    dsimp only [matComm, elemSym, elemSkew]
    rw [matMul_add_left (elemE a b) (elemE b a), matMul_sub_right (elemE a b),
        matMul_sub_right (elemE b a), matMul_sub_left (elemE c d) (elemE d c),
        matMul_add_right (elemE c d), matMul_add_right (elemE d c),
        matMul_elemE_ne a b c d hbc, matMul_elemE_ne a b d c hbd,
        matMul_elemE_ne b a c d hac, matMul_elemE_ne b a d c had,
        matMul_elemE_ne c d a b had.symm, matMul_elemE_ne c d b a hbd.symm,
        matMul_elemE_ne d c a b hac.symm, matMul_elemE_ne d c b a hbc.symm]
    funext i j; dsimp only [matAdd, matSub]; omega
  rw [hsub_left, elemSym_symm (embedUpper u) (embedLower v),
      comm_elemSym_elemSkew (embedLower v) (embedUpper u) (embedUpper w)
        (embedLower_ne_embedUpper v u) (embedLower_ne_embedUpper v w) (fun h => huw (embedUpper_inj h)),
      hdisj (embedUpper v) (embedLower u) (embedUpper u) (embedUpper w)
        (fun h => huv.symm (embedUpper_inj h)) (fun h => hvw (embedUpper_inj h))
        (embedLower_ne_embedUpper u u) (embedLower_ne_embedUpper u w),
      elemSym_symm (embedLower v) (embedUpper w)] at hc2
  have hsub0 : matSub (elemSym (embedUpper w) (embedLower v)) (fun _ _ => (0 : Int)) =
      elemSym (embedUpper w) (embedLower v) := by
    funext i j; dsimp only [matSub]; omega
  rwa [hsub0] at hc2

private theorem cub_lower_elemSym_26_of_hlow (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (cubicCochainMat (n + 1))) (embedLower u) (embedLower v)) :
    let u2 : WorkIdx n := ⟨2, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    let v6 : WorkIdx n := ⟨6, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1))) (elemSym (embedLower u2) (embedLower v6)) := by
  intro u2 v6
  have hn1 : 4 ≤ n + 1 := by omega
  have hu2_eq : cubDefU2 (n + 1) hn1 = embedLower u2 := Fin.ext rfl
  have hv6_eq : cubDefV6 (n + 1) hn1 = embedLower v6 := Fin.ext rfl
  have hne : embedLower u2 ≠ embedLower v6 := by
    intro h; have := congrArg Fin.val h; dsimp only [embedLower, u2, v6] at this; omega
  have hL0 : DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1)))
      (compressedL (cubicCochainMat (n + 1)) ⟨0, by omega⟩) :=
    DyadicLieSpan.of_gen (CompressedGen.left (⟨0, by omega⟩ : Fin (n + 1)))
  have hR1 : DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1)))
      (compressedR (cubicCochainMat (n + 1)) ⟨1, by omega⟩) :=
    DyadicLieSpan.of_gen (CompressedGen.right (⟨1, by omega⟩ : Fin (n + 1)))
  have hR2 : DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1)))
      (compressedR (cubicCochainMat (n + 1)) ⟨2, by omega⟩) :=
    DyadicLieSpan.of_gen (CompressedGen.right (⟨2, by omega⟩ : Fin (n + 1)))
  have hM26 := DyadicLieSpan.comm hR1 (DyadicLieSpan.comm hR1
    (DyadicLieSpan.comm hL0 (DyadicLieSpan.comm hR1 (DyadicLieSpan.comm hR1 (DyadicLieSpan.comm hL0 hR2)))))
  have hsk26 : DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1)))
      (elemSkew (cubDefU2 (n + 1) hn1) (cubDefV6 (n + 1) hn1)) := by
    rw [hu2_eq, hv6_eq]; exact hlow u2 v6
  have hsub := DyadicLieSpan.add hM26 (DyadicLieSpan.smul (-10) hsk26)
  have hdef_span : DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1))) (cubSym26Mat (n + 1) hn1) := by
    have heq : matAdd (matComm (compressedR (cubicCochainMat (n + 1)) ⟨1, by omega⟩)
        (matComm (compressedR (cubicCochainMat (n + 1)) ⟨1, by omega⟩)
          (matComm (compressedL (cubicCochainMat (n + 1)) ⟨0, by omega⟩)
            (matComm (compressedR (cubicCochainMat (n + 1)) ⟨1, by omega⟩)
              (matComm (compressedR (cubicCochainMat (n + 1)) ⟨1, by omega⟩)
                (matComm (compressedL (cubicCochainMat (n + 1)) ⟨0, by omega⟩)
                  (compressedR (cubicCochainMat (n + 1)) ⟨2, by omega⟩)))))))
        (matSmul (-10) (elemSkew (cubDefU2 (n + 1) hn1) (cubDefV6 (n + 1) hn1))) =
        cubSym26Mat (n + 1) hn1 := by
      funext i j; dsimp only [cubSym26Mat, matAdd, matSub, matSmul]; omega
    rwa [heq] at hsub
  have hc1 := DyadicLieSpan.comm hdef_span hsk26
  rw [cubSym26Mat_comm_skew (n + 1) hn1, hu2_eq, hv6_eq] at hc1
  have hc2 := DyadicLieSpan.smul (-1) hc1
  have hpos : matSmul (-1) (matSmul (-2) (matSmul 2 (elemDiag (embedLower u2) (embedLower v6)))) =
      matSmul 2 (matSmul 2 (elemDiag (embedLower u2) (embedLower v6))) := by
    funext i j; dsimp only [matSmul]; omega
  rw [hpos] at hc2
  have hH := DyadicLieSpan.div2 (DyadicLieSpan.div2 hc2)
  have hsym2 := DyadicLieSpan.comm hH (hlow u2 v6)
  rw [matComm_elemDiag_elemSkew_self2 (embedLower u2) (embedLower v6) hne] at hsym2
  exact DyadicLieSpan.div2 hsym2

private theorem cub_build_interlayer_bridge_succ (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (cubicCochainMat (n + 1))) (embedLower u) (embedLower v))
    (hup : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (cubicCochainMat (n + 1))) (embedUpper u) (embedUpper v)) :
    let z₀ : WorkIdx n := ⟨0, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    DyadicSkewReach (CompressedGen (cubicCochainMat (n + 1))) (embedLower z₀) (embedUpper z₀) := by
  intro z₀
  have hm : 14 ≤ workDim n := by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega
  let u2 : WorkIdx n := ⟨2, by omega⟩
  let v6 : WorkIdx n := ⟨6, by omega⟩
  have h26 := cub_lower_elemSym_26_of_hlow n hn hlow
  have h06 := DyadicLieSpan.comm h26 (hlow u2 z₀)
  rw [elemSym_symm (embedLower u2) (embedLower v6),
      comm_elemSym_elemSkew (embedLower v6) (embedLower u2) (embedLower z₀)
        (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [v6, u2] at this; omega)
        (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [v6, z₀] at this; omega)
        (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [u2, z₀] at this; omega)] at h06
  have hinter := cub_extract_interlayer_sym_of_skew hn u2 v6 z₀
    (fun h => by have := congrArg Fin.val h; dsimp only [u2, v6] at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp only [u2, z₀] at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp only [v6, z₀] at this; omega)
    (hlow u2 v6) (hup u2 z₀)
  have hbr := DyadicLieSpan.comm h06 hinter
  rw [elemSym_symm (embedLower v6) (embedLower z₀),
      elemSym_symm (embedUpper z₀) (embedLower v6),
      comm_elemSym_chain_work (embedLower z₀) (embedLower v6) (embedUpper z₀)
        (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [z₀, v6] at this; omega)
        (embedLower_ne_embedUpper z₀ z₀)
        (embedLower_ne_embedUpper v6 z₀)] at hbr
  exact hbr

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-1 END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-2A START: Экваториальные мосты cubicCochainMat] ===

private theorem cub_sub_one_xor_one {n : Nat} (hn : 4 ≤ n) :
    (2 ^ n - 1) ^^^ 1 = 2 ^ n - 2 := by
  have hp := cub_sixteen_le_two_pow hn
  have h8 := cub_two_pow_eq_eight_mul (by omega : 3 ≤ n)
  have h1 : (2 ^ n - 2) + 1 = (2 ^ n - 2) ^^^ 1 := by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_xor]
    cases k with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hev : decide ((2 ^ n - 2) % 2 = 1) = false := decide_eq_false (by rw [h8]; omega)
      have hodd : decide ((2 ^ n - 2 + 1) % 2 = 1) = true := decide_eq_true (by rw [h8]; omega)
      rw [hev, hodd]; decide
    | succ m =>
      have h2 : 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1)
      have hdiv : (2 ^ n - 2 + 1) / 2 ^ (m + 1) = (2 ^ n - 2) / 2 ^ (m + 1) := by
        by_cases hmn : m + 1 ≤ n
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
          have hpow : 2 ^ n = 2 ^ (m + 1) * 2 ^ d := by rw [hd, Nat.pow_add]
          have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          have hle : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * 2 ^ d := Nat.le_mul_of_pos_right _ (by omega)
          have hmul_sub : 2 ^ (m + 1) * 2 ^ d = 2 ^ (m + 1) * (2 ^ d - 1) + 2 ^ (m + 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
          have hdec1 : 2 ^ n - 2 + 1 = 2 ^ (m + 1) * (2 ^ d - 1) + (2 ^ (m + 1) - 1) := by rw [hpow, hmul_sub]; omega
          have hdec2 : 2 ^ n - 2 = 2 ^ (m + 1) * (2 ^ d - 1) + (2 ^ (m + 1) - 2) := by rw [hpow, hmul_sub]; omega
          rw [hdec1, hdec2, Nat.mul_add_div (by omega : 0 < 2 ^ (m + 1)),
              Nat.mul_add_div (by omega : 0 < 2 ^ (m + 1)),
              Nat.div_eq_of_lt (by omega : 2 ^ (m + 1) - 1 < 2 ^ (m + 1)),
              Nat.div_eq_of_lt (by omega : 2 ^ (m + 1) - 2 < 2 ^ (m + 1))]
        · have hlt : 2 ^ n < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
          rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega : 1 < 2 ^ (m + 1)),
          hdiv, Nat.zero_mod, (by decide : decide (0 = 1) = false), Bool.xor_false]
  have h2 : ((2 ^ n - 2) ^^^ 1) ^^^ 1 = (2 ^ n - 1) ^^^ 1 :=
    congrArg (· ^^^ 1) (by rw [← h1]; omega)
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
  exact h2.symm

private theorem cub_eqLow_axis0_entries (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let elow : WorkIdx (n + 1) := eqLowIdx n (by omega)
    let ulow : WorkIdx (n + 1) := embedLower ⟨2 ^ n - 3, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    (∀ q : WorkIdx (n + 1), compressedL (cubicCochainMat (n + 1)) a0 elow q = if q = ulow then 1 else 0) ∧
    (∀ p : WorkIdx (n + 1), compressedL (cubicCochainMat (n + 1)) a0 p elow = if p = ulow then -1 else 0) := by
  intro a0 elow ulow
  have hp := cub_sixteen_le_two_pow hn
  have hsh : (1 <<< 0 : Nat) = 1 := rfl
  have hel_val : elow.val + 1 = 2 ^ n - 1 := by dsimp only [elow, eqLowIdx]; omega
  have hul_val : ulow.val + 1 = 2 ^ n - 2 := by dsimp only [ulow, embedLower]; omega
  have hxor1 : (2 ^ n - 1) ^^^ 1 = 2 ^ n - 2 := cub_sub_one_xor_one hn
  have hxor2 : (2 ^ n - 2) ^^^ 1 = 2 ^ n - 1 := by
    have h0 := congrArg (· ^^^ 1) hxor1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0; exact h0.symm
  let c1 : CubeIdx (n + 1) := ⟨1, by rw [Nat.pow_succ]; omega⟩
  refine ⟨fun q => ?_, fun p => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hq : q = ulow
    · have hcond : ((1 <<< 0) ^^^ (q.val + 1)) = elow.val + 1 := by
        rw [hq, hsh, hul_val, hel_val, Nat.xor_comm 1 (2 ^ n - 2)]; exact hxor2
      have hq_val : q.val + 1 = 2 ^ n - 2 := (congrArg (fun x : WorkIdx (n + 1) => x.val + 1) hq).trans hul_val
      rw [ite_eq_left hq, ite_eq_left hcond]
      exact (congrArg (fun x => cubicCochainMat (n + 1) x _) (Fin.ext hsh : _ = c1)).trans
        ((congrArg (cubicCochainMat (n + 1) c1) (Fin.ext hq_val)).trans (cubicCochainMat_one_sub_two hn))
    · rw [ite_eq_right hq]; apply ite_eq_right; intro hc
      rw [hsh, hel_val] at hc
      have hq1 : 1 ^^^ (1 ^^^ (q.val + 1)) = 1 ^^^ (2 ^ n - 1) := congrArg (1 ^^^ ·) hc
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_comm 1 (2 ^ n - 1), hxor1] at hq1
      exact hq (Fin.ext (by dsimp only [ulow, embedLower]; omega))
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hp' : p = ulow
    · have hcond : ((1 <<< 0) ^^^ (elow.val + 1)) = p.val + 1 := by
        rw [hp', hsh, hul_val, hel_val, Nat.xor_comm 1 (2 ^ n - 1)]; exact hxor1
      rw [ite_eq_left hp', ite_eq_left hcond]
      exact (congrArg (fun x => cubicCochainMat (n + 1) x _) (Fin.ext hsh : _ = c1)).trans
        ((congrArg (cubicCochainMat (n + 1) c1) (Fin.ext hel_val)).trans (cubicCochainMat_one_sub_one hn))
    · rw [ite_eq_right hp']; apply ite_eq_right; intro hc
      rw [hsh, hel_val, Nat.xor_comm 1 (2 ^ n - 1), hxor1] at hc
      exact hp' (Fin.ext (by dsimp only [ulow, embedLower]; omega))

private theorem cub_eqHigh_axis0_entries (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let ehigh : WorkIdx (n + 1) := eqHighIdx n (by omega)
    let uhigh : WorkIdx (n + 1) := embedUpper ⟨0, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
    (∀ q : WorkIdx (n + 1), compressedL (cubicCochainMat (n + 1)) a0 ehigh q = if q = uhigh then 1 else 0) ∧
    (∀ p : WorkIdx (n + 1), compressedL (cubicCochainMat (n + 1)) a0 p ehigh = if p = uhigh then 1 else 0) := by
  intro a0 ehigh uhigh
  have hp := cub_sixteen_le_two_pow hn
  have hsh : (1 <<< 0 : Nat) = 1 := rfl
  have heh_val : ehigh.val + 1 = 2 ^ n := by dsimp only [ehigh, eqHighIdx]; omega
  have huh_val : uhigh.val + 1 = 2 ^ n + 1 := by dsimp only [uhigh, embedUpper]; omega
  have hxor1 : (2 ^ n) ^^^ 1 = 2 ^ n + 1 :=
    (xor_two_pow_of_lt (by omega : 1 < 2 ^ n)).trans (Nat.add_comm 1 (2 ^ n))
  have hxor2 : (2 ^ n + 1) ^^^ 1 = 2 ^ n := by
    have h0 := congrArg (· ^^^ 1) hxor1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0; exact h0.symm
  let c1 : CubeIdx (n + 1) := ⟨1, by rw [Nat.pow_succ]; omega⟩
  refine ⟨fun q => ?_, fun p => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hq : q = uhigh
    · have hcond : ((1 <<< 0) ^^^ (q.val + 1)) = ehigh.val + 1 := by
        rw [hq, hsh, huh_val, heh_val, Nat.xor_comm 1 (2 ^ n + 1)]; exact hxor2
      have hq_val : q.val + 1 = 2 ^ n + 1 := (congrArg (fun x : WorkIdx (n + 1) => x.val + 1) hq).trans huh_val
      rw [ite_eq_left hq, ite_eq_left hcond]
      exact (congrArg (fun x => cubicCochainMat (n + 1) x _) (Fin.ext hsh : _ = c1)).trans
        ((congrArg (cubicCochainMat (n + 1) c1) (Fin.ext hq_val)).trans (cubicCochainMat_one_two_pow_add_one hn))
    · rw [ite_eq_right hq]; apply ite_eq_right; intro hc
      rw [hsh, heh_val] at hc
      have hq1 : 1 ^^^ (1 ^^^ (q.val + 1)) = 1 ^^^ (2 ^ n) := congrArg (1 ^^^ ·) hc
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_comm 1 (2 ^ n), hxor1] at hq1
      exact hq (Fin.ext (by dsimp only [uhigh, embedUpper]; omega))
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hp' : p = uhigh
    · have hcond : ((1 <<< 0) ^^^ (ehigh.val + 1)) = p.val + 1 := by
        rw [hp', hsh, huh_val, heh_val, Nat.xor_comm 1 (2 ^ n)]; exact hxor1
      rw [ite_eq_left hp', ite_eq_left hcond]
      exact (congrArg (fun x => cubicCochainMat (n + 1) x _) (Fin.ext hsh : _ = c1)).trans
        ((congrArg (cubicCochainMat (n + 1) c1) (Fin.ext heh_val)).trans (cubicCochainMat_one_two_pow hn))
    · rw [ite_eq_right hp']; apply ite_eq_right; intro hc
      rw [hsh, heh_val, Nat.xor_comm 1 (2 ^ n), hxor1] at hc
      exact hp' (Fin.ext (by dsimp only [uhigh, embedUpper]; omega))

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-2A END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-2B-1A START] ===

private theorem cub_elemDiag_double_comm_eq {m : Nat} (u w : Fin m) (_huw : u ≠ w) (M : Mat m) :
    matComm (elemDiag u w) (matComm (elemDiag u w) M) =
      fun i j =>
        let wi : Int := (if i = u then 1 else 0) - (if i = w then 1 else 0)
        let wj : Int := (if j = u then 1 else 0) - (if j = w then 1 else 0)
        (wi - wj) * (wi - wj) * M i j := by
  funext i j
  rw [double_comm_elemDiag_apply M u w i j]
  dsimp only [diagWeight]
  rw [← Int.mul_assoc]

private theorem cub_elemDiag_of_skew_reach {n : Nat} {G : Mat (workDim n) → Prop} {u w : WorkIdx n}
    (huw : u ≠ w)
    (hS : DyadicLieSpan G (elemSym u w)) (hA : DyadicSkewReach G u w) :
    DyadicLieSpan G (elemDiag u w) := by
  dsimp only [DyadicSkewReach] at hA
  have hc := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm hS hA)
  rw [comm_elemSym_elemSkew_diag u w huw] at hc
  have hpos : matSmul (-1) (matSmul (-2) (elemDiag u w)) = matSmul 2 (elemDiag u w) := by
    funext i j; dsimp only [matSmul]; omega
  rw [hpos] at hc
  exact DyadicLieSpan.div2 hc

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-2B-1A END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-2B-1B-i-A START: Диагональный базис нижнего слоя] ===

private theorem cub_ite_true {P : Prop} [inst : Decidable P] (h : P) :
    @ite Int P inst 1 0 = 1 := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem cub_ite_false {P : Prop} [inst : Decidable P] (h : ¬P) :
    @ite Int P inst 1 0 = 0 := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem cub_lower_elemSym_26_target (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (cubicCochainMat (n + 1))) (embedLower u) (embedLower v))
    (w : WorkIdx n) (hw2 : w.val ≠ 2) :
    DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1)))
      (elemSym (embedLower ⟨2, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩) (embedLower w)) := by
  let u2 : WorkIdx n := ⟨2, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  let v6 : WorkIdx n := ⟨6, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have h26 := cub_lower_elemSym_26_of_hlow n hn hlow
  by_cases hw6 : w.val = 6
  · have hw_eq : w = v6 := Fin.ext hw6
    have hgoal : elemSym (embedLower u2) (embedLower w) = elemSym (embedLower u2) (embedLower v6) :=
      congrArg (fun x => elemSym (embedLower u2) (embedLower x)) hw_eq
    dsimp only [u2] at hgoal ⊢
    rwa [hgoal]
  · have hc := DyadicLieSpan.comm h26 (hlow v6 w)
    rw [comm_elemSym_elemSkew (embedLower u2) (embedLower v6) (embedLower w)
      (fun h => by have := congrArg Fin.val (embedLower_inj h); dsimp only [u2, v6] at this; omega)
      (fun h => hw2 (congrArg Fin.val (embedLower_inj h)).symm)
      (fun h => hw6 (congrArg Fin.val (embedLower_inj h)).symm)] at hc
    exact hc

private theorem cub_lower_elemDiag_of_hlow (n : Nat) (hn : 4 ≤ n)
    (hlow : ∀ u v : WorkIdx n, DyadicSkewReach (CompressedGen (cubicCochainMat (n + 1))) (embedLower u) (embedLower v))
    (a b : WorkIdx n) (hab : a ≠ b) :
    DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1))) (elemDiag (embedLower a) (embedLower b)) := by
  let u2 : WorkIdx n := ⟨2, by have := cub_sixteen_le_two_pow hn; dsimp only [workDim]; omega⟩
  have hsym : DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1))) (elemSym (embedLower a) (embedLower b)) := by
    by_cases ha2 : a.val = 2
    · have ha_eq : a = u2 := Fin.ext ha2
      have hb2 : b.val ≠ 2 := fun h => hab (ha_eq.trans (Fin.ext h).symm)
      have hgoal : elemSym (embedLower a) (embedLower b) = elemSym (embedLower u2) (embedLower b) :=
        congrArg (fun x => elemSym (embedLower x) (embedLower b)) ha_eq
      rw [hgoal]; exact cub_lower_elemSym_26_target n hn hlow b hb2
    · have h2a : DyadicLieSpan (CompressedGen (cubicCochainMat (n + 1))) (elemSym (embedLower a) (embedLower u2)) := by
        rw [elemSym_comm]; exact cub_lower_elemSym_26_target n hn hlow a ha2
      by_cases hb2 : b.val = 2
      · have hb_eq : b = u2 := Fin.ext hb2
        have hgoal : elemSym (embedLower a) (embedLower b) = elemSym (embedLower a) (embedLower u2) :=
          congrArg (fun x => elemSym (embedLower a) (embedLower x)) hb_eq
        rw [hgoal]; exact h2a
      · have hc := DyadicLieSpan.comm h2a (hlow u2 b)
        rw [comm_elemSym_elemSkew (embedLower a) (embedLower u2) (embedLower b)
          (fun h => ha2 (congrArg Fin.val (embedLower_inj h)))
          (fun h => hab (embedLower_inj h))
          (fun h => hb2 (congrArg Fin.val (embedLower_inj h)).symm)] at hc
        exact hc
  exact cub_elemDiag_of_skew_reach (fun h => hab (embedLower_inj h)) hsym (hlow a b)

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-2B-1B-i-A END] ===
-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-2A START: Экваториальные мосты cubicCochainMat] ===

private theorem cub_sub_one_xor_one {n : Nat} (hn : 4 ≤ n) :
    (2 ^ n - 1) ^^^ 1 = 2 ^ n - 2 := by
  have hp := cub_sixteen_le_two_pow hn
  have h8 := cub_two_pow_eq_eight_mul (by omega : 3 ≤ n)
  have h1 : (2 ^ n - 2) + 1 = (2 ^ n - 2) ^^^ 1 := by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_xor]
    cases k with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hev : decide ((2 ^ n - 2) % 2 = 1) = false := decide_eq_false (by rw [h8]; omega)
      have hodd : decide ((2 ^ n - 2 + 1) % 2 = 1) = true := decide_eq_true (by rw [h8]; omega)
      rw [hev, hodd]; decide
    | succ m =>
      have h2 : 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1)
      have hdiv : (2 ^ n - 2 + 1) / 2 ^ (m + 1) = (2 ^ n - 2) / 2 ^ (m + 1) := by
        by_cases hmn : m + 1 ≤ n
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
          have hpow : 2 ^ n = 2 ^ (m + 1) * 2 ^ d := by rw [hd, Nat.pow_add]
          have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          have hle : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * 2 ^ d := Nat.le_mul_of_pos_right _ (by omega)
          have hmul_sub : 2 ^ (m + 1) * 2 ^ d = 2 ^ (m + 1) * (2 ^ d - 1) + 2 ^ (m + 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
          have hdec1 : 2 ^ n - 2 + 1 = 2 ^ (m + 1) * (2 ^ d - 1) + (2 ^ (m + 1) - 1) := by rw [hpow, hmul_sub]; omega
          have hdec2 : 2 ^ n - 2 = 2 ^ (m + 1) * (2 ^ d - 1) + (2 ^ (m + 1) - 2) := by rw [hpow, hmul_sub]; omega
          rw [hdec1, hdec2, Nat.mul_add_div (by omega : 0 < 2 ^ (m + 1)),
              Nat.mul_add_div (by omega : 0 < 2 ^ (m + 1)),
              Nat.div_eq_of_lt (by omega : 2 ^ (m + 1) - 1 < 2 ^ (m + 1)),
              Nat.div_eq_of_lt (by omega : 2 ^ (m + 1) - 2 < 2 ^ (m + 1))]
        · have hlt : 2 ^ n < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
          rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega : 1 < 2 ^ (m + 1)),
          hdiv, Nat.zero_mod, (by decide : decide (0 = 1) = false), Bool.xor_false]
  have h2 : ((2 ^ n - 2) ^^^ 1) ^^^ 1 = (2 ^ n - 1) ^^^ 1 :=
    congrArg (· ^^^ 1) (by rw [← h1]; omega)
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
  exact h2.symm

private def cubZtopIdx (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨2 ^ n - 3, by have hp : 16 ≤ 2 ^ n := cub_sixteen_le_two_pow hn; show 2 ^ n - 3 < 2 ^ n - 2; omega⟩

private def cubZeroIdx (n : Nat) (hn : 4 ≤ n) : WorkIdx n :=
  ⟨0, by have hp : 16 ≤ 2 ^ n := cub_sixteen_le_two_pow hn; show 0 < 2 ^ n - 2; omega⟩

private theorem cub_eqLow_axis0_entries (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let elow : WorkIdx (n + 1) := eqLowIdx n (by omega)
    let ulow : WorkIdx (n + 1) := embedLower (cubZtopIdx n hn)
    (∀ q : WorkIdx (n + 1), compressedL (cubicCochainMat (n + 1)) a0 elow q = if q = ulow then 1 else 0) ∧
    (∀ p : WorkIdx (n + 1), compressedL (cubicCochainMat (n + 1)) a0 p elow = if p = ulow then -1 else 0) := by
  intro a0 elow ulow
  have hp := cub_sixteen_le_two_pow hn
  have hsh : (1 <<< 0 : Nat) = 1 := rfl
  have hel_val : elow.val + 1 = 2 ^ n - 1 := by dsimp only [elow, eqLowIdx]; omega
  have hul_val : ulow.val + 1 = 2 ^ n - 2 := by dsimp only [ulow, embedLower, cubZtopIdx]; omega
  have hxor1 : (2 ^ n - 1) ^^^ 1 = 2 ^ n - 2 := cub_sub_one_xor_one hn
  have hxor2 : (2 ^ n - 2) ^^^ 1 = 2 ^ n - 1 := by
    have h0 := congrArg (· ^^^ 1) hxor1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0; exact h0.symm
  let c1 : CubeIdx (n + 1) := ⟨1, by rw [Nat.pow_succ]; omega⟩
  refine ⟨fun q => ?_, fun p => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hq : q = ulow
    · have hcond : ((1 <<< 0) ^^^ (q.val + 1)) = elow.val + 1 := by
        rw [hq, hsh, hul_val, hel_val, Nat.xor_comm 1 (2 ^ n - 2)]; exact hxor2
      have hq_val : q.val + 1 = 2 ^ n - 2 := (congrArg (fun x : WorkIdx (n + 1) => x.val + 1) hq).trans hul_val
      rw [ite_eq_left hq, ite_eq_left hcond]
      exact (congrArg (fun x => cubicCochainMat (n + 1) x _) (Fin.ext hsh : _ = c1)).trans
        ((congrArg (cubicCochainMat (n + 1) c1) (Fin.ext hq_val)).trans (cubicCochainMat_one_sub_two hn))
    · rw [ite_eq_right hq]; apply ite_eq_right; intro hc
      rw [hsh, hel_val] at hc
      have hq1 : 1 ^^^ (1 ^^^ (q.val + 1)) = 1 ^^^ (2 ^ n - 1) := congrArg (1 ^^^ ·) hc
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_comm 1 (2 ^ n - 1), hxor1] at hq1
      exact hq (Fin.ext (by dsimp only [ulow, embedLower, cubZtopIdx]; omega))
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hp' : p = ulow
    · have hcond : ((1 <<< 0) ^^^ (elow.val + 1)) = p.val + 1 := by
        rw [hp', hsh, hul_val, hel_val, Nat.xor_comm 1 (2 ^ n - 1)]; exact hxor1
      rw [ite_eq_left hp', ite_eq_left hcond]
      exact (congrArg (fun x => cubicCochainMat (n + 1) x _) (Fin.ext hsh : _ = c1)).trans
        ((congrArg (cubicCochainMat (n + 1) c1) (Fin.ext hel_val)).trans (cubicCochainMat_one_sub_one hn))
    · rw [ite_eq_right hp']; apply ite_eq_right; intro hc
      rw [hsh, hel_val, Nat.xor_comm 1 (2 ^ n - 1), hxor1] at hc
      exact hp' (Fin.ext (by dsimp only [ulow, embedLower, cubZtopIdx]; omega))

private theorem cub_eqHigh_axis0_entries (n : Nat) (hn : 4 ≤ n) :
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let ehigh : WorkIdx (n + 1) := eqHighIdx n (by omega)
    let uhigh : WorkIdx (n + 1) := embedUpper (cubZeroIdx n hn)
    (∀ q : WorkIdx (n + 1), compressedL (cubicCochainMat (n + 1)) a0 ehigh q = if q = uhigh then 1 else 0) ∧
    (∀ p : WorkIdx (n + 1), compressedL (cubicCochainMat (n + 1)) a0 p ehigh = if p = uhigh then 1 else 0) := by
  intro a0 ehigh uhigh
  have hp := cub_sixteen_le_two_pow hn
  have hsh : (1 <<< 0 : Nat) = 1 := rfl
  have heh_val : ehigh.val + 1 = 2 ^ n := by dsimp only [ehigh, eqHighIdx]; omega
  have huh_val : uhigh.val + 1 = 2 ^ n + 1 := by dsimp only [uhigh, embedUpper, cubZeroIdx]; omega
  have hxor1 : (2 ^ n) ^^^ 1 = 2 ^ n + 1 :=
    (xor_two_pow_of_lt (by omega : 1 < 2 ^ n)).trans (Nat.add_comm 1 (2 ^ n))
  have hxor2 : (2 ^ n + 1) ^^^ 1 = 2 ^ n := by
    have h0 := congrArg (· ^^^ 1) hxor1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0; exact h0.symm
  let c1 : CubeIdx (n + 1) := ⟨1, by rw [Nat.pow_succ]; omega⟩
  refine ⟨fun q => ?_, fun p => ?_⟩
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hq : q = uhigh
    · have hcond : ((1 <<< 0) ^^^ (q.val + 1)) = ehigh.val + 1 := by
        rw [hq, hsh, huh_val, heh_val, Nat.xor_comm 1 (2 ^ n + 1)]; exact hxor2
      have hq_val : q.val + 1 = 2 ^ n + 1 := (congrArg (fun x : WorkIdx (n + 1) => x.val + 1) hq).trans huh_val
      rw [ite_eq_left hq, ite_eq_left hcond]
      exact (congrArg (fun x => cubicCochainMat (n + 1) x _) (Fin.ext hsh : _ = c1)).trans
        ((congrArg (cubicCochainMat (n + 1) c1) (Fin.ext hq_val)).trans (cubicCochainMat_one_two_pow_add_one hn))
    · rw [ite_eq_right hq]; apply ite_eq_right; intro hc
      rw [hsh, heh_val] at hc
      have hq1 : 1 ^^^ (1 ^^^ (q.val + 1)) = 1 ^^^ (2 ^ n) := congrArg (1 ^^^ ·) hc
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_comm 1 (2 ^ n), hxor1] at hq1
      exact hq (Fin.ext (by dsimp only [uhigh, embedUpper, cubZeroIdx]; omega))
  · dsimp only [compressedL, a0, basisCubeIdx, workToCubeIdx]
    by_cases hp' : p = uhigh
    · have hcond : ((1 <<< 0) ^^^ (ehigh.val + 1)) = p.val + 1 := by
        rw [hp', hsh, huh_val, heh_val, Nat.xor_comm 1 (2 ^ n)]; exact hxor1
      rw [ite_eq_left hp', ite_eq_left hcond]
      exact (congrArg (fun x => cubicCochainMat (n + 1) x _) (Fin.ext hsh : _ = c1)).trans
        ((congrArg (cubicCochainMat (n + 1) c1) (Fin.ext heh_val)).trans (cubicCochainMat_one_two_pow hn))
    · rw [ite_eq_right hp']; apply ite_eq_right; intro hc
      rw [hsh, heh_val, Nat.xor_comm 1 (2 ^ n), hxor1] at hc
      exact hp' (Fin.ext (by dsimp only [uhigh, embedUpper, cubZeroIdx]; omega))

-- === [THEOREM-MAXIMUM BLOCK 15-CUBIC-INDUCTION-B13-2A END] ===
  
