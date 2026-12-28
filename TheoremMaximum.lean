import CohomologicalRankJump
import RankJump
import Z4Transition

namespace CliffordOdd.TheoremMaximum

open CliffordOdd.CohomologicalRankJump

def w4 (k : Nat) (hk : k < workDim 4 := by decide) : WorkIdx 4 := ⟨k, hk⟩

def L4_sl (a : Fin 4) : Mat (workDim 4) := compressedL (slTwistCochain 4) a
def R4_sl (b : Fin 4) : Mat (workDim 4) := compressedR (slTwistCochain 4) b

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

end CliffordOdd.TheoremMaximum
