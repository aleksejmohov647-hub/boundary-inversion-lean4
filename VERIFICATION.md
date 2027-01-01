## Verification Status: `CliffordOdd.TheoremMaximum`

- **Date:** 2027-01-01
- **Commit:** `e3d9e6c` (CI run `#1200`)
- **Toolchain:** Lean 4.37.1 (Pure `Init`, 0 external dependencies, 0 warnings, complete proofs)
- **Verified Modules (8/8):** `BridgeCliffordSl`, `CohomologicalRankJump`, `RankJump`, `SkewTransport`, `SlGeneration`, `TestReach4_6I2C`, `Z4Transition`, `TheoremMaximum`
- **Main Theorem:** `CliffordOdd.TheoremMaximum.theorem_maximum_slTwist_complete_all_n_ge_4`
- **Axioms Output:**
  ```text
  'CliffordOdd.TheoremMaximum.theorem_maximum_slTwist_complete_all_n_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **CI Result:**
  ```text
  SUCCESS: All 8 Lean 4 modules verified with zero warnings and zero sorry.
  ```
- **Verified Scope:**
  - Unconditional $\mathfrak{so}(2^n - 2)$ gauge-protected escape for $T_{2,1}$ ($\forall n \ge 4$).
  - Unconditional skew-Hermitian witness $U \in \mathfrak{u}(2^n - 2)$ with $\mathrm{Im}(\mathrm{tr}\,U) > 0$ ($\forall n \ge 4$).
  - Complete $7 + 7$ split connectivity at $n = 4$ ($\dim = 14$) and $30 / 30$ bipartite span at $n = 5$ ($\dim = 30$).
  - Inductive cascade step $n \to n + 1$ ($\forall n \ge 4$) conditional on lower/upper half-cube skew connectivity.
