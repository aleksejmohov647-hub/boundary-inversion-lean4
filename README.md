# Non-Peano Boundary Inversion Arithmetic & Universal Lie Algebras

| CI Status | Core | Dependencies | Axioms | License |
| :---: | :---: | :---: | :---: | :---: |
| [🟢 **GitHub Actions**](../../actions) | [🔵 **Lean 4 Init**](lean-toolchain) | [🟢 **Zero Mathlib**](#verification-standards) | [🟢 **Standard Only**](#verification-standards) | [⚖️ **MIT License**](LICENSE.txt) |

> **Core Rank-Jump & Lie Generation Modules:**  
> [🟢 **Z4Transition.lean**](Z4Transition.lean) · [🟢 **SlGeneration.lean**](SlGeneration.lean) · [🟢 **SkewTransport.lean**](SkewTransport.lean) · [🟢 **BridgeCliffordSl.lean**](BridgeCliffordSl.lean) · [🟣 **CohomologicalRankJump.lean**](CohomologicalRankJump.lean) · [🟣 **TheoremMaximum.lean**](TheoremMaximum.lean) · [⚙️ **lean-toolchain**](lean-toolchain)

**Machine-checked foundations of three-valued boundary-absorbing inversion arithmetic $\{0, 1, \bot\}$ and dimensional Lie-algebraic phase transitions in Lean 4 (Pure `Init`, Zero-Mathlib).**

**Contents:** [Conceptual Overview](#conceptual-overview) · [Mathematical Architecture](#mathematical-architecture) · [Verification Standards](#verification-standards) · [Verified Modules & Architecture](#verified-modules--architecture) · [License](#license)

---

## Conceptual Overview

This repository formalizes the discrete algebraic mechanism by which boundary absorption on a doubly-punctured boolean hypercube and finite projective geometry govern Lie algebra generation over rigid integral and dyadic rings ($\mathbb{Z}$, $\mathbb{Z}[\tfrac{1}{2}]$, $\mathbb{Z}[\tfrac{1}{2}, i]$). Whereas classical Lie theory operates over continuous fields, twisted group-like algebras on punctured hypercubes exhibit a sharp **dimensional phase transition at $n = 4$**:

* **Subcritical Boundary Screening ($n = 3$):** Because $|I_3| = 2^3 - 2 = 6 < 7 = |\mathrm{PG}(2, 2)|$, no $7$-point Fano configuration can embed into $I_3$ without intersecting the absorbing boundary poles $\{0, \omega\}$. Every $3$-cocycle obstruction is screened by boundary absorption, locking the $\varepsilon = 0$ generated Lie algebra inside the compact orthogonal algebra $\mathfrak{so}(6, \mathbb{Z}[\tfrac{1}{2}])$.
* **Supercritical Cohomological Breakthrough ($n \ge 4$):** At $n = 4$ ($|I_4| = 14 = \dim \mathfrak{g}_2$), an unscreened copy of $\mathrm{PG}(2, 2) \cong \mathbb{F}_2^3 \setminus \{0\}$ embeds into $I_n$. On this interior configuration, a non-trivial multiplicative $3$-coboundary $\partial T_{k,\varepsilon}$ activates a symmetric commutator defect that breaks orthogonal invariance and generates the full Chevalley basis of $\mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$, extending inside the compact special unitary Cartan decomposition to $\mathfrak{su}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i])$ and within the associative matrix hull to $\mathfrak{u}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i])$.

---

## Mathematical Architecture

Rather than infinite additive successor chains ($0 \to S(0) \to S(S(0)) \dots$), states are represented by non-trivial binary vectors in the **doubly-punctured hypercube**

$$I_n = \mathbb{F}_2^n \setminus \{0, \omega\}, \qquad \omega = (1,\dots,1), \qquad |I_n| = 2^n - 2,$$

bounded by two absorbing poles: the zero vector $0$ and the antipode $\omega$. In the Lean 4 formalization (`Fin (2^n - 2)`), matrix basis index $j \in \{0, 1, \dots, 2^n - 3\}$ corresponds to the binary integer $v(j) = j + 1 \in \{1, \dots, 2^n - 2\}$ (for instance, $j = 2 \mapsto v(2) = 3 = (0011)_2$ of even Hamming weight $2$, and $j = 3 \mapsto v(3) = 4 = (0100)_2$ of odd Hamming weight $1$). Elementary transitions are **bit-axis inversions** ($v \mapsto v \oplus e_a$) with **boundary absorption** ($\bot$) whenever $v \oplus e_a \in \{0, \omega\}$.

1. **Boundary-Absorbing Inversion Arithmetic & Shifted Magmas** (*Foundational Layer: ShiftedMagma, TriBit*):
   * Three-valued state carrier $\{0, 1, \bot\}$ with involutive negation ($\neg 0 = 1$, $\neg 1 = 0$, $\neg \bot = \bot$) and absorbing bit-flips ($v \oplus e_a \in \{0, \omega\} \implies \bot$).
   * Non-associative deformations $a \circ_\varepsilon b = ab + \varepsilon|a-b|$ and mirror magmas $a \star_\varepsilon b = ab + \varepsilon(a-b)$, complete Diophantine classification of associativity loci (*primitive_ray_full_assoc*), and global linearization No-Go theorems (*no_global_associative_relabeling*).
2. **Projective Horizon Dynamics & Catalan Renormalization** (*Foundational Layer: Chronogenesis*):
   * Discrete transitions on the punctured projective space $\mathrm{PG}(n-1, 2) \setminus \{[\omega]\}$ of cardinality $2^n - 2$ (and modular reductions modulo $|\mathrm{PG}(2, q)| = q^2 + q + 1$), boundary history reset (*vacuum_absorbs_history*), and exact Catalan tree weight convergence (*countTreeCharges_eq_cnt*, *linOp_eigenVec_exact*).
3. **Fano Threshold at $n = 4$ & $3$-Cocycle Tomography** (*Foundational Layer: TwistedCliffordN4, GeneralParity, GaugeRecovery*):
   * **Geometric Screening ($n = 3$):** Proof that every $7$-element Fano plane intersects $\{0, \omega\}$ when $n = 3$ (*no_fano_in_W3*).
   * **Geometric Embedding & Interior $3$-Coboundary Recovery ($n \ge 4$):** Explicit embedding of $\mathrm{PG}(2, 2)$ into $I_n$ for all $n \ge 4$ (*fanoEmbeddingGe4*) and exact reconstruction of the multiplicative $3$-coboundary $(\partial F)(x,y,z)$ on non-absorbed interior triples ($x \oplus y, y \oplus z, x \oplus y \oplus z \in I_n$) from associator defects (*recoverDefect_eq_coboundary3*).
4. **Three-Phase Cohomological Rank-Jump Cascades** (*Core Modules: RankJump, SlGeneration, Z4Transition, SkewTransport, BridgeCliffordSl, CohomologicalRankJump, TheoremMaximum*):
   * Symmetry-breaking hierarchy for the twisted $2$-cochain family $T_{k,\varepsilon}(x,y) = (-1)^{\varepsilon x_0 y_0 + x_0 y_1 \cdots y_k}$ ($k \ge 2$, $\varepsilon \in \{0, 1\}$, with bit convention $y_r = 0$ for $r \ge n$) and the diagonal Hamming-weight parity matrix $D = \mathrm{diag}((-1)^{|x|})_{x \in I_n}$ ($D_{x,y} = 0$ for $x \neq y$, $|x| = \sum_{r=0}^{n-1} x_r$) of signature:

     $$(p_n, q_n) = \left(2^{n-1} - \frac{3 + (-1)^n}{2},\; 2^{n-1} - \frac{1 - (-1)^n}{2}\right).$$

| Phase | Regime $(n, k, \varepsilon)$ | Interior $3$-Coboundary | $D$-Invariance | Generated Lie Algebra & Extensions |
| :--- | :--- | :---: | :---: | :--- |
| **Phase I: Boundary Screening** | $3 \le n \le k + 1,\; \varepsilon = 0$ | $\partial T_{k,0} \equiv +1$ | $X^T X = 0$ | Compact orthogonal $\mathfrak{so}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$ |
| **Phase II: Split Pseudo-Orthogonal** | $n \ge k + 2,\; \varepsilon = 0$ | $\partial T_{k,0} \not\equiv +1$ | $X^T D + DX = 0$ | Split $\mathfrak{so}(p_n, q_n, \mathbb{Z}[\tfrac{1}{2}])$ of rank $\binom{2^n-2}{2}$ (e.g. $\mathfrak{so}(6,8)$ at $n=4, k=2$) |
| **Phase III: Universal Rank-Jump** | $n \ge k + 2,\; \varepsilon = 1$ | $\partial T_{k,1} \not\equiv +1$ | $X^T D + DX \neq 0$ | Full $\mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$ $\to$ $\mathfrak{su}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i])$ $\to$ $\mathfrak{u}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i])$ |

   * **Phase I (Boundary Screening, $\varepsilon = 0$):** Subcritical regime for $T_{k,0}$ ($3 \le n \le k+1$, where $y_1 \cdots y_k$ vanishes or locks onto the single vector $(0,1,\dots,1)$ on $I_n$, yielding trivial $3$-coboundary $\partial T_{k,0} \equiv +1$ on interior triples), giving $\mathfrak{g}_n(T_{k,0}) = \mathfrak{so}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$.
   * **Phase II (Split Pseudo-Orthogonal, $\varepsilon = 0$):** Pure multiplicative twist $T_{k,0}$ ($n \ge k+2$) with $\partial T_{k,0} \not\equiv +1$ preserving $X^T D + D X = 0$, giving $\mathfrak{g}_n(T_{k,0}) = \mathfrak{so}(p_n, q_n, \mathbb{Z}[\tfrac{1}{2}])$ of free module rank $\binom{2^n-2}{2}$ (recovering $\mathfrak{so}(p_n, q_n, \mathbb{Q})$ over $\mathbb{Q}$, e.g., $\mathfrak{so}(6, 8)$ of dimension $91$ at $n = 4, k = 2$).
   * **Phase III (Special Linear, Special Unitary & Associative Unitary Extension, $\varepsilon = 1$):** Parity-breaking twist $T_{k,1}$ ($n \ge k+2$, e.g., $T_{2,1}(x,y) = (-1)^{x_0 y_0 + x_0 y_1 y_2}$) violating $X^T D + D X = 0$ and generating the full Chevalley basis $\{E_{x,y} : x \neq y\} \cup \{H_{y,x} = E_{y,y} - E_{x,x} : x \neq y\}$ of $\mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$ (free module rank $195$ at $n = 4$), which immediately yields the traceless skew-Hermitian Cartan decomposition $\mathfrak{su}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i]) = \mathfrak{so}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}]) \oplus i\,\mathfrak{sym}_0(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$. Within the associative matrix hull over $\mathbb{Z}[\tfrac{1}{2}]$, squaring elementary symmetric roots ($S_{u,v} = E_{u,v} + E_{v,u}$, $u \neq v$) yields $S_{u,v}^2 = E_{u,u} + E_{v,v}$ with $\mathrm{Tr}(S_{u,v}^2) = 2 > 0$; combining $E_{v,v} = \tfrac{1}{2}(S_{u,v}^2 + H_{v,u})$ recovers $\mathfrak{gl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$ and its skew-Hermitian envelope $\mathfrak{u}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i]) = \mathfrak{so}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}]) \oplus i\,\mathrm{Sym}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$:

$$\mathfrak{so}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}]) \xrightarrow[\;X^T D + DX = 0\;]{\partial T_{k,0} \not\equiv 1} \mathfrak{so}(p_n, q_n, \mathbb{Z}[\tfrac{1}{2}]) \xrightarrow{X^T D + DX \neq 0} \mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}]) \xrightarrow{\text{Cartan}} \mathfrak{su}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i]) \xrightarrow[\frac{1}{2}(S_{u,v}^2 + H_{v,u})]{\text{assoc. hull}} \mathfrak{u}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i]).$$

---

## Verification Standards

> [!NOTE]
> ### 🔵 Pure Lean 4 `Init` Core & Audit Guarantees
> * **Zero External Dependencies:** No Mathlib and no external packages; every proof is verified directly against the Lean 4 `Init` kernel pinned in [**lean-toolchain**](lean-toolchain).
> * **Strict CI Gate:** Automated verification enforces zero `sorry` / `admit` in all completed modules, no custom axioms beyond standard `[propext, Classical.choice, Quot.sound]`, and zero linter warnings (`-DwarningAsError=true`).

### Local Verification & Axiom Audit

Run standalone kernel verification and inspect `#print axioms` directly from the repository root:

```bash
lean Z4Transition.lean
lean SlGeneration.lean
lean SkewTransport.lean
lean BridgeCliffordSl.lean
lean CohomologicalRankJump.lean
lean TheoremMaximum.lean
```

---

## Verified Modules & Architecture

> [!TIP]
> ### 🟢 [Z4Transition.lean](Z4Transition.lean) — Cubic Symmetry Breaking from $\mathfrak{so}(2^n - 2)$ to $\mathfrak{so}(p_n, q_n)$ and $\mathfrak{u}(2^n - 2)$ over $\mathbb{Z}[\tfrac{1}{2}, i]$ · **VERIFIED (Zero-Sorry)**
> Standalone module on pure Lean 4 `Init` formalizing commutator spectra, symmetric associator defects, and skew-Hermitian extensions on $I_n$ for all $n \ge 4$:
> 1. **Gauge Invariance & Commutator Spectrum** (*coboundary3_applyGauge*, *matComm_LR_entry_spectrum*): Proves invariance of the $3$-coboundary $\partial F$ under arbitrary diagonal sign-flips ($\pm 1$ basis rescalings) and restricts matrix entries of left/right twisted multiplication commutators $[L_a^{(F)}, R_b^{(F)}]$ to $\{0, \pm 1, \pm 2\}$.
> 2. **Constructive Escape from Compact $\mathfrak{so}(2^n - 2)$** (*cubicCochain_symDefect_and_escapes_so*, *cubic_C2_symPart_trace_sq_ne_zero*): For the cubic twist $T_{2,0}(x,y) = (-1)^{x_0 y_1 y_2}$ ($n \ge 4$), the nested commutator $C_2 = [[L_0, R_2], L_1]$ acquires a non-zero symmetric part $S_2 = C_2 + C_2^T$ in the off-diagonal Hamming-parity blocks (with entry $S_2(2,3) = 6$ linking $v(2) = 3$ of even weight and $v(3) = 4$ of odd weight), mapping the algebra out of compact $\mathfrak{so}(2^n - 2)$ into split $\mathfrak{so}(p_n, q_n)$ while satisfying $\mathrm{tr}(S_2^2) > 0$ in the associative matrix algebra.
> 3. **Skew-Hermitian Closure over $\mathbb{Z}[\tfrac{1}{2}, i]$** (*smulI_isSkewHermitian_of_symm*, *cmatComm_isSkewHermitian*): Proves the embedding $\mathfrak{so}(2^n - 2) \subset \mathfrak{u}(2^n - 2)$, skew-Hermitianity of $i \cdot S$ for any symmetric $S$ (including $i \cdot S_2^2$ with non-zero imaginary trace), and Lie-bracket closure of skew-Hermitian matrices over Gaussian dyadics.
>
> 🔗 **[Z4Transition.lean](Z4Transition.lean)**

> [!TIP]
> ### 🟢 [SlGeneration.lean](SlGeneration.lean) — Chevalley Basis Generation of $\mathfrak{sl}(m)$ from a Symmetric Defect · **VERIFIED (Zero-Sorry)**
> Standalone module on pure Lean 4 `Init` formalizing the generation of the full special linear Lie algebra $\mathfrak{sl}(m)$ from any non-zero symmetric off-diagonal defect:
> 1. **Symmetric Root Extraction** (*extract_symRoot_from_equal_entries*, *exists_free_triple_ge5*): For any dimension $m \ge 5$ (covering all $I_n$ with $n \ge 3$, where $m = 2^n - 2 \ge 6$) and any matrix $M$ with a non-zero symmetric entry $M_{u,v} = M_{v,u} \neq 0$ and isolated indices $w, w'$, a triple commutator with $\mathfrak{so}(m)$ isolates the elementary symmetric root $M_{u,v} \cdot S_{w,z}$ ($S_{w,z} = E_{w,z} + E_{z,w}$).
> 2. **Transitive Closure & Chevalley Basis** (*full_chevalley_basis_in_alg*, *full_chevalley_from_matrix_defect*): Shows that the generated Lie subalgebra *InDefectLieAlg* contains all $m(m-1)$ scaled root vectors $2c \cdot E_{x,y}$ ($x \neq y$) and Cartan diagonals $2c \cdot H_{y,x} = 2c(E_{y,y} - E_{x,x})$, spanning $\mathfrak{sl}(m, \mathbb{Z}[\tfrac{1}{2}])$.
> 3. **Strict Tracelessness & Center Separation** (*trace_zero_of_in_alg*, *id_not_in_span*): Proves $\mathrm{tr}(X) = 0$ for every element of *InDefectLieAlg* and proves $I_m \notin \mathrm{InDefectLieAlg}$ for all $m > 0$.
>
> 🔗 **[SlGeneration.lean](SlGeneration.lean)**

> [!TIP]
> ### 🟢 [SkewTransport.lean](SkewTransport.lean) & [BridgeCliffordSl.lean](BridgeCliffordSl.lean) — Skew-Rotation Transport, Layer Gluing, and $\mathfrak{sl}(2^n - 2)$ Generation Bridges · **VERIFIED (Zero-Sorry)**
> Standalone modules on pure Lean 4 `Init` deriving full skew-symmetric connectivity and Chevalley generation directly from boundary absorption on $\{0, \omega\}$:
> 1. **Base Connectivity at $n = 4$ for Both Branches ($\varepsilon \in \{0, 1\}$)** (*reach14_all*, *sl4_reach_all*, *sl4_full_chevalley*): Proves dyadic reachability of all $14$ vertices in $I_4$ without external $\mathfrak{so}(14)$ axioms and constructs the full Chevalley basis for $T_{2,0}$ and $T_{2,1}$.
> 2. **Half-Cube Homomorphisms & Layer Gluing $I_n \to I_{n+1}$** (*liftLower_comm*, *liftUpper_comm*, *equator_low_skew_edge*, *equator_high_skew_edge*, *reach_succ_of_halves_and_diag*): Proves block-embedding Lie homomorphisms for the lower and upper sub-hypercubes and connects the two equatorial transition vectors $v = 2^n - 1$ and $v = 2^n$ (indices $2^n - 2$ and $2^n - 1$ in `Fin (2^(n+1) - 2)`) for all $n \ge 4$.
> 3. **Unit Symmetric Root in Phase III & Tracelessness** (*slTwist_breaks_D_invariance*, *comm_R2_elemSkew13_eq_elemSym53*, *slTwist_generates_dyadic_chevalley_basis_for_all_n_ge_4*, *trace_zero_of_cliffordLieAlg*): Proves violation of $D$-invariance for $T_{2,1}$ for all $n \ge 4$, establishes the exact identity $[R_2^{(T_{2,1})}, A_{1,3}] = 1 \cdot S_{5,3}$ (for `Fin (2^n - 2)` indices $1, 2, 3, 5$, where $A_{i,j} = E_{i,j} - E_{j,i}$), and generates the dyadic Chevalley basis $2 \cdot E_{x,y}$ inside $\mathfrak{sl}(2^n - 2)$.
>
> 🔗 **[SkewTransport.lean](SkewTransport.lean)** · **[BridgeCliffordSl.lean](BridgeCliffordSl.lean)**

> [!IMPORTANT]
> ### 🟣 [CohomologicalRankJump.lean](CohomologicalRankJump.lean) — Inductive Transport & Equatorial Quotient Reductions · **IN PROGRESS (Zero-Sorry; awaiting final `Nat` induction closure)**
> Integration module on pure Lean 4 `Init` formalizing inductive transport and bridge reductions over the unified dyadic closure *DyadicLieSpan* (`div2` rule over $\mathbb{Z}[\tfrac{1}{2}]$):
> * **Unconditionally Verified Core:**
>   * **Inductive Step Combinator (`n → n + 1` for `n ≥ 4`)** (*cohomological_rank_jump_succ_cascade*, *rank_jump_cascade_of_skew_reach*): Proven full cascade *HasFullRankJumpCascade* (`HasFullChevalleySpan` $\wedge$ `HasFullUnitaryCascade` for $\mathfrak{sl}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}])$ and $\mathfrak{su}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i]) = \mathfrak{so} \oplus i\,\mathfrak{sym}_0$) conditional on global skew reachability *DyadicSkewReach*, using the isolated unit defect *sym53DefectMat* ($S_{5,3}$ via $[R_2, [R_2, R_1]]$) and strict tracelessness (*trace_zero_of_compressed_span*).
>   * **Equatorial Quotient & Interlayer Bridge (`I_n → I_{n+1}`)** (*build_interlayer_bridge_succ*, *build_eq_low_bridge_succ*, *build_eq_high_bridge_succ*, *stripEq_mem_span_of_axis_gen*): Proven half-cube block lifting (*liftLower_comm*, *liftUpper_comm*), cross-term quotient reduction *eqCrossTerm* clearing equatorial rows/columns $2^n - 2$ and $2^n - 1$, and interlayer bridge construction *DyadicSkewReach (embedLower 0) (embedUpper 0)* given half-cube reachability.
>   * **Dimension-Independent `n = 4` Core** (*lift_coreGen4_15_exists*, *reach4_core_edges*): Proven $15 \times 15$ top-left subcube isolation (*IsTopLeftBlock 15*) for all $n \ge 5$, dyadic rescaling ($2^4, 2^8, 2^{16}, 2^{24}$ via `div2`), and spanning-tree root-12 reachability for $\{5, 6, 4, 3, 8, 13, 10, 0, 11, 2\}$ on `Fin 14`.
> * **Verification Goals in Progress:** Discharging the conditional half-cube reachability hypotheses (`hlow`, `hup`) via unconditional `Nat` induction across all dimensions $n \ge 5$.
>
> 🔗 **[CohomologicalRankJump.lean](CohomologicalRankJump.lean)**

> [!IMPORTANT]
> ### 🟣 [TheoremMaximum.lean](TheoremMaximum.lean) — Unified Phase-III Main Theorem & Unconditional Induction · **IN PROGRESS (Zero-Sorry)**
> Capstone module on pure Lean 4 `Init` (imports `CohomologicalRankJump`, `RankJump`, `Z4Transition`):
> * **Unconditionally Verified Components (`theorem_maximum_all_n_ge_4`):**
>   1. **Gauge-Protected Escape from Compact $\mathfrak{so}(2^n - 2)$** (*gauge_protected_so_escape*): Proven for all $n \ge 4$ and every valid sign gauge $s$ (`IsValidGauge s`) on `RankJump.cubicCochain n`.
>   2. **Skew-Hermitian Unitary Trace Witness** (*unitary_trace_witness_exists*): Constructive $U \in \mathfrak{u}(2^n - 2, \mathbb{Z}[\tfrac{1}{2}, i])$ with `Z4Transition.IsSkewHermitian U` and $\mathrm{Im}(\mathrm{tr}\, U) > 0$ for all $n \ge 4$ on `Z4Transition.cubicCochain`.
>   3. **Base $n = 4$ Split $7 + 7$ Connectivity** (*base4_split_7_7_connectivity*): All $14$ vertices of $I_4$ on $T_{2,1}$ (`slTwistCochain 4`) are proven reachable from the two poles ($\{0, 5, 6, 9, 10, 11, 12\} \to 12$; $\{1, 2, 3, 4, 7, 8, 13\} \to 13$).
>   4. **Base $n = 5$ Bipartite Span $16 + 14$** (*base5_full_bipartite_span*, *base5_split_16_14_connectivity*): Proven for all $30$ vertices of $I_5$ on `slTwistCochain 5` (components of $16$ vertices converging to $13$ and $14$ vertices converging to $29$, linked by elementary symmetric generators `elemSym u v`).
>   5. **Conditional Inductive Step (`n → n + 1`)** (*succ_rank_jump_cascade_from_halves*): Proven that half-cube skew reachability (`hlow`, `hup`) at level $n$ yields `HasFullRankJumpCascade (CompressedGen (slTwistCochain (n + 1)))` for all $n \ge 4$.
> * **Active Verification Goals (`theorem_maximum_unified_slTwist`):**
>   1. **Single-Cochain Unification:** Unifying all conjuncts onto a single $2$-cochain carrier `slTwistCochain n` ($T_{2,1}$) across $\mathfrak{so}$-escape, $\mathfrak{u}$-trace witness, and $\mathfrak{sl}/\mathfrak{su}$ generation.
>   2. **Full Base Closure & Unconditional `Nat` Induction:** Closing the remaining cross-component skew edges ($12 \sim 13$ at $n = 4$ and $13 \sim 29$ at $n = 5$ to obtain full $30 \times 30$ skew reachability) and discharging `hlow`/`hup` to prove `∀ n ≥ 5, HasFullRankJumpCascade (CompressedGen (slTwistCochain n))` unconditionally, followed by a `#print axioms theorem_maximum_unified_slTwist` audit.
>
> 🔗 **[TheoremMaximum.lean](TheoremMaximum.lean)**

---

## License

This project is licensed under the **[MIT License](LICENSE.txt)**.

<details>
<summary>Full MIT License Text</summary>

```text
MIT License

Copyright (c) 2026 Alexander Kritov and Alexey Mokhov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

</details>
