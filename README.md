# Tournament Anti-Sidorenko Trees in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24852994.svg)](https://doi.org/10.5281/zenodo.24852994)

A self-contained, **zero-`sorry`**, **zero-`native_decide`** Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization library for **Tournament Anti-Sidorenko (TAS) Trees and Digraphs** — comprising **17 Lean files (16,288 LOC)** that unify the major 2024–2026 results on TAS orientations of trees with new theorems resolving **all 4-spiders**, **all `k`-spiders with `≤ 4` odd-multiplicity leg lengths**, **the smallest all-distinct 5-spider `(1, 2, 3, 4, 5)`**, **an infinite 5-parameter mod-4 family of 5-spiders**, **the complete 10/10 mod-4 path center-half theorem**, and **measurable tournamenton limit equivalences**.

Every headline theorem (46 audited declarations across all 15 library modules) is checked in [`TasTrees/Audit.lean`](TasTrees/Audit.lean) and depends **only** on Lean's three standard axioms:
```
[propext, Classical.choice, Quot.sound]
```
All finite rational entropy-sandwich and open-block certificates are verified inside Lean's kernel via pure `Bool`/`ℕ` `decide` (`zero` uses of `native_decide` or `Lean.ofReduceBool`), and all Mathlib imports are strictly targeted submodules (`zero` blanket `import Mathlib`).

## Mathematical Overview

An oriented digraph $D = (V, E)$ is **Tournament Anti-Sidorenko (`Digraph.IsTAS`)** if in every finite nonempty tournament $G = (W, A)$, the homomorphism density of $D$ into $G$ is at most that in a uniform random tournament:

$$
t_D(G) = \frac{\mathrm{hom}(D, G)}{|W|^{|V|}} \le \left(\frac{1}{2}\right)^{|E|}.
$$

Fox, Himwich, Mani, and Zhou (2024) conjectured that **every finite tree admits a TAS orientation**. While directed paths, caterpillars, single-even-degree trees, and 3-spiders were established between 2024 and 2026, general multi-legged spiders and higher-degree hubs face fundamental entropy-slack obstructions. This library develops a compositional **real-weighted entropy sandwich & period-4 open-block calculus** directly over finite `Finset` distributions, pushing verified TAS orientations to universal 4-spiders, arbitrary `k`-spiders of odd core `≤ 4`, and explicit finite and infinite families of 5-spiders, alongside a complete limit-object equivalence with measurable **tournamentons** on $[0, 1]^2$.

## Headline Results

| Theorem | Mathematical Statement | Reference / Status | Module |
|---|---|---|---|
| `universal_four_spider_tas`, `four_spider_has_tas_orientation` | **Universal 4-Spider Theorem**: every 4-spider $(a, b, c, d)$ with $a, b, c, d \ge 1$ admits a TAS orientation | **Original** | [`Spiders.lean`](TasTrees/Spiders.lean) |
| `k_spider_le_four_odd_has_tas_orientation` | **$\le 4$-Odd $k$-Spider Theorem**: every $k$-spider with at most $4$ odd-multiplicity leg lengths admits a TAS orientation | **Original** | [`Spiders.lean`](TasTrees/Spiders.lean) |
| `five_spider_1_2_3_4_5_has_tas_orientation`, `k_spider_oddCore_1_2_3_4_5_has_tas_orientation` | **Smallest All-Distinct 5-Spider**: $(1, 2, 3, 4, 5)$ (and every $k$-spider reducing to it) admits a TAS orientation via hub-half $(1,2,4)$ + $(3,5)$ gluing | **Original** | [`Spiders.lean`](TasTrees/Spiders.lean) |
| `five_spider_mod4_family_has_tas_orientation`, `k_spider_oddCore_mod4_five_has_tas_orientation` | **Infinite 5-Spider Family**: every 5-spider $(8 + 4t_0, \dots, 8 + 4t_4)$ admits a TAS orientation via open period-4 block $B_{5/29}$ ($5 \times \frac{5}{29} = \frac{25}{29} < 1$) | **Original** | [`Spiders.lean`](TasTrees/Spiders.lean) |
| `ccn_all_three_spiders_tas`, `three_spider_has_tas_orientation` | **All 3-Spiders Theorem**: every 3-spider $(a, b, c)$ with $a, b, c \ge 1$ admits a TAS orientation | Chen–Clemen–Noel (2026) | [`Spiders.lean`](TasTrees/Spiders.lean) |
| `all_mod4_path_center_half`, `hasPathCenterHalf_of_not_exception` | **Complete 10/10 Mod-4 Path Center-Half Theorem**: every $(a, b)$ path ($a, b \ge 1$) except $\{1,3\}$ and $\{2,3\}$ has an orientation with valid sandwich center coverage $\le 1/2$ | **Original** (50 kernel `RawCert`s + $+4t$ capping) | [`AllMod4Certs.lean`](TasTrees/AllMod4Certs.lean) |
| `dirPath_has_sandwich_endpoint_half`, `oneTurnPathSource_isTAS`, `oneTurnPathSink_isTAS` | Endpoint-half sandwiches on all `dirPath L` ($L \ge 2$) and TAS for all 1-turn paths $P_{a,b}$ ($a, b \ge 2$) | Zhao–Zhou (2025), Chen–Clemen–Noel (2026) | [`PathSandwiches.lean`](TasTrees/PathSandwiches.lean) |
| `ccn_exponential_tas_paths_general`, `ccn_exponential_tas_paths_4m` | Every $n$-edge path ($n \ge 6$) has at least $2^{\lfloor(n-2)/4\rfloor}$ distinct TAS orientations | Chen–Clemen–Noel (2026) | [`PathSandwiches.lean`](TasTrees/PathSandwiches.lean) |
| `exists_openLeftTail`, `IsOpenPathSandwich.capRight`, `IsOpenPathSandwich.capLeft` | Compositional $+4t$ open-block iteration & tail capping for $B_{\text{even}}$ ($\delta_L = 1/4$), $B_{2/11}$ ($\delta_L = 2/11$), and $B_{5/29}$ ($\delta_L = 5/29$) | **Original** | [`PathSandwiches.lean`](TasTrees/PathSandwiches.lean) |
| `IsValidSandwich.isTAS`, `sandwich_slack_conservation`, `IsValidSandwich.isStronglyTASAt_of_vertCov_zero` | Direct real-weighted entropy sandwich theorem (with automatic $P_2$–$P_{1,1}$ pairing), exact slack conservation, and zero-coverage $\Rightarrow$ strongly-TAS theorem | Chen–Clemen–Noel (2026) + **Original** | [`Sandwich.lean`](TasTrees/Sandwich.lean) |
| `isTAS_of_glued_sandwiches`, `isTAS_multiGlue` | Two-branch and $m$-branch hub sandwich gluing ($\sum_i \mathrm{cov}_i(\text{hub}) \le 1 \Rightarrow \text{TAS}$) | **Original** / CCN (2026) | [`Sandwich.lean`](TasTrees/Sandwich.lean), [`Spiders.lean`](TasTrees/Spiders.lean) |
| `RawCert.checkValid_sound`, `RawCert.checkProfile_sound` | Pure-kernel `decide` soundness for rational closed sandwiches and open-interface blocks | **Original** | [`CertChecker.lean`](TasTrees/CertChecker.lean) |
| `caterpillar_has_tas_orientation`, `dirPath_isTAS` | Every caterpillar and every directed path $P_k$ admits a TAS orientation | He–Mani–Nie–Tung–Wei (2025), SSZ / DŚ | [`Caterpillar.lean`](TasTrees/Caterpillar.lean) |
| `tournament_anti_sidorenko_single_even_degree_tree`, `exists_stronglyTASAt_of_all_nonroot_odd`, `isTAS_attachIsoPair` | Single-even-degree trees admit TAS orientations; attaching isomorphic TAS pairs preserves TAS | Fox–Himwich–Mani–Zhou (2024), HMNTW (2025) | [`SingleEvenTree.lean`](TasTrees/SingleEvenTree.lean) |
| `ent_uniform_hom_forest`, `forestEntVal_le_log_homCount`, `attEntVal_pair_le_log_homCount` | Exact forest homomorphism entropy formula & Markov tree-lifting upper bounds | Chen–Clemen–Noel (2026) | [`TreeEntropy.lean`](TasTrees/TreeEntropy.lean) |
| `pathP22_isTAS`, `starDigraph_isTAS_of_diff_le_one`, `pathP12_isTAS`, `pathP13_isTAS` | Elementary zero-spectral Cauchy–Schwarz proof for $P_{2,2}$; balanced/near-balanced stars and small paths | CCN (2026), FHMZ (2024), ZZ (2025) + **Original** | [`SkewCauchy.lean`](TasTrees/SkewCauchy.lean), [`SmallGraphs.lean`](TasTrees/SmallGraphs.lean) |
| `isTAS_iff_tournamenton`, `isTAS_iff_tournamenton_le_half`, `hasTASOrientation_iff_tournamenton`, `isTAS_iff_wHomDensity_le`, `tHomDensity_toTournamenton` | Equivalence of finite `IsTAS` with universal weighted-tournament and measurable $[0,1]^2$ tournamenton bounds $t_D(T) \le 2^{-e(D)} = t_D(W \equiv 1/2)$ | Lovász / Thörnblad limit framework + **Original** | [`Tournamenton.lean`](TasTrees/Tournamenton.lean) |

*Note: Theorems above live in `namespace TasTrees.Digraph` (with discrete entropy lemmas in `namespace TasTrees.Entropy.ProbDist`); see [`TasTrees/Audit.lean`](TasTrees/Audit.lean) for fully qualified names.*

## Proof Architecture

1. **Measure-Theory-Free Finite Shannon Entropy & Markov Tree Lifting (`Entropy.lean`, `Forest.lean`, `TreeEntropy.lean`)**:
   All tree-entropy identities (`ent_uniform_hom_forest`), conditional chain rules, and Markov extensions (`exists_markov_lift_forest`) are developed purely over finite `Finset` probability distributions (`ProbDist`), completely avoiding measure-theoretic overhead in the combinatorial core.
2. **Direct Real-Weighted Entropy Sandwiches, Slack Conservation & Zero-Coverage Duality (`Components.lean`, `Sandwich.lean`, `CertChecker.lean`)**:
   Instead of LP duality or floating-point solvers, a `Sandwich D` stores nonnegative weights on homomorphisms from 17 verified oriented tree building blocks (`CompKind`, including automatic $P_2 \sqcup P_{1,1}$ balancing) and attached isomorphic pairs. We prove exact **Slack Conservation** ($\sum_v \mathrm{vertCov}(v) = \sum_e \mathrm{edgeCov}(e) + W_{\text{unatt}}$), implying $\delta_L + \delta_R = 1$ on open periodic blocks, and prove that `vertCov r = 0` upgrades `IsTAS` directly to `IsStronglyTASAt r`. `RawCert` verifies exact integer-scaled certificates inside Lean's kernel via `decide`.
3. **Period-4 Open Blocks & $+4t$ Tail Capping (`PathSandwiches.lean`, `AllMod4Certs.lean`)**:
   Open period-4 blocks ($B_{\text{even}}$ with denom 4 and inner slack $\delta_L = 1/4$; $B_{2/11}$ with denom 11 and $\delta_L = 2/11$; $B_{5/29}$ with denom 29, interface width $r = 3$, and $\delta_L = 5/29 < 1/5$) absorb large outer slack $\delta_R = 1 - \delta_L$ into a short outer cap while exposing only small inner slack $\delta_L$ toward the hub. Combining $+4t$ induction (`exists_openLeftTail`, `IsOpenPathSandwich.capRight`, `capLeft`) with 50 kernel-checked base `RawCert`s yields the complete 10/10 mod-4 path center-half theorem.
4. **Multi-Branch Hub Gluing & Equal-Pair `oddCore` Reduction (`Spiders.lean`)**:
   Pairs of equal-length legs at a spider's hub form strongly-TAS isomorphic pair gadgets (`spiderEqualPair_exists_stronglyTASAt`), contributing zero hub coverage and reducing any $k$-spider to its `oddCore` of unpaired leg lengths. Iterated hub gluing (`isTAS_multiGlue`) then resolves all 3-spiders, all 4-spiders (handling the $\{1,3\}$ and $\{2,3\}$ path exceptions via caterpillar reductions and small certificates), $(1,2,3,4,5) = (1,2,4) \oplus (3,5)$, and the infinite 5-spider family $(8+4t_0, \dots, 8+4t_4)$ ($5 \times \frac{5}{29} = \frac{25}{29} \le 1$).
5. **Blow-Up Coin-Flip Sampling & Measurable Tournamentons (`Tournamenton.lean`)**:
   For any oriented digraph $D$, independent coin-flip sampling on $N$-fold blow-ups $U \times \mathrm{Fin}\,N$ as $N \to \infty$ lifts `D.IsTAS` to arbitrary weighted tournaments (`WTournament`). Coordinate sampling on `unitInterval` together with step-tournamenton embeddings (`tHomDensity_toTournamenton`) then establishes `D.IsTAS ↔ ∀ T : Tournamenton, tHomDensity D T ≤ (1/2)^{e(D)}`.

## Repository Structure

| File | LOC | Description |
|---|---:|---|
| [`TasTrees.lean`](TasTrees.lean) | 58 | Root umbrella import and library overview |
| [`TasTrees/Basic.lean`](TasTrees/Basic.lean) | 517 | `Digraph`, `IsTournament`, `IsOrientation`, `homDensity`, `IsTAS`, `IsStronglyTASAt` |
| [`TasTrees/SmallGraphs.lean`](TasTrees/SmallGraphs.lean) | 1,180 | Strongly-TAS gluing, `isoPairGadget`, $P_{1,2}$, $P_{1,3}$, $P_2 \sqcup P_{1,1}$, balanced stars |
| [`TasTrees/SkewCauchy.lean`](TasTrees/SkewCauchy.lean) | 245 | Elementary spectral-free Cauchy–Schwarz proof that $P_{2,2}$ is TAS |
| [`TasTrees/Entropy.lean`](TasTrees/Entropy.lean) | 427 | Finite `ProbDist` Shannon entropy, chain rule, conditional distributions, `markovExtend` |
| [`TasTrees/Forest.lean`](TasTrees/Forest.lean) | 303 | `IsForest`, leaf existence (`exists_leaf`), induced subdigraphs, `isoPairGadget` closure |
| [`TasTrees/TreeEntropy.lean`](TasTrees/TreeEntropy.lean) | 1,272 | Exact uniform forest entropy (`ent_uniform_hom_forest`) & Markov tree lifting |
| [`TasTrees/SingleEvenTree.lean`](TasTrees/SingleEvenTree.lean) | 1,044 | Single-even-degree trees (FHMZ Prop. 1.13 & 5.2) & `isTAS_attachIsoPair` (HMNTW Thm. 1.3) |
| [`TasTrees/Caterpillar.lean`](TasTrees/Caterpillar.lean) | 1,055 | Directed paths (`dirPath_isTAS`) and all caterpillars (`caterpillar_has_tas_orientation`) |
| [`TasTrees/Components.lean`](TasTrees/Components.lean) | 362 | Catalog & TAS proofs for all 17 oriented tree building blocks (`CompKind`) |
| [`TasTrees/Sandwich.lean`](TasTrees/Sandwich.lean) | 1,704 | Real-weighted entropy sandwiches, slack conservation, zero-coverage, two-branch gluing |
| [`TasTrees/CertChecker.lean`](TasTrees/CertChecker.lean) | 425 | Pure-kernel `RawCert` checker for closed sandwiches and open-interface blocks |
| [`TasTrees/PathSandwiches.lean`](TasTrees/PathSandwiches.lean) | 2,569 | Endpoint-half `dirPath`, all $P_{a,b}$, exponential TAS paths, period-4 open blocks & capping |
| [`TasTrees/AllMod4Certs.lean`](TasTrees/AllMod4Certs.lean) | 1,453 | 50 kernel-checked `RawCert`s & Complete 10/10 Mod-4 Path Center-Half Theorem |
| [`TasTrees/Spiders.lean`](TasTrees/Spiders.lean) | 2,013 | Multi-branch hub gluing, `oddCore`, 3-spiders, universal 4-spiders, $\le 4$-odd $k$-spiders, 5-spiders |
| [`TasTrees/Tournamenton.lean`](TasTrees/Tournamenton.lean) | 1,588 | Weighted tournaments, step embeddings, and measurable `[0, 1]` tournamenton equivalences |
| [`TasTrees/Audit.lean`](TasTrees/Audit.lean) | 73 | `#print axioms` verification for all 46 headline theorems |
| **Total** | **16,288** | **17 Lean 4 source files — 0 `sorry`, 0 `native_decide`, standard 3 axioms** |

## Building and Auditing

Requires Lean 4 (`v4.36.0`) and Mathlib (`v4.36.0`):

```bash
lake build
lake env lean TasTrees/Audit.lean
```

## License

Licensed under the [Apache License 2.0](LICENSE).
