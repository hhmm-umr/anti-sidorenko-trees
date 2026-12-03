/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TasTrees.Basic
import TasTrees.SmallGraphs
import TasTrees.SkewCauchy
import TasTrees.Entropy
import TasTrees.Forest
import TasTrees.TreeEntropy
import TasTrees.SingleEvenTree
import TasTrees.Caterpillar
import TasTrees.Components
import TasTrees.Sandwich
import TasTrees.CertChecker
import TasTrees.PathSandwiches
import TasTrees.AllMod4Certs
import TasTrees.Spiders
import TasTrees.Tournamenton

/-!
# Tournament Anti-Sidorenko Trees — Lean 4 Formalization Library

This library provides a self-contained, zero-`sorry`, zero-`native_decide`, standard-3-axioms
(`[propext, Classical.choice, Quot.sound]`) Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization
of **Tournament Anti-Sidorenko (TAS) Trees and Digraphs**, covering both the classical 2024–2026
literature and new structural, spider-tree, and limit-object breakthroughs:

- **Universal 4-Spider & `≤ 4`-Odd `k`-Spider Theorems**
  (`TasTrees.Digraph.universal_four_spider_tas`,
  `TasTrees.Digraph.k_spider_le_four_odd_has_tas_orientation`): every 4-spider `(a, b, c, d)` and
  more generally every `k`-spider with at most `4` odd-multiplicity leg lengths admits a TAS
  orientation, together with Chen–Clemen–Noel's **All 3-Spiders Theorem**
  (`TasTrees.Digraph.ccn_all_three_spiders_tas`).
- **5-Spider Breakthroughs** (`TasTrees.Digraph.five_spider_1_2_3_4_5_has_tas_orientation`,
  `TasTrees.Digraph.five_spider_mod4_family_has_tas_orientation`): TAS orientations for the
  smallest all-distinct 5-spider `(1, 2, 3, 4, 5)` and for the infinite 5-parameter mod-4 family
  `(8 + 4 t₀, 8 + 4 t₁, 8 + 4 t₂, 8 + 4 t₃, 8 + 4 t₄)` via the period-4 open block `B_{5/29}`
  (`5 × 5/29 = 25/29 < 1`).
- **Complete 10/10 Mod-4 Path Center-Half Theorem, All 1-Turn Paths `P_{a,b}` & Exponential
  TAS Path Families** (`TasTrees.Digraph.all_mod4_path_center_half`,
  `TasTrees.Digraph.oneTurnPathSource_isTAS`, `TasTrees.Digraph.oneTurnPathSink_isTAS`,
  `TasTrees.Digraph.ccn_exponential_tas_paths_general`).
- **Direct Real-Weighted Entropy Sandwich Theory, Slack Conservation, Zero-Coverage Obstruction &
  Pure-Kernel Certificate Checker** (`TasTrees.Digraph.IsValidSandwich.isTAS`,
  `TasTrees.Digraph.sandwich_slack_conservation`,
  `TasTrees.Digraph.IsValidSandwich.isStronglyTASAt_of_vertCov_zero`,
  `TasTrees.Digraph.isTAS_of_glued_sandwiches`, `TasTrees.Digraph.RawCert.checkValid_sound`,
  `TasTrees.Digraph.RawCert.checkProfile_sound`).
- **Caterpillars, Directed Paths, Single-Even-Degree Trees, Balanced Stars & Elementary `P_{2,2}`**
  (`TasTrees.Digraph.caterpillar_has_tas_orientation`, `TasTrees.Digraph.dirPath_isTAS`,
  `TasTrees.Digraph.tournament_anti_sidorenko_single_even_degree_tree`,
  `TasTrees.Digraph.isTAS_attachIsoPair`, `TasTrees.Digraph.starDigraph_isTAS_of_diff_le_one`,
  `TasTrees.Digraph.pathP22_isTAS`).
- **Weighted Tournaments & Measurable Tournamentons on `[0, 1]`**
  (`TasTrees.Digraph.isTAS_iff_wHomDensity_le`, `TasTrees.Digraph.tHomDensity_toTournamenton`,
  `TasTrees.Digraph.isTAS_iff_tournamenton`, `TasTrees.Digraph.hasTASOrientation_iff_tournamenton`).
-/
