/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TasTrees

/-!
# Axiom Audit for the `TasTrees` Formalization Library

Running `lake env lean TasTrees/Audit.lean` verifies that every headline theorem in this
library depends ONLY on Lean's standard three axioms `[propext, Classical.choice, Quot.sound]`,
with zero `sorryAx` and zero `Lean.ofReduceBool` / `native_decide`.
-/

-- Core TAS definitions, gadgets, small paths, stars, and elementary Cauchy–Schwarz P_{2,2}
#print axioms TasTrees.Digraph.isTAS_disjointUnion
#print axioms TasTrees.Digraph.IsStronglyTASAt.isTAS
#print axioms TasTrees.Digraph.stronglyTAS_glue_isTAS
#print axioms TasTrees.Digraph.isoPairGadget_isStronglyTASAt
#print axioms TasTrees.Digraph.pathP12_isTAS
#print axioms TasTrees.Digraph.pathP13_isTAS
#print axioms TasTrees.Digraph.pathP2_disjointUnion_pathP11Snk_isTAS
#print axioms TasTrees.Digraph.starDigraph_balanced_isStronglyTASAt
#print axioms TasTrees.Digraph.starDigraph_isTAS_of_diff_le_one
#print axioms TasTrees.Digraph.pathP22_isTAS

-- Discrete Shannon entropy, finite oriented forests, and tree-entropy Markov lifting
#print axioms TasTrees.Entropy.ProbDist.ent_le_log_card
#print axioms TasTrees.Entropy.ProbDist.ent_prod_chain
#print axioms TasTrees.Entropy.ProbDist.ent_markovExtend
#print axioms TasTrees.Digraph.IsForest.exists_leaf
#print axioms TasTrees.Digraph.ent_uniform_hom_forest
#print axioms TasTrees.Digraph.forestEntVal_le_log_homCount
#print axioms TasTrees.Digraph.attEntVal_pair_le_log_homCount

-- Single-even-degree trees (FHMZ), isomorphic pair pruning, directed paths, and caterpillars (HMNTW)
#print axioms TasTrees.Digraph.exists_stronglyTASAt_of_all_nonroot_odd
#print axioms TasTrees.Digraph.tournament_anti_sidorenko_single_even_degree_tree
#print axioms TasTrees.Digraph.isTAS_attachIsoPair
#print axioms TasTrees.Digraph.dirPath_isTAS
#print axioms TasTrees.Digraph.caterpillar_has_tas_orientation

-- Verified building blocks, real-weighted entropy sandwich, slack conservation, zero-coverage, and kernel cert checker
#print axioms TasTrees.Digraph.CompKind.isTAS_of_ne_p11
#print axioms TasTrees.Digraph.sandwich_slack_conservation
#print axioms TasTrees.Digraph.sandwich_entropy_bound
#print axioms TasTrees.Digraph.IsValidSandwich.isTAS
#print axioms TasTrees.Digraph.IsValidSandwich.isStronglyTASAt_of_vertCov_zero
#print axioms TasTrees.Digraph.isTAS_of_glued_sandwiches
#print axioms TasTrees.Digraph.RawCert.checkValid_sound
#print axioms TasTrees.Digraph.RawCert.checkProfile_sound

-- Path sandwiches, all 1-turn paths P_{a,b}, exponential TAS path families, open blocks, and 10/10 mod-4 center-half
#print axioms TasTrees.Digraph.dirPath_has_sandwich_endpoint_half
#print axioms TasTrees.Digraph.oneTurnPathSource_isTAS
#print axioms TasTrees.Digraph.oneTurnPathSink_isTAS
#print axioms TasTrees.Digraph.ccn_exponential_tas_paths_general
#print axioms TasTrees.Digraph.exists_openLeftTail
#print axioms TasTrees.Digraph.all_mod4_path_center_half

-- Multi-branch hub gluing, all 3-spiders, universal 4-spiders, <=4-odd k-spiders, and 5-spider breakthroughs
#print axioms TasTrees.Digraph.isTAS_multiGlue
#print axioms TasTrees.Digraph.ccn_all_three_spiders_tas
#print axioms TasTrees.Digraph.universal_four_spider_tas
#print axioms TasTrees.Digraph.k_spider_le_four_odd_has_tas_orientation
#print axioms TasTrees.Digraph.five_spider_1_2_3_4_5_has_tas_orientation
#print axioms TasTrees.Digraph.five_spider_mod4_family_has_tas_orientation

-- Weighted tournaments and measurable tournamenton limit equivalences
#print axioms TasTrees.Digraph.isTAS_iff_wHomDensity_le
#print axioms TasTrees.Digraph.tHomDensity_toTournamenton
#print axioms TasTrees.Digraph.isTAS_iff_tournamenton
#print axioms TasTrees.Digraph.hasTASOrientation_iff_tournamenton
