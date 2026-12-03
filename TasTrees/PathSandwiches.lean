/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TasTrees.CertChecker

/-!
# Path Sandwiches, All 1-Turn Paths, Exponential TAS Families, and Period-4 Open Blocks

This module develops the path-sandwich theory and periodic open-block machinery:

1. **General Oriented Paths (`pathGraph`, `pathDigraph`) & Depth-Map Acyclicity**:
   Every `pathDigraph n dirs` is a finite oriented forest orienting the tree `pathGraph n`.
2. **Endpoint-Half Sandwiches on All Directed Paths `dirPath L` (`L ≥ 2`)**:
   Using a denominator-10 doubly-half certificate on `dirPath 4` (`vertCov 0 = 1/2` and
   `vertCov 4 = 1/2`) together with pure-kernel certificates for `L = 2, 3, 5`, we prove by
   `+4` induction that every `dirPath L` (`L ≥ 2`) admits a valid sandwich with endpoint
   coverage `≤ 1/2`.
3. **All 1-Turn Paths `P_{a,b}` (`a, b ≥ 2`) Are TAS**:
   Gluing two endpoint-half directed paths at their roots proves that both 1-turn path
   orientations (`oneTurnPathSource a b` and `oneTurnPathSink a b`) are TAS for all `a, b ≥ 2`.
4. **Chen–Clemen–Noel Exponential Family of TAS Paths**:
   Concatenating arbitrary sign sequences of length-4 directed blocks yields `2^m` distinct
   TAS orientations of `pathGraph (4 * m)` (and `≥ 2 ^ ((n - 2) / 4)` distinct TAS orientations
   of `pathGraph n` for every `n ≥ 6`).
5. **Period-4 Open Blocks (`B_even`, `B_{2/11}`, `B_{5/29}`), `+4t` Iteration & Tail Capping**:
   Kernel-verified open blocks and caps, general `+4t` iteration `exists_openLeftTail` (and its
   arc-reversed dual `exists_openLeftTail_rev`), and compositional right/left path capping
   theorems (`IsOpenPathSandwich.capRight`, `IsOpenPathSandwich.capLeft`) powering the complete
   10/10 mod-4 path theorem and infinite 5-spider theorem.
-/

open Finset

namespace TasTrees
namespace Digraph

/-! ### Section 1: Depth-Map Acyclicity, `pathGraph`, and `pathDigraph` -/

/-- General tree/forest acyclicity criterion via a depth function `depth : V → ℕ`:
if adjacent vertices never have equal depth and every vertex has at most one neighbor of
strictly smaller depth, then `G` is acyclic. -/
theorem isAcyclic_of_depthMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (depth : V → ℕ)
    (hadj_ne : ∀ u v, G.Adj u v → depth u ≠ depth v)
    (hparent_uniq : ∀ x y₁ y₂, G.Adj x y₁ → G.Adj x y₂ →
      depth y₁ < depth x → depth y₂ < depth x → y₁ = y₂) :
    G.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  have hsupp_ne : c.support.toFinset.Nonempty :=
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset depth hsupp_ne
  have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
  let c' := c.rotate m hm_supp
  have hc' : c'.IsCycle := hc.rotate hm_supp
  have hc'_len : 3 ≤ c'.length := hc'.three_le_length
  cases hc'eq : c' with
  | nil => rw [hc'eq] at hc'_len; simp at hc'_len
  | cons hadj1 rest =>
    rename_i w1
    have hw1_in : w1 ∈ c.support := by
      have : w1 ∈ c'.support := by rw [hc'eq]; simp
      exact (SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp this
    have hw1_lt : depth w1 < depth m :=
      lt_of_le_of_ne (hm_max w1 (List.mem_toFinset.mpr hw1_in)) (hadj_ne m w1 hadj1).symm
    cases hrev : c'.reverse with
    | nil =>
      have : c'.reverse.length = c'.length := SimpleGraph.Walk.length_reverse c'
      rw [hrev] at this; simp at this; omega
    | cons hadj2 rest2 =>
      rename_i w2
      have hw2_in : w2 ∈ c.support := by
        have : w2 ∈ c'.reverse.support := by rw [hrev]; simp
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact (SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp this
      have hw2_lt : depth w2 < depth m :=
        lt_of_le_of_ne (hm_max w2 (List.mem_toFinset.mpr hw2_in)) (hadj_ne m w2 hadj2).symm
      have hw12 : w1 = w2 := hparent_uniq m w1 w2 hadj1 hadj2 hw1_lt hw2_lt
      have hnd : c'.edges.Nodup := hc'.edges_nodup
      have hfirst : c'.edges.head? = some s(m, w1) := by rw [hc'eq]; rfl
      have hlast : c'.edges.getLast? = some s(w2, m) := by
        have h1 : c'.reverse.edges = c'.edges.reverse := SimpleGraph.Walk.edges_reverse c'
        have h2 : c'.reverse.edges.head? = some s(m, w2) := by rw [hrev]; rfl
        rw [h1, List.head?_reverse] at h2
        rw [h2, Sym2.eq_swap]
      have hlen_e : 2 ≤ c'.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
      cases hedg : c'.edges with
      | nil => rw [hedg] at hlen_e; simp at hlen_e
      | cons e0 etail =>
        cases etail with
        | nil => rw [hedg] at hlen_e; simp at hlen_e
        | cons e1 erest =>
          rw [hedg] at hfirst hlast hnd
          simp only [List.head?_cons, Option.some.injEq] at hfirst
          rw [List.getLast?_cons_cons] at hlast
          have hmem_tail : s(w2, m) ∈ e1 :: erest := List.mem_of_getLast? hlast
          have heq_edges : e0 = s(w2, m) := by rw [hfirst, hw12, Sym2.eq_swap]
          rw [List.nodup_cons] at hnd
          exact hnd.1 (heq_edges ▸ hmem_tail)

/-- The undirected path graph `P_n` on `Fin (n + 1)` with `n` edges `{i, i + 1}`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v := v.1 = u.1 + 1 ∨ u.1 = v.1 + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1))

theorem pathGraph_isAcyclic (n : ℕ) : (pathGraph n).IsAcyclic :=
  isAcyclic_of_depthMap (pathGraph n) (fun u => u.1)
    (fun _ _ h => by dsimp [pathGraph] at h; omega)
    (fun _ _ _ h1 h2 _ _ => by
      dsimp [pathGraph] at h1 h2
      ext; omega)

theorem pathGraph_connected (n : ℕ) : (pathGraph n).Connected where
  preconnected := by
    have hreach0 : ∀ k (hk : k ≤ n), (pathGraph n).Reachable ⟨0, Nat.zero_lt_succ n⟩ ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
    intro u v
    exact (hreach0 u.1 (Nat.le_of_lt_succ u.2)).symm.trans (hreach0 v.1 (Nat.le_of_lt_succ v.2))
  nonempty := ⟨⟨0, Nat.zero_lt_succ n⟩⟩

theorem pathGraph_isTree (n : ℕ) : (pathGraph n).IsTree :=
  ⟨pathGraph_connected n, pathGraph_isAcyclic n⟩

/-- Oriented path on `Fin (n + 1)` determined by edge direction list `dirs`:
for `0 ≤ i < n`, edge `i` is oriented `i → i + 1` if `dirs.getD i false = true`
and `i + 1 → i` if `dirs.getD i false = false`. -/
def pathDigraph (n : ℕ) (dirs : List Bool) : Digraph (Fin (n + 1)) where
  Adj u v := (v.1 = u.1 + 1 ∧ dirs.getD u.1 false = true) ∨
             (u.1 = v.1 + 1 ∧ dirs.getD v.1 false = false)
  loopless _ h := by omega

instance (n : ℕ) (dirs : List Bool) : DecidableRel (pathDigraph n dirs).Adj :=
  fun u v => inferInstanceAs (Decidable
    ((v.1 = u.1 + 1 ∧ dirs.getD u.1 false = true) ∨ (u.1 = v.1 + 1 ∧ dirs.getD v.1 false = false)))

lemma pathDigraph_isOriented (n : ℕ) (dirs : List Bool) : (pathDigraph n dirs).IsOriented := by
  intro u v huv hvu
  dsimp [pathDigraph] at huv hvu
  rcases huv with ⟨h1, hb1⟩ | ⟨h1, hb1⟩ <;> rcases hvu with ⟨h2, hb2⟩ | ⟨h2, hb2⟩
  · omega
  · exact Bool.noConfusion (hb1.symm.trans hb2)
  · exact Bool.noConfusion (hb1.symm.trans hb2)
  · omega

theorem pathDigraph_isOrientation (n : ℕ) (dirs : List Bool) :
    (pathDigraph n dirs).IsOrientation (pathGraph n) := by
  refine ⟨pathDigraph_isOriented n dirs, fun u v => ?_⟩
  dsimp [pathGraph, pathDigraph]
  constructor
  · rintro (h | h)
    · cases hb : dirs.getD u.1 false
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
      · exact Or.inl (Or.inl ⟨h, rfl⟩)
    · cases hb : dirs.getD v.1 false
      · exact Or.inl (Or.inr ⟨h, rfl⟩)
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h

theorem pathDigraph_isForest (n : ℕ) (dirs : List Bool) : (pathDigraph n dirs).IsForest := by
  refine ⟨pathDigraph_isOriented n dirs, ?_⟩
  refine isAcyclic_of_depthMap _ (fun u => u.1) (fun u v h => ?_) (fun x y₁ y₂ h1 h2 _ _ => ?_)
  · dsimp [underlying, pathDigraph] at h; omega
  · dsimp [underlying, pathDigraph] at h1 h2; ext; omega

theorem dirPath_isForest (k : ℕ) : (dirPath k).IsForest := by
  refine ⟨fun u v h1 h2 => by dsimp [dirPath] at h1 h2; omega, ?_⟩
  refine isAcyclic_of_depthMap _ (fun u => u.1) (fun u v h => ?_) (fun x y₁ y₂ h1 h2 _ _ => ?_)
  · dsimp [underlying, dirPath] at h; omega
  · dsimp [underlying, dirPath] at h1 h2; ext; omega

theorem dirPath_reverse_isForest (k : ℕ) : (dirPath k).reverse.IsForest := by
  refine ⟨fun u v h1 h2 => by dsimp [reverse, dirPath] at h1 h2; omega, ?_⟩
  refine isAcyclic_of_depthMap _ (fun u => u.1) (fun u v h => ?_) (fun x y₁ y₂ h1 h2 _ _ => ?_)
  · dsimp [underlying, reverse, dirPath] at h; omega
  · dsimp [underlying, reverse, dirPath] at h1 h2; ext; omega

lemma getD_replicate_true (n i : ℕ) (hi : i < n) :
    (List.replicate n true).getD i false = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  simp

lemma getD_replicate_false (n i : ℕ) (hi : i < n) :
    (List.replicate n false).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  simp

private lemma digraph_eq_of_adj_iff {V : Type*} {D₁ D₂ : Digraph V}
    (h : ∀ u v, D₁.Adj u v ↔ D₂.Adj u v) : D₁ = D₂ := by
  cases D₁; cases D₂; congr; funext u v; exact propext (h u v)

/-- Direct projection-free form of `IsValidSandwich.edge_eq_one` avoiding higher-order pair unification. -/
lemma IsValidSandwich.edgeCov_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {S : Sandwich D}
    (hS : IsValidSandwich D S) {u v : V} (hadj : D.Adj u v) :
    S.edgeCov u v = 1 :=
  hS.edge_eq_one (u, v) ((mem_arcFinset D (u, v)).mpr hadj)

/-- Non-dependent wrapper around `Sandwich.edgeCov_map_apply` avoiding motive abstraction issues. -/
lemma edgeCov_map_eq_of_eq {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : V₁ → V₂) (hφ : D₁.IsHom D₂ φ) (hinj : Function.Injective φ)
    (S : Sandwich D₁) {u v : V₂} {u₀ v₀ : V₁} (hu : φ u₀ = u) (hv : φ v₀ = v) :
    (S.map φ hφ).edgeCov u v = S.edgeCov u₀ v₀ := by
  rw [← hu, ← hv, Sandwich.edgeCov_map_apply φ hφ hinj]

/-- Non-dependent wrapper around `Sandwich.vertCov_map_apply` avoiding motive abstraction issues. -/
lemma vertCov_map_eq_of_eq {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : V₁ → V₂) (hφ : D₁.IsHom D₂ φ) (hinj : Function.Injective φ)
    (S : Sandwich D₁) {x : V₂} {x₀ : V₁} (hx : φ x₀ = x) :
    (S.map φ hφ).vertCov x = S.vertCov x₀ := by
  rw [← hx, Sandwich.vertCov_map_apply φ hφ hinj]

/-! ### Pure-Bool Bridge from `RawCert` to `dirPath` and `pathDigraph` -/

def checkCertIsDirPath (c : RawCert) (k : ℕ) : Bool :=
  decide (c.n = k + 1) &&
  decide (c.arcs = (List.range k).map (fun i => (i, i + 1)))

def checkCertIsPath (c : RawCert) (L : ℕ) (dirs : List Bool) : Bool :=
  decide (c.n = L + 1) &&
  decide (c.arcs = (List.range L).map (fun i => if dirs.getD i false then (i, i + 1) else (i + 1, i)))

lemma checkCertIsDirPath_props {c : RawCert} {k : ℕ} (h : checkCertIsDirPath c k = true) :
    ∃ hn : c.n = k + 1,
      c.arcs.length = k ∧
      (∀ j < k, c.arcs.getD j (0, 0) = (j, j + 1)) ∧
      c.digraph.IsHom (dirPath k) (finCongr hn) := by
  simp only [checkCertIsDirPath, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hn, harcs⟩
  refine ⟨hn, by simp [harcs], ?_, ?_⟩
  · intro j hj
    rw [harcs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  · intro u v huv
    have hmem : (u.1, v.1) ∈ (List.range k).map (fun i => (i, i + 1)) := by
      rw [← harcs]; exact huv.2
    rw [List.mem_map] at hmem
    rcases hmem with ⟨i, _, hi⟩
    simp only [Prod.mk.injEq] at hi
    dsimp [dirPath]
    omega

lemma checkCertIsPath_props {c : RawCert} {L : ℕ} {dirs : List Bool}
    (h : checkCertIsPath c L dirs = true) :
    ∃ hn : c.n = L + 1,
      c.arcs.length = L ∧
      (∀ j < L, c.arcs.getD j (0, 0) = if dirs.getD j false then (j, j + 1) else (j + 1, j)) ∧
      c.digraph.IsHom (pathDigraph L dirs) (finCongr hn) := by
  simp only [checkCertIsPath, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hn, harcs⟩
  refine ⟨hn, by simp [harcs], ?_, ?_⟩
  · intro j hj
    rw [harcs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  · intro u v huv
    have hmem : (u.1, v.1) ∈ (List.range L).map (fun i => if dirs.getD i false then (i, i + 1) else (i + 1, i)) := by
      rw [← harcs]; exact huv.2
    rw [List.mem_map] at hmem
    rcases hmem with ⟨i, _, hi⟩
    dsimp [pathDigraph]
    cases hb : dirs.getD i false
    · rw [hb] at hi; simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hi
      rcases hi with ⟨hu, hv⟩; subst hv
      exact Or.inr ⟨hu.symm, hb⟩
    · rw [hb] at hi; simp only [↓reduceIte, Prod.mk.injEq] at hi
      rcases hi with ⟨hu, hv⟩; subst hu
      exact Or.inl ⟨hv.symm, hb⟩

/-- Lift `RawCert.checkProfile` directly onto `dirPath k`. -/
lemma dirPath_of_checkProfile {c : RawCert} {k : ℕ} {ep vp : List ℕ}
    (hc : checkCertIsDirPath c k = true)
    (hp : c.checkProfile ep vp 0 = true) :
    ∃ S : Sandwich (dirPath k),
      (∀ j : ℕ, (hj : j < k) →
        S.edgeCov ⟨j, by omega⟩ ⟨j + 1, by omega⟩ = (ep.getD j 0 : ℝ) / (c.denom : ℝ)) ∧
      (∀ x : Fin (k + 1),
        S.vertCov x ≤ (vp.getD x.1 0 : ℝ) / (c.denom : ℝ)) ∧
      S.p11Balanced := by
  obtain ⟨hn, hlen_a, harc, hhom⟩ := checkCertIsDirPath_props hc
  obtain ⟨S₀, hedge, hvert, hbal⟩ := RawCert.checkProfile_sound c ep vp 0 hp
  let e : Fin c.n ≃ Fin (k + 1) := finCongr hn
  refine ⟨S₀.map e hhom, ?_, ?_, ?_⟩
  · intro j hj
    rw [edgeCov_map_eq_of_eq e hhom e.injective S₀ (u₀ := ⟨j, by omega⟩) (v₀ := ⟨j + 1, by omega⟩)
          (by ext; simp [e]) (by ext; simp [e])]
    have hget := harc j hj
    have he0 := hedge j (by omega) (by rw [hget]; omega) (by rw [hget]; omega)
    have hp1 : (⟨(c.arcs.getD j (0, 0)).1, by rw [hget]; omega⟩ : Fin c.n) = ⟨j, by omega⟩ := by
      ext; dsimp only; rw [hget]
    have hp2 : (⟨(c.arcs.getD j (0, 0)).2, by rw [hget]; omega⟩ : Fin c.n) = ⟨j + 1, by omega⟩ := by
      ext; dsimp only; rw [hget]
    rw [hp1, hp2] at he0
    exact he0
  · intro x
    rw [vertCov_map_eq_of_eq e hhom e.injective S₀ (x₀ := ⟨x.1, by omega⟩) (by ext; rfl)]
    exact hvert ⟨x.1, by omega⟩
  · unfold Sandwich.p11Balanced
    simp only [Sandwich.kindWeight_map]
    simp only [Nat.cast_zero, zero_div, add_zero] at hbal
    exact hbal

/-! ### Raw Certificates for `PathSandwiches` -/

private def cert_dirPath_4_sym : RawCert where
  n := 5
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4)]
  denom := 10
  unatt := []
  pairs := [
    ⟨.P2, 2, 3, [0, 1, 2], [2, 3, 4], 2⟩,
    ⟨.P11_snk, 0, 3, [2, 1, 1], [4, 3, 3], 1⟩,
    ⟨.P11_src, 0, 1, [0, 1, 1], [2, 3, 3], 1⟩,
    ⟨.P12_a, 3, 1, [1, 2, 1, 0], [3, 4, 3, 2], 1⟩,
    ⟨.P12_b, 1, 1, [1, 0, 1, 2], [3, 2, 3, 4], 1⟩
  ]

private def cert_dirPath_2 : RawCert where
  n := 3
  arcs := [(0, 1), (1, 2)]
  denom := 2
  unatt := [⟨.P22_b, [2, 1, 0, 1, 2], 1⟩]
  pairs := []

private def cert_dirPath_3 : RawCert where
  n := 4
  arcs := [(0, 1), (1, 2), (2, 3)]
  denom := 16
  unatt := [⟨.P12_a, [2, 3, 2, 1], 2⟩, ⟨.P12_b, [1, 0, 1, 2], 1⟩, ⟨.P12_b, [2, 1, 2, 3], 1⟩, ⟨.S22, [2, 1, 1, 3, 3], 2⟩]
  pairs := [
    ⟨.P1, 0, 1, [0, 1], [2, 3], 7⟩
  ]

private def cert_dirPath_5 : RawCert where
  n := 6
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
  denom := 64
  unatt := [⟨.P11_src, [0, 1, 1], 9⟩, ⟨.P11_src, [4, 5, 5], 23⟩]
  pairs := [
    ⟨.P0, 0, 4, [3], [5], 5⟩,
    ⟨.P2, 0, 1, [0, 1, 2], [2, 3, 4], 13⟩,
    ⟨.P2, 1, 3, [1, 2, 3], [3, 4, 5], 3⟩,
    ⟨.P22_b, 0, 3, [2, 1, 0, 1, 2], [4, 3, 2, 3, 4], 10⟩,
    ⟨.S22, 1, 2, [2, 1, 1, 3, 3], [4, 3, 3, 5, 5], 5⟩
  ]

private def cert_B_even : RawCert where
  n := 6
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
  denom := 16
  unatt := []
  pairs := [
    ⟨.P0, 0, 4, [3], [5], 1⟩,
    ⟨.P2, 0, 1, [0, 1, 2], [2, 3, 4], 3⟩,
    ⟨.P11_snk, 0, 3, [2, 1, 1], [4, 3, 3], 1⟩,
    ⟨.P11_src, 0, 3, [2, 3, 3], [4, 5, 5], 2⟩,
    ⟨.P12_b, 0, 3, [2, 1, 2, 3], [4, 3, 4, 5], 1⟩,
    ⟨.P22_b, 2, 2, [3, 2, 1, 2, 3], [5, 4, 3, 4, 5], 1⟩,
    ⟨.S12, 1, 1, [1, 0, 2, 2], [3, 2, 4, 4], 1⟩
  ]

private def cert_C_even : RawCert where
  n := 5
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4)]
  denom := 16
  unatt := [⟨.P22_b, [4, 3, 2, 3, 4], 4⟩]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 1⟩,
    ⟨.P0, 0, 2, [1], [3], 2⟩,
    ⟨.P2, 0, 1, [0, 1, 2], [2, 3, 4], 2⟩,
    ⟨.P11_src, 0, 2, [1, 2, 2], [3, 4, 4], 2⟩,
    ⟨.P22_b, 2, 1, [2, 1, 0, 1, 2], [4, 3, 2, 3, 4], 1⟩
  ]

private def cert_B_2_11 : RawCert where
  n := 6
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
  denom := 22
  unatt := []
  pairs := [
    ⟨.P0, 0, 4, [3], [5], 3⟩,
    ⟨.P1, 0, 3, [2, 3], [4, 5], 2⟩,
    ⟨.P2, 1, 3, [1, 2, 3], [3, 4, 5], 1⟩,
    ⟨.P11_src, 0, 3, [2, 3, 3], [4, 5, 5], 1⟩,
    ⟨.P22_b, 2, 2, [3, 2, 1, 2, 3], [5, 4, 3, 4, 5], 3⟩,
    ⟨.S12, 1, 1, [1, 0, 2, 2], [3, 2, 4, 4], 4⟩
  ]

private def cert_C_2_11 : RawCert where
  n := 6
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
  denom := 11
  unatt := [⟨.P11_src, [4, 5, 5], 2⟩]
  pairs := [
    ⟨.P0, 0, 3, [2], [4], 1⟩,
    ⟨.P0, 0, 4, [3], [5], 2⟩,
    ⟨.P1, 0, 3, [2, 3], [4, 5], 1⟩,
    ⟨.P2, 0, 1, [0, 1, 2], [2, 3, 4], 1⟩,
    ⟨.P22_b, 2, 2, [3, 2, 1, 2, 3], [5, 4, 3, 4, 5], 2⟩,
    ⟨.S12, 1, 1, [1, 0, 2, 2], [3, 2, 4, 4], 1⟩
  ]

private def cert_B_5_29 : RawCert where
  n := 8
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
  denom := 29
  unatt := []
  pairs := [
    ⟨.P0, 0, 5, [4], [6], 1⟩,
    ⟨.P0, 0, 6, [5], [7], 4⟩,
    ⟨.P2, 0, 1, [0, 1, 2], [2, 3, 4], 1⟩,
    ⟨.P2, 1, 2, [0, 1, 2], [2, 3, 4], 1⟩,
    ⟨.P11_src, 0, 5, [4, 5, 5], [6, 7, 7], 2⟩,
    ⟨.P22_b, 2, 4, [5, 4, 3, 4, 5], [7, 6, 5, 6, 7], 5⟩,
    ⟨.S12, 1, 3, [3, 2, 4, 4], [5, 4, 6, 6], 4⟩
  ]

private def cert_C_5_29 : RawCert where
  n := 8
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
  denom := 29
  unatt := [⟨.P11_src, [6, 7, 7], 4⟩, ⟨.P22_b, [7, 6, 5, 6, 7], 1⟩]
  pairs := [
    ⟨.P0, 0, 6, [5], [7], 4⟩,
    ⟨.P1, 0, 5, [4, 5], [6, 7], 5⟩,
    ⟨.P2, 0, 1, [0, 1, 2], [2, 3, 4], 1⟩,
    ⟨.P2, 1, 2, [0, 1, 2], [2, 3, 4], 1⟩,
    ⟨.P22_b, 2, 4, [5, 4, 3, 4, 5], [7, 6, 5, 6, 7], 5⟩,
    ⟨.S12, 1, 3, [3, 2, 4, 4], [5, 4, 6, 6], 4⟩
  ]

/-! ### Section 2: `dirPath L` (`L ≥ 2`) Endpoint-Half, All 1-Turn Paths, and CCN Exponential Family -/

/-- **Doubly-Half Sandwich on `dirPath 4`**:
`dirPath 4` admits a valid sandwich with `vertCov 0 ≤ 1 / 2` AND `vertCov 4 ≤ 1 / 2`. -/
theorem dirPath4_has_both_endpoints_half :
    ∃ S : Sandwich (dirPath 4),
      IsValidSandwich (dirPath 4) S ∧
      S.vertCov 0 ≤ 1 / 2 ∧
      S.vertCov ⟨4, by decide⟩ ≤ 1 / 2 := by
  obtain ⟨S, hedge, hvert, hbal⟩ := dirPath_of_checkProfile
    (c := cert_dirPath_4_sym) (k := 4) (ep := [10, 10, 10, 10]) (vp := [5, 10, 10, 10, 5])
    (by decide) (by decide)
  have hden : (cert_dirPath_4_sym.denom : ℝ) = 10 := by rfl
  have hep : ∀ j < 4, ([10, 10, 10, 10].getD j 0 : ℕ) = 10 := fun j hj => by
    interval_cases j <;> rfl
  have hvp_le : ∀ i < 5, ([5, 10, 10, 10, 5].getD i 0 : ℕ) ≤ 10 := fun i hi => by
    interval_cases i <;> decide
  refine ⟨S, ⟨?_, ?_, hbal⟩, ?_, ?_⟩
  · rintro ⟨u, v⟩ he_mem
    dsimp only
    have hadj : v.1 = u.1 + 1 := (mem_arcFinset _ _).mp he_mem
    have hu_lt : u.1 < 4 := by omega
    have hv_eq : v = ⟨u.1 + 1, by omega⟩ := Fin.ext hadj
    rw [hv_eq, hedge u.1 hu_lt, hep u.1 hu_lt, hden]; norm_num
  · intro x
    have hvx := hvert x
    rw [hden] at hvx
    have hleR : (([5, 10, 10, 10, 5].getD x.1 0 : ℕ) : ℝ) ≤ 10 := by
      exact_mod_cast hvp_le x.1 x.2
    linarith
  · have hv0 := hvert 0
    have h0 : ([5, 10, 10, 10, 5].getD (0 : Fin 5).1 0 : ℕ) = 5 := rfl
    rw [h0, hden] at hv0; norm_num at hv0; exact hv0
  · have hv4 := hvert ⟨4, by decide⟩
    have h4 : ([5, 10, 10, 10, 5].getD 4 0 : ℕ) = 5 := rfl
    rw [h4, hden] at hv4; norm_num at hv4; exact hv4

private lemma dirPath_cert_endpoint_half {c : RawCert} {k : ℕ}
    (hc : checkCertIsDirPath c k = true)
    (hv : c.checkValid 0 (c.denom / 2) = true)
    (heven : c.denom % 2 = 0) :
    ∃ S : Sandwich (dirPath k), IsValidSandwich (dirPath k) S ∧ S.vertCov 0 ≤ 1 / 2 := by
  obtain ⟨hn, hlen_a, harc, hhom⟩ := checkCertIsDirPath_props hc
  obtain ⟨S₀, hval, hroot⟩ := RawCert.checkValid_sound c 0 (c.denom / 2) hv (by omega)
  let e : Fin c.n ≃ Fin (k + 1) := finCongr hn
  refine ⟨S₀.map e hhom, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ he_mem
    dsimp only
    have hadj : v.1 = u.1 + 1 := (mem_arcFinset _ _).mp he_mem
    have hu_lt : u.1 < k := by omega
    rw [edgeCov_map_eq_of_eq e hhom e.injective S₀ (u₀ := ⟨u.1, by omega⟩) (v₀ := ⟨u.1 + 1, by omega⟩)
          (by ext; rfl) (by ext; dsimp [e]; omega)]
    refine hval.edgeCov_eq_one ?_
    dsimp [RawCert.digraph]
    refine ⟨by omega, ?_⟩
    have hget := harc u.1 hu_lt
    have hlen : u.1 < c.arcs.length := by omega
    rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem hlen
  · intro x
    rw [vertCov_map_eq_of_eq e hhom e.injective S₀ (x₀ := ⟨x.1, by omega⟩) (by ext; rfl)]
    exact hval.vert_le_one _
  · unfold Sandwich.p11Balanced
    simp only [Sandwich.kindWeight_map]; exact hval.p11_bal
  · rw [vertCov_map_eq_of_eq e hhom e.injective S₀ (x₀ := ⟨0, by omega⟩) (by ext; rfl)]
    have hhalf : ((c.denom / 2 : ℕ) : ℝ) / (c.denom : ℝ) ≤ 1 / 2 := by
      have hd2 : 2 * (c.denom / 2) = c.denom := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)
      have hpos : (0 : ℝ) < (c.denom : ℝ) := by
        have h1 : 0 < c.denom := by
          simp only [RawCert.checkValid, RawCert.checkHoms, Bool.and_eq_true, decide_eq_true_eq] at hv
          exact hv.1.1.1.1.1.1
        exact Nat.cast_pos.mpr h1
      rw [div_le_iff₀ hpos]
      have hd2R : (2 : ℝ) * ((c.denom / 2 : ℕ) : ℝ) = (c.denom : ℝ) := by exact_mod_cast hd2
      linarith
    exact le_trans hroot hhalf

private lemma dirPath_endpoint_half_add4 {L : ℕ}
    (hL : ∃ S : Sandwich (dirPath L), IsValidSandwich (dirPath L) S ∧ S.vertCov 0 ≤ 1 / 2) :
    ∃ S' : Sandwich (dirPath (L + 4)), IsValidSandwich (dirPath (L + 4)) S' ∧ S'.vertCov 0 ≤ 1 / 2 := by
  obtain ⟨S₄, hv₄, h4_0, h4_4⟩ := dirPath4_has_both_endpoints_half
  obtain ⟨SL, hvL, hL_0⟩ := hL
  let emb₀ : Fin 5 → Fin (L + 4 + 1) := fun i => ⟨i.1, by omega⟩
  have hemb₀_inj : Function.Injective emb₀ := fun a b h => by
    simp only [emb₀, Fin.mk.injEq] at h; exact Fin.ext h
  have hemb₀_hom : (dirPath 4).IsHom (dirPath (L + 4)) emb₀ := fun a b hab => by
    dsimp [dirPath, emb₀] at hab ⊢; exact hab
  let shift₄ : Fin (L + 1) → Fin (L + 4 + 1) := fun j => ⟨4 + j.1, by omega⟩
  have hsh_inj : Function.Injective shift₄ := fun a b h => by
    simp only [shift₄, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hsh_hom : (dirPath L).IsHom (dirPath (L + 4)) shift₄ := fun a b hab => by
    dsimp [dirPath, shift₄] at hab ⊢; omega
  refine ⟨(S₄.map emb₀ hemb₀_hom).add (SL.map shift₄ hsh_hom), ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ he_mem
    dsimp only
    have hadj : v.1 = u.1 + 1 := (mem_arcFinset _ _).mp he_mem
    rw [Sandwich.edgeCov_add]
    by_cases hu4 : u.1 < 4
    · have h1 : (S₄.map emb₀ hemb₀_hom).edgeCov u v = 1 := by
        rw [edgeCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₄
              (u₀ := ⟨u.1, by omega⟩) (v₀ := ⟨u.1 + 1, by omega⟩)
              (by ext; rfl) (by ext; dsimp [emb₀]; omega)]
        exact hv₄.edgeCov_eq_one rfl
      have hno : ¬ ∃ a b, shift₄ a = u ∧ shift₄ b = v := by
        rintro ⟨a, _, ha, _⟩; simp only [shift₄, Fin.ext_iff] at ha; omega
      rw [h1, Sandwich.edgeCov_map_eq_zero shift₄ hsh_hom hsh_inj SL hno, add_zero]
    · have hno : ¬ ∃ a b, emb₀ a = u ∧ emb₀ b = v := by
        rintro ⟨_, b, _, hb⟩; simp only [emb₀, Fin.ext_iff] at hb; have := b.2; omega
      have h2 : (SL.map shift₄ hsh_hom).edgeCov u v = 1 := by
        rw [edgeCov_map_eq_of_eq shift₄ hsh_hom hsh_inj SL
              (u₀ := ⟨u.1 - 4, by omega⟩) (v₀ := ⟨u.1 - 4 + 1, by omega⟩)
              (by ext; dsimp [shift₄]; omega) (by ext; dsimp [shift₄]; omega)]
        exact hvL.edgeCov_eq_one rfl
      rw [Sandwich.edgeCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj S₄ hno, h2, zero_add]
  · intro x
    rw [Sandwich.vertCov_add]
    by_cases hx_lt4 : x.1 < 4
    · have hno : ¬ ∃ j, shift₄ j = x := by
        rintro ⟨j, hj⟩; simp only [shift₄, Fin.ext_iff] at hj; omega
      rw [Sandwich.vertCov_map_eq_zero shift₄ hsh_hom hsh_inj SL hno, add_zero,
          vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₄ (x₀ := ⟨x.1, by omega⟩) (by ext; rfl)]
      exact hv₄.vert_le_one _
    · by_cases hx_eq4 : x.1 = 4
      · have h1 : (S₄.map emb₀ hemb₀_hom).vertCov x = S₄.vertCov ⟨4, by decide⟩ :=
          vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₄ (by ext; exact hx_eq4.symm)
        have h2 : (SL.map shift₄ hsh_hom).vertCov x = SL.vertCov 0 :=
          vertCov_map_eq_of_eq shift₄ hsh_hom hsh_inj SL (by ext; dsimp [shift₄]; omega)
        rw [h1, h2]; linarith
      · have hno : ¬ ∃ i, emb₀ i = x := by
          rintro ⟨i, hi⟩; simp only [emb₀, Fin.ext_iff] at hi; have := i.2; omega
        have h2 : (SL.map shift₄ hsh_hom).vertCov x = SL.vertCov ⟨x.1 - 4, by omega⟩ :=
          vertCov_map_eq_of_eq shift₄ hsh_hom hsh_inj SL (by ext; dsimp [shift₄]; omega)
        rw [Sandwich.vertCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj S₄ hno, h2, zero_add]
        exact hvL.vert_le_one _
  · refine Sandwich.p11Balanced_add ?_ ?_ <;>
      (unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map])
    · exact hv₄.p11_bal
    · exact hvL.p11_bal
  · rw [Sandwich.vertCov_add]
    have hno : ¬ ∃ j, shift₄ j = (0 : Fin (L + 4 + 1)) := by
      rintro ⟨j, hj⟩; simp only [shift₄, Fin.ext_iff] at hj; change 4 + j.1 = 0 at hj; omega
    rw [Sandwich.vertCov_map_eq_zero shift₄ hsh_hom hsh_inj SL hno, add_zero,
        vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₄ (x := 0) (x₀ := 0) rfl]
    exact h4_0

/-- Helper transferring valid endpoint-half sandwich across equal path lengths. -/
private lemma dirPath_endpoint_half_congr {a b : ℕ} (h : a = b)
    (ha : ∃ S : Sandwich (dirPath a), IsValidSandwich (dirPath a) S ∧ S.vertCov 0 ≤ 1 / 2) :
    ∃ S : Sandwich (dirPath b), IsValidSandwich (dirPath b) S ∧ S.vertCov 0 ≤ 1 / 2 := by
  subst h; exact ha

/-- **Endpoint-Half Theorem for All Directed Paths `dirPath L` (`L ≥ 2`)**:
Every directed path of length `L ≥ 2` admits a valid sandwich with coverage `≤ 1 / 2`
at its starting endpoint `0`. -/
theorem dirPath_has_sandwich_endpoint_half (L : ℕ) (hL : 2 ≤ L) :
    ∃ S : Sandwich (dirPath L), IsValidSandwich (dirPath L) S ∧ S.vertCov 0 ≤ 1 / 2 := by
  suffices h : ∀ q : ℕ, ∀ r : ℕ, 2 ≤ r → r ≤ 5 →
      ∃ S : Sandwich (dirPath (r + 4 * q)),
        IsValidSandwich (dirPath (r + 4 * q)) S ∧ S.vertCov 0 ≤ 1 / 2 by
    exact dirPath_endpoint_half_congr (a := (L - 2) % 4 + 2 + 4 * ((L - 2) / 4)) (by omega)
      (h ((L - 2) / 4) ((L - 2) % 4 + 2) (by omega) (by omega))
  intro q
  induction q with
  | zero =>
    intro r hr1 hr2
    simp only [Nat.mul_zero, Nat.add_zero]
    interval_cases r
    · exact dirPath_cert_endpoint_half (c := cert_dirPath_2) (by decide) (by decide) (by decide)
    · exact dirPath_cert_endpoint_half (c := cert_dirPath_3) (by decide) (by decide) (by decide)
    · obtain ⟨S, hv, h0, _⟩ := dirPath4_has_both_endpoints_half
      exact ⟨S, hv, h0⟩
    · exact dirPath_cert_endpoint_half (c := cert_dirPath_5) (by decide) (by decide) (by decide)
  | succ q ih =>
    intro r hr1 hr2
    exact dirPath_endpoint_half_congr (by omega) (dirPath_endpoint_half_add4 (ih r hr1 hr2))

/-- Dual endpoint-half theorem: every `dirPath L` (`L ≥ 2`) also admits a valid sandwich with
coverage `≤ 1 / 2` at its terminal vertex `Fin.last L`. -/
theorem dirPath_has_sandwich_last_half (L : ℕ) (hL : 2 ≤ L) :
    ∃ S : Sandwich (dirPath L), IsValidSandwich (dirPath L) S ∧ S.vertCov (Fin.last L) ≤ 1 / 2 := by
  obtain ⟨S₀, hv₀, h0⟩ := dirPath_has_sandwich_endpoint_half L hL
  let revf : Fin (L + 1) → Fin (L + 1) := fun i => ⟨L - i.1, by omega⟩
  have hrev_inj : Function.Injective revf := fun a b h => by
    simp only [revf, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hrev_hom : (dirPath L).reverse.IsHom (dirPath L) revf := by
    intro a b hab
    dsimp [reverse, dirPath, revf] at hab ⊢
    omega
  refine ⟨S₀.reverse.map revf hrev_hom, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ he_mem
    dsimp only
    have hadj : v.1 = u.1 + 1 := (mem_arcFinset _ _).mp he_mem
    rw [edgeCov_map_eq_of_eq revf hrev_hom hrev_inj S₀.reverse
          (u₀ := revf u) (v₀ := revf v) (by ext; dsimp [revf]; omega) (by ext; dsimp [revf]; omega),
        Sandwich.edgeCov_reverse]
    refine hv₀.edgeCov_eq_one ?_
    dsimp [dirPath, revf]; omega
  · intro x
    rw [vertCov_map_eq_of_eq revf hrev_hom hrev_inj S₀.reverse
          (x₀ := revf x) (by ext; dsimp [revf]; omega),
        Sandwich.vertCov_reverse]
    exact hv₀.vert_le_one _
  · unfold Sandwich.p11Balanced
    simp only [Sandwich.kindWeight_map]
    exact Sandwich.p11Balanced_reverse hv₀.p11_bal
  · rw [vertCov_map_eq_of_eq revf hrev_hom hrev_inj S₀.reverse
          (x₀ := 0) (by ext; simp [revf, Fin.last]),
        Sandwich.vertCov_reverse]
    exact h0

/-! ### All 1-Turn Paths `P_{a,b}` (`a, b ≥ 2`) Are TAS -/

/-- The 1-turn source path `P_{a,b}^src` on `Fin (a + b + 1)`:
`0 ← 1 ← ... ← a → (a + 1) → ... → (a + b)`. -/
abbrev oneTurnPathSource (a b : ℕ) : Digraph (Fin (a + b + 1)) :=
  pathDigraph (a + b) (List.replicate a false ++ List.replicate b true)

/-- The 1-turn sink path `P_{a,b}^snk` on `Fin (a + b + 1)`:
`0 → 1 → ... → a ← (a + 1) ← ... ← (a + b)`. -/
abbrev oneTurnPathSink (a b : ℕ) : Digraph (Fin (a + b + 1)) :=
  pathDigraph (a + b) (List.replicate a true ++ List.replicate b false)

/-- **All 1-Turn Source Paths `P_{a,b}` (`a, b ≥ 2`) Are TAS** (Chen–Clemen–Noel). -/
theorem oneTurnPathSource_isTAS {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (oneTurnPathSource a b).IsTAS := by
  obtain ⟨Sa, hva, ha0⟩ := dirPath_has_sandwich_endpoint_half a ha
  obtain ⟨Sb, hvb, hb0⟩ := dirPath_has_sandwich_endpoint_half b hb
  let φL : Fin (a + 1) → Fin (a + b + 1) := fun i => ⟨a - i.1, by omega⟩
  have hφL_inj : Function.Injective φL := fun x y h => by
    simp only [φL, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hφL_hom : (dirPath a).IsHom (oneTurnPathSource a b) φL := by
    intro x y hxy
    dsimp [dirPath] at hxy
    have hx_lt : x.1 < a := by omega
    dsimp [oneTurnPathSource, pathDigraph, φL]
    right
    refine ⟨by omega, ?_⟩
    have hidx : a - y.1 < a := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hidx)]
    rw [List.getElem?_eq_getElem (by simpa using hidx)]
    simp
  let φR : Fin (b + 1) → Fin (a + b + 1) := fun j => ⟨a + j.1, by omega⟩
  have hφR_inj : Function.Injective φR := fun x y h => by
    simp only [φR, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hφR_hom : (dirPath b).IsHom (oneTurnPathSource a b) φR := by
    intro x y hxy
    dsimp [dirPath] at hxy
    have hx_lt : x.1 < b := by omega
    dsimp [oneTurnPathSource, pathDigraph, φR]
    left
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp only [List.length_replicate, Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simpa using hx_lt)]
    simp
  have hvalid : IsValidSandwich (oneTurnPathSource a b)
      ((Sa.map φL hφL_hom).add (Sb.map φR hφR_hom)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v⟩ he_mem
      dsimp only
      have hadj := (mem_arcFinset _ _).mp he_mem
      rw [Sandwich.edgeCov_add]
      dsimp [oneTurnPathSource, pathDigraph] at hadj
      rcases hadj with ⟨hstep, hdir⟩ | ⟨hstep, hdir⟩
      · have hua : a ≤ u.1 := by
          by_contra hlt
          have hidx : u.1 < a := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hidx),
              List.getElem?_eq_getElem (by simpa using hidx)] at hdir
          simp at hdir
        have hno : ¬ ∃ x y, φL x = u ∧ φL y = v := by
          rintro ⟨_, y, _, hy⟩; simp only [φL, Fin.ext_iff] at hy; omega
        have h2 : (Sb.map φR hφR_hom).edgeCov u v = 1 := by
          rw [edgeCov_map_eq_of_eq φR hφR_hom hφR_inj Sb
                (u₀ := ⟨u.1 - a, by omega⟩) (v₀ := ⟨u.1 - a + 1, by omega⟩)
                (by ext; dsimp [φR]; omega) (by ext; dsimp [φR]; omega)]
          exact hvb.edgeCov_eq_one rfl
        rw [Sandwich.edgeCov_map_eq_zero φL hφL_hom hφL_inj Sa hno, h2, zero_add]
      · have hv_lt : v.1 < a := by
          by_contra hge
          have hv_lt_ab : v.1 < a + b := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)] at hdir
          simp only [List.length_replicate] at hdir
          rw [List.getElem?_eq_getElem (by simp; omega)] at hdir
          simp at hdir
        have hno : ¬ ∃ x y, φR x = u ∧ φR y = v := by
          rintro ⟨_, y, _, hy⟩; simp only [φR, Fin.ext_iff] at hy; omega
        have h1 : (Sa.map φL hφL_hom).edgeCov u v = 1 := by
          rw [edgeCov_map_eq_of_eq φL hφL_hom hφL_inj Sa
                (u₀ := ⟨a - u.1, by omega⟩) (v₀ := ⟨a - u.1 + 1, by omega⟩)
                (by ext; dsimp [φL]; omega) (by ext; dsimp [φL]; omega)]
          exact hva.edgeCov_eq_one rfl
        rw [h1, Sandwich.edgeCov_map_eq_zero φR hφR_hom hφR_inj Sb hno, add_zero]
    · intro x
      rw [Sandwich.vertCov_add]
      by_cases hxa : x.1 < a
      · have hno : ¬ ∃ j, φR j = x := by rintro ⟨j, hj⟩; simp only [φR, Fin.ext_iff] at hj; omega
        rw [Sandwich.vertCov_map_eq_zero φR hφR_hom hφR_inj Sb hno, add_zero,
            vertCov_map_eq_of_eq φL hφL_hom hφL_inj Sa (x₀ := ⟨a - x.1, by omega⟩)
              (by ext; dsimp [φL]; omega)]
        exact hva.vert_le_one _
      · by_cases hxeq : x.1 = a
        · have h1 : (Sa.map φL hφL_hom).vertCov x = Sa.vertCov 0 :=
            vertCov_map_eq_of_eq φL hφL_hom hφL_inj Sa (by ext; dsimp [φL]; omega)
          have h2 : (Sb.map φR hφR_hom).vertCov x = Sb.vertCov 0 :=
            vertCov_map_eq_of_eq φR hφR_hom hφR_inj Sb (by ext; dsimp [φR]; omega)
          rw [h1, h2]; linarith
        · have hno : ¬ ∃ i, φL i = x := by rintro ⟨i, hi⟩; simp only [φL, Fin.ext_iff] at hi; omega
          rw [Sandwich.vertCov_map_eq_zero φL hφL_hom hφL_inj Sa hno, zero_add,
              vertCov_map_eq_of_eq φR hφR_hom hφR_inj Sb (x₀ := ⟨x.1 - a, by omega⟩)
                (by ext; dsimp [φR]; omega)]
          exact hvb.vert_le_one _
    · refine Sandwich.p11Balanced_add ?_ ?_ <;>
        (unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map])
      · exact hva.p11_bal
      · exact hvb.p11_bal
  intro W _ _ _
  exact IsValidSandwich.isTAS (D := oneTurnPathSource a b) (pathDigraph_isForest _ _) hvalid

/-- **All 1-Turn Sink Paths `P_{a,b}` (`a, b ≥ 2`) Are TAS** (Chen–Clemen–Noel). -/
theorem oneTurnPathSink_isTAS {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (oneTurnPathSink a b).IsTAS := by
  have hnot_get : ∀ i < a + b,
      (List.replicate a true ++ List.replicate b false).getD i false =
      !(List.replicate a false ++ List.replicate b true).getD i false := by
    intro i hi
    by_cases hia : i < a
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simpa using hia),
          List.getElem?_append_left (by simpa using hia),
          List.getElem?_eq_getElem (by simpa using hia),
          List.getElem?_eq_getElem (by simpa using hia)]
      simp
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega),
          List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate]
      rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega)]
      simp
  rw [← isTAS_reverse_iff]
  have hD : (oneTurnPathSink a b).reverse = oneTurnPathSource a b := by
    refine digraph_eq_of_adj_iff (fun u v => ?_)
    dsimp [reverse, oneTurnPathSink, oneTurnPathSource, pathDigraph]
    constructor
    · rintro (⟨h1, hb1⟩ | ⟨h1, hb1⟩)
      · right
        rw [hnot_get v.1 (by omega)] at hb1
        refine ⟨h1, ?_⟩
        cases hd : (List.replicate a false ++ List.replicate b true).getD v.1 false
        · rfl
        · rw [hd] at hb1; exact Bool.noConfusion hb1
      · left
        rw [hnot_get u.1 (by omega)] at hb1
        refine ⟨h1, ?_⟩
        cases hd : (List.replicate a false ++ List.replicate b true).getD u.1 false
        · rw [hd] at hb1; exact Bool.noConfusion hb1
        · rfl
    · rintro (⟨h1, hb1⟩ | ⟨h1, hb1⟩)
      · right; exact ⟨h1, by rw [hnot_get u.1 (by omega), hb1]; rfl⟩
      · left; exact ⟨h1, by rw [hnot_get v.1 (by omega), hb1]; rfl⟩
  rw [isTAS_congr (D₁ := (oneTurnPathSink a b).reverse) (D₂ := oneTurnPathSource a b)
        (fun u v => by rw [hD])]
  exact oneTurnPathSource_isTAS ha hb

/-! ### Chen–Clemen–Noel Exponential Family of TAS Paths -/

/-- Expand a Boolean word `signs` of length `m` into `4 * m` edge directions by repeating each
sign 4 times (`+ + + +` or `- - - -`). -/
def ccnBlockDirs (signs : List Bool) : List Bool :=
  signs.flatMap (fun b => List.replicate 4 b)

lemma ccnBlockDirs_cons (b : Bool) (tl : List Bool) :
    ccnBlockDirs (b :: tl) = List.replicate 4 b ++ ccnBlockDirs tl := rfl

lemma length_ccnBlockDirs (signs : List Bool) :
    (ccnBlockDirs signs).length = 4 * signs.length := by
  induction signs with
  | nil => rfl
  | cons b tl ih =>
    rw [ccnBlockDirs_cons, List.length_append, List.length_replicate, ih, List.length_cons]
    omega

/-- The Chen–Clemen–Noel block-of-4 oriented path associated to a sign word `signs : List Bool`. -/
abbrev ccnBlockPath (m : ℕ) (signs : List Bool) : Digraph (Fin (4 * m + 1)) :=
  pathDigraph (4 * m) (ccnBlockDirs signs)

private lemma singleBlock4_both_half (b : Bool) :
    ∃ S : Sandwich (pathDigraph 4 (List.replicate 4 b)),
      IsValidSandwich (pathDigraph 4 (List.replicate 4 b)) S ∧
      S.vertCov 0 ≤ 1 / 2 ∧
      S.vertCov ⟨4, by decide⟩ ≤ 1 / 2 := by
  obtain ⟨S₄, hv₄, h0, h4⟩ := dirPath4_has_both_endpoints_half
  cases b with
  | true =>
    have hhom : (dirPath 4).IsHom (pathDigraph 4 (List.replicate 4 true)) id := by
      intro u v huv
      dsimp [dirPath] at huv
      have hu : u.1 < 4 := by omega
      exact Or.inl ⟨huv, getD_replicate_true 4 u.1 hu⟩
    refine ⟨S₄.map id hhom, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨u, v⟩ he_mem
      dsimp only
      rw [edgeCov_map_eq_of_eq id hhom Function.injective_id S₄ (u := u) (v := v) (u₀ := u) (v₀ := v) rfl rfl]
      have hadj := (mem_arcFinset _ _).mp he_mem
      dsimp only [pathDigraph] at hadj
      rcases hadj with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hv₄.edgeCov_eq_one h1
      · rw [getD_replicate_true 4 v.1 (by omega)] at h2; exact Bool.noConfusion h2
    · intro x
      rw [vertCov_map_eq_of_eq id hhom Function.injective_id S₄ (x := x) (x₀ := x) rfl]
      exact hv₄.vert_le_one x
    · unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact hv₄.p11_bal
    · rw [vertCov_map_eq_of_eq id hhom Function.injective_id S₄ (x := 0) (x₀ := 0) rfl]; exact h0
    · rw [vertCov_map_eq_of_eq id hhom Function.injective_id S₄ (x := ⟨4, by decide⟩) (x₀ := ⟨4, by decide⟩) rfl]; exact h4
  | false =>
    have hhom : (dirPath 4).reverse.IsHom (pathDigraph 4 (List.replicate 4 false)) id := by
      intro u v huv
      dsimp [reverse, dirPath] at huv
      have hv : v.1 < 4 := by omega
      exact Or.inr ⟨huv, getD_replicate_false 4 v.1 hv⟩
    refine ⟨S₄.reverse.map id hhom, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨u, v⟩ he_mem
      dsimp only
      rw [edgeCov_map_eq_of_eq id hhom Function.injective_id S₄.reverse (u := u) (v := v) (u₀ := u) (v₀ := v) rfl rfl,
          Sandwich.edgeCov_reverse]
      have hadj := (mem_arcFinset _ _).mp he_mem
      dsimp only [pathDigraph] at hadj
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, _⟩
      · rw [getD_replicate_false 4 u.1 (by omega)] at h2; exact Bool.noConfusion h2
      · exact hv₄.edgeCov_eq_one h1
    · intro x
      rw [vertCov_map_eq_of_eq id hhom Function.injective_id S₄.reverse (x := x) (x₀ := x) rfl,
          Sandwich.vertCov_reverse]
      exact hv₄.vert_le_one x
    · unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]
      exact Sandwich.p11Balanced_reverse hv₄.p11_bal
    · rw [vertCov_map_eq_of_eq id hhom Function.injective_id S₄.reverse (x := 0) (x₀ := 0) rfl,
          Sandwich.vertCov_reverse]; exact h0
    · rw [vertCov_map_eq_of_eq id hhom Function.injective_id S₄.reverse (x := ⟨4, by decide⟩) (x₀ := ⟨4, by decide⟩) rfl,
          Sandwich.vertCov_reverse]; exact h4

/-- Inductive doubly-half sandwich construction on `ccnBlockPath m signs` (`m ≥ 1`). -/
theorem ccnBlockPath_both_half :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (signs : List Bool) (_hlen : signs.length = m),
      ∃ S : Sandwich (ccnBlockPath m signs),
        IsValidSandwich (ccnBlockPath m signs) S ∧
        S.vertCov 0 ≤ 1 / 2 ∧
        S.vertCov ⟨4 * m, by omega⟩ ≤ 1 / 2 := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    intro signs hlen
    cases signs with
    | nil => simp at hlen
    | cons b tl =>
      have htl_len : tl.length = k := by simp at hlen; exact hlen
      cases k with
      | zero =>
        have htl_nil : tl = [] := List.eq_nil_of_length_eq_zero htl_len
        subst htl_nil
        have hdirs : ccnBlockDirs [b] = List.replicate 4 b := by
          unfold ccnBlockDirs; simp
        change ∃ S : Sandwich (pathDigraph 4 (ccnBlockDirs [b])),
          IsValidSandwich (pathDigraph 4 (ccnBlockDirs [b])) S ∧
          S.vertCov 0 ≤ 1 / 2 ∧ S.vertCov ⟨4, by decide⟩ ≤ 1 / 2
        rw [hdirs]
        exact singleBlock4_both_half b
      | succ k' =>
        obtain ⟨S₁, hv₁, h1_0, h1_4⟩ := singleBlock4_both_half b
        obtain ⟨S₂, hv₂, h2_0, h2_end⟩ := ih (by omega) tl htl_len
        let emb₀ : Fin 5 → Fin (4 * (k' + 1 + 1) + 1) := fun i => ⟨i.1, by omega⟩
        have hemb₀_inj : Function.Injective emb₀ := fun x y h => by
          simp only [emb₀, Fin.mk.injEq] at h; exact Fin.ext h
        have hemb₀_hom : (pathDigraph 4 (List.replicate 4 b)).IsHom (ccnBlockPath (k' + 1 + 1) (b :: tl)) emb₀ := by
          intro x y hxy
          dsimp [ccnBlockPath, pathDigraph, emb₀] at hxy ⊢
          rw [ccnBlockDirs_cons]
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            refine ⟨h1, ?_⟩
            have hx4 : x.1 < 4 := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hx4)]
            rwa [← List.getD_eq_getElem?_getD]
          · right
            refine ⟨h1, ?_⟩
            have hy4 : y.1 < 4 := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hy4)]
            rwa [← List.getD_eq_getElem?_getD]
        let shift₄ : Fin (4 * (k' + 1) + 1) → Fin (4 * (k' + 1 + 1) + 1) := fun j => ⟨4 + j.1, by omega⟩
        have hsh_inj : Function.Injective shift₄ := fun x y h => by
          simp only [shift₄, Fin.mk.injEq] at h; exact Fin.ext (by omega)
        have hsh_hom : (ccnBlockPath (k' + 1) tl).IsHom (ccnBlockPath (k' + 1 + 1) (b :: tl)) shift₄ := by
          intro x y hxy
          dsimp [ccnBlockPath, pathDigraph, shift₄] at hxy ⊢
          rw [ccnBlockDirs_cons]
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            refine ⟨by omega, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
            simp only [List.length_replicate, Nat.add_sub_cancel_left]
            rwa [← List.getD_eq_getElem?_getD]
          · right
            refine ⟨by omega, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
            simp only [List.length_replicate, Nat.add_sub_cancel_left]
            rwa [← List.getD_eq_getElem?_getD]
        refine ⟨(S₁.map emb₀ hemb₀_hom).add (S₂.map shift₄ hsh_hom), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · rintro ⟨u, v⟩ he_mem
          dsimp only
          have hadj := (mem_arcFinset _ _).mp he_mem
          rw [Sandwich.edgeCov_add]
          dsimp [ccnBlockPath, pathDigraph] at hadj
          rw [ccnBlockDirs_cons] at hadj
          by_cases hlt4 : min u.1 v.1 < 4
          · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hu4 : u.1 < 4 := by omega
              have hno : ¬ ∃ x y, shift₄ x = u ∧ shift₄ y = v := by
                rintro ⟨x, _, hx, _⟩; simp only [shift₄, Fin.ext_iff] at hx; omega
              have hc1 : (S₁.map emb₀ hemb₀_hom).edgeCov u v = 1 := by
                rw [edgeCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₁
                      (u₀ := ⟨u.1, by omega⟩) (v₀ := ⟨u.1 + 1, by omega⟩)
                      (by ext; rfl) (by ext; dsimp [emb₀]; omega)]
                refine hv₁.edgeCov_eq_one (Or.inl ⟨rfl, ?_⟩)
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hu4)] at h2
                rwa [List.getD_eq_getElem?_getD]
              rw [hc1, Sandwich.edgeCov_map_eq_zero shift₄ hsh_hom hsh_inj S₂ hno, add_zero]
            · have hv4 : v.1 < 4 := by omega
              have hno : ¬ ∃ x y, shift₄ x = u ∧ shift₄ y = v := by
                rintro ⟨_, y, _, hy⟩; simp only [shift₄, Fin.ext_iff] at hy; omega
              have hc1 : (S₁.map emb₀ hemb₀_hom).edgeCov u v = 1 := by
                rw [edgeCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₁
                      (u₀ := ⟨v.1 + 1, by omega⟩) (v₀ := ⟨v.1, by omega⟩)
                      (by ext; dsimp [emb₀]; omega) (by ext; rfl)]
                refine hv₁.edgeCov_eq_one (Or.inr ⟨rfl, ?_⟩)
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hv4)] at h2
                rwa [List.getD_eq_getElem?_getD]
              rw [hc1, Sandwich.edgeCov_map_eq_zero shift₄ hsh_hom hsh_inj S₂ hno, add_zero]
          · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hu4 : 4 ≤ u.1 := by omega
              have hno : ¬ ∃ x y, emb₀ x = u ∧ emb₀ y = v := by
                rintro ⟨_, y, _, hy⟩; simp only [emb₀, Fin.ext_iff] at hy; have := y.2; omega
              have hc2 : (S₂.map shift₄ hsh_hom).edgeCov u v = 1 := by
                rw [edgeCov_map_eq_of_eq shift₄ hsh_hom hsh_inj S₂
                      (u₀ := ⟨u.1 - 4, by omega⟩) (v₀ := ⟨u.1 - 4 + 1, by omega⟩)
                      (by ext; dsimp [shift₄]; omega) (by ext; dsimp [shift₄]; omega)]
                refine hv₂.edgeCov_eq_one (Or.inl ⟨rfl, ?_⟩)
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)] at h2
                simp only [List.length_replicate] at h2
                rwa [List.getD_eq_getElem?_getD]
              rw [Sandwich.edgeCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj S₁ hno, hc2, zero_add]
            · have hv4 : 4 ≤ v.1 := by omega
              have hno : ¬ ∃ x y, emb₀ x = u ∧ emb₀ y = v := by
                rintro ⟨x, _, hx, _⟩; simp only [emb₀, Fin.ext_iff] at hx; have := x.2; omega
              have hc2 : (S₂.map shift₄ hsh_hom).edgeCov u v = 1 := by
                rw [edgeCov_map_eq_of_eq shift₄ hsh_hom hsh_inj S₂
                      (u₀ := ⟨v.1 - 4 + 1, by omega⟩) (v₀ := ⟨v.1 - 4, by omega⟩)
                      (by ext; dsimp [shift₄]; omega) (by ext; dsimp [shift₄]; omega)]
                refine hv₂.edgeCov_eq_one (Or.inr ⟨rfl, ?_⟩)
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)] at h2
                simp only [List.length_replicate] at h2
                rwa [List.getD_eq_getElem?_getD]
              rw [Sandwich.edgeCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj S₁ hno, hc2, zero_add]
        · intro x
          rw [Sandwich.vertCov_add]
          by_cases hx_lt4 : x.1 < 4
          · have hno : ¬ ∃ j, shift₄ j = x := by rintro ⟨j, hj⟩; simp only [shift₄, Fin.ext_iff] at hj; omega
            rw [Sandwich.vertCov_map_eq_zero shift₄ hsh_hom hsh_inj S₂ hno, add_zero,
                vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₁ (x₀ := ⟨x.1, by omega⟩) (by ext; rfl)]
            exact hv₁.vert_le_one _
          · by_cases hx_eq4 : x.1 = 4
            · have hc1 : (S₁.map emb₀ hemb₀_hom).vertCov x = S₁.vertCov ⟨4, by decide⟩ :=
                vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₁ (by ext; exact hx_eq4.symm)
              have hc2 : (S₂.map shift₄ hsh_hom).vertCov x = S₂.vertCov 0 :=
                vertCov_map_eq_of_eq shift₄ hsh_hom hsh_inj S₂ (by ext; dsimp [shift₄]; omega)
              rw [hc1, hc2]; linarith
            · have hno : ¬ ∃ i, emb₀ i = x := by
                rintro ⟨i, hi⟩; simp only [emb₀, Fin.ext_iff] at hi; have := i.2; omega
              rw [Sandwich.vertCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj S₁ hno, zero_add,
                  vertCov_map_eq_of_eq shift₄ hsh_hom hsh_inj S₂ (x₀ := ⟨x.1 - 4, by omega⟩)
                    (by ext; dsimp [shift₄]; omega)]
              exact hv₂.vert_le_one _
        · refine Sandwich.p11Balanced_add ?_ ?_ <;>
            (unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map])
          · exact hv₁.p11_bal
          · exact hv₂.p11_bal
        · rw [Sandwich.vertCov_add]
          have hno : ¬ ∃ j, shift₄ j = (0 : Fin (4 * (k' + 1 + 1) + 1)) := by
            rintro ⟨j, hj⟩; simp only [shift₄, Fin.ext_iff] at hj; change 4 + j.1 = 0 at hj; omega
          rw [Sandwich.vertCov_map_eq_zero shift₄ hsh_hom hsh_inj S₂ hno, add_zero,
              vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₁ (x := 0) (x₀ := 0) rfl]
          exact h1_0
        · rw [Sandwich.vertCov_add]
          have hno : ¬ ∃ i, emb₀ i = (⟨4 * (k' + 1 + 1), by omega⟩ : Fin (4 * (k' + 1 + 1) + 1)) := by
            rintro ⟨i, hi⟩; simp only [emb₀, Fin.ext_iff] at hi; have := i.2; omega
          rw [Sandwich.vertCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj S₁ hno, zero_add,
              vertCov_map_eq_of_eq shift₄ hsh_hom hsh_inj S₂ (x₀ := ⟨4 * (k' + 1), by omega⟩)
                (by ext; dsimp [shift₄]; omega)]
          exact h2_end

/-- Every Chen–Clemen–Noel block-of-4 oriented path `ccnBlockPath m signs` (`signs.length = m`) is TAS. -/
theorem ccnBlockPath_isTAS (m : ℕ) (signs : List Bool) (hlen : signs.length = m) :
    (ccnBlockPath m signs).IsTAS := by
  cases m with
  | zero =>
    have hD : ccnBlockPath 0 signs = dirPath 0 := by
      refine digraph_eq_of_adj_iff (fun u v => ?_)
      fin_cases u; fin_cases v; simp [ccnBlockPath, pathDigraph, dirPath]
    rw [isTAS_congr (D₁ := ccnBlockPath 0 signs) (D₂ := dirPath 0) (fun u v => by rw [hD])]
    exact dirPath_isTAS 0
  | succ k =>
    obtain ⟨S, hv, _, _⟩ := ccnBlockPath_both_half (k + 1) (by omega) signs hlen
    exact IsValidSandwich.isTAS (D := ccnBlockPath (k + 1) signs) (pathDigraph_isForest _ _) hv

/-- **Chen–Clemen–Noel Exponential Family of TAS Paths (`P_{4m}`)**:
For every `m : ℕ` and every Boolean vector `w : Fin m → Bool`, the oriented path
`ccnBlockPath m (List.ofFn w)` is an orientation of `pathGraph (4 * m)` that is `IsTAS`,
and distinct Boolean vectors `w₁ ≠ w₂` produce distinct digraphs on `Fin (4 * m + 1)`. -/
theorem ccn_exponential_tas_paths_4m (m : ℕ) :
    (∀ w : Fin m → Bool,
      (ccnBlockPath m (List.ofFn w)).IsOrientation (pathGraph (4 * m)) ∧
      (ccnBlockPath m (List.ofFn w)).IsTAS) ∧
    Function.Injective (fun w : Fin m → Bool => ccnBlockPath m (List.ofFn w)) := by
  refine ⟨fun w => ⟨pathDigraph_isOrientation _ _, ccnBlockPath_isTAS m (List.ofFn w) List.length_ofFn⟩, ?_⟩
  intro w₁ w₂ heq
  dsimp only at heq
  funext i
  have h4i : 4 * i.1 < 4 * m := by omega
  have hadj_eq := congrArg (fun D => D.Adj ⟨4 * i.1, by omega⟩ ⟨4 * i.1 + 1, by omega⟩) heq
  have hadj_iff : (ccnBlockPath m (List.ofFn w₁)).Adj ⟨4 * i.1, by omega⟩ ⟨4 * i.1 + 1, by omega⟩ ↔
      (ccnBlockPath m (List.ofFn w₂)).Adj ⟨4 * i.1, by omega⟩ ⟨4 * i.1 + 1, by omega⟩ :=
    eq_iff_iff.mp hadj_eq
  have hget : ∀ w : Fin m → Bool,
      (ccnBlockDirs (List.ofFn w)).getD (4 * i.1) false = w i := by
    intro w
    have hsplit : List.ofFn w = (List.ofFn w).take i.1 ++ w i :: (List.ofFn w).drop (i.1 + 1) := by
      have hi_lt : i.1 < (List.ofFn w).length := by simp [i.2]
      conv_lhs => rw [← List.take_append_drop i.1 (List.ofFn w)]
      congr 1
      rw [List.drop_eq_getElem_cons hi_lt, List.getElem_ofFn]
    rw [hsplit]
    unfold ccnBlockDirs
    rw [List.flatMap_append, List.flatMap_cons]
    have hlen_pre : (((List.ofFn w).take i.1).flatMap (fun b => List.replicate 4 b)).length = 4 * i.1 := by
      have h1 := length_ccnBlockDirs ((List.ofFn w).take i.1)
      unfold ccnBlockDirs at h1
      rw [h1, List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt i.2)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_pre])]
    rw [hlen_pre, Nat.sub_self, List.getElem?_append_left (by simp)]
    simp
  dsimp [ccnBlockPath, pathDigraph] at hadj_iff
  have h1 : ¬ (4 * i.1 = 4 * i.1 + 1 + 1) := by omega
  simp only [true_and, h1, false_and, or_false, hget] at hadj_iff
  cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp [hw1, hw2] at hadj_iff ⊢

/-- **General Exponential Family of TAS Orientations of `pathGraph n` (`n ≥ 6`)**:
For every `n ≥ 6`, writing `m = (n - 2) / 4 ≥ 1`, there is an explicit family
`w ↦ pathDigraph n (ccnBlockDirs (List.ofFn w) ++ List.replicate (n - 4 * m) true)`
mapping `Fin m → Bool` injectively into TAS orientations of `pathGraph n`
(`2 ^ ((n - 2) / 4)` distinct TAS orientations). -/
theorem ccn_exponential_tas_paths_general (n : ℕ) (hn : 6 ≤ n) :
    let m := (n - 2) / 4
    let orient := fun w : Fin m → Bool =>
      pathDigraph n (ccnBlockDirs (List.ofFn w) ++ List.replicate (n - 4 * m) true)
    Function.Injective orient ∧
    ∀ w : Fin m → Bool,
      (orient w).IsOrientation (pathGraph n) ∧ (orient w).IsTAS := by
  intro m orient
  have hm : 1 ≤ m := by omega
  let rem := n - 4 * m
  have hrem_ge : 2 ≤ rem := by omega
  let mkDirs : (Fin m → Bool) → List Bool :=
    fun w => ccnBlockDirs (List.ofFn w) ++ List.replicate rem true
  refine ⟨?_, ?_⟩
  · intro w₁ w₂ heq
    funext i
    have hadj_eq := congrArg (fun D => D.Adj ⟨4 * i.1, by omega⟩ ⟨4 * i.1 + 1, by omega⟩) heq
    have hadj_iff : (pathDigraph n (mkDirs w₁)).Adj ⟨4 * i.1, by omega⟩ ⟨4 * i.1 + 1, by omega⟩ ↔
        (pathDigraph n (mkDirs w₂)).Adj ⟨4 * i.1, by omega⟩ ⟨4 * i.1 + 1, by omega⟩ :=
      eq_iff_iff.mp hadj_eq
    have hget : ∀ w : Fin m → Bool, (mkDirs w).getD (4 * i.1) false = w i := by
      intro w
      dsimp [mkDirs]
      have hlen_ccn : (ccnBlockDirs (List.ofFn w)).length = 4 * m := by
        rw [length_ccnBlockDirs, List.length_ofFn]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_ccn]; omega)]
      rw [← List.getD_eq_getElem?_getD]
      have hsplit : List.ofFn w = (List.ofFn w).take i.1 ++ w i :: (List.ofFn w).drop (i.1 + 1) := by
        have hi_lt : i.1 < (List.ofFn w).length := by simp [i.2]
        conv_lhs => rw [← List.take_append_drop i.1 (List.ofFn w)]
        congr 1
        rw [List.drop_eq_getElem_cons hi_lt, List.getElem_ofFn]
      rw [hsplit]; unfold ccnBlockDirs; rw [List.flatMap_append, List.flatMap_cons]
      have hlen_pre : (((List.ofFn w).take i.1).flatMap (fun b => List.replicate 4 b)).length = 4 * i.1 := by
        have h1 := length_ccnBlockDirs ((List.ofFn w).take i.1)
        unfold ccnBlockDirs at h1
        rw [h1, List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt i.2)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_pre])]
      rw [hlen_pre, Nat.sub_self, List.getElem?_append_left (by simp)]
      simp
    dsimp [pathDigraph] at hadj_iff
    have h1 : ¬ (4 * i.1 = 4 * i.1 + 1 + 1) := by omega
    simp only [true_and, h1, false_and, or_false, hget] at hadj_iff
    cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp [hw1, hw2] at hadj_iff ⊢
  · intro w
    refine ⟨pathDigraph_isOrientation _ _, ?_⟩
    obtain ⟨S₁, hv₁, _, h1_end⟩ := ccnBlockPath_both_half m hm (List.ofFn w) List.length_ofFn
    obtain ⟨S₂, hv₂, h2_0⟩ := dirPath_has_sandwich_endpoint_half rem hrem_ge
    let emb₀ : Fin (4 * m + 1) → Fin (n + 1) := fun x => ⟨x.1, by omega⟩
    have hemb₀_inj : Function.Injective emb₀ := fun x y h => by
      simp only [emb₀, Fin.mk.injEq] at h; exact Fin.ext h
    have hemb₀_hom : (ccnBlockPath m (List.ofFn w)).IsHom (pathDigraph n (mkDirs w)) emb₀ := by
      intro x y hxy
      have hlen_ccn : (ccnBlockDirs (List.ofFn w)).length = 4 * m := by
        rw [length_ccnBlockDirs, List.length_ofFn]
      dsimp [ccnBlockPath, pathDigraph, mkDirs, emb₀] at hxy ⊢
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; refine ⟨h1, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_ccn]; omega)]
        rwa [← List.getD_eq_getElem?_getD]
      · right; refine ⟨h1, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_ccn]; omega)]
        rwa [← List.getD_eq_getElem?_getD]
    let shift : Fin (rem + 1) → Fin (n + 1) := fun j => ⟨4 * m + j.1, by omega⟩
    have hsh_inj : Function.Injective shift := fun x y h => by
      simp only [shift, Fin.mk.injEq] at h; exact Fin.ext (by omega)
    have hsh_hom : (dirPath rem).IsHom (pathDigraph n (mkDirs w)) shift := by
      intro x y hxy
      dsimp [dirPath] at hxy
      have hx_lt : x.1 < rem := by omega
      have hlen_ccn : (ccnBlockDirs (List.ofFn w)).length = 4 * m := by
        rw [length_ccnBlockDirs, List.length_ofFn]
      dsimp [pathDigraph, mkDirs, shift]
      left; refine ⟨by omega, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_ccn]; omega)]
      rw [hlen_ccn, Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simpa using hx_lt)]
      simp
    have hvalid : IsValidSandwich (pathDigraph n (mkDirs w))
        ((S₁.map emb₀ hemb₀_hom).add (S₂.map shift hsh_hom)) := by
      have hlen_ccn : (ccnBlockDirs (List.ofFn w)).length = 4 * m := by
        rw [length_ccnBlockDirs, List.length_ofFn]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨u, v⟩ he_mem
        dsimp only
        have hadj := (mem_arcFinset _ _).mp he_mem
        rw [Sandwich.edgeCov_add]
        dsimp [pathDigraph, mkDirs] at hadj
        by_cases hlt : min u.1 v.1 < 4 * m
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu_lt : u.1 < 4 * m := by omega
            have hno : ¬ ∃ x y, shift x = u ∧ shift y = v := by
              rintro ⟨x, _, hx, _⟩; simp only [shift, Fin.ext_iff] at hx; omega
            have hc1 : (S₁.map emb₀ hemb₀_hom).edgeCov u v = 1 := by
              rw [edgeCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₁
                    (u₀ := ⟨u.1, by omega⟩) (v₀ := ⟨u.1 + 1, by omega⟩)
                    (by ext; rfl) (by ext; dsimp [emb₀]; omega)]
              refine hv₁.edgeCov_eq_one (Or.inl ⟨rfl, ?_⟩)
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_ccn]; omega)] at h2
              rwa [List.getD_eq_getElem?_getD]
            rw [hc1, Sandwich.edgeCov_map_eq_zero shift hsh_hom hsh_inj S₂ hno, add_zero]
          · have hv_lt : v.1 < 4 * m := by omega
            have hno : ¬ ∃ x y, shift x = u ∧ shift y = v := by
              rintro ⟨_, y, _, hy⟩; simp only [shift, Fin.ext_iff] at hy; omega
            have hc1 : (S₁.map emb₀ hemb₀_hom).edgeCov u v = 1 := by
              rw [edgeCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₁
                    (u₀ := ⟨v.1 + 1, by omega⟩) (v₀ := ⟨v.1, by omega⟩)
                    (by ext; dsimp [emb₀]; omega) (by ext; rfl)]
              refine hv₁.edgeCov_eq_one (Or.inr ⟨rfl, ?_⟩)
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_ccn]; omega)] at h2
              rwa [List.getD_eq_getElem?_getD]
            rw [hc1, Sandwich.edgeCov_map_eq_zero shift hsh_hom hsh_inj S₂ hno, add_zero]
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu_ge : 4 * m ≤ u.1 := by omega
            have hno : ¬ ∃ x y, emb₀ x = u ∧ emb₀ y = v := by
              rintro ⟨_, y, _, hy⟩; simp only [emb₀, Fin.ext_iff] at hy; have := y.2; omega
            have hc2 : (S₂.map shift hsh_hom).edgeCov u v = 1 := by
              rw [edgeCov_map_eq_of_eq shift hsh_hom hsh_inj S₂
                    (u₀ := ⟨u.1 - 4 * m, by omega⟩) (v₀ := ⟨u.1 - 4 * m + 1, by omega⟩)
                    (by ext; dsimp [shift]; omega) (by ext; dsimp [shift]; omega)]
              exact hv₂.edgeCov_eq_one rfl
            rw [Sandwich.edgeCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj S₁ hno, hc2, zero_add]
          · have hv_ge : 4 * m ≤ v.1 := by omega
            have hv_lt_n : v.1 < n := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_ccn]; omega),
                hlen_ccn, List.getElem?_eq_getElem (by simp; omega)] at h2
            simp at h2
      · intro x
        rw [Sandwich.vertCov_add]
        by_cases hx_lt : x.1 < 4 * m
        · have hno : ¬ ∃ j, shift j = x := by rintro ⟨j, hj⟩; simp only [shift, Fin.ext_iff] at hj; omega
          rw [Sandwich.vertCov_map_eq_zero shift hsh_hom hsh_inj S₂ hno, add_zero,
              vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₁ (x₀ := ⟨x.1, by omega⟩) (by ext; rfl)]
          exact hv₁.vert_le_one _
        · by_cases hx_eq : x.1 = 4 * m
          · have hc1 : (S₁.map emb₀ hemb₀_hom).vertCov x = S₁.vertCov ⟨4 * m, by omega⟩ :=
              vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj S₁ (by ext; exact hx_eq.symm)
            have hc2 : (S₂.map shift hsh_hom).vertCov x = S₂.vertCov 0 :=
              vertCov_map_eq_of_eq shift hsh_hom hsh_inj S₂ (by ext; dsimp [shift]; omega)
            rw [hc1, hc2]; linarith
          · have hno : ¬ ∃ i, emb₀ i = x := by
              rintro ⟨i, hi⟩; simp only [emb₀, Fin.ext_iff] at hi; have := i.2; omega
            rw [Sandwich.vertCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj S₁ hno, zero_add,
                vertCov_map_eq_of_eq shift hsh_hom hsh_inj S₂ (x₀ := ⟨x.1 - 4 * m, by omega⟩)
                  (by ext; dsimp [shift]; omega)]
            exact hv₂.vert_le_one _
      · refine Sandwich.p11Balanced_add ?_ ?_ <;>
          (unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map])
        · exact hv₁.p11_bal
        · exact hv₂.p11_bal
    intro W _ _ _
    exact IsValidSandwich.isTAS (D := pathDigraph n (mkDirs w)) (pathDigraph_isForest _ _) hvalid

/-! ### Section 3: Period-4 Open Blocks (`B_even`, `B_{2/11}`, `B_{5/29}`), `+4t` Iteration & Tail Capping -/

/-- Enumeration of our three kernel-verified Period-4 open block interfaces:
- `even`: `r = 1`, `δ_L = 1/4` (`eL = [1/2]`, `vL = [1/4, 1/2]`), cap length `4` (`ext = +3`)
- `b2_11`: `r = 1`, `δ_L = 2/11` (`eL = [4/11]`, `vL = [2/11, 4/11]`), cap length `5` (`ext = +4`)
- `b5_29`: `r = 3`, `δ_L = 5/29` (`eL = [3/29, 4/29, 11/29]`, `vL = [2/29, 2/29, 8/29, 11/29]`), cap length `7` (`ext = +4`) -/
inductive BlockKind : Type
  | even
  | b2_11
  | b5_29
  deriving DecidableEq, Repr

namespace BlockKind

def r : BlockKind → ℕ
  | even => 1
  | b2_11 => 1
  | b5_29 => 3

def capLen : BlockKind → ℕ
  | even => 4
  | b2_11 => 5
  | b5_29 => 7

def ext : BlockKind → ℕ
  | even => 3
  | b2_11 => 4
  | b5_29 => 4

lemma capLen_eq_r_add_ext (bk : BlockKind) : bk.capLen = bk.r + bk.ext := by
  cases bk <;> rfl

lemma r_lt_four (bk : BlockKind) : bk.r < 4 := by
  cases bk <;> decide

def ifaceDenom : BlockKind → ℕ
  | even => 4
  | b2_11 => 11
  | b5_29 => 29

lemma ifaceDenom_pos (bk : BlockKind) : 0 < bk.ifaceDenom := by
  cases bk <;> decide

def eLNum : BlockKind → ℕ → ℕ
  | even, _ => 2
  | b2_11, _ => 4
  | b5_29, 0 => 3
  | b5_29, 1 => 4
  | b5_29, _ => 11

def vLNum : BlockKind → ℕ → ℕ
  | even, 0 => 1
  | even, _ => 2
  | b2_11, 0 => 2
  | b2_11, _ => 4
  | b5_29, 0 => 2
  | b5_29, 1 => 2
  | b5_29, 2 => 8
  | b5_29, _ => 11

def eRNum (bk : BlockKind) (j : ℕ) : ℕ := bk.ifaceDenom - bk.eLNum j
def vRNum (bk : BlockKind) (j : ℕ) : ℕ := bk.ifaceDenom - bk.vLNum j

noncomputable def eL (bk : BlockKind) (j : ℕ) : ℝ :=
  (bk.eLNum j : ℝ) / (bk.ifaceDenom : ℝ)

noncomputable def vL (bk : BlockKind) (j : ℕ) : ℝ :=
  (bk.vLNum j : ℝ) / (bk.ifaceDenom : ℝ)

noncomputable def eR (bk : BlockKind) (j : ℕ) : ℝ := 1 - bk.eL j
noncomputable def vR (bk : BlockKind) (j : ℕ) : ℝ := 1 - bk.vL j

lemma eLNum_le (bk : BlockKind) (j : ℕ) : bk.eLNum j ≤ bk.ifaceDenom := by
  cases bk with
  | even => simp [eLNum, ifaceDenom]
  | b2_11 => simp [eLNum, ifaceDenom]
  | b5_29 => rcases j with _ | _ | _ <;> simp [eLNum, ifaceDenom]

lemma vLNum_le (bk : BlockKind) (j : ℕ) : bk.vLNum j ≤ bk.ifaceDenom := by
  cases bk with
  | even => rcases j with _ | _ <;> simp [vLNum, ifaceDenom]
  | b2_11 => rcases j with _ | _ <;> simp [vLNum, ifaceDenom]
  | b5_29 => rcases j with _ | _ | _ | _ <;> simp [vLNum, ifaceDenom]

lemma eR_eq_num_div (bk : BlockKind) (j : ℕ) :
    bk.eR j = (bk.eRNum j : ℝ) / (bk.ifaceDenom : ℝ) := by
  unfold eR eL eRNum
  have hpos : (bk.ifaceDenom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt bk.ifaceDenom_pos)
  rw [Nat.cast_sub (bk.eLNum_le j), sub_div, div_self hpos]

lemma vR_eq_num_div (bk : BlockKind) (j : ℕ) :
    bk.vR j = (bk.vRNum j : ℝ) / (bk.ifaceDenom : ℝ) := by
  unfold vR vL vRNum
  have hpos : (bk.ifaceDenom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt bk.ifaceDenom_pos)
  rw [Nat.cast_sub (bk.vLNum_le j), sub_div, div_self hpos]

end BlockKind

/-- A sandwich `S` on `dirPath K` is a right-closed, left-open tail for `bk : BlockKind`
if its first `bk.r` arcs / `bk.r + 1` vertices have profile `(bk.eL, bk.vL)` and all remaining
arcs/vertices have profile `(= 1, ≤ 1)`. -/
structure IsOpenLeftTail (bk : BlockKind) (K : ℕ) (S : Sandwich (dirPath K)) : Prop where
  r_le : bk.r ≤ K
  edge_eq : ∀ j : ℕ, (hj : j < K) →
    S.edgeCov ⟨j, by omega⟩ ⟨j + 1, by omega⟩ = if j < bk.r then bk.eL j else 1
  vert_le : ∀ x : Fin (K + 1),
    S.vertCov x ≤ if x.1 ≤ bk.r then bk.vL x.1 else 1
  p11_bal : S.p11Balanced

/-- A sandwich `S` on `dirPath (4 + bk.r)` is a Period-4 open block for `bk : BlockKind`
if its left `bk.r` interface has `(bk.eL, bk.vL)`, interior has `(= 1, ≤ 1)`, and right `bk.r`
interface has `(1 - bk.eL, 1 - bk.vL)`. -/
structure IsPeriod4Block (bk : BlockKind) (S : Sandwich (dirPath (4 + bk.r))) : Prop where
  edge_eq : ∀ j : ℕ, (hj : j < 4 + bk.r) →
    S.edgeCov ⟨j, by omega⟩ ⟨j + 1, by omega⟩ =
      if j < bk.r then bk.eL j else if j < 4 then 1 else 1 - bk.eL (j - 4)
  vert_le : ∀ x : Fin (4 + bk.r + 1),
    S.vertCov x ≤
      if x.1 ≤ bk.r then bk.vL x.1 else if x.1 < 4 then 1 else 1 - bk.vL (x.1 - 4)
  p11_bal : S.p11Balanced

/-- Prepending one Period-4 open block `SB` onto an open tail `SK` of length `K` produces an
open tail of length `K + 4` with the identical left interface `(bk.eL, bk.vL)`. -/
theorem IsOpenLeftTail.step {bk : BlockKind} {K : ℕ}
    {SB : Sandwich (dirPath (4 + bk.r))} (hB : IsPeriod4Block bk SB)
    {SK : Sandwich (dirPath K)} (hK : IsOpenLeftTail bk K SK) :
    ∃ S' : Sandwich (dirPath (K + 4)), IsOpenLeftTail bk (K + 4) S' := by
  have hr4 : bk.r < 4 := bk.r_lt_four
  have hrK : bk.r ≤ K := hK.r_le
  let emb₀ : Fin (4 + bk.r + 1) → Fin (K + 4 + 1) := fun i => ⟨i.1, by omega⟩
  have hemb₀_inj : Function.Injective emb₀ := fun a b h => by
    simp only [emb₀, Fin.mk.injEq] at h; exact Fin.ext h
  have hemb₀_hom : (dirPath (4 + bk.r)).IsHom (dirPath (K + 4)) emb₀ := fun a b hab => by
    dsimp [dirPath, emb₀] at hab ⊢; exact hab
  let shift₄ : Fin (K + 1) → Fin (K + 4 + 1) := fun j => ⟨4 + j.1, by omega⟩
  have hsh_inj : Function.Injective shift₄ := fun a b h => by
    simp only [shift₄, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hsh_hom : (dirPath K).IsHom (dirPath (K + 4)) shift₄ := fun a b hab => by
    dsimp [dirPath, shift₄] at hab ⊢; omega
  refine ⟨(SB.map emb₀ hemb₀_hom).add (SK.map shift₄ hsh_hom), ⟨by omega, ?_, ?_, ?_⟩⟩
  · intro j hj
    rw [Sandwich.edgeCov_add]
    by_cases hj4 : j < 4
    · have hno : ¬ ∃ a b, shift₄ a = ⟨j, by omega⟩ ∧ shift₄ b = ⟨j + 1, by omega⟩ := by
        rintro ⟨a, _, ha, _⟩; simp only [shift₄, Fin.ext_iff] at ha; omega
      rw [Sandwich.edgeCov_map_eq_zero shift₄ hsh_hom hsh_inj SK hno, add_zero,
          edgeCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj SB
            (u₀ := ⟨j, by omega⟩) (v₀ := ⟨j + 1, by omega⟩) rfl rfl,
          hB.edge_eq j (by omega)]
      simp [hj4]
    · by_cases hj4r : j < 4 + bk.r
      · have hc1 : (SB.map emb₀ hemb₀_hom).edgeCov ⟨j, by omega⟩ ⟨j + 1, by omega⟩ =
            1 - bk.eL (j - 4) := by
          rw [edgeCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj SB
                (u₀ := ⟨j, by omega⟩) (v₀ := ⟨j + 1, by omega⟩) rfl rfl,
              hB.edge_eq j hj4r]
          have hnot_r : ¬ (j < bk.r) := by omega
          simp [hnot_r, hj4]
        have hc2 : (SK.map shift₄ hsh_hom).edgeCov ⟨j, by omega⟩ ⟨j + 1, by omega⟩ =
            bk.eL (j - 4) := by
          rw [edgeCov_map_eq_of_eq shift₄ hsh_hom hsh_inj SK
                (u₀ := ⟨j - 4, by omega⟩) (v₀ := ⟨j - 4 + 1, by omega⟩)
                (by ext; dsimp [shift₄]; omega) (by ext; dsimp [shift₄]; omega),
              hK.edge_eq (j - 4) (by omega)]
          have hlt_r : j - 4 < bk.r := by omega
          simp [hlt_r]
        have hnot_r : ¬ (j < bk.r) := by omega
        rw [hc1, hc2]; simp [hnot_r]
      · have hno : ¬ ∃ a b, emb₀ a = ⟨j, by omega⟩ ∧ emb₀ b = ⟨j + 1, by omega⟩ := by
          rintro ⟨_, b, _, hb⟩; simp only [emb₀, Fin.ext_iff] at hb; have := b.2; omega
        have hc2 : (SK.map shift₄ hsh_hom).edgeCov ⟨j, by omega⟩ ⟨j + 1, by omega⟩ = 1 := by
          rw [edgeCov_map_eq_of_eq shift₄ hsh_hom hsh_inj SK
                (u₀ := ⟨j - 4, by omega⟩) (v₀ := ⟨j - 4 + 1, by omega⟩)
                (by ext; dsimp [shift₄]; omega) (by ext; dsimp [shift₄]; omega),
              hK.edge_eq (j - 4) (by omega)]
          have hnot_r : ¬ (j - 4 < bk.r) := by omega
          simp [hnot_r]
        have hnot_r : ¬ (j < bk.r) := by omega
        rw [Sandwich.edgeCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj SB hno, hc2, zero_add]
        simp [hnot_r]
  · intro x
    rw [Sandwich.vertCov_add]
    by_cases hx4 : x.1 < 4
    · have hno : ¬ ∃ j, shift₄ j = x := by rintro ⟨j, hj⟩; simp only [shift₄, Fin.ext_iff] at hj; omega
      rw [Sandwich.vertCov_map_eq_zero shift₄ hsh_hom hsh_inj SK hno, add_zero,
          vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj SB (x₀ := ⟨x.1, by omega⟩) (by ext; rfl)]
      have hle := hB.vert_le ⟨x.1, by omega⟩
      simpa [hx4] using hle
    · by_cases hx4r : x.1 ≤ 4 + bk.r
      · have hc1 : (SB.map emb₀ hemb₀_hom).vertCov x ≤ 1 - bk.vL (x.1 - 4) := by
          rw [vertCov_map_eq_of_eq emb₀ hemb₀_hom hemb₀_inj SB (x₀ := ⟨x.1, by omega⟩) (by ext; rfl)]
          have hle := hB.vert_le ⟨x.1, by omega⟩
          have hnot_r : ¬ (x.1 ≤ bk.r) := by omega
          simpa [hnot_r, hx4] using hle
        have hc2 : (SK.map shift₄ hsh_hom).vertCov x ≤ bk.vL (x.1 - 4) := by
          rw [vertCov_map_eq_of_eq shift₄ hsh_hom hsh_inj SK (x₀ := ⟨x.1 - 4, by omega⟩)
                (by ext; dsimp [shift₄]; omega)]
          have hle := hK.vert_le ⟨x.1 - 4, by omega⟩
          have hle_r : x.1 - 4 ≤ bk.r := by omega
          dsimp only at hle
          simp only [hle_r, ↓reduceIte] at hle
          exact hle
        have hnot_r : ¬ (x.1 ≤ bk.r) := by omega
        simp only [hnot_r, ↓reduceIte]; linarith
      · have hno : ¬ ∃ i, emb₀ i = x := by
          rintro ⟨i, hi⟩; simp only [emb₀, Fin.ext_iff] at hi; have := i.2; omega
        have hc2 : (SK.map shift₄ hsh_hom).vertCov x ≤ 1 := by
          rw [vertCov_map_eq_of_eq shift₄ hsh_hom hsh_inj SK (x₀ := ⟨x.1 - 4, by omega⟩)
                (by ext; dsimp [shift₄]; omega)]
          have hle := hK.vert_le ⟨x.1 - 4, by omega⟩
          have hnot_r : ¬ (x.1 - 4 ≤ bk.r) := by omega
          dsimp only at hle
          simp only [hnot_r, ↓reduceIte] at hle
          exact hle
        have hnot_r : ¬ (x.1 ≤ bk.r) := by omega
        rw [Sandwich.vertCov_map_eq_zero emb₀ hemb₀_hom hemb₀_inj SB hno, zero_add]
        simpa [hnot_r] using hc2
  · refine Sandwich.p11Balanced_add ?_ ?_ <;>
      (unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map])
    · exact hB.p11_bal
    · exact hK.p11_bal

/-! ### Kernel Verification of All Three Period-4 Blocks and Caps -/

private lemma period4Block_congr {bk : BlockKind} {k : ℕ} (hk : k = 4 + bk.r)
    {S : Sandwich (dirPath k)}
    (he : ∀ j : ℕ, (hj : j < k) →
      S.edgeCov ⟨j, by omega⟩ ⟨j + 1, by omega⟩ =
        if j < bk.r then bk.eL j else if j < 4 then 1 else 1 - bk.eL (j - 4))
    (hv : ∀ x : Fin (k + 1),
      S.vertCov x ≤
        if x.1 ≤ bk.r then bk.vL x.1 else if x.1 < 4 then 1 else 1 - bk.vL (x.1 - 4))
    (hb : S.p11Balanced) :
    ∃ SB : Sandwich (dirPath (4 + bk.r)), IsPeriod4Block bk SB := by
  subst hk; exact ⟨S, ⟨he, hv, hb⟩⟩

private lemma openLeftTail_congr {bk : BlockKind} {a b : ℕ} (h : a = b)
    (ha : ∃ S : Sandwich (dirPath a), IsOpenLeftTail bk a S) :
    ∃ S : Sandwich (dirPath b), IsOpenLeftTail bk b S := by
  subst h; exact ha

private theorem exists_period4Block (bk : BlockKind) :
    ∃ SB : Sandwich (dirPath (4 + bk.r)), IsPeriod4Block bk SB := by
  cases bk with
  | even =>
    obtain ⟨S, hedge, hvert, hbal⟩ := dirPath_of_checkProfile
      (c := cert_B_even) (k := 5) (ep := [8, 16, 16, 16, 8]) (vp := [4, 8, 16, 16, 12, 8])
      (by decide) (by decide)
    have hden : (cert_B_even.denom : ℝ) = 16 := rfl
    refine period4Block_congr (k := 5) rfl (S := S) ?_ ?_ hbal
    · intro j hj
      rw [hedge j hj, hden]
      interval_cases j <;>
        (dsimp only [BlockKind.r, BlockKind.eL, BlockKind.eLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
    · intro x
      have hvx := hvert x
      rw [hden] at hvx
      have hx_lt : x.1 < 6 := x.2
      interval_cases hx : x.1 <;>
        (refine le_trans hvx ?_
         dsimp only [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
  | b2_11 =>
    obtain ⟨S, hedge, hvert, hbal⟩ := dirPath_of_checkProfile
      (c := cert_B_2_11) (k := 5) (ep := [8, 22, 22, 22, 14]) (vp := [4, 8, 22, 22, 18, 14])
      (by decide) (by decide)
    have hden : (cert_B_2_11.denom : ℝ) = 22 := rfl
    refine period4Block_congr (k := 5) rfl (S := S) ?_ ?_ hbal
    · intro j hj
      rw [hedge j hj, hden]
      interval_cases j <;>
        (dsimp only [BlockKind.r, BlockKind.eL, BlockKind.eLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
    · intro x
      have hvx := hvert x
      rw [hden] at hvx
      have hx_lt : x.1 < 6 := x.2
      interval_cases hx : x.1 <;>
        (refine le_trans hvx ?_
         dsimp only [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
  | b5_29 =>
    obtain ⟨S, hedge, hvert, hbal⟩ := dirPath_of_checkProfile
      (c := cert_B_5_29) (k := 7) (ep := [3, 4, 11, 29, 26, 25, 18]) (vp := [2, 2, 8, 11, 27, 27, 21, 18])
      (by decide) (by decide)
    have hden : (cert_B_5_29.denom : ℝ) = 29 := rfl
    refine period4Block_congr (k := 7) rfl (S := S) ?_ ?_ hbal
    · intro j hj
      rw [hedge j hj, hden]
      interval_cases j <;>
        (dsimp only [BlockKind.r, BlockKind.eL, BlockKind.eLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
    · intro x
      have hvx := hvert x
      rw [hden] at hvx
      have hx_lt : x.1 < 8 := x.2
      interval_cases hx : x.1 <;>
        (refine le_trans hvx ?_
         dsimp only [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)

private theorem exists_capTail (bk : BlockKind) :
    ∃ SC : Sandwich (dirPath bk.capLen), IsOpenLeftTail bk bk.capLen SC := by
  cases bk with
  | even =>
    obtain ⟨S, hedge, hvert, hbal⟩ := dirPath_of_checkProfile
      (c := cert_C_even) (k := 4) (ep := [8, 16, 16, 16]) (vp := [4, 8, 16, 16, 16])
      (by decide) (by decide)
    have hden : (cert_C_even.denom : ℝ) = 16 := rfl
    refine openLeftTail_congr (a := 4) rfl ⟨S, ⟨by decide, ?_, ?_, hbal⟩⟩
    · intro j hj
      rw [hedge j hj, hden]
      interval_cases j <;>
        (dsimp only [BlockKind.r, BlockKind.eL, BlockKind.eLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
    · intro x
      have hvx := hvert x
      rw [hden] at hvx
      have hx_lt : x.1 < 5 := x.2
      interval_cases hx : x.1 <;>
        (refine le_trans hvx ?_
         dsimp only [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
  | b2_11 =>
    obtain ⟨S, hedge, hvert, hbal⟩ := dirPath_of_checkProfile
      (c := cert_C_2_11) (k := 5) (ep := [4, 11, 11, 11, 11]) (vp := [2, 4, 11, 11, 11, 11])
      (by decide) (by decide)
    have hden : (cert_C_2_11.denom : ℝ) = 11 := rfl
    refine openLeftTail_congr (a := 5) rfl ⟨S, ⟨by decide, ?_, ?_, hbal⟩⟩
    · intro j hj
      rw [hedge j hj, hden]
      interval_cases j <;>
        (dsimp only [BlockKind.r, BlockKind.eL, BlockKind.eLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
    · intro x
      have hvx := hvert x
      rw [hden] at hvx
      have hx_lt : x.1 < 6 := x.2
      interval_cases hx : x.1 <;>
        (refine le_trans hvx ?_
         dsimp only [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
  | b5_29 =>
    obtain ⟨S, hedge, hvert, hbal⟩ := dirPath_of_checkProfile
      (c := cert_C_5_29) (k := 7) (ep := [3, 4, 11, 29, 29, 29, 29]) (vp := [2, 2, 8, 11, 29, 29, 29, 29])
      (by decide) (by decide)
    have hden : (cert_C_5_29.denom : ℝ) = 29 := rfl
    refine openLeftTail_congr (a := 7) rfl ⟨S, ⟨by decide, ?_, ?_, hbal⟩⟩
    · intro j hj
      rw [hedge j hj, hden]
      interval_cases j <;>
        (dsimp only [BlockKind.r, BlockKind.eL, BlockKind.eLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)
    · intro x
      have hvx := hvert x
      rw [hden] at hvx
      have hx_lt : x.1 < 8 := x.2
      interval_cases hx : x.1 <;>
        (refine le_trans hvx ?_
         dsimp only [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom]
         simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
         norm_num)

/-- **General `+4t` Open-Tail Existence Theorem** for `B_even`, `B_{2/11}`, and `B_{5/29}`:
For every `bk : BlockKind` and `t : ℕ`, `dirPath (bk.capLen + 4 * t)` admits an `IsOpenLeftTail`
sandwich with left interface `(bk.eL, bk.vL)`. -/
theorem exists_openLeftTail (bk : BlockKind) (t : ℕ) :
    ∃ S : Sandwich (dirPath (bk.capLen + 4 * t)), IsOpenLeftTail bk (bk.capLen + 4 * t) S := by
  obtain ⟨SB, hB⟩ := exists_period4Block bk
  induction t with
  | zero =>
    simpa using exists_capTail bk
  | succ t ih =>
    obtain ⟨SK, hK⟩ := ih
    exact openLeftTail_congr (by omega) (hK.step hB)

/-- **Arc-Reversed `+4t` Open-Tail Existence Theorem**:
Reversing `exists_openLeftTail bk t` via `Sandwich.reverse` gives an inward-oriented open tail
on `(dirPath (bk.capLen + 4 * t)).reverse` with identical vertex bounds and reversed edge profile. -/
theorem exists_openLeftTail_rev (bk : BlockKind) (t : ℕ) :
    let K := bk.capLen + 4 * t
    ∃ S : Sandwich (dirPath K).reverse,
      bk.r ≤ K ∧
      (∀ j : ℕ, (hj : j < K) →
        S.edgeCov ⟨j + 1, by omega⟩ ⟨j, by omega⟩ = if j < bk.r then bk.eL j else 1) ∧
      (∀ x : Fin (K + 1),
        S.vertCov x ≤ if x.1 ≤ bk.r then bk.vL x.1 else 1) ∧
      S.p11Balanced := by
  intro K
  obtain ⟨S₀, hS₀⟩ := exists_openLeftTail bk t
  refine ⟨S₀.reverse, hS₀.r_le, ?_, ?_, Sandwich.p11Balanced_reverse hS₀.p11_bal⟩
  · intro j hj
    rw [Sandwich.edgeCov_reverse]
    exact hS₀.edge_eq j hj
  · intro x
    rw [Sandwich.vertCov_reverse]
    exact hS₀.vert_le x

/-! ### Compositional Open-Path Sandwiches, Capping Theorems & Pure-Bool Checker -/

/-- Open-interface path sandwich on `pathDigraph L dirs` centered at `a` with root bound `c`
and optional Period-4 open interfaces `ifL` (on `0 .. bkL.r`) and `ifR` (on `L - bkR.r .. L`). -/
structure IsOpenPathSandwich (L : ℕ) (dirs : List Bool) (a : ℕ) (c : ℝ)
    (ifL ifR : Option BlockKind) (S : Sandwich (pathDigraph L dirs)) : Prop where
  ha : a ≤ L
  hL_ok : match ifL with
    | none => True
    | some bkL => bkL.r < a ∧ ∀ i < bkL.r, dirs.getD i false = dirs.getD 0 false
  hR_ok : match ifR with
    | none => True
    | some bkR => a + bkR.r < L ∧ ∀ j < bkR.r, dirs.getD (L - bkR.r + j) false = dirs.getD (L - 1) false
  edge_eq : ∀ i : ℕ, (hi : i < L) →
    (if dirs.getD i false then S.edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
     else S.edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) =
      match ifL with
      | some bkL =>
        if i < bkL.r then bkL.eR (bkL.r - 1 - i)
        else match ifR with
          | some bkR => if L - bkR.r ≤ i then bkR.eR (i - (L - bkR.r)) else 1
          | none => 1
      | none =>
        match ifR with
        | some bkR => if L - bkR.r ≤ i then bkR.eR (i - (L - bkR.r)) else 1
        | none => 1
  vert_le : ∀ x : Fin (L + 1),
    S.vertCov x ≤
      match ifL with
      | some bkL =>
        if x.1 ≤ bkL.r then bkL.vR (bkL.r - x.1)
        else if x.1 = a then c
        else match ifR with
          | some bkR => if L - bkR.r ≤ x.1 then bkR.vR (x.1 - (L - bkR.r)) else 1
          | none => 1
      | none =>
        if x.1 = a then c
        else match ifR with
          | some bkR => if L - bkR.r ≤ x.1 then bkR.vR (x.1 - (L - bkR.r)) else 1
          | none => 1
  p11_bal : S.p11Balanced

/-- A closed `IsOpenPathSandwich` (`ifL = none`, `ifR = none`) with `c ≤ 1` is a valid sandwich
with center coverage `≤ c`. -/
theorem IsOpenPathSandwich.toValid {L : ℕ} {dirs : List Bool} {a : ℕ} {c : ℝ}
    {S : Sandwich (pathDigraph L dirs)} (hc : c ≤ 1)
    (hS : IsOpenPathSandwich L dirs a c none none S) :
    IsValidSandwich (pathDigraph L dirs) S ∧ S.vertCov ⟨a, Nat.lt_succ_of_le hS.ha⟩ ≤ c := by
  refine ⟨⟨?_, ?_, hS.p11_bal⟩, ?_⟩
  · rintro ⟨u, v⟩ he_mem
    dsimp only
    have hadj := (mem_arcFinset _ _).mp he_mem
    dsimp [pathDigraph] at hadj
    rcases hadj with ⟨h1, hb⟩ | ⟨h1, hb⟩
    · have hu_lt : u.1 < L := by omega
      have he := hS.edge_eq u.1 hu_lt
      simp only [hb, ↓reduceIte] at he
      have hv_eq : v = ⟨u.1 + 1, by omega⟩ := Fin.ext h1
      rw [hv_eq]; exact he
    · have hv_lt : v.1 < L := by omega
      have he := hS.edge_eq v.1 hv_lt
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at he
      have hu_eq : u = ⟨v.1 + 1, by omega⟩ := Fin.ext h1
      rw [hu_eq]; exact he
  · intro x
    have hv := hS.vert_le x
    dsimp at hv
    split_ifs at hv <;> linarith
  · have hv := hS.vert_le ⟨a, Nat.lt_succ_of_le hS.ha⟩
    simpa using hv

/-- Extend `dirs` on the right by replacing the `bkR.r`-edge interface with `bkR.capLen + 4 * t`
copies of the boundary direction `dirs.getD (L - 1) false`. -/
def dirsCapRight (L : ℕ) (dirs : List Bool) (bkR : BlockKind) (t : ℕ) : List Bool :=
  dirs.take (L - bkR.r) ++ List.replicate (bkR.capLen + 4 * t) (dirs.getD (L - 1) false)

/-- Extend `dirs` on the left by replacing the `bkL.r`-edge interface with `bkL.capLen + 4 * t`
copies of the boundary direction `dirs.getD 0 false`. -/
def dirsCapLeft (dirs : List Bool) (bkL : BlockKind) (t : ℕ) : List Bool :=
  List.replicate (bkL.capLen + 4 * t) (dirs.getD 0 false) ++ dirs.drop bkL.r

/-- **Right-End Path Capping Theorem**:
Attaching `bkR`'s `+4t` open tail (or its `.reverse` when inward) onto the right open interface
of `S` closes the right end while preserving `ifL` and the center bound `c` at `a`. -/
theorem IsOpenPathSandwich.capRight {L : ℕ} {dirs : List Bool} {a : ℕ} {c : ℝ}
    {ifL : Option BlockKind} {bkR : BlockKind}
    {S : Sandwich (pathDigraph L dirs)}
    (hS : IsOpenPathSandwich L dirs a c ifL (some bkR) S) (t : ℕ)
    (hlen_dirs : dirs.length = L) :
    let L' := L + bkR.ext + 4 * t
    ∃ S' : Sandwich (pathDigraph L' (dirsCapRight L dirs bkR t)),
      IsOpenPathSandwich L' (dirsCapRight L dirs bkR t) a c ifL none S' ∧
      (dirsCapRight L dirs bkR t).length = L' := by
  intro L'
  have hL'_def : L' = L + bkR.ext + 4 * t := rfl
  have haR : a + bkR.r < L := hS.hR_ok.1
  have hdirR : ∀ j < bkR.r, dirs.getD (L - bkR.r + j) false = dirs.getD (L - 1) false := hS.hR_ok.2
  let K := bkR.capLen + 4 * t
  have hK_def : K = bkR.capLen + 4 * t := rfl
  have hK_eq : L - bkR.r + K = L' := by
    have := bkR.capLen_eq_r_add_ext; omega
  let bR := dirs.getD (L - 1) false
  let dirs' := dirsCapRight L dirs bkR t
  have hlen' : dirs'.length = L' := by
    dsimp [dirs', dirsCapRight]
    rw [List.length_append, List.length_take, hlen_dirs, List.length_replicate,
        Nat.min_eq_left (by omega)]
    exact hK_eq
  have hget_agree : ∀ i < L, dirs'.getD i false = dirs.getD i false := by
    intro i hi
    dsimp [dirs', dirsCapRight]
    by_cases hi_pre : i < L - bkR.r
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlen_dirs]; omega)]
      rw [List.getElem?_take_of_lt hi_pre, ← List.getD_eq_getElem?_getD]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen_dirs]; omega)]
      have hlen_tk : (dirs.take (L - bkR.r)).length = L - bkR.r := by simp [hlen_dirs]
      rw [hlen_tk, List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_replicate, Option.getD_some]
      have hj : i - (L - bkR.r) < bkR.r := by omega
      have heq_i : L - bkR.r + (i - (L - bkR.r)) = i := by omega
      rw [← hdirR (i - (L - bkR.r)) hj, heq_i]
  have hget_tail : ∀ j < K, dirs'.getD (L - bkR.r + j) false = bR := by
    intro j hj
    dsimp [dirs', dirsCapRight]
    have hlen_tk : (dirs.take (L - bkR.r)).length = L - bkR.r := by simp [hlen_dirs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_tk]; omega)]
    rw [hlen_tk, Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simpa [hK_def] using hj)]
    simp [bR]
  let embBase : Fin (L + 1) → Fin (L' + 1) := fun x => ⟨x.1, by omega⟩
  have hemb_inj : Function.Injective embBase := fun x y h => by
    simp only [embBase, Fin.mk.injEq] at h; exact Fin.ext h
  have hemb_hom : (pathDigraph L dirs).IsHom (pathDigraph L' dirs') embBase := by
    intro x y hxy
    dsimp [pathDigraph, embBase] at hxy ⊢
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, (hget_agree x.1 (by omega)).trans h2⟩
    · right; exact ⟨h1, (hget_agree y.1 (by omega)).trans h2⟩
  have htail_mapped : ∃ ST : Sandwich (pathDigraph L' dirs'),
      (∀ i (hi : i < L'), (if dirs'.getD i false then ST.edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
                           else ST.edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) =
        if i < L - bkR.r then 0 else if i < L then bkR.eL (i - (L - bkR.r)) else 1) ∧
      (∀ x : Fin (L' + 1), ST.vertCov x ≤
        if x.1 < L - bkR.r then 0 else if x.1 ≤ L then bkR.vL (x.1 - (L - bkR.r)) else 1) ∧
      ST.p11Balanced := by
    let embT : Fin (K + 1) → Fin (L' + 1) := fun y => ⟨L - bkR.r + y.1, by omega⟩
    have hembT_inj : Function.Injective embT := fun x y h => by
      simp only [embT, Fin.mk.injEq] at h; exact Fin.ext (by omega)
    cases hbR : bR with
    | true =>
      obtain ⟨St, hSt⟩ := exists_openLeftTail bkR t
      have hhomT : (dirPath K).IsHom (pathDigraph L' dirs') embT := by
        intro x y hxy; dsimp [dirPath] at hxy
        have hxK : x.1 < K := by omega
        dsimp [pathDigraph, embT]
        left; exact ⟨by omega, (hget_tail x.1 hxK).trans hbR⟩
      refine ⟨St.map embT hhomT, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hip : i < L - bkR.r
        · have hno1 : ¬ ∃ x y, embT x = ⟨i, by omega⟩ ∧ embT y = ⟨i + 1, by omega⟩ := by
            rintro ⟨x, _, hx, _⟩; simp only [embT, Fin.ext_iff] at hx; omega
          have hno2 : ¬ ∃ x y, embT x = ⟨i + 1, by omega⟩ ∧ embT y = ⟨i, by omega⟩ := by
            rintro ⟨_, y, _, hy⟩; simp only [embT, Fin.ext_iff] at hy; omega
          simp only [hip, ↓reduceIte]
          split_ifs
          · exact Sandwich.edgeCov_map_eq_zero embT hhomT hembT_inj St hno1
          · exact Sandwich.edgeCov_map_eq_zero embT hhomT hembT_inj St hno2
        · have hjK : i - (L - bkR.r) < K := by omega
          have hi_eq : L - bkR.r + (i - (L - bkR.r)) = i := by omega
          have hdir_i : dirs'.getD i false = true := by
            rw [← hi_eq]; exact (hget_tail _ hjK).trans hbR
          simp only [hdir_i, ↓reduceIte, hip]
          rw [edgeCov_map_eq_of_eq embT hhomT hembT_inj St
                (u₀ := ⟨i - (L - bkR.r), by omega⟩) (v₀ := ⟨i - (L - bkR.r) + 1, by omega⟩)
                (by ext; dsimp [embT]; omega) (by ext; dsimp [embT]; omega),
              hSt.edge_eq _ hjK]
          by_cases hiL : i < L
          · have hlt_r : i - (L - bkR.r) < bkR.r := by omega
            simp [hiL, hlt_r]
          · have hnot_r : ¬ (i - (L - bkR.r) < bkR.r) := by omega
            simp [hiL, hnot_r]
      · intro x
        by_cases hxp : x.1 < L - bkR.r
        · have hno : ¬ ∃ y, embT y = x := by rintro ⟨y, hy⟩; simp only [embT, Fin.ext_iff] at hy; omega
          rw [Sandwich.vertCov_map_eq_zero embT hhomT hembT_inj St hno]; simp [hxp]
        · rw [vertCov_map_eq_of_eq embT hhomT hembT_inj St (x₀ := ⟨x.1 - (L - bkR.r), by omega⟩)
                (by ext; dsimp [embT]; omega)]
          have hle := hSt.vert_le ⟨x.1 - (L - bkR.r), by omega⟩
          dsimp only at hle
          by_cases hxL : x.1 ≤ L
          · have hle_r : x.1 - (L - bkR.r) ≤ bkR.r := by omega
            simp only [hle_r, ↓reduceIte] at hle
            simp only [hxp, hxL, ↓reduceIte]; exact hle
          · have hnot_r : ¬ (x.1 - (L - bkR.r) ≤ bkR.r) := by omega
            simp only [hnot_r, ↓reduceIte] at hle
            simp only [hxp, hxL, ↓reduceIte]; exact hle
      · unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact hSt.p11_bal
    | false =>
      obtain ⟨St, _, hedge_rev, hvert_rev, hbal_rev⟩ := exists_openLeftTail_rev bkR t
      have hhomT : (dirPath K).reverse.IsHom (pathDigraph L' dirs') embT := by
        intro x y hxy; dsimp [reverse, dirPath] at hxy
        have hyK : y.1 < K := by omega
        dsimp [pathDigraph, embT]
        right; exact ⟨by omega, (hget_tail y.1 hyK).trans hbR⟩
      refine ⟨St.map embT hhomT, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hip : i < L - bkR.r
        · have hno1 : ¬ ∃ x y, embT x = ⟨i, by omega⟩ ∧ embT y = ⟨i + 1, by omega⟩ := by
            rintro ⟨x, _, hx, _⟩; simp only [embT, Fin.ext_iff] at hx; omega
          have hno2 : ¬ ∃ x y, embT x = ⟨i + 1, by omega⟩ ∧ embT y = ⟨i, by omega⟩ := by
            rintro ⟨_, y, _, hy⟩; simp only [embT, Fin.ext_iff] at hy; omega
          simp only [hip, ↓reduceIte]
          split_ifs
          · exact Sandwich.edgeCov_map_eq_zero embT hhomT hembT_inj St hno1
          · exact Sandwich.edgeCov_map_eq_zero embT hhomT hembT_inj St hno2
        · have hjK : i - (L - bkR.r) < K := by omega
          have hi_eq : L - bkR.r + (i - (L - bkR.r)) = i := by omega
          have hdir_i : dirs'.getD i false = false := by
            rw [← hi_eq]; exact (hget_tail _ hjK).trans hbR
          simp only [hdir_i, Bool.false_eq_true, ↓reduceIte, hip]
          rw [edgeCov_map_eq_of_eq embT hhomT hembT_inj St
                (u₀ := ⟨i - (L - bkR.r) + 1, by omega⟩) (v₀ := ⟨i - (L - bkR.r), by omega⟩)
                (by ext; dsimp [embT]; omega) (by ext; dsimp [embT]; omega),
              hedge_rev _ hjK]
          by_cases hiL : i < L
          · have hlt_r : i - (L - bkR.r) < bkR.r := by omega
            simp [hiL, hlt_r]
          · have hnot_r : ¬ (i - (L - bkR.r) < bkR.r) := by omega
            simp [hiL, hnot_r]
      · intro x
        by_cases hxp : x.1 < L - bkR.r
        · have hno : ¬ ∃ y, embT y = x := by rintro ⟨y, hy⟩; simp only [embT, Fin.ext_iff] at hy; omega
          rw [Sandwich.vertCov_map_eq_zero embT hhomT hembT_inj St hno]; simp [hxp]
        · rw [vertCov_map_eq_of_eq embT hhomT hembT_inj St (x₀ := ⟨x.1 - (L - bkR.r), by omega⟩)
                (by ext; dsimp [embT]; omega)]
          have hle := hvert_rev ⟨x.1 - (L - bkR.r), by omega⟩
          dsimp only at hle
          by_cases hxL : x.1 ≤ L
          · have hle_r : x.1 - (L - bkR.r) ≤ bkR.r := by omega
            simp only [hle_r, ↓reduceIte] at hle
            simp only [hxp, hxL, ↓reduceIte]; exact hle
          · have hnot_r : ¬ (x.1 - (L - bkR.r) ≤ bkR.r) := by omega
            simp only [hnot_r, ↓reduceIte] at hle
            simp only [hxp, hxL, ↓reduceIte]; exact hle
      · unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact hbal_rev
  obtain ⟨ST, hST_e, hST_v, hST_bal⟩ := htail_mapped
  refine ⟨(S.map embBase hemb_hom).add ST, ⟨by omega, ?_, trivial, ?_, ?_, ?_⟩, hlen'⟩
  · cases ifL with
    | none => trivial
    | some bkL =>
      rcases hS.hL_ok with ⟨hr_a, hdirL⟩
      refine ⟨hr_a, fun i hi => ?_⟩
      rw [hget_agree i (by omega), hget_agree 0 (by omega)]
      exact hdirL i hi
  · intro i hi
    have hadd_e : (if dirs'.getD i false then ((S.map embBase hemb_hom).add ST).edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
        else ((S.map embBase hemb_hom).add ST).edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) =
        (if dirs'.getD i false then (S.map embBase hemb_hom).edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
         else (S.map embBase hemb_hom).edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) +
        (if dirs'.getD i false then ST.edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
         else ST.edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) := by
      split_ifs <;> exact Sandwich.edgeCov_add _ _ _ _
    rw [hadd_e, hST_e i hi]
    by_cases hiL : i < L
    · have hbase_i : (if dirs'.getD i false then (S.map embBase hemb_hom).edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
          else (S.map embBase hemb_hom).edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) =
          (if dirs.getD i false then S.edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
           else S.edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) := by
        rw [hget_agree i hiL]
        split_ifs
        · exact edgeCov_map_eq_of_eq embBase hemb_hom hemb_inj S
            (u₀ := ⟨i, by omega⟩) (v₀ := ⟨i + 1, by omega⟩) rfl rfl
        · exact edgeCov_map_eq_of_eq embBase hemb_hom hemb_inj S
            (u₀ := ⟨i + 1, by omega⟩) (v₀ := ⟨i, by omega⟩) rfl rfl
      rw [hbase_i, hS.edge_eq i hiL]
      by_cases hip : i < L - bkR.r
      · have hnot_ge : ¬ (L - bkR.r ≤ i) := by omega
        cases ifL with
        | none => simp [hip, hnot_ge]
        | some bkL =>
          by_cases hil : i < bkL.r <;> simp [hil, hip, hnot_ge]
      · have hge : L - bkR.r ≤ i := by omega
        cases ifL with
        | none =>
          simp only [hge, hip, hiL, ↓reduceIte, BlockKind.eR]; ring
        | some bkL =>
          have hr_a : bkL.r < a := hS.hL_ok.1
          have hnot_l : ¬ (i < bkL.r) := by omega
          simp only [hnot_l, hge, hip, hiL, ↓reduceIte, BlockKind.eR]; ring
    · have hno1 : ¬ ∃ x y, embBase x = ⟨i, by omega⟩ ∧ embBase y = ⟨i + 1, by omega⟩ := by
        rintro ⟨_, y, _, hy⟩; simp only [embBase, Fin.ext_iff] at hy; have := y.2; omega
      have hno2 : ¬ ∃ x y, embBase x = ⟨i + 1, by omega⟩ ∧ embBase y = ⟨i, by omega⟩ := by
        rintro ⟨x, _, hx, _⟩; simp only [embBase, Fin.ext_iff] at hx; have := x.2; omega
      have hbase0 : (if dirs'.getD i false then (S.map embBase hemb_hom).edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
          else (S.map embBase hemb_hom).edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = 0 := by
        split_ifs
        · exact Sandwich.edgeCov_map_eq_zero embBase hemb_hom hemb_inj S hno1
        · exact Sandwich.edgeCov_map_eq_zero embBase hemb_hom hemb_inj S hno2
      have hnot_pre : ¬ (i < L - bkR.r) := by omega
      rw [hbase0, zero_add]
      cases ifL with
      | none => simp [hnot_pre, hiL]
      | some bkL =>
        have hr_a : bkL.r < a := hS.hL_ok.1
        have hnot_l : ¬ (i < bkL.r) := by omega
        simp [hnot_l, hnot_pre, hiL]
  · intro x
    rw [Sandwich.vertCov_add]
    have htv := hST_v x
    by_cases hxL : x.1 ≤ L
    · have hbv : (S.map embBase hemb_hom).vertCov x = S.vertCov ⟨x.1, by omega⟩ :=
        vertCov_map_eq_of_eq embBase hemb_hom hemb_inj S (by ext; rfl)
      rw [hbv]
      have hsb := hS.vert_le ⟨x.1, by omega⟩
      by_cases hxp : x.1 < L - bkR.r
      · have hnot_ge : ¬ (L - bkR.r ≤ x.1) := by omega
        simp only [hxp, ↓reduceIte] at htv
        cases ifL with
        | none =>
          simp only [hnot_ge, ↓reduceIte] at hsb ⊢
          split_ifs at hsb ⊢ <;> linarith
        | some bkL =>
          simp only [hnot_ge, ↓reduceIte] at hsb ⊢
          by_cases hxl : x.1 ≤ bkL.r
          · simp only [hxl, ↓reduceIte] at hsb ⊢; linarith
          · simp only [hxl, ↓reduceIte] at hsb ⊢
            split_ifs at hsb ⊢ <;> linarith
      · have hge : L - bkR.r ≤ x.1 := by omega
        have hne_a : x.1 ≠ a := by omega
        simp only [hxp, hxL, ↓reduceIte] at htv
        cases ifL with
        | none =>
          simp only [hne_a, hge, ↓reduceIte, BlockKind.vR] at hsb ⊢; linarith
        | some bkL =>
          have hr_a : bkL.r < a := hS.hL_ok.1
          have hnot_l : ¬ (x.1 ≤ bkL.r) := by omega
          simp only [hnot_l, hne_a, hge, ↓reduceIte, BlockKind.vR] at hsb ⊢; linarith
    · have hno : ¬ ∃ y, embBase y = x := by
        rintro ⟨y, hy⟩; simp only [embBase, Fin.ext_iff] at hy; have := y.2; omega
      rw [Sandwich.vertCov_map_eq_zero embBase hemb_hom hemb_inj S hno, zero_add]
      have hnot_pre : ¬ (x.1 < L - bkR.r) := by omega
      have hne_a : x.1 ≠ a := by omega
      simp only [hnot_pre, hxL, ↓reduceIte] at htv
      cases ifL with
      | none => simp only [hne_a, ↓reduceIte]; exact htv
      | some bkL =>
        have hr_a : bkL.r < a := hS.hL_ok.1
        have hnot_l : ¬ (x.1 ≤ bkL.r) := by omega
        simp only [hnot_l, hne_a, ↓reduceIte]; exact htv
  · refine Sandwich.p11Balanced_add ?_ hST_bal
    unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact hS.p11_bal

/-- **Left-End Path Capping Theorem**:
Attaching `bkL`'s reversed `+4t` open tail onto the left open interface of a right-closed path `S`
closes the left end and shifts the center vertex from `a` to `(bkL.ext + 4 * t) + a`. -/
theorem IsOpenPathSandwich.capLeft {L : ℕ} {dirs : List Bool} {a : ℕ} {c : ℝ}
    {bkL : BlockKind}
    {S : Sandwich (pathDigraph L dirs)}
    (hS : IsOpenPathSandwich L dirs a c (some bkL) none S) (t : ℕ)
    (hlen_dirs : dirs.length = L) :
    let extL := bkL.ext + 4 * t
    let L' := extL + L
    ∃ S' : Sandwich (pathDigraph L' (dirsCapLeft dirs bkL t)),
      IsOpenPathSandwich L' (dirsCapLeft dirs bkL t) (extL + a) c none none S' ∧
      (dirsCapLeft dirs bkL t).length = L' := by
  intro extL L'
  have hextL_def : extL = bkL.ext + 4 * t := rfl
  have hL'_def : L' = extL + L := rfl
  have hr_a : bkL.r < a := hS.hL_ok.1
  have haL : a ≤ L := hS.ha
  have hdirL : ∀ i < bkL.r, dirs.getD i false = dirs.getD 0 false := hS.hL_ok.2
  let K := bkL.capLen + 4 * t
  have hK_def : K = bkL.capLen + 4 * t := rfl
  have hK_eq : extL + bkL.r = K := by
    have := bkL.capLen_eq_r_add_ext; omega
  let bL := dirs.getD 0 false
  let dirs' := dirsCapLeft dirs bkL t
  have hlen' : dirs'.length = L' := by
    dsimp [dirs', dirsCapLeft]
    rw [List.length_append, List.length_replicate, List.length_drop, hlen_dirs]
    omega
  have hget_tail : ∀ j < K, dirs'.getD j false = bL := by
    intro j hj
    dsimp [dirs', dirsCapLeft]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [hK_def] using hj),
        List.getElem?_eq_getElem (by simpa [hK_def] using hj)]
    simp [bL]
  have hget_agree : ∀ i < L, dirs'.getD (extL + i) false = dirs.getD i false := by
    intro i hi
    by_cases hil : i < bkL.r
    · rw [hget_tail (extL + i) (by omega), hdirL i hil]
    · dsimp [dirs', dirsCapLeft]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate]
      have hidx : extL + i - K = i - bkL.r := by omega
      rw [hidx, List.getElem?_drop, show bkL.r + (i - bkL.r) = i by omega,
          ← List.getD_eq_getElem?_getD]
  let embBase : Fin (L + 1) → Fin (L' + 1) := fun x => ⟨extL + x.1, by omega⟩
  have hemb_inj : Function.Injective embBase := fun x y h => by
    simp only [embBase, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hemb_hom : (pathDigraph L dirs).IsHom (pathDigraph L' dirs') embBase := by
    intro x y hxy
    dsimp [pathDigraph, embBase] at hxy ⊢
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by omega, (hget_agree x.1 (by omega)).trans h2⟩
    · right; exact ⟨by omega, (hget_agree y.1 (by omega)).trans h2⟩
  have htail_mapped : ∃ ST : Sandwich (pathDigraph L' dirs'),
      (∀ i (hi : i < L'), (if dirs'.getD i false then ST.edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
                           else ST.edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) =
        if i < extL then 1 else if i < K then bkL.eL (K - 1 - i) else 0) ∧
      (∀ x : Fin (L' + 1), ST.vertCov x ≤
        if x.1 < extL then 1 else if x.1 ≤ K then bkL.vL (K - x.1) else 0) ∧
      ST.p11Balanced := by
    let embT : Fin (K + 1) → Fin (L' + 1) := fun y => ⟨K - y.1, by omega⟩
    have hembT_inj : Function.Injective embT := fun x y h => by
      simp only [embT, Fin.mk.injEq] at h; exact Fin.ext (by omega)
    cases hbL : bL with
    | false =>
      obtain ⟨St, hSt⟩ := exists_openLeftTail bkL t
      have hhomT : (dirPath K).IsHom (pathDigraph L' dirs') embT := by
        intro x y hxy; dsimp [dirPath] at hxy
        have hxK : x.1 < K := by omega
        dsimp [pathDigraph, embT]
        right; exact ⟨by omega, (hget_tail (K - y.1) (by omega)).trans hbL⟩
      refine ⟨St.map embT hhomT, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hiK : i < K
        · have hdir_i : dirs'.getD i false = false := (hget_tail i hiK).trans hbL
          simp only [hdir_i, Bool.false_eq_true, ↓reduceIte, hiK]
          rw [edgeCov_map_eq_of_eq embT hhomT hembT_inj St
                (u₀ := ⟨K - 1 - i, by omega⟩) (v₀ := ⟨K - 1 - i + 1, by omega⟩)
                (by ext; dsimp [embT]; omega) (by ext; dsimp [embT]; omega),
              hSt.edge_eq (K - 1 - i) (by omega)]
          by_cases hie : i < extL
          · have hnot_r : ¬ (K - 1 - i < bkL.r) := by omega
            simp [hie, hnot_r]
          · have hlt_r : K - 1 - i < bkL.r := by omega
            simp [hie, hlt_r]
        · have hie : ¬ (i < extL) := by omega
          have hno1 : ¬ ∃ x y, embT x = ⟨i, by omega⟩ ∧ embT y = ⟨i + 1, by omega⟩ := by
            rintro ⟨_, y, _, hy⟩; simp only [embT, Fin.ext_iff] at hy; omega
          have hno2 : ¬ ∃ x y, embT x = ⟨i + 1, by omega⟩ ∧ embT y = ⟨i, by omega⟩ := by
            rintro ⟨x, _, hx, _⟩; simp only [embT, Fin.ext_iff] at hx; omega
          simp only [hie, hiK, ↓reduceIte]
          split_ifs
          · exact Sandwich.edgeCov_map_eq_zero embT hhomT hembT_inj St hno1
          · exact Sandwich.edgeCov_map_eq_zero embT hhomT hembT_inj St hno2
      · intro x
        by_cases hxK : x.1 ≤ K
        · rw [vertCov_map_eq_of_eq embT hhomT hembT_inj St (x₀ := ⟨K - x.1, by omega⟩)
                (by ext; dsimp [embT]; omega)]
          have hle := hSt.vert_le ⟨K - x.1, by omega⟩
          dsimp only at hle
          by_cases hxe : x.1 < extL
          · have hnot_r : ¬ (K - x.1 ≤ bkL.r) := by omega
            simp only [hnot_r, ↓reduceIte] at hle
            simp only [hxe, ↓reduceIte]; exact hle
          · have hle_r : K - x.1 ≤ bkL.r := by omega
            simp only [hle_r, ↓reduceIte] at hle
            simp only [hxe, hxK, ↓reduceIte]; exact hle
        · have hxe : ¬ (x.1 < extL) := by omega
          have hno : ¬ ∃ y, embT y = x := by rintro ⟨y, hy⟩; simp only [embT, Fin.ext_iff] at hy; omega
          rw [Sandwich.vertCov_map_eq_zero embT hhomT hembT_inj St hno]; simp [hxe, hxK]
      · unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact hSt.p11_bal
    | true =>
      obtain ⟨St, _, hedge_rev, hvert_rev, hbal_rev⟩ := exists_openLeftTail_rev bkL t
      have hhomT : (dirPath K).reverse.IsHom (pathDigraph L' dirs') embT := by
        intro x y hxy; dsimp [reverse, dirPath] at hxy
        have hyK : y.1 < K := by omega
        dsimp [pathDigraph, embT]
        left; exact ⟨by omega, (hget_tail (K - x.1) (by omega)).trans hbL⟩
      refine ⟨St.map embT hhomT, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hiK : i < K
        · have hdir_i : dirs'.getD i false = true := (hget_tail i hiK).trans hbL
          simp only [hdir_i, ↓reduceIte, hiK]
          rw [edgeCov_map_eq_of_eq embT hhomT hembT_inj St
                (u₀ := ⟨K - 1 - i + 1, by omega⟩) (v₀ := ⟨K - 1 - i, by omega⟩)
                (by ext; dsimp [embT]; omega) (by ext; dsimp [embT]; omega),
              hedge_rev (K - 1 - i) (by omega)]
          by_cases hie : i < extL
          · have hnot_r : ¬ (K - 1 - i < bkL.r) := by omega
            simp [hie, hnot_r]
          · have hlt_r : K - 1 - i < bkL.r := by omega
            simp [hie, hlt_r]
        · have hie : ¬ (i < extL) := by omega
          have hno1 : ¬ ∃ x y, embT x = ⟨i, by omega⟩ ∧ embT y = ⟨i + 1, by omega⟩ := by
            rintro ⟨_, y, _, hy⟩; simp only [embT, Fin.ext_iff] at hy; omega
          have hno2 : ¬ ∃ x y, embT x = ⟨i + 1, by omega⟩ ∧ embT y = ⟨i, by omega⟩ := by
            rintro ⟨x, _, hx, _⟩; simp only [embT, Fin.ext_iff] at hx; omega
          simp only [hie, hiK, ↓reduceIte]
          split_ifs
          · exact Sandwich.edgeCov_map_eq_zero embT hhomT hembT_inj St hno1
          · exact Sandwich.edgeCov_map_eq_zero embT hhomT hembT_inj St hno2
      · intro x
        by_cases hxK : x.1 ≤ K
        · rw [vertCov_map_eq_of_eq embT hhomT hembT_inj St (x₀ := ⟨K - x.1, by omega⟩)
                (by ext; dsimp [embT]; omega)]
          have hle := hvert_rev ⟨K - x.1, by omega⟩
          dsimp only at hle
          by_cases hxe : x.1 < extL
          · have hnot_r : ¬ (K - x.1 ≤ bkL.r) := by omega
            simp only [hnot_r, ↓reduceIte] at hle
            simp only [hxe, ↓reduceIte]; exact hle
          · have hle_r : K - x.1 ≤ bkL.r := by omega
            simp only [hle_r, ↓reduceIte] at hle
            simp only [hxe, hxK, ↓reduceIte]; exact hle
        · have hxe : ¬ (x.1 < extL) := by omega
          have hno : ¬ ∃ y, embT y = x := by rintro ⟨y, hy⟩; simp only [embT, Fin.ext_iff] at hy; omega
          rw [Sandwich.vertCov_map_eq_zero embT hhomT hembT_inj St hno]; simp [hxe, hxK]
      · unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact hbal_rev
  obtain ⟨ST, hST_e, hST_v, hST_bal⟩ := htail_mapped
  refine ⟨(S.map embBase hemb_hom).add ST, ⟨by omega, trivial, trivial, ?_, ?_, ?_⟩, hlen'⟩
  · intro i hi
    have hadd_e : (if dirs'.getD i false then ((S.map embBase hemb_hom).add ST).edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
        else ((S.map embBase hemb_hom).add ST).edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) =
        (if dirs'.getD i false then (S.map embBase hemb_hom).edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
         else (S.map embBase hemb_hom).edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) +
        (if dirs'.getD i false then ST.edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
         else ST.edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) := by
      split_ifs <;> exact Sandwich.edgeCov_add _ _ _ _
    rw [hadd_e, hST_e i hi]
    by_cases hie : i < extL
    · have hno1 : ¬ ∃ x y, embBase x = ⟨i, by omega⟩ ∧ embBase y = ⟨i + 1, by omega⟩ := by
        rintro ⟨x, _, hx, _⟩; simp only [embBase, Fin.ext_iff] at hx; omega
      have hno2 : ¬ ∃ x y, embBase x = ⟨i + 1, by omega⟩ ∧ embBase y = ⟨i, by omega⟩ := by
        rintro ⟨_, y, _, hy⟩; simp only [embBase, Fin.ext_iff] at hy; omega
      have hbase0 : (if dirs'.getD i false then (S.map embBase hemb_hom).edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
          else (S.map embBase hemb_hom).edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = 0 := by
        split_ifs
        · exact Sandwich.edgeCov_map_eq_zero embBase hemb_hom hemb_inj S hno1
        · exact Sandwich.edgeCov_map_eq_zero embBase hemb_hom hemb_inj S hno2
      rw [hbase0, zero_add]; simp [hie]
    · have hi0 : i - extL < L := by omega
      have hdir_eq : dirs'.getD i false = dirs.getD (i - extL) false := by
        have h1 := hget_agree (i - extL) hi0
        rwa [show extL + (i - extL) = i by omega] at h1
      have hbase_i : (if dirs'.getD i false then (S.map embBase hemb_hom).edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
          else (S.map embBase hemb_hom).edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) =
          (if dirs.getD (i - extL) false then S.edgeCov ⟨i - extL, by omega⟩ ⟨i - extL + 1, by omega⟩
           else S.edgeCov ⟨i - extL + 1, by omega⟩ ⟨i - extL, by omega⟩) := by
        rw [hdir_eq]
        split_ifs
        · exact edgeCov_map_eq_of_eq embBase hemb_hom hemb_inj S
            (u₀ := ⟨i - extL, by omega⟩) (v₀ := ⟨i - extL + 1, by omega⟩)
            (by ext; dsimp [embBase]; omega) (by ext; dsimp [embBase]; omega)
        · exact edgeCov_map_eq_of_eq embBase hemb_hom hemb_inj S
            (u₀ := ⟨i - extL + 1, by omega⟩) (v₀ := ⟨i - extL, by omega⟩)
            (by ext; dsimp [embBase]; omega) (by ext; dsimp [embBase]; omega)
      rw [hbase_i, hS.edge_eq (i - extL) hi0]
      by_cases hiK : i < K
      · have hlt_r : i - extL < bkL.r := by omega
        have hidx_eq : bkL.r - 1 - (i - extL) = K - 1 - i := by omega
        simp only [hlt_r, hie, hiK, ↓reduceIte, hidx_eq, BlockKind.eR]; ring
      · have hnot_r : ¬ (i - extL < bkL.r) := by omega
        simp [hnot_r, hie, hiK]
  · intro x
    rw [Sandwich.vertCov_add]
    have htv := hST_v x
    by_cases hxe : x.1 < extL
    · have hno : ¬ ∃ y, embBase y = x := by rintro ⟨y, hy⟩; simp only [embBase, Fin.ext_iff] at hy; omega
      have hne_a : x.1 ≠ extL + a := by omega
      rw [Sandwich.vertCov_map_eq_zero embBase hemb_hom hemb_inj S hno, zero_add]
      simpa [hxe, hne_a] using htv
    · have hbv : (S.map embBase hemb_hom).vertCov x = S.vertCov ⟨x.1 - extL, by omega⟩ :=
        vertCov_map_eq_of_eq embBase hemb_hom hemb_inj S (by ext; dsimp [embBase]; omega)
      rw [hbv]
      have hsb := hS.vert_le ⟨x.1 - extL, by omega⟩
      dsimp only at hsb
      by_cases hxK : x.1 ≤ K
      · have hle_r : x.1 - extL ≤ bkL.r := by omega
        have hne_a : x.1 ≠ extL + a := by omega
        have hidx_eq : bkL.r - (x.1 - extL) = K - x.1 := by omega
        simp only [hle_r, ↓reduceIte, hidx_eq, BlockKind.vR] at hsb
        simp only [hxe, hxK, hne_a, ↓reduceIte] at htv ⊢; linarith
      · have hnot_r : ¬ (x.1 - extL ≤ bkL.r) := by omega
        simp only [hxe, hxK, ↓reduceIte] at htv
        simp only [hnot_r, ↓reduceIte] at hsb
        split_ifs at hsb ⊢
        · linarith
        · omega
        · omega
        · linarith
  · refine Sandwich.p11Balanced_add ?_ hST_bal
    unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact hS.p11_bal

/-! ### Pure-Bool Checker Lifting `RawCert` Directly to `IsOpenPathSandwich` -/

def mkOpenPathEdgeProf (denom L : ℕ) (ifL ifR : Option BlockKind) : List ℕ :=
  (List.range L).map fun i =>
    match ifL with
    | some bkL =>
      if i < bkL.r then (denom / bkL.ifaceDenom) * bkL.eRNum (bkL.r - 1 - i)
      else match ifR with
        | some bkR =>
          if L - bkR.r ≤ i then (denom / bkR.ifaceDenom) * bkR.eRNum (i - (L - bkR.r))
          else denom
        | none => denom
    | none =>
      match ifR with
      | some bkR =>
        if L - bkR.r ≤ i then (denom / bkR.ifaceDenom) * bkR.eRNum (i - (L - bkR.r))
        else denom
      | none => denom

def mkOpenPathVertProf (denom L a rootCapNum : ℕ) (ifL ifR : Option BlockKind) : List ℕ :=
  (List.range (L + 1)).map fun x =>
    match ifL with
    | some bkL =>
      if x ≤ bkL.r then (denom / bkL.ifaceDenom) * bkL.vRNum (bkL.r - x)
      else if x = a then rootCapNum
      else match ifR with
        | some bkR =>
          if L - bkR.r ≤ x then (denom / bkR.ifaceDenom) * bkR.vRNum (x - (L - bkR.r))
          else denom
        | none => denom
    | none =>
      if x = a then rootCapNum
      else match ifR with
        | some bkR =>
          if L - bkR.r ≤ x then (denom / bkR.ifaceDenom) * bkR.vRNum (x - (L - bkR.r))
          else denom
        | none => denom

def checkOpenPathCert (c : RawCert) (dirs : List Bool) (a rootCapNum : ℕ)
    (ifL ifR : Option BlockKind) : Bool :=
  let L := dirs.length
  checkCertIsPath c L dirs &&
  decide (a ≤ L) &&
  decide (2 * rootCapNum ≤ c.denom) &&
  (match ifL with
   | none => true
   | some bkL =>
     decide (c.denom % bkL.ifaceDenom = 0) &&
     decide (bkL.r < a) &&
     (List.range bkL.r).all (fun i => decide (dirs.getD i false = dirs.getD 0 false))) &&
  (match ifR with
   | none => true
   | some bkR =>
     decide (c.denom % bkR.ifaceDenom = 0) &&
     decide (a + bkR.r < L) &&
     (List.range bkR.r).all (fun j => decide (dirs.getD (L - bkR.r + j) false = dirs.getD (L - 1) false))) &&
  c.checkProfile (mkOpenPathEdgeProf c.denom L ifL ifR)
                 (mkOpenPathVertProf c.denom L a rootCapNum ifL ifR) 0

private lemma scale_div_eq {denom d num : ℕ} (hd_pos : 0 < d) (hdvd : denom % d = 0) (hden_pos : (0 : ℝ) < (denom : ℝ)) :
    (((denom / d) * num : ℕ) : ℝ) / (denom : ℝ) = (num : ℝ) / (d : ℝ) := by
  have hm : d * (denom / d) = denom := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
  have hden_ne : (denom : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hmR : (d : ℝ) * ((denom / d : ℕ) : ℝ) = (denom : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_mul, div_eq_div_iff hden_ne hd_ne]
  calc ((denom / d : ℕ) : ℝ) * (num : ℝ) * (d : ℝ)
      = (num : ℝ) * ((d : ℝ) * ((denom / d : ℕ) : ℝ)) := by ring
    _ = (num : ℝ) * (denom : ℝ) := by rw [hmR]

/-- **Soundness of `checkOpenPathCert`**:
A single `by decide` check of `checkOpenPathCert c dirs a rootCapNum ifL ifR = true`
produces an `IsOpenPathSandwich dirs.length dirs a (1 / 2) ifL ifR`! -/
theorem checkOpenPathCert_sound (c : RawCert) (dirs : List Bool) (a rootCapNum : ℕ)
    (ifL ifR : Option BlockKind)
    (hok : checkOpenPathCert c dirs a rootCapNum ifL ifR = true) :
    ∃ S : Sandwich (pathDigraph dirs.length dirs),
      IsOpenPathSandwich dirs.length dirs a (1 / 2) ifL ifR S := by
  unfold checkOpenPathCert at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨hc_path, ha_le⟩, hcap⟩, hL_chk⟩, hR_chk⟩, hprof⟩
  simp only [decide_eq_true_eq] at ha_le hcap
  obtain ⟨hn, hlen_a, harc, hhom⟩ := checkCertIsPath_props hc_path
  obtain ⟨S₀, hedge, hvert, hbal⟩ := RawCert.checkProfile_sound _ _ _ _ hprof
  have hden_pos : (0 : ℝ) < (c.denom : ℝ) := by
    simp only [RawCert.checkProfile, RawCert.checkHoms, Bool.and_eq_true, decide_eq_true_eq] at hprof
    exact Nat.cast_pos.mpr hprof.1.1.1.1.1.1.1
  have hden_ne : (c.denom : ℝ) ≠ 0 := ne_of_gt hden_pos
  let L := dirs.length
  let e : Fin c.n ≃ Fin (L + 1) := finCongr hn
  refine ⟨S₀.map e hhom, ⟨ha_le, ?_, ?_, ?_, ?_, ?_⟩⟩
  · cases ifL with
    | none => trivial
    | some bkL =>
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hL_chk
      exact ⟨hL_chk.1.2, hL_chk.2⟩
  · cases ifR with
    | none => trivial
    | some bkR =>
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hR_chk
      exact ⟨hR_chk.1.2, hR_chk.2⟩
  · intro i hi
    have hget := harc i hi
    have he0 := hedge i (by omega) (by rw [hget]; split_ifs <;> omega) (by rw [hget]; split_ifs <;> omega)
    have hlhs : (if dirs.getD i false then (S₀.map e hhom).edgeCov ⟨i, by omega⟩ ⟨i + 1, by omega⟩
                 else (S₀.map e hhom).edgeCov ⟨i + 1, by omega⟩ ⟨i, by omega⟩) =
        ((mkOpenPathEdgeProf c.denom L ifL ifR).getD i 0 : ℝ) / (c.denom : ℝ) := by
      cases hb : dirs.getD i false
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hget ⊢
        have hp1 : (⟨(c.arcs.getD i (0, 0)).1, by rw [hget]; omega⟩ : Fin c.n) = ⟨i + 1, by omega⟩ := by ext; dsimp only; rw [hget]
        have hp2 : (⟨(c.arcs.getD i (0, 0)).2, by rw [hget]; omega⟩ : Fin c.n) = ⟨i, by omega⟩ := by ext; dsimp only; rw [hget]
        rw [hp1, hp2] at he0
        rw [edgeCov_map_eq_of_eq e hhom e.injective S₀ (u₀ := ⟨i + 1, by omega⟩) (v₀ := ⟨i, by omega⟩)
              (by ext; simp [e]) (by ext; simp [e]), he0]
      · simp only [hb, ↓reduceIte] at hget ⊢
        have hp1 : (⟨(c.arcs.getD i (0, 0)).1, by rw [hget]; omega⟩ : Fin c.n) = ⟨i, by omega⟩ := by ext; dsimp only; rw [hget]
        have hp2 : (⟨(c.arcs.getD i (0, 0)).2, by rw [hget]; omega⟩ : Fin c.n) = ⟨i + 1, by omega⟩ := by ext; dsimp only; rw [hget]
        rw [hp1, hp2] at he0
        rw [edgeCov_map_eq_of_eq e hhom e.injective S₀ (u₀ := ⟨i, by omega⟩) (v₀ := ⟨i + 1, by omega⟩)
              (by ext; simp [e]) (by ext; simp [e]), he0]
    rw [hlhs]
    have hprof_get : (mkOpenPathEdgeProf c.denom L ifL ifR).getD i 0 =
        match ifL with
        | some bkL =>
          if i < bkL.r then (c.denom / bkL.ifaceDenom) * bkL.eRNum (bkL.r - 1 - i)
          else match ifR with
            | some bkR => if L - bkR.r ≤ i then (c.denom / bkR.ifaceDenom) * bkR.eRNum (i - (L - bkR.r)) else c.denom
            | none => c.denom
        | none =>
          match ifR with
          | some bkR => if L - bkR.r ≤ i then (c.denom / bkR.ifaceDenom) * bkR.eRNum (i - (L - bkR.r)) else c.denom
          | none => c.denom := by
      unfold mkOpenPathEdgeProf
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      simp only [Option.map_some, Option.getD_some]
      cases ifL <;> rfl
    rw [hprof_get]
    cases ifL with
    | none =>
      cases ifR with
      | none => dsimp only; exact div_self hden_ne
      | some bkR =>
        dsimp only [L]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_chk
        split_ifs
        · rw [scale_div_eq bkR.ifaceDenom_pos hR_chk.1.1 hden_pos, ← bkR.eR_eq_num_div]
        · exact div_self hden_ne
    | some bkL =>
      dsimp only [L]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hL_chk
      split_ifs with hil
      · rw [scale_div_eq bkL.ifaceDenom_pos hL_chk.1.1 hden_pos, ← bkL.eR_eq_num_div]
      · cases ifR with
        | none => dsimp only; exact div_self hden_ne
        | some bkR =>
          dsimp only
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_chk
          split_ifs
          · rw [scale_div_eq bkR.ifaceDenom_pos hR_chk.1.1 hden_pos, ← bkR.eR_eq_num_div]
          · exact div_self hden_ne
  · intro x
    rw [vertCov_map_eq_of_eq e hhom e.injective S₀ (x₀ := ⟨x.1, by omega⟩) (by ext; rfl)]
    have hv0 := hvert ⟨x.1, by omega⟩
    have hprof_get : (mkOpenPathVertProf c.denom L a rootCapNum ifL ifR).getD x.1 0 =
        match ifL with
        | some bkL =>
          if x.1 ≤ bkL.r then (c.denom / bkL.ifaceDenom) * bkL.vRNum (bkL.r - x.1)
          else if x.1 = a then rootCapNum
          else match ifR with
            | some bkR => if L - bkR.r ≤ x.1 then (c.denom / bkR.ifaceDenom) * bkR.vRNum (x.1 - (L - bkR.r)) else c.denom
            | none => c.denom
        | none =>
          if x.1 = a then rootCapNum
          else match ifR with
            | some bkR => if L - bkR.r ≤ x.1 then (c.denom / bkR.ifaceDenom) * bkR.vRNum (x.1 - (L - bkR.r)) else c.denom
            | none => c.denom := by
      unfold mkOpenPathVertProf
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.2]
      simp only [Option.map_some, Option.getD_some]
      cases ifL <;> rfl
    change S₀.vertCov ⟨x.1, _⟩ ≤ ((mkOpenPathVertProf c.denom L a rootCapNum ifL ifR).getD x.1 0 : ℝ) / (c.denom : ℝ) at hv0
    rw [hprof_get] at hv0
    have hcap_le : (rootCapNum : ℝ) / (c.denom : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden_pos]
      have hcapR : (2 : ℝ) * (rootCapNum : ℝ) ≤ (c.denom : ℝ) := by exact_mod_cast hcap
      linarith
    cases ifL with
    | none =>
      cases ifR with
      | none =>
        dsimp only [L] at hv0 ⊢
        by_cases hxa : x.1 = a
        · simp only [hxa, ↓reduceIte] at hv0 ⊢; exact le_trans hv0 hcap_le
        · simp only [hxa, ↓reduceIte] at hv0 ⊢; rwa [div_self hden_ne] at hv0
      | some bkR =>
        dsimp only [L] at hv0 ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_chk
        by_cases hxa : x.1 = a
        · simp only [hxa, ↓reduceIte] at hv0 ⊢; exact le_trans hv0 hcap_le
        · simp only [hxa, ↓reduceIte] at hv0 ⊢
          by_cases hxr : dirs.length - bkR.r ≤ x.1
          · simp only [hxr, ↓reduceIte] at hv0 ⊢
            rwa [scale_div_eq bkR.ifaceDenom_pos hR_chk.1.1 hden_pos, ← bkR.vR_eq_num_div] at hv0
          · simp only [hxr, ↓reduceIte] at hv0 ⊢
            rwa [div_self hden_ne] at hv0
    | some bkL =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hL_chk
      cases ifR with
      | none =>
        dsimp only [L] at hv0 ⊢
        by_cases hxl : x.1 ≤ bkL.r
        · simp only [hxl, ↓reduceIte] at hv0 ⊢
          rwa [scale_div_eq bkL.ifaceDenom_pos hL_chk.1.1 hden_pos, ← bkL.vR_eq_num_div] at hv0
        · simp only [hxl, ↓reduceIte] at hv0 ⊢
          by_cases hxa : x.1 = a
          · simp only [hxa, ↓reduceIte] at hv0 ⊢; exact le_trans hv0 hcap_le
          · simp only [hxa, ↓reduceIte] at hv0 ⊢; rwa [div_self hden_ne] at hv0
      | some bkR =>
        dsimp only [L] at hv0 ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_chk
        by_cases hxl : x.1 ≤ bkL.r
        · simp only [hxl, ↓reduceIte] at hv0 ⊢
          rwa [scale_div_eq bkL.ifaceDenom_pos hL_chk.1.1 hden_pos, ← bkL.vR_eq_num_div] at hv0
        · simp only [hxl, ↓reduceIte] at hv0 ⊢
          by_cases hxa : x.1 = a
          · simp only [hxa, ↓reduceIte] at hv0 ⊢; exact le_trans hv0 hcap_le
          · simp only [hxa, ↓reduceIte] at hv0 ⊢
            by_cases hxr : dirs.length - bkR.r ≤ x.1
            · simp only [hxr, ↓reduceIte] at hv0 ⊢
              rwa [scale_div_eq bkR.ifaceDenom_pos hR_chk.1.1 hden_pos, ← bkR.vR_eq_num_div] at hv0
            · simp only [hxr, ↓reduceIte] at hv0 ⊢
              rwa [div_self hden_ne] at hv0
  · unfold Sandwich.p11Balanced
    simp only [Sandwich.kindWeight_map]
    simp only [Nat.cast_zero, zero_div, add_zero] at hbal
    exact hbal

/-! ### Path Reflection Symmetry (`(b, a) ↦ (a, b)`) -/

/-- Reflect a direction list `dirs` of length `a + b` end-to-end (`i ↦ (a + b - 1) - i` and flip
each edge sign), mapping center `b` of a `(b, a)` path to center `a` of an `(a, b)` path. -/
def reflectDirs (dirs : List Bool) : List Bool :=
  dirs.reverse.map (! ·)

lemma length_reflectDirs (dirs : List Bool) : (reflectDirs dirs).length = dirs.length := by
  simp [reflectDirs]

theorem validPathSandwich_reflect {a b : ℕ} {dirs : List Bool}
    (hlen : dirs.length = b + a)
    {S : Sandwich (pathDigraph (b + a) dirs)}
    (hv : IsValidSandwich (pathDigraph (b + a) dirs) S)
    (hcov : S.vertCov ⟨b, by omega⟩ ≤ 1 / 2) :
    ∃ S' : Sandwich (pathDigraph (a + b) (reflectDirs dirs)),
      IsValidSandwich (pathDigraph (a + b) (reflectDirs dirs)) S' ∧
      S'.vertCov ⟨a, by omega⟩ ≤ 1 / 2 := by
  let φ : Fin (b + a + 1) → Fin (a + b + 1) := fun x => ⟨a + b - x.1, by omega⟩
  let φinv : Fin (a + b + 1) → Fin (b + a + 1) := fun y => ⟨a + b - y.1, by omega⟩
  have hφ_inj : Function.Injective φ := fun x y h => by
    simp only [φ, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hget_ref : ∀ j < a + b, (reflectDirs dirs).getD j false = !dirs.getD (a + b - 1 - j) false := by
    intro j hj
    unfold reflectDirs
    have hj_len : j < dirs.reverse.length := by simp [hlen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj_len]
    simp only [Option.map_some, Option.getD_some, List.getElem_reverse]
    have hidx : dirs.length - 1 - j = a + b - 1 - j := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp [hidx]
  have hhom : (pathDigraph (b + a) dirs).IsHom (pathDigraph (a + b) (reflectDirs dirs)) φ := by
    intro x y hxy
    dsimp [pathDigraph, φ] at hxy ⊢
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      have hj : a + b - y.1 < a + b := by omega
      refine ⟨by omega, ?_⟩
      rw [hget_ref _ hj, show a + b - 1 - (a + b - y.1) = x.1 by omega, h2]; rfl
    · left
      have hj : a + b - x.1 < a + b := by omega
      refine ⟨by omega, ?_⟩
      rw [hget_ref _ hj, show a + b - 1 - (a + b - x.1) = y.1 by omega, h2]; rfl
  refine ⟨S.map φ hhom, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ he_mem
    dsimp only
    have hadj := (mem_arcFinset _ _).mp he_mem
    rw [edgeCov_map_eq_of_eq φ hhom hφ_inj S (u₀ := φinv u) (v₀ := φinv v)
          (by ext; dsimp [φ, φinv]; omega) (by ext; dsimp [φ, φinv]; omega)]
    refine hv.edgeCov_eq_one ?_
    dsimp [pathDigraph, φinv] at hadj ⊢
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      have hu_lt : u.1 < a + b := by omega
      rw [hget_ref u.1 hu_lt] at h2
      have hfalse : dirs.getD (a + b - 1 - u.1) false = false := by
        cases hd : dirs.getD (a + b - 1 - u.1) false
        · rfl
        · rw [hd] at h2; exact Bool.noConfusion h2
      refine ⟨by omega, ?_⟩
      rwa [show a + b - v.1 = a + b - 1 - u.1 by omega]
    · left
      have hv_lt : v.1 < a + b := by omega
      rw [hget_ref v.1 hv_lt] at h2
      have htrue : dirs.getD (a + b - 1 - v.1) false = true := by
        cases hd : dirs.getD (a + b - 1 - v.1) false
        · rw [hd] at h2; exact Bool.noConfusion h2
        · rfl
      refine ⟨by omega, ?_⟩
      rwa [show a + b - u.1 = a + b - 1 - v.1 by omega]
  · intro x
    rw [vertCov_map_eq_of_eq φ hhom hφ_inj S (x₀ := φinv x) (by ext; dsimp [φ, φinv]; omega)]
    exact hv.vert_le_one _
  · unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact hv.p11_bal
  · rw [vertCov_map_eq_of_eq φ hhom hφ_inj S (x₀ := ⟨b, by omega⟩) (by ext; dsimp [φ]; omega)]
    exact hcov

end Digraph
end TasTrees
