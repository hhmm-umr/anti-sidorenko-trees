import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TasTrees.SmallGraphs

/-!
# Finite Oriented Forests: Leaf Existence and Isomorphic-Pair Closure

This module provides the finite-forest structural lemmas needed for our
tree-entropy and sandwich proofs:
- `underlying`: underlying simple graph of a digraph,
- `IsForest`: oriented digraph with acyclic underlying graph,
- `IsForest.induce`: induced subdigraphs of forests are forests,
- `IsForest.exists_leaf`: every finite oriented forest with at least one arc
  contains a vertex of undirected degree `1`,
- `IsForest.isoPairGadget`: `isoPairGadget C r` is a forest whenever `C` is a forest.
-/

open Finset BigOperators

namespace TasTrees
namespace Digraph

variable {V : Type*}

/-- Underlying simple graph of a digraph `D`. -/
def underlying (D : Digraph V) : SimpleGraph V where
  Adj u v := D.Adj u v ∨ D.Adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by rcases h with h | h <;> exact D.loopless v h⟩

instance instDecidableRelUnderlying (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel D.underlying.Adj :=
  fun u v => inferInstanceAs (Decidable (D.Adj u v ∨ D.Adj v u))

/-- A digraph is an oriented forest if it is oriented and its underlying graph is acyclic. -/
def IsForest (D : Digraph V) : Prop :=
  D.IsOriented ∧ D.underlying.IsAcyclic

/-- Undirected degree of vertex `v` in `D`. -/
def udeg [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun u => D.Adj u v ∨ D.Adj v u)).card

/-- Induced subdigraph on a subtype `p : V → Prop`. -/
def induce (D : Digraph V) (p : V → Prop) : Digraph {v : V // p v} where
  Adj u v := D.Adj u.1 v.1
  loopless u := D.loopless u.1

instance instDecidableRelInduce (D : Digraph V) [DecidableRel D.Adj] (p : V → Prop) :
    DecidableRel (D.induce p).Adj :=
  fun u v => inferInstanceAs (Decidable (D.Adj u.1 v.1))

lemma IsForest.induce {D : Digraph V} (hD : D.IsForest) (p : V → Prop) :
    (D.induce p).IsForest := by
  refine ⟨fun u v h1 h2 => hD.1 u.1 v.1 h1 h2, ?_⟩
  have hle : (D.induce p).underlying ≤ D.underlying.induce {v : V | p v} := fun _ _ h => h
  exact (hD.2.induce {v : V | p v}).anti hle

/-- Every finite oriented forest with at least one arc has a leaf (a vertex with a unique
undirected neighbor). -/
theorem IsForest.exists_leaf [Fintype V] [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsForest) (harc : ∃ u v, D.Adj u v) :
    ∃ ℓ p : V, ℓ ≠ p ∧ ∀ x, D.underlying.Adj x ℓ ↔ x = p := by
  obtain ⟨u₀, v₀, huv₀⟩ := harc
  let G := D.underlying
  let c : G.ConnectedComponent := G.connectedComponentMk u₀
  have htree : (G.induce c.supp).IsTree := hD.2.isTree_connectedComponent c
  let H := G.induce c.supp
  let _ : DecidablePred (· ∈ c.supp) := Classical.decPred _
  let _ : Fintype c.supp := Subtype.fintype (· ∈ c.supp)
  let _ : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  have hv₀_mem : v₀ ∈ c.supp :=
    SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (Or.inl huv₀)).symm
  have hu₀_mem : u₀ ∈ c.supp := rfl
  have hne₀ : u₀ ≠ v₀ := fun h => D.loopless u₀ (h ▸ huv₀)
  have hcard_ge : 2 ≤ Fintype.card c.supp := by
    have h1 : (⟨u₀, hu₀_mem⟩ : c.supp) ≠ ⟨v₀, hv₀_mem⟩ := fun h => hne₀ (congrArg Subtype.val h)
    exact Fintype.one_lt_card_iff.mpr ⟨⟨u₀, hu₀_mem⟩, ⟨v₀, hv₀_mem⟩, h1⟩
  have hedge : H.edgeFinset.card + 1 = Fintype.card c.supp := htree.card_edgeFinset
  have hsum : ∑ x : c.supp, H.degree x = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hdeg_pos : ∀ x : c.supp, 1 ≤ H.degree x := by
    intro x
    have hother : ∃ y : c.supp, y ≠ x := by
      by_cases hx : x = ⟨u₀, hu₀_mem⟩
      · exact ⟨⟨v₀, hv₀_mem⟩, fun h => hne₀ (congrArg Subtype.val (h.trans hx)).symm⟩
      · exact ⟨⟨u₀, hu₀_mem⟩, Ne.symm hx⟩
    obtain ⟨y, hyx⟩ := hother
    obtain ⟨w⟩ := htree.1 x y
    cases w with
    | nil => exact False.elim (hyx rfl)
    | @cons _ z _ hadj _ =>
      have hz : z ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x z).mpr hadj
      exact Finset.card_pos.mpr ⟨z, hz⟩
  have hex : ∃ x : c.supp, H.degree x = 1 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ x : c.supp, 2 ≤ H.degree x := fun x => by
      have h1 := hdeg_pos x
      have h2 := hall x
      omega
    have hsum_ge : 2 * Fintype.card c.supp ≤ ∑ x : c.supp, H.degree x := by
      calc
        2 * Fintype.card c.supp = ∑ _x : c.supp, 2 := by simp [mul_comm]
        _ ≤ ∑ x : c.supp, H.degree x := Finset.sum_le_sum fun x _ => hge2 x
    omega
  obtain ⟨⟨ℓ, hℓmem⟩, hdeg1⟩ := hex
  obtain ⟨⟨p, hpmem⟩, hp_eq⟩ := Finset.card_eq_one.mp hdeg1
  refine ⟨ℓ, p, ?_, ?_⟩
  · have hadj : H.Adj ⟨ℓ, hℓmem⟩ ⟨p, hpmem⟩ := by
      have hmem : (⟨p, hpmem⟩ : c.supp) ∈ H.neighborFinset ⟨ℓ, hℓmem⟩ := by
        rw [hp_eq]; exact mem_singleton_self _
      exact (SimpleGraph.mem_neighborFinset H _ _).mp hmem
    exact G.ne_of_adj hadj
  · intro x
    constructor
    · intro hx
      have hxmem : x ∈ c.supp :=
        SimpleGraph.ConnectedComponent.eq.mpr
          ((SimpleGraph.Adj.reachable hx).trans (SimpleGraph.ConnectedComponent.eq.mp hℓmem))
      have hmem : (⟨x, hxmem⟩ : c.supp) ∈ H.neighborFinset ⟨ℓ, hℓmem⟩ :=
        (SimpleGraph.mem_neighborFinset H _ _).mpr hx.symm
      rw [hp_eq, mem_singleton] at hmem
      exact congrArg Subtype.val hmem
    · intro hxp
      rw [hxp]
      have hmem : (⟨p, hpmem⟩ : c.supp) ∈ H.neighborFinset ⟨ℓ, hℓmem⟩ := by
        rw [hp_eq]; exact mem_singleton_self _
      exact ((SimpleGraph.mem_neighborFinset H _ _).mp hmem).symm

/-- `isoPairGadget C r` is a forest whenever `C` is a forest. -/
lemma IsForest.isoPairGadget [DecidableEq V] {C : Digraph V} (hC : C.IsForest) (r : V) :
    (Digraph.isoPairGadget C r).IsForest := by
  let G0Adj : Option (V ⊕ V) → Option (V ⊕ V) → Prop := fun a b =>
    (∃ x y, a = some (Sum.inl x) ∧ b = some (Sum.inl y) ∧ C.underlying.Adj x y) ∨
    (∃ x y, a = some (Sum.inr x) ∧ b = some (Sum.inr y) ∧ C.underlying.Adj x y)
  let G0 : SimpleGraph (Option (V ⊕ V)) :=
    { Adj := G0Adj
      symm := ⟨fun a b h => by
        rcases h with ⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩
        · exact Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩
        · exact Or.inr ⟨y, x, rfl, rfl, hxy.symm⟩⟩
      loopless := ⟨fun a h => by
        rcases h with ⟨x, y, h1, h2, hxy⟩ | ⟨x, y, h1, h2, hxy⟩
        · rw [h1] at h2; cases h2; exact C.underlying.loopless.irrefl _ hxy
        · rw [h1] at h2; cases h2; exact C.underlying.loopless.irrefl _ hxy⟩ }
  have hG0_reach : ∀ {a b : Option (V ⊕ V)}, G0.Reachable a b →
      (a = none ∧ b = none) ∨
      (∃ x y, a = some (Sum.inl x) ∧ b = some (Sum.inl y)) ∨
      (∃ x y, a = some (Sum.inr x) ∧ b = some (Sum.inr y)) := by
    intro a b ⟨w⟩
    induction w with
    | @nil u =>
      cases u with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some s => cases s with
        | inl x => exact Or.inr (Or.inl ⟨x, x, rfl, rfl⟩)
        | inr x => exact Or.inr (Or.inr ⟨x, x, rfl, rfl⟩)
    | @cons x y z hadj _ ih =>
      rcases hadj with ⟨x0, y0, rfl, rfl, _⟩ | ⟨x0, y0, rfl, rfl, _⟩
      · rcases ih with ⟨h, _⟩ | ⟨_, u, _, hz⟩ | ⟨_, _, h, _⟩
        · cases h
        · exact Or.inr (Or.inl ⟨x0, u, rfl, hz⟩)
        · cases h
      · rcases ih with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, u, _, hz⟩
        · cases h
        · cases h
        · exact Or.inr (Or.inr ⟨x0, u, rfl, hz⟩)
  -- `G0` is acyclic via projection `proj : G0 →g C.underlying` (injective on each component!).
  let proj : G0 →g C.underlying :=
    { toFun := fun o => match o with
        | none => r
        | some (Sum.inl x) => x
        | some (Sum.inr x) => x
      map_rel' := fun {a b} h => by
        rcases h with ⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩ <;> exact hxy }
  have hG0_acyc : G0.IsAcyclic := by
    intro a c hc
    have hstay : ∀ x ∈ c.support, ∀ y ∈ c.support, proj x = proj y → x = y := by
      intro x hx y hy hpeq
      have hrx : G0.Reachable a x := ⟨c.takeUntil x hx⟩
      have hry : G0.Reachable a y := ⟨c.takeUntil y hy⟩
      have hrxy : G0.Reachable x y := hrx.symm.trans hry
      rcases hG0_reach hrxy with ⟨rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩
      · rfl
      · dsimp [proj] at hpeq; rw [hpeq]
      · dsimp [proj] at hpeq; rw [hpeq]
    -- Show `c.map proj` is a cycle in `C.underlying`!
    have hc_map : (c.map proj).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, ?_, ?_⟩
      · -- `IsTrail`: `edges.Nodup`
        rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
        refine List.Nodup.map_on ?_ hc.edges_nodup
        intro e₁ he₁ e₂ he₂ heq
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        have hu₁ : u₁ ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c he₁
        have hv₁ : v₁ ∈ c.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges c he₁
        have hu₂ : u₂ ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c he₂
        have hv₂ : v₂ ∈ c.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges c he₂
        change s(proj u₁, proj v₁) = s(proj u₂, proj v₂) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hstay u₁ hu₁ u₂ hu₂ h1, hstay v₁ hv₁ v₂ hv₂ h2]
        · rw [hstay u₁ hu₁ v₂ hv₂ h1, hstay v₁ hv₁ u₂ hu₂ h2, Sym2.eq_swap]
      · intro hnil
        have hlen : (c.map proj).length = 0 := by rw [hnil]; rfl
        rw [SimpleGraph.Walk.length_map] at hlen
        have h3 := hc.three_le_length
        omega
      · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
        refine List.Nodup.map_on ?_ hc.support_nodup
        intro x hx y hy hpeq
        exact hstay x (List.mem_of_mem_tail hx) y (List.mem_of_mem_tail hy) hpeq
    exact hC.2 (c.map proj) hc_map
  -- Step 1: Add bridge `(some (inl r), none)` to `G0`.
  have hnr1 : ¬ G0.Reachable (some (Sum.inl r)) none := by
    intro hr
    rcases hG0_reach hr with ⟨h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  let G1 := G0 ⊔ SimpleGraph.fromEdgeSet {s(some (Sum.inl r), none)}
  have hG1_acyc : G1.IsAcyclic :=
    SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mpr ⟨hG0_acyc, fun hr => False.elim (hnr1 hr)⟩
  -- Step 2: Add bridge `(none, some (inr r))` to `G1`.
  have hnr2 : ¬ G1.Reachable none (some (Sum.inr r)) := by
    intro ⟨w⟩
    have hinv : ∀ {a b : Option (V ⊕ V)} (p : G1.Walk a b),
        (∃ y, a = some (Sum.inr y)) ↔ (∃ y, b = some (Sum.inr y)) := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons x y z hadj _ ih =>
        have hstep : (∃ u, x = some (Sum.inr u)) ↔ (∃ u, y = some (Sum.inr u)) := by
          rcases hadj with h0 | h1
          · rcases h0 with ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩ <;> simp
          · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h1
            rcases h1.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        exact hstep.trans ih
    have := (hinv w).mpr ⟨r, rfl⟩
    rcases this with ⟨_, h⟩; cases h
  let G2 := G1 ⊔ SimpleGraph.fromEdgeSet {s(none, some (Sum.inr r))}
  have hG2_acyc : G2.IsAcyclic :=
    SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mpr ⟨hG1_acyc, fun hr => False.elim (hnr2 hr)⟩
  refine ⟨?_, ?_⟩
  · intro a b h1 h2
    cases a with
    | none =>
      cases b with
      | none => exact h1
      | some s => cases s with
        | inl _ => exact h1
        | inr _ => exact h2
    | some s => cases s with
      | inl x => cases b with
        | none => exact h2
        | some s' => cases s' with
          | inl y => exact hC.1 x y h1 h2
          | inr _ => exact h1
      | inr x => cases b with
        | none => exact h1
        | some s' => cases s' with
          | inl _ => exact h1
          | inr y => exact hC.1 x y h1 h2
  · refine hG2_acyc.anti ?_
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rcases hab with h | h <;> exact False.elim h
      | some s => cases s with
        | inl x =>
          rcases hab with h | h
          · exact False.elim h
          · change x = r at h; subst h
            left; right; simp [SimpleGraph.fromEdgeSet_adj, Sym2.eq_swap]
        | inr x =>
          rcases hab with h | h
          · change x = r at h; subst h
            right; simp [SimpleGraph.fromEdgeSet_adj]
          · exact False.elim h
    | some s => cases s with
      | inl x =>
        cases b with
        | none =>
          rcases hab with h | h
          · change x = r at h; subst h
            left; right; simp [SimpleGraph.fromEdgeSet_adj]
          · exact False.elim h
        | some s' => cases s' with
          | inl y => left; left; exact Or.inl ⟨x, y, rfl, rfl, hab⟩
          | inr y => rcases hab with h | h <;> exact False.elim h
      | inr x =>
        cases b with
        | none =>
          rcases hab with h | h
          · exact False.elim h
          · change x = r at h; subst h
            right; simp [SimpleGraph.fromEdgeSet_adj, Sym2.eq_swap]
        | some s' => cases s' with
          | inl y => rcases hab with h | h <;> exact False.elim h
          | inr y => left; left; exact Or.inr ⟨x, y, rfl, rfl, hab⟩

end Digraph
end TasTrees
