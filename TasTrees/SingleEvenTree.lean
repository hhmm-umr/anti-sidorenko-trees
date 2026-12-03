import TasTrees.SmallGraphs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Single-Even-Degree Trees (FHMZ Prop. 5.2 & Prop. 1.13) and Isomorphic Pair Pruning

We formalize:
1. `pairBranchGadget` & `pairBranchGadget_isStronglyTASAt`: attaching two strongly-TAS
   branches `(D₁, u₁)` (incoming) and `(D₂, u₂)` (outgoing) at a root `r` yields a
   digraph strongly TAS at `r`.
2. `bridgeDigraph` & `bridgeDigraph_isTAS`: connecting two strongly-TAS rooted digraphs
   `(D₁, u)` and `(D₂, v)` by a single arc `u → v` yields a TAS digraph.
3. `splitTreeAtEdge`: splitting a finite `SimpleGraph.IsTree` along any edge `{r, u}`
   into two vertex-disjoint subtrees with exact degree preservation.
4. `exists_stronglyTASAt_of_all_nonroot_odd` (**FHMZ Prop. 5.2**): every finite tree with
   an even-degree root `r` and all non-root vertices of odd degree admits an orientation
   strongly TAS at `r`.
5. `tournament_anti_sidorenko_single_even_degree_tree` (**FHMZ Prop. 1.13**): every finite
   tree with at most one even-degree vertex admits a TAS orientation.
6. `isTAS_attachIsoPair` (**HMNTW Theorem 1.3**): attaching an isomorphic pair `(H, w)`
   of any TAS digraph `H` at any vertex `v` of a TAS digraph `D` preserves TAS.
-/

open Finset

namespace TasTrees
namespace Digraph

section Gadgets

/-- Attaching two rooted digraphs `(D₁, u₁)` (with arc `u₁ → r`) and `(D₂, u₂)`
(with arc `r → u₂`) to a fresh root `none`. -/
def pairBranchGadget {V₁ V₂ : Type*} (D₁ : Digraph V₁) (u₁ : V₁)
    (D₂ : Digraph V₂) (u₂ : V₂) : Digraph (Option (V₁ ⊕ V₂)) where
  Adj a b :=
    match a, b with
    | some (Sum.inl x), some (Sum.inl y) => D₁.Adj x y
    | some (Sum.inr x), some (Sum.inr y) => D₂.Adj x y
    | some (Sum.inl x), none => x = u₁
    | none, some (Sum.inr y) => y = u₂
    | _, _ => False
  loopless := by
    intro a
    cases a with
    | none => exact id
    | some s => cases s with
      | inl x => exact D₁.loopless x
      | inr x => exact D₂.loopless x

instance {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (u₁ : V₁)
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] (u₂ : V₂) :
    DecidableRel (pairBranchGadget D₁ u₁ D₂ u₂).Adj := by
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact isFalse id
    | some s => cases s with
      | inl _ => exact isFalse id
      | inr y => dsimp [pairBranchGadget]; infer_instance
  | some s =>
    cases s with
    | inl x =>
      cases b with
      | none => dsimp [pairBranchGadget]; infer_instance
      | some s' => cases s' with
        | inl y => dsimp [pairBranchGadget]; infer_instance
        | inr _ => exact isFalse id
    | inr x =>
      cases b with
      | none => exact isFalse id
      | some s' => cases s' with
        | inl _ => exact isFalse id
        | inr y => dsimp [pairBranchGadget]; infer_instance

lemma arcCount_pairBranchGadget {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (u₁ : V₁)
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] (u₂ : V₂) :
    (pairBranchGadget D₁ u₁ D₂ u₂).arcCount = D₁.arcCount + D₂.arcCount + 2 := by
  unfold arcCount
  let eL : (V₁ × V₁) ↪ (Option (V₁ ⊕ V₂) × Option (V₁ ⊕ V₂)) :=
    ⟨fun p => (some (Sum.inl p.1), some (Sum.inl p.2)), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2⟩
  let eR : (V₂ × V₂) ↪ (Option (V₁ ⊕ V₂) × Option (V₁ ⊕ V₂)) :=
    ⟨fun p => (some (Sum.inr p.1), some (Sum.inr p.2)), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq, Option.some.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2⟩
  let S₁ := D₁.arcFinset.map eL
  let S₂ := D₂.arcFinset.map eR
  let S₃ : Finset (Option (V₁ ⊕ V₂) × Option (V₁ ⊕ V₂)) :=
    {(some (Sum.inl u₁), none), (none, some (Sum.inr u₂))}
  have hL : ∀ p : V₁ × V₁, eL p = (some (Sum.inl p.1), some (Sum.inl p.2)) := fun _ => rfl
  have hR : ∀ p : V₂ × V₂, eR p = (some (Sum.inr p.1), some (Sum.inr p.2)) := fun _ => rfl
  have hEq : (pairBranchGadget D₁ u₁ D₂ u₂).arcFinset = S₁ ∪ S₂ ∪ S₃ := by
    ext ⟨a, b⟩
    simp only [mem_arcFinset, mem_union, mem_map, mem_insert, mem_singleton, S₁, S₂, S₃, hL, hR]
    cases a with
    | none =>
      cases b with
      | none => simp [pairBranchGadget]
      | some s => cases s with
        | inl y => simp [pairBranchGadget]
        | inr y => simp [pairBranchGadget, eq_comm]
    | some s => cases s with
      | inl x =>
        cases b with
        | none => simp [pairBranchGadget]
        | some s' => cases s' with
          | inl y => simp [pairBranchGadget]
          | inr y => simp [pairBranchGadget]
      | inr x =>
        cases b with
        | none => simp [pairBranchGadget]
        | some s' => cases s' with
          | inl y => simp [pairBranchGadget]
          | inr y => simp [pairBranchGadget]
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h0⟩; cases h0
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]; intro p h12 h3
    rw [mem_union, mem_map, mem_map] at h12
    simp only [S₃, mem_insert, mem_singleton] at h3
    rcases h12 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> rcases h3 with h0 | h0 <;> cases h0
  have hS3 : S₃.card = 2 := by
    rw [Finset.card_pair]; intro h0; cases h0
  rw [hEq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    Finset.card_map, Finset.card_map, hS3]

lemma homCountPin_pairBranchGadget {V₁ V₂ W : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W] [DecidableEq W]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (u₁ : V₁)
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] (u₂ : V₂)
    (G : Digraph W) [DecidableRel G.Adj] (t : W) :
    (pairBranchGadget D₁ u₁ D₂ u₂).homCountPin G none t =
      (∑ x ∈ Finset.univ.filter (fun x => G.Adj x t), D₁.homCountPin G u₁ x) *
      (∑ y ∈ Finset.univ.filter (fun y => G.Adj t y), D₂.homCountPin G u₂ y) := by
  classical
  unfold homCountPin
  let A₁ := (D₁.homFinset G).filter (fun f₁ => G.Adj (f₁ u₁) t)
  let A₂ := (D₂.homFinset G).filter (fun f₂ => G.Adj t (f₂ u₂))
  have hA₁ : A₁.card = ∑ x ∈ Finset.univ.filter (fun x => G.Adj x t),
      ((D₁.homFinset G).filter (fun f₁ => f₁ u₁ = x)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f₁
      simp only [A₁, mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · intro ⟨hf, ha⟩; exact ⟨f₁ u₁, ha, hf, rfl⟩
      · rintro ⟨x, ha, hf, rfl⟩; exact ⟨hf, ha⟩
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro f₁ h1 h2
      simp only [mem_filter] at h1 h2
      exact hxy (h1.2.symm.trans h2.2)
  have hA₂ : A₂.card = ∑ y ∈ Finset.univ.filter (fun y => G.Adj t y),
      ((D₂.homFinset G).filter (fun f₂ => f₂ u₂ = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f₂
      simp only [A₂, mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · intro ⟨hf, ha⟩; exact ⟨f₂ u₂, ha, hf, rfl⟩
      · rintro ⟨y, ha, hf, rfl⟩; exact ⟨hf, ha⟩
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro f₂ h1 h2
      simp only [mem_filter] at h1 h2
      exact hxy (h1.2.symm.trans h2.2)
  rw [← hA₁, ← hA₂, ← Finset.card_product]
  refine Finset.card_bij
    (fun f _ => (fun x => f (some (Sum.inl x)), fun y => f (some (Sum.inr y)))) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_homFinset] at hf
    simp only [Finset.mem_product, A₁, A₂, mem_filter, mem_homFinset]
    refine ⟨⟨fun a b hab => hf.1 _ _ hab, ?_⟩, ⟨fun a b hab => hf.1 _ _ hab, ?_⟩⟩
    · have h1 := hf.1 (some (Sum.inl u₁)) none rfl; rwa [hf.2] at h1
    · have h2 := hf.1 none (some (Sum.inr u₂)) rfl; rwa [hf.2] at h2
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [mem_filter] at hf₁ hf₂
    simp only [Prod.mk.injEq] at heq
    funext o
    cases o with
    | none => exact hf₁.2.trans hf₂.2.symm
    | some s => cases s with
      | inl x => exact congrFun heq.1 x
      | inr y => exact congrFun heq.2 y
  · rintro ⟨f₁, f₂⟩ hp
    simp only [Finset.mem_product, A₁, A₂, mem_filter, mem_homFinset] at hp
    let f : Option (V₁ ⊕ V₂) → W := fun o =>
      match o with
      | none => t
      | some (Sum.inl x) => f₁ x
      | some (Sum.inr y) => f₂ y
    refine ⟨f, ?_, rfl⟩
    simp only [mem_filter, mem_homFinset]
    refine ⟨?_, rfl⟩
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact False.elim hab
      | some s => cases s with
        | inl _ => exact False.elim hab
        | inr y =>
          dsimp [pairBranchGadget] at hab; subst hab
          exact hp.2.2
    | some s => cases s with
      | inl x =>
        cases b with
        | none =>
          dsimp [pairBranchGadget] at hab; subst hab
          exact hp.1.2
        | some s' => cases s' with
          | inl y => exact hp.1.1 x y hab
          | inr _ => exact False.elim hab
      | inr x =>
        cases b with
        | none => exact False.elim hab
        | some s' => cases s' with
          | inl _ => exact False.elim hab
          | inr y => exact hp.2.1 x y hab

theorem pairBranchGadget_isStronglyTASAt {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {D₁ : Digraph V₁} [DecidableRel D₁.Adj] {u₁ : V₁} (h₁ : D₁.IsStronglyTASAt u₁)
    {D₂ : Digraph V₂} [DecidableRel D₂.Adj] {u₂ : V₂} (h₂ : D₂.IsStronglyTASAt u₂) :
    (pairBranchGadget D₁ u₁ D₂ u₂).IsStronglyTASAt none := by
  intro W _ _ _ G _ hG t
  classical
  have hpos1 : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨u₁⟩
  have hpos2 : 0 < Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨u₂⟩
  let m : ℝ := (Fintype.card W : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let din := (Finset.univ.filter (fun x : W => G.Adj x t)).card
  let dout := (Finset.univ.filter (fun y : W => G.Adj t y)).card
  have hsum1 : (∑ x ∈ Finset.univ.filter (fun x => G.Adj x t), (D₁.homCountPin G u₁ x : ℝ)) ≤
      (din : ℝ) * (((1 / 2 : ℝ) ^ D₁.arcCount) * (m ^ (Fintype.card V₁ - 1))) := by
    calc _ ≤ ∑ _x ∈ Finset.univ.filter (fun x => G.Adj x t),
            (((1 / 2 : ℝ) ^ D₁.arcCount) * (m ^ (Fintype.card V₁ - 1))) :=
          Finset.sum_le_sum fun x _ => h₁.homCountPin_le G hG x
      _ = _ := by simp [din]
  have hsum2 : (∑ y ∈ Finset.univ.filter (fun y => G.Adj t y), (D₂.homCountPin G u₂ y : ℝ)) ≤
      (dout : ℝ) * (((1 / 2 : ℝ) ^ D₂.arcCount) * (m ^ (Fintype.card V₂ - 1))) := by
    calc _ ≤ ∑ _y ∈ Finset.univ.filter (fun y => G.Adj t y),
            (((1 / 2 : ℝ) ^ D₂.arcCount) * (m ^ (Fintype.card V₂ - 1))) :=
          Finset.sum_le_sum fun y _ => h₂.homCountPin_le G hG y
      _ = _ := by simp [dout]
  have hdd : (dout : ℝ) + (din : ℝ) ≤ m := by
    have hle : dout + din ≤ Fintype.card W := outDeg_add_inDeg_le G hG.isOriented t
    dsimp only [m]; exact_mod_cast hle
  have hprod_d : (din : ℝ) * (dout : ℝ) ≤ ((1 / 2 : ℝ) ^ 2) * (m ^ 2) := by
    have h4 := four_mul_le_sq_add (din : ℝ) (dout : ℝ)
    have hsq : ((din : ℝ) + (dout : ℝ)) ^ 2 ≤ m ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) din, Nat.cast_nonneg (α := ℝ) dout]
    nlinarith
  have hpin := homCountPin_pairBranchGadget D₁ u₁ D₂ u₂ G t
  have hcard : Fintype.card (Option (V₁ ⊕ V₂)) - 1 = Fintype.card V₁ + Fintype.card V₂ := by
    simp [Fintype.card_option, Fintype.card_sum]
  have hpow : (Fintype.card V₁ - 1) + (Fintype.card V₂ - 1) + 2 = Fintype.card V₁ + Fintype.card V₂ := by
    omega
  rw [hpin, arcCount_pairBranchGadget, hcard]
  push_cast
  calc (∑ x ∈ Finset.univ.filter (fun x => G.Adj x t), (D₁.homCountPin G u₁ x : ℝ)) *
        (∑ y ∈ Finset.univ.filter (fun y => G.Adj t y), (D₂.homCountPin G u₂ y : ℝ))
      ≤ ((din : ℝ) * (((1 / 2 : ℝ) ^ D₁.arcCount) * (m ^ (Fintype.card V₁ - 1)))) *
        ((dout : ℝ) * (((1 / 2 : ℝ) ^ D₂.arcCount) * (m ^ (Fintype.card V₂ - 1)))) :=
        mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (by positivity)
    _ = ((din : ℝ) * (dout : ℝ)) *
        (((1 / 2 : ℝ) ^ D₁.arcCount * (1 / 2 : ℝ) ^ D₂.arcCount) *
         (m ^ (Fintype.card V₁ - 1) * m ^ (Fintype.card V₂ - 1))) := by ring
    _ ≤ (((1 / 2 : ℝ) ^ 2) * (m ^ 2)) *
        (((1 / 2 : ℝ) ^ D₁.arcCount * (1 / 2 : ℝ) ^ D₂.arcCount) *
         (m ^ (Fintype.card V₁ - 1) * m ^ (Fintype.card V₂ - 1))) :=
        mul_le_mul_of_nonneg_right hprod_d (by positivity)
    _ = (1 / 2 : ℝ) ^ (D₁.arcCount + D₂.arcCount + 2) *
        m ^ ((Fintype.card V₁ - 1) + (Fintype.card V₂ - 1) + 2) := by
        rw [pow_add, pow_add, pow_add, pow_add]; ring
    _ = (1 / 2 : ℝ) ^ (D₁.arcCount + D₂.arcCount + 2) *
        m ^ (Fintype.card V₁ + Fintype.card V₂) := by rw [hpow]

/-- Connecting two rooted digraphs `(D₁, u₁)` and `(D₂, u₂)` by a single bridge arc `inl u₁ → inr u₂`. -/
def bridgeDigraph {V₁ V₂ : Type*} (D₁ : Digraph V₁) (u₁ : V₁)
    (D₂ : Digraph V₂) (u₂ : V₂) : Digraph (V₁ ⊕ V₂) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y => D₁.Adj x y
    | Sum.inr x, Sum.inr y => D₂.Adj x y
    | Sum.inl x, Sum.inr y => x = u₁ ∧ y = u₂
    | Sum.inr _, Sum.inl _ => False
  loopless := by
    intro a; cases a with
    | inl x => exact D₁.loopless x
    | inr x => exact D₂.loopless x

instance {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (u₁ : V₁)
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] (u₂ : V₂) :
    DecidableRel (bridgeDigraph D₁ u₁ D₂ u₂).Adj := by
  intro a b
  cases a with
  | inl x => cases b with
    | inl y => dsimp [bridgeDigraph]; infer_instance
    | inr y => dsimp [bridgeDigraph]; infer_instance
  | inr x => cases b with
    | inl _ => exact isFalse id
    | inr y => dsimp [bridgeDigraph]; infer_instance

lemma arcCount_bridgeDigraph {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (u₁ : V₁)
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] (u₂ : V₂) :
    (bridgeDigraph D₁ u₁ D₂ u₂).arcCount = D₁.arcCount + D₂.arcCount + 1 := by
  unfold arcCount
  let eL : (V₁ × V₁) ↪ ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) :=
    ⟨fun p => (Sum.inl p.1, Sum.inl p.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2⟩
  let eR : (V₂ × V₂) ↪ ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) :=
    ⟨fun p => (Sum.inr p.1, Sum.inr p.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2⟩
  let S₁ := D₁.arcFinset.map eL
  let S₂ := D₂.arcFinset.map eR
  have hL : ∀ p : V₁ × V₁, eL p = (Sum.inl p.1, Sum.inl p.2) := fun _ => rfl
  have hR : ∀ p : V₂ × V₂, eR p = (Sum.inr p.1, Sum.inr p.2) := fun _ => rfl
  have hEq : (bridgeDigraph D₁ u₁ D₂ u₂).arcFinset = insert (Sum.inl u₁, Sum.inr u₂) (S₁ ∪ S₂) := by
    ext ⟨a, b⟩
    simp only [mem_arcFinset, mem_insert, mem_union, mem_map, S₁, S₂, hL, hR]
    cases a with
    | inl x => cases b with
      | inl y => simp [bridgeDigraph]
      | inr y => simp [bridgeDigraph]
    | inr x => cases b with
      | inl y => simp [bridgeDigraph]
      | inr y => simp [bridgeDigraph]
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [mem_map] at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h0⟩; cases h0
  have hnot : (Sum.inl u₁, Sum.inr u₂) ∉ S₁ ∪ S₂ := by
    rw [mem_union, mem_map, mem_map]
    rintro (⟨_, _, h0⟩ | ⟨_, _, h0⟩) <;> cases h0
  rw [hEq, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hd12,
    Finset.card_map, Finset.card_map]

lemma homCount_bridgeDigraph {V₁ V₂ W : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W] [DecidableEq W]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (u₁ : V₁)
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] (u₂ : V₂)
    (G : Digraph W) [DecidableRel G.Adj] :
    (bridgeDigraph D₁ u₁ D₂ u₂).homCount G =
      ∑ p ∈ G.arcFinset, D₁.homCountPin G u₁ p.1 * D₂.homCountPin G u₂ p.2 := by
  classical
  unfold homCount homCountPin
  have h1 : (bridgeDigraph D₁ u₁ D₂ u₂).homFinset G =
      G.arcFinset.biUnion (fun p =>
        ((bridgeDigraph D₁ u₁ D₂ u₂).homFinset G).filter
          (fun f => f (Sum.inl u₁) = p.1 ∧ f (Sum.inr u₂) = p.2)) := by
    ext f
    simp only [mem_biUnion, mem_filter, mem_arcFinset, mem_homFinset]
    constructor
    · intro hf
      refine ⟨(f (Sum.inl u₁), f (Sum.inr u₂)), ?_, hf, rfl, rfl⟩
      exact hf (Sum.inl u₁) (Sum.inr u₂) ⟨rfl, rfl⟩
    · rintro ⟨_, _, hf, _, _⟩; exact hf
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_arcFinset] at hp
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun f _ => (fun x => f (Sum.inl x), fun y => f (Sum.inr y))) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_homFinset] at hf
      simp only [Finset.mem_product, mem_filter, mem_homFinset]
      exact ⟨⟨fun a b hab => hf.1 _ _ hab, hf.2.1⟩, ⟨fun a b hab => hf.1 _ _ hab, hf.2.2⟩⟩
    · intro f₁ _ f₂ _ heq
      simp only [Prod.mk.injEq] at heq
      funext s; cases s with
      | inl x => exact congrFun heq.1 x
      | inr y => exact congrFun heq.2 y
    · rintro ⟨f₁, f₂⟩ hq
      simp only [Finset.mem_product, mem_filter, mem_homFinset] at hq
      let f : V₁ ⊕ V₂ → W := Sum.elim f₁ f₂
      refine ⟨f, ?_, rfl⟩
      simp only [mem_filter, mem_homFinset]
      refine ⟨?_, hq.1.2, hq.2.2⟩
      intro a b hab
      cases a with
      | inl x => cases b with
        | inl y => exact hq.1.1 x y hab
        | inr y =>
          rcases hab with ⟨rfl, rfl⟩
          dsimp [f]; rw [hq.1.2, hq.2.2]; exact hp
      | inr x => cases b with
        | inl _ => exact False.elim hab
        | inr y => exact hq.2.1 x y hab
  · intro p _ q _ hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro f h1 h2
    simp only [mem_filter] at h1 h2
    exact hpq (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))

theorem bridgeDigraph_isTAS {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {D₁ : Digraph V₁} [DecidableRel D₁.Adj] {u₁ : V₁} (h₁ : D₁.IsStronglyTASAt u₁)
    {D₂ : Digraph V₂} [DecidableRel D₂.Adj] {u₂ : V₂} (h₂ : D₂.IsStronglyTASAt u₂) :
    (bridgeDigraph D₁ u₁ D₂ u₂).IsTAS := by
  rw [isTAS_iff_homCount_le]
  intro W _ _ _ G _ hG
  classical
  have hpos1 : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨u₁⟩
  have hpos2 : 0 < Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨u₂⟩
  let m : ℝ := (Fintype.card W : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hpow : (Fintype.card V₁ - 1) + (Fintype.card V₂ - 1) + 2 = Fintype.card (V₁ ⊕ V₂) := by
    simp [Fintype.card_sum]; omega
  rw [homCount_bridgeDigraph, arcCount_bridgeDigraph]
  push_cast
  have hG_arcs : (G.arcCount : ℝ) ≤ (1 / 2 : ℝ) * (m ^ 2) := by
    have hnat := two_mul_arcCount_le_sq G hG.isOriented
    have h2 : (2 : ℝ) * (G.arcCount : ℝ) ≤ m * m := by dsimp only [m]; exact_mod_cast hnat
    nlinarith
  calc ∑ p ∈ G.arcFinset, (D₁.homCountPin G u₁ p.1 : ℝ) * (D₂.homCountPin G u₂ p.2 : ℝ)
      ≤ ∑ _p ∈ G.arcFinset,
          (((1 / 2 : ℝ) ^ D₁.arcCount * m ^ (Fintype.card V₁ - 1)) *
           ((1 / 2 : ℝ) ^ D₂.arcCount * m ^ (Fintype.card V₂ - 1))) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by positivity)
        · exact h₁.homCountPin_le G hG p.1
        · exact h₂.homCountPin_le G hG p.2
    _ = (G.arcCount : ℝ) *
        (((1 / 2 : ℝ) ^ D₁.arcCount * (1 / 2 : ℝ) ^ D₂.arcCount) *
         (m ^ (Fintype.card V₁ - 1) * m ^ (Fintype.card V₂ - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; unfold arcCount; ring
    _ ≤ ((1 / 2 : ℝ) * (m ^ 2)) *
        (((1 / 2 : ℝ) ^ D₁.arcCount * (1 / 2 : ℝ) ^ D₂.arcCount) *
         (m ^ (Fintype.card V₁ - 1) * m ^ (Fintype.card V₂ - 1))) :=
        mul_le_mul_of_nonneg_right hG_arcs (by positivity)
    _ = (1 / 2 : ℝ) ^ (D₁.arcCount + D₂.arcCount + 1) *
        m ^ ((Fintype.card V₁ - 1) + (Fintype.card V₂ - 1) + 2) := by
        rw [pow_add, pow_add, pow_add, pow_add, pow_one]; ring
    _ = (1 / 2 : ℝ) ^ (D₁.arcCount + D₂.arcCount + 1) *
        m ^ Fintype.card (V₁ ⊕ V₂) := by rw [hpow]

end Gadgets

/-! ### Splitting a finite tree at any edge -/

section TreeSplit

lemma splitTreeAtEdge {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {r u : V} (hru : T.Adj r u) :
    let T' := T.deleteEdges {s(r, u)}
    let A : Set V := {v | T'.Reachable v u}
    let B : Set V := {v | T'.Reachable v r}
    (u ∈ A ∧ r ∈ B) ∧
    (∀ v, v ∈ A ↔ v ∉ B) ∧
    (∀ x y, x ∈ A → y ∈ B → (T.Adj x y ↔ x = u ∧ y = r)) ∧
    (T.induce A).IsTree ∧ (T.induce B).IsTree := by
  classical
  intro T' A B
  have hle : T' ≤ T := SimpleGraph.deleteEdges_le {s(r, u)}
  have hbridge : T.IsBridge s(r, u) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hru
  have hnot_ru : ¬ T'.Reachable r u := SimpleGraph.isBridge_iff.mp hbridge
  have huA : u ∈ A := SimpleGraph.Reachable.refl u
  have hrB : r ∈ B := SimpleGraph.Reachable.refl r
  have hpart : ∀ v, v ∈ A ↔ v ∉ B := by
    intro v
    constructor
    · intro hvA hvB
      exact hnot_ru (hvB.symm.trans hvA)
    · intro hvnotB
      obtain ⟨p⟩ := hT.connected v r
      let q := p.toPath
      by_cases hm : s(r, u) ∈ q.1.edges
      · have hu_supp : u ∈ q.1.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (by rwa [Sym2.eq_swap] at hm)
        let q1 := q.1.takeUntil u hu_supp
        have hno : s(r, u) ∉ q1.edges := by
          intro hm1
          have hr_supp1 : r ∈ q1.support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hm1
          have htake_drop := SimpleGraph.Walk.take_spec q.1 hu_supp
          have hnd : q.1.support.Nodup := q.2.support_nodup
          rw [← htake_drop] at hnd
          have hsupp_append := SimpleGraph.Walk.support_append q1 (q.1.dropUntil u hu_supp)
          rw [hsupp_append] at hnd
          have hr_in_tail : r ∈ (q.1.dropUntil u hu_supp).support.tail := by
            cases htail : (q.1.dropUntil u hu_supp) with
            | nil => exact absurd rfl hru.ne.symm
            | cons hadj rest =>
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
              exact SimpleGraph.Walk.end_mem_support rest
          have hdisj := List.disjoint_of_nodup_append hnd
          exact hdisj hr_supp1 hr_in_tail
        exact ⟨q1.toDeleteEdges {s(r, u)} (fun e he hm' => hno ((Set.mem_singleton_iff.mp hm') ▸ he))⟩
      · exact False.elim (hvnotB ⟨q.1.toDeleteEdges {s(r, u)} (fun e he hm' => hm ((Set.mem_singleton_iff.mp hm') ▸ he))⟩)
  have hcross : ∀ x y, x ∈ A → y ∈ B → (T.Adj x y ↔ x = u ∧ y = r) := by
    intro x y hxA hyB
    constructor
    · intro hxy
      by_cases he : s(x, y) = s(r, u)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨hxr, hyu⟩ | ⟨hxu, hyr⟩
        · exact False.elim ((hpart r).mp (hxr ▸ hxA) hrB)
        · exact ⟨hxu, hyr⟩
      · exfalso
        have hxy' : T'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, fun hm => he (Set.mem_singleton_iff.mp hm)⟩
        exact hnot_ru (hyB.symm.trans (SimpleGraph.Adj.reachable hxy').symm |>.trans hxA)
    · rintro ⟨rfl, rfl⟩; exact hru.symm
  have hA_tree : (T.induce A).IsTree := by
    refine ⟨{ preconnected := ?_, nonempty := ⟨⟨u, huA⟩⟩ }, hT.isAcyclic.induce A⟩
    intro ⟨x, hxA⟩ ⟨y, hyA⟩
    have hreach_to_u : ∀ (z : V) (hz : z ∈ A), (T.induce A).Reachable ⟨z, hz⟩ ⟨u, huA⟩ := by
      intro z hz
      obtain ⟨w⟩ := hz
      have hsub : ∀ v ∈ w.support, v ∈ A := fun v hv => ⟨w.dropUntil v hv⟩
      let wT : T.Walk z u := w.map (SimpleGraph.Hom.ofLE hle)
      have hsubT : ∀ v ∈ wT.support, v ∈ A := by
        intro v hv
        have hv' : v ∈ w.support := by simpa [wT] using hv
        exact hsub v hv'
      exact ⟨wT.induce A hsubT⟩
    exact (hreach_to_u x hxA).trans (hreach_to_u y hyA).symm
  have hB_tree : (T.induce B).IsTree := by
    refine ⟨{ preconnected := ?_, nonempty := ⟨⟨r, hrB⟩⟩ }, hT.isAcyclic.induce B⟩
    intro ⟨x, hxB⟩ ⟨y, hyB⟩
    have hreach_to_r : ∀ (z : V) (hz : z ∈ B), (T.induce B).Reachable ⟨z, hz⟩ ⟨r, hrB⟩ := by
      intro z hz
      obtain ⟨w⟩ := hz
      have hsub : ∀ v ∈ w.support, v ∈ B := fun v hv => ⟨w.dropUntil v hv⟩
      let wT : T.Walk z r := w.map (SimpleGraph.Hom.ofLE hle)
      have hsubT : ∀ v ∈ wT.support, v ∈ B := by
        intro v hv
        have hv' : v ∈ w.support := by simpa [wT] using hv
        exact hsub v hv'
      exact ⟨wT.induce B hsubT⟩
    exact (hreach_to_r x hxB).trans (hreach_to_r y hyB).symm
  exact ⟨⟨huA, hrB⟩, hpart, hcross, hA_tree, hB_tree⟩

lemma degree_induce_of_split {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    {A B : Set V} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    {r u : V} (huA : u ∈ A) (hrB : r ∈ B)
    (hpart : ∀ v, v ∈ A ↔ v ∉ B)
    (hcross : ∀ x y, x ∈ A → y ∈ B → (T.Adj x y ↔ x = u ∧ y = r)) :
    (∀ x : A, (T.induce A).degree x = if x.1 = u then T.degree u - 1 else T.degree x.1) ∧
    (∀ y : B, (T.induce B).degree y = if y.1 = r then T.degree r - 1 else T.degree y.1) := by
  classical
  constructor
  · intro ⟨x, hxA⟩
    have hdeg_ind : (T.induce A).degree ⟨x, hxA⟩ =
        (Finset.univ.filter (fun z : V => z ∈ A ∧ T.Adj x z)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨⟨z, hz.2.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz.2.2, rfl⟩
    rw [hdeg_ind]
    by_cases hxu : x = u
    · rcases hxu with rfl
      simp only [↓reduceIte]
      have hru : T.Adj x r := (hcross x r huA hrB).mpr ⟨rfl, rfl⟩
      have hset : T.neighborFinset x = insert r (Finset.univ.filter (fun z : V => z ∈ A ∧ T.Adj x z)) := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_filter, mem_univ, true_and]
        by_cases hzA : z ∈ A
        · have hzr : z ≠ r := fun h => (hpart r).mp (h ▸ hzA) hrB
          simp [hzA, hzr]
        · have hzB : z ∈ B := by by_contra h; exact hzA ((hpart z).mpr h)
          simp only [hzA, false_and, or_false]
          constructor
          · intro hadj; exact ((hcross x z huA hzB).mp hadj).2
          · rintro rfl; exact hru
      have hrnot : r ∉ Finset.univ.filter (fun z : V => z ∈ A ∧ T.Adj x z) := by
        simp only [mem_filter, mem_univ, true_and, not_and]
        intro hrA; exact False.elim ((hpart r).mp hrA hrB)
      have hcard : T.degree x = (Finset.univ.filter (fun z : V => z ∈ A ∧ T.Adj x z)).card + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hrnot]
      omega
    · simp only [hxu, ↓reduceIte]
      have hset : T.neighborFinset x = Finset.univ.filter (fun z : V => z ∈ A ∧ T.Adj x z) := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
        constructor
        · intro hadj
          refine ⟨?_, hadj⟩
          by_contra hznotA
          have hzB : z ∈ B := by by_contra h; exact hznotA ((hpart z).mpr h)
          exact hxu ((hcross x z hxA hzB).mp hadj).1
        · exact fun h => h.2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
  · intro ⟨y, hyB⟩
    have hdeg_ind : (T.induce B).degree ⟨y, hyB⟩ =
        (Finset.univ.filter (fun z : V => z ∈ B ∧ T.Adj y z)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨⟨z, hz.2.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz.2.2, rfl⟩
    rw [hdeg_ind]
    by_cases hyr : y = r
    · rcases hyr with rfl
      simp only [↓reduceIte]
      have hru : T.Adj y u := ((hcross u y huA hrB).mpr ⟨rfl, rfl⟩).symm
      have hset : T.neighborFinset y = insert u (Finset.univ.filter (fun z : V => z ∈ B ∧ T.Adj y z)) := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_filter, mem_univ, true_and]
        by_cases hzB : z ∈ B
        · have hzu : z ≠ u := fun h => (hpart u).mp huA (h ▸ hzB)
          simp [hzB, hzu]
        · have hzA : z ∈ A := (hpart z).mpr hzB
          simp only [hzB, false_and, or_false]
          constructor
          · intro hadj; exact ((hcross z y hzA hrB).mp hadj.symm).1
          · rintro rfl; exact hru
      have hunot : u ∉ Finset.univ.filter (fun z : V => z ∈ B ∧ T.Adj y z) := by
        simp only [mem_filter, mem_univ, true_and, not_and]
        intro huB; exact False.elim ((hpart u).mp huA huB)
      have hcard : T.degree y = (Finset.univ.filter (fun z : V => z ∈ B ∧ T.Adj y z)).card + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hunot]
      omega
    · simp only [hyr, ↓reduceIte]
      have hset : T.neighborFinset y = Finset.univ.filter (fun z : V => z ∈ B ∧ T.Adj y z) := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
        constructor
        · intro hadj
          refine ⟨?_, hadj⟩
          by_contra hznotB
          have hzA : z ∈ A := (hpart z).mpr hznotB
          exact hyr ((hcross z y hzA hyB).mp hadj.symm).2
        · exact fun h => h.2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]

end TreeSplit

lemma homCountPin_comap {V U W : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (D : Digraph V) [DecidableRel D.Adj] (e : U ≃ V)
    (G : Digraph W) [DecidableRel G.Adj] (u : U) (t : W) :
    (D.comap e).homCountPin G u t = D.homCountPin G (e u) t := by
  unfold homCountPin
  refine Finset.card_bij (fun f _ => f ∘ e.symm) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_homFinset] at hf ⊢
    refine ⟨fun a b hab => ?_, ?_⟩
    · have := hf.1 (e.symm a) (e.symm b) (by simpa [comap] using hab)
      exact this
    · simp [hf.2]
  · intro f₁ _ f₂ _ h
    funext x
    have := congrFun h (e x)
    simpa using this
  · intro g hg
    simp only [mem_filter, mem_homFinset] at hg
    refine ⟨g ∘ e, ?_, ?_⟩
    · simp only [mem_filter, mem_homFinset]
      exact ⟨fun a b hab => hg.1 (e a) (e b) hab, hg.2⟩
    · funext x; simp

lemma isStronglyTASAt_comap_iff {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (D : Digraph V) [DecidableRel D.Adj]
    (e : U ≃ V) (u : U) :
    (D.comap e).IsStronglyTASAt u ↔ D.IsStronglyTASAt (e u) := by
  unfold IsStronglyTASAt
  simp only [homCountPin_comap, arcCount_comap, Fintype.card_congr e]

/-- **FHMZ (2024) Proposition 5.2**: Every finite tree `T` with an even-degree root `r`
and all other vertices of odd degree admits an orientation strongly TAS at `r`. -/
theorem exists_stronglyTASAt_of_all_nonroot_odd :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → T.IsTree →
      ∀ (r : V), Even (T.degree r) → (∀ v : V, v ≠ r → Odd (T.degree v)) →
      ∃ (D : Digraph V), ∃ (_ : DecidableRel D.Adj),
        D.IsOrientation T ∧ D.IsStronglyTASAt r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ T _ hcard hT r hr_even hodd
    classical
    by_cases hdeg0 : T.degree r = 0
    · have huniq : ∀ v : V, v = r := by
        intro v
        by_contra hne
        obtain ⟨p⟩ := hT.connected r v
        cases p with
        | nil => exact hne rfl
        | cons hadj _ =>
          have : 0 < T.degree r := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
          omega
      refine ⟨emptyDigraph V, inferInstance, ?_, emptyDigraph_isStronglyTASAt r⟩
      refine ⟨fun _ _ h => False.elim h, fun a b => ?_⟩
      rw [huniq a, huniq b]
      simp [emptyDigraph]
    · have hdeg2 : 2 ≤ T.degree r := by
        rcases hr_even with ⟨k, hk⟩; omega
      have hne1 : (T.neighborFinset r).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨u₁, hu₁_mem⟩ := hne1
      have hru₁ : T.Adj r u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hu₁_mem
      obtain ⟨⟨hu₁A, hrB₁⟩, hpart₁, hcross₁, hA₁_tree, hB₁_tree⟩ := splitTreeAtEdge T hT hru₁
      let T₁' := T.deleteEdges {s(r, u₁)}
      let A₁ : Set V := {v | T₁'.Reachable v u₁}
      let B₁ : Set V := {v | T₁'.Reachable v r}
      have hdeg₁ := degree_induce_of_split T hu₁A hrB₁ hpart₁ hcross₁
      let TB1 := T.induce B₁
      let r1 : B₁ := ⟨r, hrB₁⟩
      have hdeg_r1 : TB1.degree r1 = T.degree r - 1 := by
        simpa [TB1, r1] using hdeg₁.2 r1
      have hne2 : (TB1.neighborFinset r1).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨u₂, hu₂_mem⟩ := hne2
      have hru₂ : TB1.Adj r1 u₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hu₂_mem
      obtain ⟨⟨hu₂A, hrB₂⟩, hpart₂, hcross₂, hA₂_tree, hB₂_tree⟩ := splitTreeAtEdge TB1 hB₁_tree hru₂
      let T₂' := TB1.deleteEdges {s(r1, u₂)}
      let A₂ : Set B₁ := {v | T₂'.Reachable v u₂}
      let B₂ : Set B₁ := {v | T₂'.Reachable v r1}
      have hdeg₂ := degree_induce_of_split TB1 hu₂A hrB₂ hpart₂ hcross₂
      have hcard_A1 : Fintype.card A₁ < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := r) (fun hrA => (hpart₁ r).mp hrA hrB₁)
      have hcard_B1 : Fintype.card B₁ < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := u₁) (fun huB => (hpart₁ u₁).mp hu₁A huB)
      have hcard_A2 : Fintype.card A₂ < n :=
        lt_trans (Fintype.card_subtype_lt (x := r1) (fun hrA => (hpart₂ r1).mp hrA hrB₂)) hcard_B1
      have hcard_B2 : Fintype.card B₂ < n :=
        lt_trans (Fintype.card_subtype_lt (x := u₂) (fun huB => (hpart₂ u₂).mp hu₂A huB)) hcard_B1
      have hA1_even : Even ((T.induce A₁).degree ⟨u₁, hu₁A⟩) := by
        rw [hdeg₁.1 ⟨u₁, hu₁A⟩]; simp only [↓reduceIte]
        have ho := hodd u₁ hru₁.ne.symm
        rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩
      have hA1_odd : ∀ v : A₁, v ≠ ⟨u₁, hu₁A⟩ → Odd ((T.induce A₁).degree v) := by
        intro v hv
        have hne_u : v.1 ≠ u₁ := fun h => hv (Subtype.ext h)
        have hne_r : v.1 ≠ r := by
          intro h; have hvA : v.1 ∈ A₁ := v.2; rw [h] at hvA; exact (hpart₁ r).mp hvA hrB₁
        rw [hdeg₁.1 v]; simp only [hne_u, ↓reduceIte]
        exact hodd v.1 hne_r
      obtain ⟨D₁, _, hD₁_ori, hD₁_str⟩ := ih _ hcard_A1 (T.induce A₁) rfl hA₁_tree ⟨u₁, hu₁A⟩ hA1_even hA1_odd
      have hA2_even : Even ((TB1.induce A₂).degree ⟨u₂, hu₂A⟩) := by
        rw [hdeg₂.1 ⟨u₂, hu₂A⟩]; simp only [↓reduceIte]
        have hne_r : u₂.1 ≠ r := fun h => hru₂.ne.symm (Subtype.ext h)
        have hdu2 : TB1.degree u₂ = T.degree u₂.1 := by
          rw [hdeg₁.2 u₂]; simp [hne_r]
        rw [hdu2]
        rcases hodd u₂.1 hne_r with ⟨m, hm⟩; exact ⟨m, by omega⟩
      have hA2_odd : ∀ v : A₂, v ≠ ⟨u₂, hu₂A⟩ → Odd ((TB1.induce A₂).degree v) := by
        intro v hv
        have hne_u2 : v.1 ≠ u₂ := fun h => hv (Subtype.ext h)
        have hne_r1 : v.1 ≠ r1 := by
          intro h; have hvA : v.1 ∈ A₂ := v.2; rw [h] at hvA; exact (hpart₂ r1).mp hvA hrB₂
        have hne_r : v.1.1 ≠ r := fun h => hne_r1 (Subtype.ext h)
        rw [hdeg₂.1 v]; simp only [hne_u2, ↓reduceIte]
        rw [hdeg₁.2 v.1]; simp only [hne_r, ↓reduceIte]
        exact hodd v.1.1 hne_r
      obtain ⟨D₂, _, hD₂_ori, hD₂_str⟩ := ih _ hcard_A2 (TB1.induce A₂) rfl hA₂_tree ⟨u₂, hu₂A⟩ hA2_even hA2_odd
      let r2 : B₂ := ⟨r1, hrB₂⟩
      have hB2_even : Even ((TB1.induce B₂).degree r2) := by
        rw [hdeg₂.2 r2]; simp only [r2, ↓reduceIte, hdeg_r1]
        rcases hr_even with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hB2_odd : ∀ v : B₂, v ≠ r2 → Odd ((TB1.induce B₂).degree v) := by
        intro v hv
        have hne_r1 : v.1 ≠ r1 := fun h => hv (Subtype.ext h)
        have hne_r : v.1.1 ≠ r := fun h => hne_r1 (Subtype.ext h)
        rw [hdeg₂.2 v]; simp only [hne_r1, ↓reduceIte]
        rw [hdeg₁.2 v.1]; simp only [hne_r, ↓reduceIte]
        exact hodd v.1.1 hne_r
      obtain ⟨D_rest, _, hDrest_ori, hDrest_str⟩ :=
        ih _ hcard_B2 (TB1.induce B₂) rfl hB₂_tree r2 hB2_even hB2_odd
      let P := pairBranchGadget D₁ ⟨u₁, hu₁A⟩ D₂ ⟨u₂, hu₂A⟩
      have hP_str : P.IsStronglyTASAt none := pairBranchGadget_isStronglyTASAt hD₁_str hD₂_str
      let G_glued := glueAt P none D_rest r2
      have hG_str : G_glued.IsStronglyTASAt (Sum.inl r2) :=
        stronglyTAS_glue_stronglyTAS hP_str hDrest_str r2
      let e : V ≃ B₂ ⊕ {o : Option (A₁ ⊕ A₂) // o ≠ none} :=
        { toFun := fun v =>
            if hv1 : v ∈ A₁ then
              Sum.inr ⟨some (Sum.inl ⟨v, hv1⟩), Option.some_ne_none _⟩
            else
              let v1 : B₁ := ⟨v, by by_contra h; exact hv1 ((hpart₁ v).mpr h)⟩
              if hv2 : v1 ∈ A₂ then
                Sum.inr ⟨some (Sum.inr ⟨v1, hv2⟩), Option.some_ne_none _⟩
              else
                Sum.inl ⟨v1, by by_contra h; exact hv2 ((hpart₂ v1).mpr h)⟩
          invFun := fun s =>
            match s with
            | Sum.inl b => b.1.1
            | Sum.inr ⟨none, h⟩ => absurd rfl h
            | Sum.inr ⟨some (Sum.inl a1), _⟩ => a1.1
            | Sum.inr ⟨some (Sum.inr a2), _⟩ => a2.1.1
          left_inv := fun v => by
            dsimp only
            split_ifs with hv1 hv2 <;> rfl
          right_inv := fun s => by
            cases s with
            | inl b =>
              have hnotA1 : b.1.1 ∉ A₁ := fun h => (hpart₁ b.1.1).mp h b.1.2
              have hnotA2 : b.1 ∉ A₂ := fun h => (hpart₂ b.1).mp h b.2
              simp [hnotA1, hnotA2]
            | inr o =>
              rcases o with ⟨o, ho⟩
              cases o with
              | none => exact absurd rfl ho
              | some s' => cases s' with
                | inl a1 => simp [a1.2]
                | inr a2 =>
                  have hnotA1 : a2.1.1 ∉ A₁ := fun h => (hpart₁ a2.1.1).mp h a2.1.2
                  simp [hnotA1, a2.2] }
      have her : e r = Sum.inl r2 := by
        have hnotA1 : r ∉ A₁ := fun h => (hpart₁ r).mp h hrB₁
        have hnotA2 : r1 ∉ A₂ := fun h => (hpart₂ r1).mp h hrB₂
        simp [e, hnotA1, hnotA2, r1, r2]
      let D : Digraph V := G_glued.comap e
      have he_A1 : ∀ (x : V) (hx : x ∈ A₁),
          e x = Sum.inr ⟨some (Sum.inl ⟨x, hx⟩), Option.some_ne_none _⟩ := fun x hx => by
        simp [e, hx]
      have he_A2 : ∀ (x : V) (hx1 : x ∉ A₁) (hxB : x ∈ B₁) (hx2 : (⟨x, hxB⟩ : B₁) ∈ A₂),
          e x = Sum.inr ⟨some (Sum.inr ⟨⟨x, hxB⟩, hx2⟩), Option.some_ne_none _⟩ := fun x hx1 hxB hx2 => by
        simp [e, hx1, hx2]
      have he_B2 : ∀ (x : V) (hx1 : x ∉ A₁) (hxB : x ∈ B₁) (hx2 : (⟨x, hxB⟩ : B₁) ∉ A₂) (hxB2 : (⟨x, hxB⟩ : B₁) ∈ B₂),
          e x = Sum.inl ⟨⟨x, hxB⟩, hxB2⟩ := fun x hx1 hxB hx2 hxB2 => by
        simp [e, hx1, hx2]
      -- Auxiliary: classify any `v : V` into one of the three regions `A₁`, `A₂`, `B₂`.
      have hreg : ∀ v : V, (∃ hv : v ∈ A₁, e v = Sum.inr ⟨some (Sum.inl ⟨v, hv⟩), Option.some_ne_none _⟩) ∨
          (∃ (hvB : v ∈ B₁) (hv2 : (⟨v, hvB⟩ : B₁) ∈ A₂), e v = Sum.inr ⟨some (Sum.inr ⟨⟨v, hvB⟩, hv2⟩), Option.some_ne_none _⟩) ∨
          (∃ (hvB : v ∈ B₁) (hvB2 : (⟨v, hvB⟩ : B₁) ∈ B₂), e v = Sum.inl ⟨⟨v, hvB⟩, hvB2⟩) := by
        intro v
        by_cases hv1 : v ∈ A₁
        · exact Or.inl ⟨hv1, he_A1 v hv1⟩
        · have hvB : v ∈ B₁ := by by_contra h; exact hv1 ((hpart₁ v).mpr h)
          by_cases hv2 : (⟨v, hvB⟩ : B₁) ∈ A₂
          · exact Or.inr (Or.inl ⟨hvB, hv2, he_A2 v hv1 hvB hv2⟩)
          · have hvB2 : (⟨v, hvB⟩ : B₁) ∈ B₂ := by by_contra h; exact hv2 ((hpart₂ _).mpr h)
            exact Or.inr (Or.inr ⟨hvB, hvB2, he_B2 v hv1 hvB hv2 hvB2⟩)
      refine ⟨D, inferInstance, ?_, ?_⟩
      · constructor
        · intro x y hxy hyx
          change G_glued.Adj (e x) (e y) at hxy
          change G_glued.Adj (e y) (e x) at hyx
          rcases hreg x with ⟨hx1, hex⟩ | ⟨hxB, hx2, hex⟩ | ⟨hxB, hxB2, hex⟩ <;>
          rcases hreg y with ⟨hy1, hey⟩ | ⟨hyB, hy2, hey⟩ | ⟨hyB, hyB2, hey⟩ <;>
          (rw [hex, hey] at hxy hyx; simp only [G_glued, glueAt, P, pairBranchGadget] at hxy hyx)
          · exact hD₁_ori.1 ⟨x, hx1⟩ ⟨y, hy1⟩ hxy hyx
          · exact False.elim hyx.2
          · exact hD₂_ori.1 ⟨⟨x, hxB⟩, hx2⟩ ⟨⟨y, hyB⟩, hy2⟩ hxy hyx
          · exact False.elim hxy.2
          · exact False.elim hxy.2
          · exact False.elim hyx.2
          · exact hDrest_ori.1 ⟨⟨x, hxB⟩, hxB2⟩ ⟨⟨y, hyB⟩, hyB2⟩ hxy hyx
        · intro x y
          change T.Adj x y ↔ G_glued.Adj (e x) (e y) ∨ G_glued.Adj (e y) (e x)
          rcases hreg x with ⟨hx1, hex⟩ | ⟨hxB, hx2, hex⟩ | ⟨hxB, hxB2, hex⟩ <;>
          rcases hreg y with ⟨hy1, hey⟩ | ⟨hyB, hy2, hey⟩ | ⟨hyB, hyB2, hey⟩ <;>
          (rw [hex, hey]; simp only [G_glued, glueAt, P, pairBranchGadget])
          · exact hD₁_ori.2 ⟨x, hx1⟩ ⟨y, hy1⟩
          · have hyr : y ≠ r := by
              intro h
              have hy_eq : (⟨y, hyB⟩ : B₁) = r1 := Subtype.ext h
              exact (hpart₂ ⟨y, hyB⟩).mp hy2 (by rw [hy_eq]; exact hrB₂)
            have hno : ¬ T.Adj x y := fun h => hyr ((hcross₁ x y hx1 hyB).mp h).2
            simp [hno]
          · by_cases hyr : y = r
            · rcases hyr with rfl
              have hB2_eq : (⟨⟨y, hyB⟩, hyB2⟩ : B₂) = r2 := Subtype.ext (Subtype.ext rfl)
              simp only [hB2_eq, true_and, and_false, or_false]
              constructor
              · intro hxr; exact Subtype.ext ((hcross₁ x y hx1 hyB).mp hxr).1
              · intro hxu; have h1 : x = u₁ := congrArg Subtype.val hxu; subst h1; exact hru₁.symm
            · have hne_r2 : (⟨⟨y, hyB⟩, hyB2⟩ : B₂) ≠ r2 := fun h => hyr (congrArg (fun z : B₂ => z.1.1) h)
              have hno : ¬ T.Adj x y := fun h => hyr ((hcross₁ x y hx1 hyB).mp h).2
              simp [hne_r2, hno]
          · have hxr : x ≠ r := by
              intro h
              have hx_eq : (⟨x, hxB⟩ : B₁) = r1 := Subtype.ext h
              exact (hpart₂ ⟨x, hxB⟩).mp hx2 (by rw [hx_eq]; exact hrB₂)
            have hno : ¬ T.Adj x y := fun h => hxr ((hcross₁ y x hy1 hxB).mp h.symm).2
            simp [hno]
          · exact hD₂_ori.2 ⟨⟨x, hxB⟩, hx2⟩ ⟨⟨y, hyB⟩, hy2⟩
          · by_cases hyr : y = r
            · rcases hyr with rfl
              have hB2_eq : (⟨⟨y, hyB⟩, hyB2⟩ : B₂) = r2 := Subtype.ext (Subtype.ext rfl)
              simp only [hB2_eq, true_and, and_false, false_or]
              constructor
              · intro hxr
                have h1 : TB1.Adj ⟨x, hxB⟩ r1 := hxr
                exact Subtype.ext ((hcross₂ ⟨x, hxB⟩ r1 hx2 hrB₂).mp h1).1
              · intro hxu
                have h1 : (⟨x, hxB⟩ : B₁) = u₂ := congrArg Subtype.val hxu
                have h2 : TB1.Adj ⟨x, hxB⟩ r1 := h1 ▸ hru₂.symm
                exact h2
            · have hne_r2 : (⟨⟨y, hyB⟩, hyB2⟩ : B₂) ≠ r2 := fun h => hyr (congrArg (fun z : B₂ => z.1.1) h)
              have hno : ¬ T.Adj x y := by
                intro hxy
                have h1 : TB1.Adj ⟨x, hxB⟩ ⟨y, hyB⟩ := hxy
                exact hyr (congrArg Subtype.val ((hcross₂ ⟨x, hxB⟩ ⟨y, hyB⟩ hx2 hyB2).mp h1).2)
              simp [hne_r2, hno]
          · by_cases hxr : x = r
            · rcases hxr with rfl
              have hB2_eq : (⟨⟨x, hxB⟩, hxB2⟩ : B₂) = r2 := Subtype.ext (Subtype.ext rfl)
              simp only [hB2_eq, true_and, and_false, false_or]
              constructor
              · intro hry; exact Subtype.ext ((hcross₁ y x hy1 hxB).mp hry.symm).1
              · intro hyu; have h1 : y = u₁ := congrArg Subtype.val hyu; subst h1; exact hru₁
            · have hne_r2 : (⟨⟨x, hxB⟩, hxB2⟩ : B₂) ≠ r2 := fun h => hxr (congrArg (fun z : B₂ => z.1.1) h)
              have hno : ¬ T.Adj x y := fun h => hxr ((hcross₁ y x hy1 hxB).mp h.symm).2
              simp [hne_r2, hno]
          · by_cases hxr : x = r
            · rcases hxr with rfl
              have hB2_eq : (⟨⟨x, hxB⟩, hxB2⟩ : B₂) = r2 := Subtype.ext (Subtype.ext rfl)
              simp only [hB2_eq, true_and, and_false, or_false]
              constructor
              · intro hry
                have h1 : TB1.Adj ⟨y, hyB⟩ r1 := hry.symm
                exact Subtype.ext ((hcross₂ ⟨y, hyB⟩ r1 hy2 hrB₂).mp h1).1
              · intro hyu
                have h1 : (⟨y, hyB⟩ : B₁) = u₂ := congrArg Subtype.val hyu
                have h2 : TB1.Adj r1 ⟨y, hyB⟩ := h1 ▸ hru₂
                exact h2
            · have hne_r2 : (⟨⟨x, hxB⟩, hxB2⟩ : B₂) ≠ r2 := fun h => hxr (congrArg (fun z : B₂ => z.1.1) h)
              have hno : ¬ T.Adj x y := by
                intro hxy
                have h1 : TB1.Adj ⟨y, hyB⟩ ⟨x, hxB⟩ := hxy.symm
                exact hxr (congrArg Subtype.val ((hcross₂ ⟨y, hyB⟩ ⟨x, hxB⟩ hy2 hxB2).mp h1).2)
              simp [hne_r2, hno]
          · exact hDrest_ori.2 ⟨⟨x, hxB⟩, hxB2⟩ ⟨⟨y, hyB⟩, hyB2⟩
      · rw [isStronglyTASAt_comap_iff, her]
        exact hG_str

/-- **FHMZ (2024) Proposition 1.13** (`tournament_anti_sidorenko_single_even_degree_tree`):
Every finite tree with at most one vertex of even degree admits a TAS orientation. -/
theorem tournament_anti_sidorenko_single_even_degree_tree
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree)
    (heven : ∀ u v : V, Even (T.degree u) → Even (T.degree v) → u = v) :
    ∃ (D : Digraph V), ∃ (_ : DecidableRel D.Adj), D.IsOrientation T ∧ D.IsTAS := by
  classical
  by_cases hex : ∃ r : V, Even (T.degree r)
  · obtain ⟨r, hr⟩ := hex
    have hodd : ∀ v : V, v ≠ r → Odd (T.degree v) := by
      intro v hv
      rw [← Nat.not_even_iff_odd]
      intro hve
      exact hv (heven v r hve hr)
    obtain ⟨D, _, hD_ori, hD_str⟩ :=
      exists_stronglyTASAt_of_all_nonroot_odd (Fintype.card V) T rfl hT r hr hodd
    exact ⟨D, inferInstance, hD_ori, hD_str.isTAS⟩
  · have hall_odd : ∀ v : V, Odd (T.degree v) := fun v =>
      Nat.not_even_iff_odd.mp fun hv => hex ⟨v, hv⟩
    obtain ⟨r⟩ := hT.connected.nonempty
    have hne : (T.neighborFinset r).Nonempty := by
      rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
      rcases hall_odd r with ⟨m, hm⟩; omega
    obtain ⟨u, hu_mem⟩ := hne
    have hru : T.Adj r u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu_mem
    obtain ⟨⟨huA, hrB⟩, hpart, hcross, hA_tree, hB_tree⟩ := splitTreeAtEdge T hT hru
    let T' := T.deleteEdges {s(r, u)}
    let A : Set V := {v | T'.Reachable v u}
    let B : Set V := {v | T'.Reachable v r}
    have hdeg := degree_induce_of_split T huA hrB hpart hcross
    have hA_even : Even ((T.induce A).degree ⟨u, huA⟩) := by
      rw [hdeg.1 ⟨u, huA⟩]; simp only [↓reduceIte]
      rcases hall_odd u with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hA_odd : ∀ v : A, v ≠ ⟨u, huA⟩ → Odd ((T.induce A).degree v) := by
      intro v hv
      have hne_u : v.1 ≠ u := fun h => hv (Subtype.ext h)
      rw [hdeg.1 v]; simp only [hne_u, ↓reduceIte]; exact hall_odd v.1
    have hB_even : Even ((T.induce B).degree ⟨r, hrB⟩) := by
      rw [hdeg.2 ⟨r, hrB⟩]; simp only [↓reduceIte]
      rcases hall_odd r with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hB_odd : ∀ v : B, v ≠ ⟨r, hrB⟩ → Odd ((T.induce B).degree v) := by
      intro v hv
      have hne_r : v.1 ≠ r := fun h => hv (Subtype.ext h)
      rw [hdeg.2 v]; simp only [hne_r, ↓reduceIte]; exact hall_odd v.1
    obtain ⟨D₁, _, hD₁_ori, hD₁_str⟩ :=
      exists_stronglyTASAt_of_all_nonroot_odd (Fintype.card A) (T.induce A) rfl hA_tree ⟨u, huA⟩ hA_even hA_odd
    obtain ⟨D₂, _, hD₂_ori, hD₂_str⟩ :=
      exists_stronglyTASAt_of_all_nonroot_odd (Fintype.card B) (T.induce B) rfl hB_tree ⟨r, hrB⟩ hB_even hB_odd
    let G_br := bridgeDigraph D₁ ⟨u, huA⟩ D₂ ⟨r, hrB⟩
    have hG_tas : G_br.IsTAS := bridgeDigraph_isTAS hD₁_str hD₂_str
    let e : V ≃ A ⊕ B :=
      { toFun := fun v => if hv : v ∈ A then Sum.inl ⟨v, hv⟩
            else Sum.inr ⟨v, by by_contra h; exact hv ((hpart v).mpr h)⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun v => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          cases s with
          | inl a => simp [a.2]
          | inr b =>
            have hnot : b.1 ∉ A := fun h => (hpart b.1).mp h b.2
            simp [hnot] }
    let D := G_br.comap e
    refine ⟨D, inferInstance, ?_, (isTAS_comap_iff G_br e).mpr hG_tas⟩
    constructor
    · intro x y hxy hyx
      change G_br.Adj (e x) (e y) at hxy
      change G_br.Adj (e y) (e x) at hyx
      revert hxy hyx
      dsimp only [e, Equiv.coe_fn_mk]
      split_ifs with hxA hyA hyA'
      · exact hD₁_ori.1 ⟨x, hxA⟩ ⟨y, hyA⟩
      · intro _ h; exact False.elim h
      · intro h _; exact False.elim h
      · exact hD₂_ori.1 ⟨x, _⟩ ⟨y, _⟩
    · intro x y
      change T.Adj x y ↔ G_br.Adj (e x) (e y) ∨ G_br.Adj (e y) (e x)
      dsimp only [e, Equiv.coe_fn_mk]
      split_ifs with hxA hyA hyA'
      · exact hD₁_ori.2 ⟨x, hxA⟩ ⟨y, hyA⟩
      · have hyB : y ∈ B := by by_contra h; exact hyA ((hpart y).mpr h)
        simp only [G_br, bridgeDigraph, or_false, Subtype.mk.injEq]
        exact hcross x y hxA hyB
      · have hxB : x ∈ B := by by_contra h; exact hxA ((hpart x).mpr h)
        simp only [G_br, bridgeDigraph, false_or, Subtype.mk.injEq]
        rw [SimpleGraph.adj_comm]
        exact hcross y x hyA' hxB
      · exact hD₂_ori.2 ⟨x, _⟩ ⟨y, _⟩

/-- **HMNTW (2025/2026) Theorem 1.3 (General Isomorphic Pair Pruning)**:
Attaching an isomorphic pair `(H, w)` of ANY TAS digraph `H` at ANY vertex `v` of a
TAS digraph `D` (one copy incoming to `v`, one copy outgoing from `v`) yields a TAS digraph. -/
theorem isTAS_attachIsoPair {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsTAS) (v : V)
    {H : Digraph U} [DecidableRel H.Adj] (hH : H.IsTAS) (w : U) :
    (glueAt (isoPairGadget H w) none D v).IsTAS :=
  stronglyTAS_glue_isTAS (isoPairGadget_isStronglyTASAt hH w) hD v

end Digraph
end TasTrees
