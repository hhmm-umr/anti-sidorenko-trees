/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TasTrees.Caterpillar
import TasTrees.CertChecker
import TasTrees.PathSandwiches
import TasTrees.AllMod4Certs

/-!
# Spider Trees: Multi-Branch Hub Gluing, Pair Pruning, 3-Spiders, Universal 4-Spiders & 5-Spiders

This module formalizes Tournament Anti-Sidorenko (`IsTAS`) orientations of spider trees
`spiderGraph legs` (trees consisting of a central hub vertex `spiderHub` and `k` legs of
lengths `l₁, …, lₖ`).
-/

open Finset BigOperators

namespace TasTrees
namespace Digraph

/-! ### 1. General Multi-Branch Hub Gluing Lemma -/

section MultiBranchGluing

/-- A finite oriented forest `D` rooted at `hub`, equipped with a valid sandwich `S`
satisfying `S.vertCov hub ≤ cov`. -/
structure HubBranch where
  V : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  D : Digraph V
  decAdj : DecidableRel D.Adj
  hub : V
  isForest : D.IsForest
  S : Sandwich D
  valid : IsValidSandwich D S
  cov : ℝ
  hub_cov_le : S.vertCov hub ≤ cov

attribute [instance] HubBranch.fintypeV HubBranch.decEqV HubBranch.decAdj

lemma HubBranch.cov_nonneg (B : HubBranch) : 0 ≤ B.cov :=
  le_trans (Sandwich.vertCov_nonneg B.S B.hub) B.hub_cov_le

/-- Vertex type of the iterated hub-gluing of a list of `HubBranch`es. -/
def MultiGlueV : List HubBranch → Type
  | [] => Unit
  | B :: bs => MultiGlueV bs ⊕ {x : B.V // x ≠ B.hub}

instance instFintypeMultiGlueV : (bs : List HubBranch) → Fintype (MultiGlueV bs)
  | [] => inferInstanceAs (Fintype Unit)
  | B :: bs =>
    let _ := instFintypeMultiGlueV bs
    inferInstanceAs (Fintype (MultiGlueV bs ⊕ {x : B.V // x ≠ B.hub}))

instance instDecidableEqMultiGlueV : (bs : List HubBranch) → DecidableEq (MultiGlueV bs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | B :: bs =>
    let _ := instDecidableEqMultiGlueV bs
    inferInstanceAs (DecidableEq (MultiGlueV bs ⊕ {x : B.V // x ≠ B.hub}))

/-- Central hub vertex of `MultiGlueV bs`. -/
def multiGlueHub : (bs : List HubBranch) → MultiGlueV bs
  | [] => ()
  | _ :: bs => Sum.inl (multiGlueHub bs)

/-- Iterated `Digraph.glueAt` of `bs : List HubBranch` at their hubs. -/
def multiGlueDigraph : (bs : List HubBranch) → Digraph (MultiGlueV bs)
  | [] => emptyDigraph Unit
  | B :: bs => Digraph.glueAt B.D B.hub (multiGlueDigraph bs) (multiGlueHub bs)

instance instDecidableRelMultiGlueDigraph :
    (bs : List HubBranch) → DecidableRel (multiGlueDigraph bs).Adj
  | [] => inferInstanceAs (DecidableRel (emptyDigraph Unit).Adj)
  | B :: bs =>
    let _ := instDecidableRelMultiGlueDigraph bs
    inferInstanceAs
      (DecidableRel (Digraph.glueAt B.D B.hub (multiGlueDigraph bs) (multiGlueHub bs)).Adj)

lemma emptyDigraph_isForest (α : Type*) : (emptyDigraph α).IsForest := by
  refine ⟨fun _ _ h => False.elim h, ?_⟩
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ _ _ hadj _ => rcases hadj with h | h <;> exact h

/-- Iterated hub-gluing of oriented-forest branches is an oriented forest. -/
theorem multiGlueDigraph_isForest : (bs : List HubBranch) → (multiGlueDigraph bs).IsForest
  | [] => emptyDigraph_isForest Unit
  | B :: bs => B.isForest.glueAt B.hub (multiGlueDigraph_isForest bs) (multiGlueHub bs)

/-- Iterated `Sandwich.glueAt` of `bs : List HubBranch` at their hubs. -/
def multiGlueSandwich : (bs : List HubBranch) → Sandwich (multiGlueDigraph bs)
  | [] => Sandwich.empty (emptyDigraph Unit)
  | B :: bs => B.S.glueAt B.hub (multiGlueHub bs) (multiGlueSandwich bs)

/-- Exact hub vertex coverage of `multiGlueSandwich bs`. -/
theorem vertCov_multiGlueSandwich_hub : (bs : List HubBranch) →
    (multiGlueSandwich bs).vertCov (multiGlueHub bs) =
      (bs.map (fun B => B.S.vertCov B.hub)).sum
  | [] => by
    change (Sandwich.empty (emptyDigraph Unit)).vertCov () = 0
    simp [Sandwich.empty, Sandwich.vertCov]
  | B :: bs => by
    change (B.S.glueAt B.hub (multiGlueHub bs) (multiGlueSandwich bs)).vertCov
      (Sum.inl (multiGlueHub bs)) = B.S.vertCov B.hub + (bs.map (fun B => B.S.vertCov B.hub)).sum
    rw [Sandwich.vertCov_glueAt]
    simp [vertCov_multiGlueSandwich_hub bs]

lemma vertCov_multiGlueSandwich_hub_le : (bs : List HubBranch) →
    (multiGlueSandwich bs).vertCov (multiGlueHub bs) ≤ (bs.map HubBranch.cov).sum
  | [] => by simp [vertCov_multiGlueSandwich_hub]
  | B :: bs => by
    rw [vertCov_multiGlueSandwich_hub]
    simp only [List.map_cons, List.sum_cons]
    have ih := vertCov_multiGlueSandwich_hub_le bs
    rw [vertCov_multiGlueSandwich_hub] at ih
    linarith [B.hub_cov_le]

/-- **General Multi-Branch Hub Gluing Lemma**:
If the upper bounds `B.cov` on hub coverage satisfy `∑ B ∈ bs, B.cov ≤ 1`, then the iterated
`Sandwich.glueAt` of `bs` at the central hub is a valid sandwich on `multiGlueDigraph bs`. -/
theorem isValidSandwich_multiGlue : (bs : List HubBranch) →
    (hcov : (bs.map HubBranch.cov).sum ≤ 1) →
    IsValidSandwich (multiGlueDigraph bs) (multiGlueSandwich bs)
  | [], _ =>
    { edge_eq_one := fun e he => by
        have hadj := (mem_arcFinset _ _).mp he
        exact False.elim hadj
      vert_le_one := fun x => by
        change (Sandwich.empty (emptyDigraph Unit)).vertCov x ≤ 1
        simp [Sandwich.empty, Sandwich.vertCov]
      p11_bal := by
        change (Sandwich.empty (emptyDigraph Unit)).p11Balanced
        simp [Sandwich.empty, Sandwich.p11Balanced, Sandwich.kindWeight] }
  | B :: bs, hcov => by
    simp only [List.map_cons, List.sum_cons] at hcov
    have hbs_le : (bs.map HubBranch.cov).sum ≤ 1 := by linarith [B.cov_nonneg]
    have ih := isValidSandwich_multiGlue bs hbs_le
    have hhub : B.S.vertCov B.hub + (multiGlueSandwich bs).vertCov (multiGlueHub bs) ≤ 1 := by
      have hle := vertCov_multiGlueSandwich_hub_le bs
      linarith [B.hub_cov_le]
    exact B.valid.glueAt B.hub (multiGlueHub bs) ih hhub

/-- **Multi-Branch Hub Gluing TAS Corollary**:
Whenever `∑ B ∈ bs, B.cov ≤ 1`, the multi-branch hub-glued digraph `multiGlueDigraph bs` is TAS. -/
theorem isTAS_multiGlue (bs : List HubBranch) (hcov : (bs.map HubBranch.cov).sum ≤ 1) :
    (multiGlueDigraph bs).IsTAS :=
  (isValidSandwich_multiGlue bs hcov).isTAS (multiGlueDigraph_isForest bs)

end MultiBranchGluing

/-! ### 2. Spider Graph & Tree Definitions -/

/-- A finite simple graph `T` admits a Tournament Anti-Sidorenko orientation. -/
def HasTASOrientation {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) : Prop :=
  ∃ (D : Digraph V), ∃ (_ : DecidableRel D.Adj), D.IsOrientation T ∧ D.IsTAS

/-- Vertex type of the spider `spiderGraph legs` with central hub `none` and `legs.length` legs
of lengths `legs[0], …, legs[k - 1]`. Vertex `some ⟨i, j⟩` lies at distance `j + 1` from the hub
along leg `i`. -/
abbrev SpiderV (legs : List ℕ) : Type :=
  Option (Σ i : Fin legs.length, Fin (legs[i.1]'i.2))

/-- Central hub vertex of `spiderGraph legs`. -/
abbrev spiderHub {legs : List ℕ} : SpiderV legs := none

lemma spiderVert_eq {legs : List ℕ} {i₁ i₂ : Fin legs.length}
    {j₁ : Fin (legs[i₁.1]'i₁.2)} {j₂ : Fin (legs[i₂.1]'i₂.2)}
    (hi : i₁.1 = i₂.1) (hj : j₁.1 = j₂.1) :
    (some ⟨i₁, j₁⟩ : SpiderV legs) = some ⟨i₂, j₂⟩ := by
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hi'
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hj'
  rfl

/-- Undirected simple graph of the spider with leg lengths `legs : List ℕ`. -/
def spiderGraph (legs : List ℕ) : SimpleGraph (SpiderV legs) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some ⟨_, j⟩ => j.1 = 0
    | some ⟨_, j⟩, none => j.1 = 0
    | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ => i₁ = i₂ ∧ (j₂.1 = j₁.1 + 1 ∨ j₁.1 = j₂.1 + 1)
  symm := ⟨by
    rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨i, j⟩) h
    · exact h
    · rcases h.2 with h1 | h1 <;> omega⟩

instance instDecidableRelSpiderGraph (legs : List ℕ) : DecidableRel (spiderGraph legs).Adj :=
  fun u v => by
    cases u <;> cases v <;> dsimp [spiderGraph] <;> infer_instance

lemma card_spiderV (legs : List ℕ) : Fintype.card (SpiderV legs) = 1 + legs.sum := by
  rw [Fintype.card_option, Fintype.card_sigma]
  have hsum : ∀ l : List ℕ, (∑ i : Fin l.length, l[i.1]'i.2) = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.sum_cons]
      exact (Fin.sum_univ_succ (fun i : Fin (tl.length + 1) => (a :: tl)[i.1]'i.2)).trans
        (congrArg (a + ·) ih)
  simp only [Fintype.card_fin]
  rw [hsum legs, add_comm]

/-- Every spider graph `spiderGraph legs` is connected. -/
lemma spiderGraph_connected (legs : List ℕ) : (spiderGraph legs).Connected := by
  have hreach : ∀ u : SpiderV legs, (spiderGraph legs).Reachable none u := by
    rintro (_ | ⟨i, ⟨d, hd⟩⟩)
    · exact SimpleGraph.Reachable.refl none
    · induction d with
      | zero =>
        exact SimpleGraph.Adj.reachable (show (spiderGraph legs).Adj none (some ⟨i, ⟨0, hd⟩⟩) from rfl)
      | succ m ih =>
        have hm : m < legs[i.1]'i.2 := by omega
        have hadj : (spiderGraph legs).Adj (some ⟨i, ⟨m, hm⟩⟩) (some ⟨i, ⟨m + 1, hd⟩⟩) :=
          ⟨rfl, Or.inl rfl⟩
        exact (ih hm).trans (SimpleGraph.Adj.reachable hadj)
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

/-- Helper: transferring `SimpleGraph.IsAcyclic` across a vertex equivalence preserving adjacency. -/
lemma isAcyclic_of_equiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : V₁ ≃ V₂) (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (h₂ : G₂.IsAcyclic) : G₁.IsAcyclic := by
  let iso : G₁ ≃g G₂ := ⟨e, fun {u v} => (hadj u v).symm⟩
  intro v p hp
  exact h₂ (p.map iso.toHom) (hp.map iso.injective)

/-- Helper: transferring `Digraph.IsForest` across `comap e`. -/
lemma isForest_comap_of_equiv {V₁ V₂ : Type*} {D₂ : Digraph V₂} (e : V₁ ≃ V₂)
    (h₂ : D₂.IsForest) : (D₂.comap e).IsForest := by
  refine ⟨fun u v h1 h2 => h₂.1 (e u) (e v) h1 h2, ?_⟩
  exact isAcyclic_of_equiv e (fun _ _ => Iff.rfl) h₂.2

private lemma dirPath_isForest' (k : ℕ) : (dirPath k).IsForest := by
  cases k with
  | zero =>
    refine ⟨fun u v h1 _ => by fin_cases u; fin_cases v; simp [dirPath] at h1, ?_⟩
    intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ w _ hadj _ =>
      fin_cases v; fin_cases w; simp [Digraph.underlying, dirPath] at hadj
  | succ m =>
    let b := List.replicate m false
    have hblen : b.length = m := List.length_replicate
    let e : Fin (m + 2) ≃ RedCatV b :=
      { toFun := fun z => Sum.inl ⟨z.1, by rw [hblen]; exact z.2⟩
        invFun := fun s =>
          match s with
          | Sum.inl z => ⟨z.1, by rw [← hblen]; exact z.2⟩
          | Sum.inr x =>
            False.elim (Bool.noConfusion ((by simp [b] : b[x.1] = false).symm.trans x.2))
        left_inv := fun _ => rfl
        right_inv := fun s => by
          cases s with
          | inl _ => rfl
          | inr x =>
            exact False.elim (Bool.noConfusion ((by simp [b] : b[x.1] = false).symm.trans x.2)) }
    have hfor : ((reducedCaterpillar b).comap e).IsForest :=
      isForest_comap_of_equiv e (reducedCaterpillar_isForest b)
    have hadj_eq : ∀ x y : Fin (m + 2),
        (dirPath (m + 1)).Adj x y ↔ ((reducedCaterpillar b).comap e).Adj x y := by
      intro x y
      change y.1 = x.1 + 1 ↔ (reducedCaterpillar b).Adj (e x) (e y)
      dsimp only [e, Equiv.coe_fn_mk, reducedCaterpillar]
      simp [b, spineDir_replicate_false]
    refine ⟨fun x y h1 h2 => hfor.1 x y ((hadj_eq x y).mp h1) ((hadj_eq y x).mp h2), ?_⟩
    refine isAcyclic_of_equiv (Equiv.refl _) ?_ hfor.2
    intro x y
    exact or_congr (hadj_eq x y) (hadj_eq y x)

/-! ### 3. Spider Equivalences (`[L]`, `[a, b]`, `legs₁ ++ legs₂`, `Perm`) & Tree Proof -/

/-- Canonical equivalence `SpiderV [L] ≃ Fin (L + 1)` sending `none ↦ 0` and
`some ⟨0, j⟩ ↦ j + 1`. -/
def spiderOneLegEquiv (L : ℕ) : SpiderV [L] ≃ Fin (L + 1) where
  toFun
    | none => ⟨0, Nat.zero_lt_succ L⟩
    | some ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ =>
      have hi0 : i = 0 := by simp at hi; exact hi
      ⟨j + 1, by subst hi0; simp at hj; omega⟩
  invFun x :=
    if hx : x.1 = 0 then none
    else some ⟨⟨0, by simp⟩, ⟨x.1 - 1, by simp; omega⟩⟩
  left_inv := by
    rintro (_ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · simp
    · have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      exact spiderVert_eq rfl rfl
  right_inv x := by
    by_cases hx : x.1 = 0
    · ext; simp [hx]
    · ext; simp [hx]; omega

lemma spiderOneLegEquiv_hub (L : ℕ) : spiderOneLegEquiv L none = ⟨0, Nat.zero_lt_succ L⟩ := rfl

lemma dirPath_comap_spiderOneLegEquiv_isOrientation (L : ℕ) :
    ((dirPath L).comap (spiderOneLegEquiv L)).IsOrientation (spiderGraph [L]) := by
  refine ⟨(isForest_comap_of_equiv (spiderOneLegEquiv L) (dirPath_isForest' L)).1, ?_⟩
  rintro (_ | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩) (_ | ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩)
  · simp [spiderGraph, Digraph.comap, spiderOneLegEquiv, dirPath]
  · have hi₂0 : i₂ = 0 := by simp at hi₂; exact hi₂
    subst hi₂0
    simp [spiderGraph, Digraph.comap, spiderOneLegEquiv, dirPath]
  · have hi₁0 : i₁ = 0 := by simp at hi₁; exact hi₁
    subst hi₁0
    simp [spiderGraph, Digraph.comap, spiderOneLegEquiv, dirPath]
  · have hi₁0 : i₁ = 0 := by simp at hi₁; exact hi₁
    have hi₂0 : i₂ = 0 := by simp at hi₂; exact hi₂
    subst hi₁0; subst hi₂0
    simp [spiderGraph, Digraph.comap, spiderOneLegEquiv, dirPath]

/-- Canonical equivalence `SpiderV [a, b] ≃ Fin (a + b + 1)` sending leg `0` to `a - 1 - j`,
`none` (hub) to `a`, and leg `1` to `a + 1 + k`. -/
def spiderTwoLegsEquiv (a b : ℕ) : SpiderV [a, b] ≃ Fin (a + b + 1) where
  toFun
    | none => ⟨a, by omega⟩
    | some ⟨⟨0, _⟩, ⟨j, hj⟩⟩ => ⟨a - 1 - j, by simp at hj; omega⟩
    | some ⟨⟨i + 1, hi⟩, ⟨k, hk⟩⟩ =>
      have hi0 : i = 0 := by simp at hi; omega
      ⟨a + 1 + k, by subst hi0; simp at hk; omega⟩
  invFun x :=
    if hlt : x.1 < a then
      some ⟨⟨0, by simp⟩, ⟨a - 1 - x.1, by simp; omega⟩⟩
    else if _ : x.1 = a then
      none
    else
      some ⟨⟨1, by simp⟩, ⟨x.1 - a - 1, by simp; omega⟩⟩
  left_inv := by
    rintro (_ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · simp
    · rcases i with _ | i
      · simp at hj
        have hlt : a - 1 - j < a := by omega
        simp only [hlt, ↓reduceDIte]
        exact spiderVert_eq rfl (by dsimp; omega)
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp at hj
        have h1 : ¬ (a + 1 + j < a) := by omega
        have h2 : ¬ (a + 1 + j = a) := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact spiderVert_eq rfl (by dsimp; omega)
  right_inv x := by
    by_cases hlt : x.1 < a
    · ext; simp [hlt]; omega
    · by_cases heq : x.1 = a
      · ext; simp [heq]
      · ext; simp [hlt, heq]; omega

lemma spiderTwoLegsEquiv_hub (a b : ℕ) :
    spiderTwoLegsEquiv a b none = ⟨a, by omega⟩ := rfl

lemma spiderTwoLegsEquiv_adj_iff (a b : ℕ) (u v : SpiderV [a, b]) :
    (spiderGraph [a, b]).Adj u v ↔
      (spiderTwoLegsEquiv a b v).1 = (spiderTwoLegsEquiv a b u).1 + 1 ∨
      (spiderTwoLegsEquiv a b u).1 = (spiderTwoLegsEquiv a b v).1 + 1 := by
  rcases u with _ | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ <;> rcases v with _ | ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
  · simp [spiderGraph, spiderTwoLegsEquiv]
  · rcases i₂ with _ | i₂
    · simp at hj₂; simp [spiderGraph, spiderTwoLegsEquiv]; omega
    · have hi₂0 : i₂ = 0 := by simp at hi₂; omega
      subst hi₂0; simp at hj₂; simp [spiderGraph, spiderTwoLegsEquiv]; omega
  · rcases i₁ with _ | i₁
    · simp at hj₁; simp [spiderGraph, spiderTwoLegsEquiv]; omega
    · have hi₁0 : i₁ = 0 := by simp at hi₁; omega
      subst hi₁0; simp at hj₁; simp [spiderGraph, spiderTwoLegsEquiv]; omega
  · rcases i₁ with _ | i₁ <;> rcases i₂ with _ | i₂
    · simp at hj₁ hj₂; simp [spiderGraph, spiderTwoLegsEquiv]; omega
    · have hi₂0 : i₂ = 0 := by simp at hi₂; omega
      subst hi₂0; simp at hj₁ hj₂; simp [spiderGraph, spiderTwoLegsEquiv]; omega
    · have hi₁0 : i₁ = 0 := by simp at hi₁; omega
      subst hi₁0; simp at hj₁ hj₂; simp [spiderGraph, spiderTwoLegsEquiv]; omega
    · have hi₁0 : i₁ = 0 := by simp at hi₁; omega
      have hi₂0 : i₂ = 0 := by simp at hi₂; omega
      subst hi₁0; subst hi₂0; simp at hj₁ hj₂; simp [spiderGraph, spiderTwoLegsEquiv]; omega

/-- Canonical equivalence identifying `SpiderV (legs₁ ++ legs₂)` with the hub-glued vertex type
`SpiderV legs₂ ⊕ {x : SpiderV legs₁ // x ≠ none}` (sending `none ↦ Sum.inl none`). -/
def spiderAppendEquiv (legs₁ legs₂ : List ℕ) :
    SpiderV (legs₁ ++ legs₂) ≃ SpiderV legs₂ ⊕ {x : SpiderV legs₁ // x ≠ none} where
  toFun
    | none => Sum.inl none
    | some ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ =>
      if h₁ : i < legs₁.length then
        Sum.inr ⟨some ⟨⟨i, h₁⟩, ⟨j, by rw [List.getElem_append_left h₁] at hj; exact hj⟩⟩,
          Option.some_ne_none _⟩
      else
        have h₂ : i - legs₁.length < legs₂.length := by rw [List.length_append] at hi; omega
        Sum.inl (some ⟨⟨i - legs₁.length, h₂⟩,
          ⟨j, by
            rw [List.getElem_append_right (Nat.le_of_not_lt h₁)] at hj
            exact hj⟩⟩)
  invFun
    | Sum.inl none => none
    | Sum.inl (some ⟨⟨i₂, hi₂⟩, ⟨j, hj⟩⟩) =>
      some ⟨⟨legs₁.length + i₂, by rw [List.length_append]; omega⟩,
        ⟨j, by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simpa using hj⟩⟩
    | Sum.inr ⟨none, hne⟩ => False.elim (hne rfl)
    | Sum.inr ⟨some ⟨⟨i₁, hi₁⟩, ⟨j, hj⟩⟩, _⟩ =>
      some ⟨⟨i₁, by rw [List.length_append]; omega⟩,
        ⟨j, by rw [List.getElem_append_left hi₁]; exact hj⟩⟩
  left_inv := by
    rintro (_ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · rfl
    · by_cases h₁ : i < legs₁.length
      · simp only [h₁, ↓reduceDIte]
      · simp only [h₁, ↓reduceDIte]
        exact spiderVert_eq (by dsimp; omega) rfl
  right_inv := by
    rintro ((_ | ⟨⟨i₂, hi₂⟩, ⟨j, hj⟩⟩) | ⟨(_ | ⟨⟨i₁, hi₁⟩, ⟨j, hj⟩⟩), hne⟩)
    · rfl
    · have hnot : ¬ (legs₁.length + i₂ < legs₁.length) := by omega
      simp only [hnot, ↓reduceDIte, Sum.inl.injEq]
      exact spiderVert_eq (by dsimp; omega) rfl
    · exact False.elim (hne rfl)
    · simp only [hi₁, ↓reduceDIte]

lemma spiderAppendEquiv_hub (legs₁ legs₂ : List ℕ) :
    spiderAppendEquiv legs₁ legs₂ none = Sum.inl none := rfl

lemma glueAt_comap_spiderAppendEquiv_isOrientation {legs₁ legs₂ : List ℕ}
    {D₁ : Digraph (SpiderV legs₁)} (h₁ : D₁.IsOrientation (spiderGraph legs₁))
    {D₂ : Digraph (SpiderV legs₂)} (h₂ : D₂.IsOrientation (spiderGraph legs₂)) :
    ((Digraph.glueAt D₁ none D₂ none).comap (spiderAppendEquiv legs₁ legs₂)).IsOrientation
      (spiderGraph (legs₁ ++ legs₂)) := by
  refine ⟨?_, ?_⟩
  · intro u v huv hvu
    change (Digraph.glueAt D₁ none D₂ none).Adj _ _ at huv hvu
    rcases hx : spiderAppendEquiv legs₁ legs₂ u with (a | a) <;>
      rcases hy : spiderAppendEquiv legs₁ legs₂ v with (b | b) <;>
      rw [hx, hy] at huv hvu
    · exact h₂.1 a b huv hvu
    · exact h₁.1 none b.1 huv.2 hvu.2
    · exact h₁.1 a.1 none huv.2 hvu.2
    · exact h₁.1 a.1 b.1 huv hvu
  · rintro (_ | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩) (_ | ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩)
    · simp [spiderGraph, Digraph.comap, spiderAppendEquiv, Digraph.glueAt, D₂.loopless]
    · by_cases hc₂ : i₂ < legs₁.length
      · simp [Digraph.comap, spiderAppendEquiv, hc₂, Digraph.glueAt]
        exact h₁.2 none (some ⟨⟨i₂, hc₂⟩, ⟨j₂, _⟩⟩)
      · simp [Digraph.comap, spiderAppendEquiv, hc₂, Digraph.glueAt]
        exact h₂.2 none (some ⟨⟨i₂ - legs₁.length, _⟩, ⟨j₂, _⟩⟩)
    · by_cases hc₁ : i₁ < legs₁.length
      · simp [Digraph.comap, spiderAppendEquiv, hc₁, Digraph.glueAt]
        exact h₁.2 (some ⟨⟨i₁, hc₁⟩, ⟨j₁, _⟩⟩) none
      · simp [Digraph.comap, spiderAppendEquiv, hc₁, Digraph.glueAt]
        exact h₂.2 (some ⟨⟨i₁ - legs₁.length, _⟩, ⟨j₁, _⟩⟩) none
    · by_cases hc₁ : i₁ < legs₁.length <;> by_cases hc₂ : i₂ < legs₁.length
      · simp [Digraph.comap, spiderAppendEquiv, hc₁, hc₂, Digraph.glueAt, ← h₁.2,
          spiderGraph, Fin.ext_iff]
      · have hne : i₁ ≠ i₂ := by omega
        simp [Digraph.comap, spiderAppendEquiv, hc₁, hc₂, Digraph.glueAt, spiderGraph,
          Fin.ext_iff, hne]
      · have hne : i₁ ≠ i₂ := by omega
        simp [Digraph.comap, spiderAppendEquiv, hc₁, hc₂, Digraph.glueAt, spiderGraph,
          Fin.ext_iff, hne]
      · have hiff : i₁ - legs₁.length = i₂ - legs₁.length ↔ i₁ = i₂ := by omega
        simp [Digraph.comap, spiderAppendEquiv, hc₁, hc₂, Digraph.glueAt, ← h₂.2,
          spiderGraph, Fin.ext_iff, hiff]

/-- Every spider `spiderGraph legs` admits an oriented-forest orientation. -/
lemma spiderGraph_exists_forest_orientation : (legs : List ℕ) →
    ∃ D : Digraph (SpiderV legs), D.IsOrientation (spiderGraph legs) ∧ D.IsForest
  | [] =>
    ⟨emptyDigraph (SpiderV []),
      ⟨fun _ _ h => False.elim h, by
        rintro (_ | ⟨⟨i, hi⟩, _⟩) (_ | ⟨⟨i₂, hi₂⟩, _⟩)
        · simp [spiderGraph, emptyDigraph]
        · simp at hi₂
        · simp at hi
        · simp at hi⟩,
      emptyDigraph_isForest _⟩
  | L :: tl => by
    obtain ⟨D_tl, htl_ori, htl_for⟩ := spiderGraph_exists_forest_orientation tl
    let D_L := (dirPath L).comap (spiderOneLegEquiv L)
    have hL_ori : D_L.IsOrientation (spiderGraph [L]) :=
      dirPath_comap_spiderOneLegEquiv_isOrientation L
    have hL_for : D_L.IsForest :=
      isForest_comap_of_equiv (spiderOneLegEquiv L) (dirPath_isForest' L)
    let _ : DecidableRel D_L.Adj := Classical.decRel _
    let _ : DecidableRel D_tl.Adj := Classical.decRel _
    let D_gl := (Digraph.glueAt D_L none D_tl none).comap (spiderAppendEquiv [L] tl)
    have hgl_for : (Digraph.glueAt D_L none D_tl none).IsForest :=
      hL_for.glueAt none htl_for none
    exact ⟨D_gl, glueAt_comap_spiderAppendEquiv_isOrientation hL_ori htl_ori,
      isForest_comap_of_equiv (spiderAppendEquiv [L] tl) hgl_for⟩

/-- Every spider graph `spiderGraph legs` is acyclic. -/
theorem spiderGraph_isAcyclic (legs : List ℕ) : (spiderGraph legs).IsAcyclic := by
  obtain ⟨D, hD_ori, hD_for⟩ := spiderGraph_exists_forest_orientation legs
  have heq : D.underlying = spiderGraph legs := by
    ext u v; exact (hD_ori.2 u v).symm
  rw [← heq]
  exact hD_for.2

/-- **Spider Tree Theorem**: Every `spiderGraph legs` is a tree (`SimpleGraph.IsTree`). -/
theorem spiderGraph_isTree (legs : List ℕ) : (spiderGraph legs).IsTree :=
  ⟨spiderGraph_connected legs, spiderGraph_isAcyclic legs⟩

/-- Every orientation of `spiderGraph legs` is automatically an oriented forest! -/
lemma isForest_of_isOrientation_spiderGraph {legs : List ℕ} {D : Digraph (SpiderV legs)}
    (hD : D.IsOrientation (spiderGraph legs)) : D.IsForest := by
  refine ⟨hD.1, ?_⟩
  have heq : D.underlying = spiderGraph legs := by
    ext u v; exact (hD.2 u v).symm
  rw [heq]
  exact spiderGraph_isAcyclic legs

/-- Edge count of `spiderGraph legs` equals `legs.sum`. -/
lemma card_edgeFinset_spiderGraph (legs : List ℕ) :
    (spiderGraph legs).edgeFinset.card = legs.sum := by
  have hcard := (spiderGraph_isTree legs).card_edgeFinset
  rw [card_spiderV] at hcard
  omega

/-! ### 4. `HasHubSandwich`, Permutation Invariance & Spider Gluing Algebra -/

/-- Pullback of a valid sandwich along a vertex equivalence `e : V₁ ≃ V₂` into `D₂.comap e`. -/
lemma exists_validSandwich_comap {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {D₂ : Digraph V₂} [DecidableRel D₂.Adj] (e : V₁ ≃ V₂)
    {S₂ : Sandwich D₂} (hS₂ : IsValidSandwich D₂ S₂) :
    ∃ S₁ : Sandwich (D₂.comap e),
      IsValidSandwich (D₂.comap e) S₁ ∧ ∀ x : V₁, S₁.vertCov x = S₂.vertCov (e x) := by
  have hhom : D₂.IsHom (D₂.comap e) e.symm := fun a b hab => by
    change D₂.Adj (e (e.symm a)) (e (e.symm b))
    simp [hab]
  let S₁ : Sandwich (D₂.comap e) := S₂.map e.symm hhom
  have hvert : ∀ x : V₁, S₁.vertCov x = S₂.vertCov (e x) := by
    intro x
    have h := Sandwich.vertCov_map_apply e.symm hhom e.symm.injective S₂ (e x)
    simpa using h
  refine ⟨S₁, ⟨?_, ?_, ?_⟩, hvert⟩
  · rintro ⟨u, v⟩ he
    have hadj : D₂.Adj (e u) (e v) := (mem_arcFinset _ _).mp he
    have h := Sandwich.edgeCov_map_apply e.symm hhom e.symm.injective S₂ (e u) (e v)
    simp only [Equiv.symm_apply_apply] at h
    rw [h]
    exact hS₂.edge_eq_one (e u, e v) ((mem_arcFinset _ _).mpr hadj)
  · intro x
    rw [hvert x]
    exact hS₂.vert_le_one (e x)
  · unfold Sandwich.p11Balanced
    simp only [S₁, Sandwich.kindWeight_map]
    exact hS₂.p11_bal

/-- `HasHubSandwich legs c` means `spiderGraph legs` admits an orientation `D` with a valid
sandwich `S` whose hub vertex coverage satisfies `S.vertCov spiderHub ≤ c`. -/
def HasHubSandwich (legs : List ℕ) (c : ℝ) : Prop :=
  ∃ (D : Digraph (SpiderV legs)) (_ : DecidableRel D.Adj) (S : Sandwich D),
    D.IsOrientation (spiderGraph legs) ∧ IsValidSandwich D S ∧ S.vertCov spiderHub ≤ c

lemma HasHubSandwich.hasTASOrientation {legs : List ℕ} {c : ℝ}
    (h : HasHubSandwich legs c) : HasTASOrientation (spiderGraph legs) := by
  obtain ⟨D, inst, S, hori, hval, _⟩ := h
  exact ⟨D, inst, hori, hval.isTAS (isForest_of_isOrientation_spiderGraph hori)⟩

lemma HasHubSandwich.mono {legs : List ℕ} {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (h : HasHubSandwich legs c₁) : HasHubSandwich legs c₂ := by
  obtain ⟨D, inst, S, hori, hval, hcov⟩ := h
  exact ⟨D, inst, S, hori, hval, le_trans hcov hle⟩

lemma HasHubSandwich.nil : HasHubSandwich [] 0 := by
  refine ⟨emptyDigraph (SpiderV []), inferInstance, Sandwich.empty _, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ h => False.elim h, ?_⟩
    rintro (_ | ⟨⟨i, hi⟩, _⟩) (_ | ⟨⟨i₂, hi₂⟩, _⟩)
    · simp [spiderGraph, emptyDigraph]
    · simp at hi₂
    · simp at hi
    · simp at hi
  · exact
      { edge_eq_one := fun e he => False.elim ((mem_arcFinset _ _).mp he)
        vert_le_one := fun _ => by simp [Sandwich.empty, Sandwich.vertCov]
        p11_bal := by simp [Sandwich.empty, Sandwich.p11Balanced, Sandwich.kindWeight] }
  · simp [Sandwich.empty, Sandwich.vertCov]

/-- Binary hub-gluing for spider sandwiches: if `HasHubSandwich legs₁ c₁`,
`HasHubSandwich legs₂ c₂`, and `c₁ + c₂ ≤ 1`, then `HasHubSandwich (legs₁ ++ legs₂) (c₁ + c₂)`. -/
theorem HasHubSandwich.append {legs₁ legs₂ : List ℕ} {c₁ c₂ : ℝ}
    (h₁ : HasHubSandwich legs₁ c₁) (h₂ : HasHubSandwich legs₂ c₂)
    (hsum : c₁ + c₂ ≤ 1) :
    HasHubSandwich (legs₁ ++ legs₂) (c₁ + c₂) := by
  obtain ⟨D₁, _, S₁, hori₁, hval₁, hcov₁⟩ := h₁
  obtain ⟨D₂, _, S₂, hori₂, hval₂, hcov₂⟩ := h₂
  have hroot : S₁.vertCov none + S₂.vertCov none ≤ 1 := by linarith
  have hgl_val : IsValidSandwich (Digraph.glueAt D₁ none D₂ none) (S₁.glueAt none none S₂) :=
    hval₁.glueAt none none hval₂ hroot
  obtain ⟨S, hS_val, hS_vert⟩ :=
    exists_validSandwich_comap (spiderAppendEquiv legs₁ legs₂) hgl_val
  refine ⟨(Digraph.glueAt D₁ none D₂ none).comap (spiderAppendEquiv legs₁ legs₂),
    inferInstance, S, glueAt_comap_spiderAppendEquiv_isOrientation hori₁ hori₂, hS_val, ?_⟩
  rw [hS_vert none, spiderAppendEquiv_hub, Sandwich.vertCov_glueAt]
  simp only [↓reduceIte]
  linarith

/-- **Spider Multi-Branch Hub Gluing Theorem**:
Given any list `branches : List (List ℕ × ℝ)` of spider branches with `HasHubSandwich p.1 p.2`
and `∑ p ∈ branches, p.2 ≤ 1`, the combined spider `branches.flatMap Prod.fst` admits a valid
hub sandwich of hub coverage `≤ ∑ p ∈ branches, p.2` (and hence a TAS orientation). -/
theorem HasHubSandwich.multi_glue : (branches : List (List ℕ × ℝ)) →
    (∀ p ∈ branches, HasHubSandwich p.1 p.2) →
    (branches.map Prod.snd).sum ≤ 1 →
    HasHubSandwich (branches.flatMap Prod.fst) ((branches.map Prod.snd).sum)
  | [], _, _ => by simpa using HasHubSandwich.nil
  | (legs, c) :: rest, hall, hsum => by
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons] at hsum ⊢
    have h_head : HasHubSandwich legs c := hall (legs, c) (List.mem_cons_self ..)
    have hc_nn : 0 ≤ c := by
      obtain ⟨_, _, S, _, _, hle⟩ := h_head
      exact le_trans (Sandwich.vertCov_nonneg S _) hle
    have h_rest := HasHubSandwich.multi_glue rest
      (fun p hp => hall p (List.mem_cons_of_mem _ hp)) (by linarith)
    exact h_head.append h_rest hsum

/-- Lifting a valid sandwich on `dirPath L` (`0` = hub) to `HasHubSandwich [L] c`. -/
lemma spiderOneLeg_hasHubSandwich_of_dirPath (L : ℕ) {c : ℝ}
    {S : Sandwich (dirPath L)} (hval : IsValidSandwich (dirPath L) S)
    (hcov : S.vertCov ⟨0, Nat.zero_lt_succ L⟩ ≤ c) :
    HasHubSandwich [L] c := by
  obtain ⟨S', hval', hvert'⟩ := exists_validSandwich_comap (spiderOneLegEquiv L) hval
  refine ⟨(dirPath L).comap (spiderOneLegEquiv L), inferInstance, S',
    dirPath_comap_spiderOneLegEquiv_isOrientation L, hval', ?_⟩
  rw [hvert' none, spiderOneLegEquiv_hub]
  exact hcov

/-- Lifting a valid sandwich on any orientation `D` of the `(a + b)`-edge path `0 — 1 — … — (a + b)`
with center `a` coverage `≤ c` to `HasHubSandwich [a, b] c`. -/
lemma spiderTwoLegs_hasHubSandwich (a b : ℕ) {c : ℝ}
    {D : Digraph (Fin (a + b + 1))} [DecidableRel D.Adj]
    (hori : D.IsOriented)
    (hpath : ∀ u v : Fin (a + b + 1),
      (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1) ↔ D.Adj u v ∨ D.Adj v u)
    {S : Sandwich D} (hval : IsValidSandwich D S)
    (hcov : S.vertCov ⟨a, by omega⟩ ≤ c) :
    HasHubSandwich [a, b] c := by
  obtain ⟨S', hval', hvert'⟩ := exists_validSandwich_comap (spiderTwoLegsEquiv a b) hval
  refine ⟨D.comap (spiderTwoLegsEquiv a b), inferInstance, S', ?_, hval', ?_⟩
  · refine ⟨fun u v h1 h2 => hori _ _ h1 h2, fun u v => ?_⟩
    rw [spiderTwoLegsEquiv_adj_iff, hpath]
    rfl
  · rw [hvert' none, spiderTwoLegsEquiv_hub]
    exact hcov

/-- Every list permutation `List.Perm l₁ l₂` induces a length-preserving bijection of leg indices. -/
lemma exists_legEquiv_of_perm {l₁ l₂ : List ℕ} (hp : List.Perm l₁ l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length,
      l₁[i.1]'i.2 = l₂[(σ i).1]'(σ i).2 := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    let e : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun
          | ⟨0, _⟩ => ⟨0, by simp⟩
          | ⟨k + 1, hk⟩ => ⟨(σ ⟨k, by simpa using hk⟩).1 + 1, by simp⟩
        invFun
          | ⟨0, _⟩ => ⟨0, by simp⟩
          | ⟨k + 1, hk⟩ => ⟨(σ.symm ⟨k, by simpa using hk⟩).1 + 1, by simp⟩
        left_inv := by
          rintro ⟨_ | k, hk⟩
          · rfl
          · ext; simp
        right_inv := by
          rintro ⟨_ | k, hk⟩
          · rfl
          · ext; simp }
    refine ⟨e, ?_⟩
    rintro ⟨_ | k, hk⟩
    · rfl
    · exact hσ ⟨k, by simpa using hk⟩
  | @swap x y l =>
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      { toFun
          | ⟨0, _⟩ => ⟨1, by simp⟩
          | ⟨1, _⟩ => ⟨0, by simp⟩
          | ⟨k + 2, hk⟩ => ⟨k + 2, by simpa using hk⟩
        invFun
          | ⟨0, _⟩ => ⟨1, by simp⟩
          | ⟨1, _⟩ => ⟨0, by simp⟩
          | ⟨k + 2, hk⟩ => ⟨k + 2, by simpa using hk⟩
        left_inv := by rintro ⟨_ | _ | k, hk⟩ <;> rfl
        right_inv := by rintro ⟨_ | _ | k, hk⟩ <;> rfl }
    refine ⟨e, ?_⟩
    rintro ⟨_ | _ | k, hk⟩ <;> rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁
    obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i => (h₁ i).trans (h₂ (σ₁ i))⟩

/-- Permutation of `legs` induces a hub-preserving graph isomorphism of `spiderGraph`. -/
lemma exists_spiderGraphIso_of_perm {l₁ l₂ : List ℕ} (hp : List.Perm l₁ l₂) :
    ∃ e : SpiderV l₁ ≃ SpiderV l₂,
      e none = none ∧ ∀ u v, (spiderGraph l₁).Adj u v ↔ (spiderGraph l₂).Adj (e u) (e v) := by
  obtain ⟨σ, hσ⟩ := exists_legEquiv_of_perm hp
  have hσ' : ∀ i : Fin l₂.length, l₂[i.1]'i.2 = l₁[(σ.symm i).1]'(σ.symm i).2 := by
    intro i
    have h := hσ (σ.symm i)
    simp at h
    exact h.symm
  let e : SpiderV l₁ ≃ SpiderV l₂ :=
    { toFun
        | none => none
        | some ⟨i, ⟨j, hj⟩⟩ => some ⟨σ i, ⟨j, by rw [← hσ i]; exact hj⟩⟩
      invFun
        | none => none
        | some ⟨i, ⟨j, hj⟩⟩ => some ⟨σ.symm i, ⟨j, by rw [← hσ' i]; exact hj⟩⟩
      left_inv := by
        rintro (_ | ⟨i, ⟨j, hj⟩⟩)
        · rfl
        · exact spiderVert_eq (by simp) rfl
      right_inv := by
        rintro (_ | ⟨i, ⟨j, hj⟩⟩)
        · rfl
        · exact spiderVert_eq (by simp) rfl }
  refine ⟨e, rfl, ?_⟩
  rintro (_ | ⟨i₁, ⟨j₁, hj₁⟩⟩) (_ | ⟨i₂, ⟨j₂, hj₂⟩⟩)
  · rfl
  · rfl
  · rfl
  · dsimp [e, spiderGraph]
    rw [σ.injective.eq_iff]

theorem HasHubSandwich.perm {l₁ l₂ : List ℕ} (hp : List.Perm l₁ l₂) {c : ℝ}
    (h : HasHubSandwich l₁ c) : HasHubSandwich l₂ c := by
  obtain ⟨e, hhub, hadj⟩ := exists_spiderGraphIso_of_perm hp.symm
  obtain ⟨D₁, _, S₁, hori₁, hval₁, hcov₁⟩ := h
  obtain ⟨S₂, hval₂, hvert₂⟩ := exists_validSandwich_comap e hval₁
  refine ⟨D₁.comap e, inferInstance, S₂, ?_, hval₂, ?_⟩
  · refine ⟨fun u v h1 h2 => hori₁.1 (e u) (e v) h1 h2, fun u v => ?_⟩
    rw [hadj u v, hori₁.2 (e u) (e v)]
    rfl
  · rw [hvert₂ none, hhub]
    exact hcov₁

theorem HasTASOrientation.perm {l₁ l₂ : List ℕ} (hp : List.Perm l₁ l₂)
    (h : HasTASOrientation (spiderGraph l₁)) : HasTASOrientation (spiderGraph l₂) := by
  obtain ⟨e, _, hadj⟩ := exists_spiderGraphIso_of_perm hp.symm
  obtain ⟨D₁, _, hori₁, htas₁⟩ := h
  refine ⟨D₁.comap e, inferInstance, ?_, (isTAS_comap_iff D₁ e).mpr htas₁⟩
  refine ⟨fun u v h1 h2 => hori₁.1 (e u) (e v) h1 h2, fun u v => ?_⟩
  rw [hadj u v, hori₁.2 (e u) (e v)]
  rfl

/-! ### 5. Equal-Length Leg Pair Reduction & Odd-Multiplicity Core -/

/-- Every 1-spider `spiderGraph [L]` (a path of length `L`) has a TAS orientation. -/
theorem spiderOneLeg_hasTASOrientation (L : ℕ) : HasTASOrientation (spiderGraph [L]) :=
  ⟨(dirPath L).comap (spiderOneLegEquiv L), inferInstance,
    dirPath_comap_spiderOneLegEquiv_isOrientation L,
    (isTAS_comap_iff (dirPath L) (spiderOneLegEquiv L)).mpr (dirPath_isTAS L)⟩

/-- Every 2-spider `spiderGraph [a, b]` (a path of length `a + b`) has a TAS orientation. -/
theorem spiderTwoLegs_hasTASOrientation (a b : ℕ) : HasTASOrientation (spiderGraph [a, b]) := by
  refine ⟨(dirPath (a + b)).comap (spiderTwoLegsEquiv a b), inferInstance, ?_,
    (isTAS_comap_iff (dirPath (a + b)) (spiderTwoLegsEquiv a b)).mpr (dirPath_isTAS (a + b))⟩
  refine ⟨(isForest_comap_of_equiv (spiderTwoLegsEquiv a b) (dirPath_isForest' (a + b))).1, ?_⟩
  intro u v
  rw [spiderTwoLegsEquiv_adj_iff]
  rfl

/-- Vertex equivalence `SpiderV [m + 1, m + 1] ≃ Option (Fin (m + 1) ⊕ Fin (m + 1))`
identifying two equal-length legs of length `m + 1` at the hub with `isoPairGadget (dirPath m) 0`. -/
def equalLegPairEquiv (m : ℕ) :
    SpiderV [m + 1, m + 1] ≃ Option (Fin (m + 1) ⊕ Fin (m + 1)) where
  toFun
    | none => none
    | some ⟨⟨0, _⟩, ⟨j, hj⟩⟩ => some (Sum.inl ⟨j, by simpa using hj⟩)
    | some ⟨⟨i + 1, hi⟩, ⟨j, hj⟩⟩ =>
      have hi0 : i = 0 := by simp at hi; omega
      some (Sum.inr ⟨j, by subst hi0; simpa using hj⟩)
  invFun
    | none => none
    | some (Sum.inl ⟨j, hj⟩) => some ⟨⟨0, by simp⟩, ⟨j, by simpa using hj⟩⟩
    | some (Sum.inr ⟨j, hj⟩) => some ⟨⟨1, by simp⟩, ⟨j, by simpa using hj⟩⟩
  left_inv := by
    rintro (_ | ⟨⟨_ | i, hi⟩, ⟨j, hj⟩⟩)
    · rfl
    · exact spiderVert_eq rfl rfl
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact spiderVert_eq rfl rfl
  right_inv := by
    rintro (_ | (⟨j, hj⟩ | ⟨j, hj⟩)) <;> rfl

/-- **Equal-Length Leg Pair Strongly-TAS Lemma**:
For every `L : ℕ`, `spiderGraph [L, L]` admits an orientation that is `IsStronglyTASAt spiderHub`
(contributing `0` hub obstruction when glued onto any TAS spider!). -/
theorem spiderEqualPair_exists_stronglyTASAt (L : ℕ) :
    ∃ (D : Digraph (SpiderV [L, L])), ∃ (_ : DecidableRel D.Adj),
      D.IsOrientation (spiderGraph [L, L]) ∧ D.IsStronglyTASAt spiderHub := by
  cases L with
  | zero =>
    refine ⟨emptyDigraph (SpiderV [0, 0]), inferInstance, ?_, emptyDigraph_isStronglyTASAt none⟩
    refine ⟨fun _ _ h => False.elim h, ?_⟩
    rintro (_ | ⟨⟨_ | i, hi⟩, ⟨j, hj⟩⟩) (_ | ⟨⟨_ | i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩)
    · simp [spiderGraph, emptyDigraph]
    · simp at hj₂
    · have hi₂0 : i₂ = 0 := by simp at hi₂; omega
      subst hi₂0; simp at hj₂
    · simp at hj
    · simp at hj
    · simp at hj
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp at hj
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp at hj
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp at hj
  | succ m =>
    let G_iso := isoPairGadget (dirPath m) ⟨0, Nat.zero_lt_succ m⟩
    have hstr : G_iso.IsStronglyTASAt none :=
      isoPairGadget_isStronglyTASAt (dirPath_isTAS m) ⟨0, Nat.zero_lt_succ m⟩
    let D := G_iso.comap (equalLegPairEquiv m)
    have hD_str : D.IsStronglyTASAt none :=
      (isStronglyTASAt_comap_iff G_iso (equalLegPairEquiv m) none).mpr hstr
    refine ⟨D, inferInstance, ?_, hD_str⟩
    have hfor : G_iso.IsForest := (dirPath_isForest' m).isoPairGadget ⟨0, Nat.zero_lt_succ m⟩
    refine ⟨(isForest_comap_of_equiv (equalLegPairEquiv m) hfor).1, ?_⟩
    rintro (_ | ⟨⟨_ | i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩) (_ | ⟨⟨_ | i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩)
    · dsimp [D, G_iso, Digraph.comap, equalLegPairEquiv, isoPairGadget, spiderGraph]; simp
    · dsimp [D, G_iso, Digraph.comap, equalLegPairEquiv, isoPairGadget, spiderGraph]
      simp [Fin.ext_iff]
    · have hi₂0 : i₂ = 0 := by simp at hi₂; omega
      subst hi₂0
      dsimp [D, G_iso, Digraph.comap, equalLegPairEquiv, isoPairGadget, spiderGraph]
      simp [Fin.ext_iff]
    · dsimp [D, G_iso, Digraph.comap, equalLegPairEquiv, isoPairGadget, spiderGraph]
      simp [Fin.ext_iff]
    · dsimp [D, G_iso, Digraph.comap, equalLegPairEquiv, isoPairGadget, spiderGraph, dirPath]
      simp
    · have hi₂0 : i₂ = 0 := by simp at hi₂; omega
      subst hi₂0
      dsimp [D, G_iso, Digraph.comap, equalLegPairEquiv, isoPairGadget, spiderGraph]
      simp
    · have hi₁0 : i₁ = 0 := by simp at hi₁; omega
      subst hi₁0
      dsimp [D, G_iso, Digraph.comap, equalLegPairEquiv, isoPairGadget, spiderGraph]
      simp
    · have hi₁0 : i₁ = 0 := by simp at hi₁; omega
      subst hi₁0
      dsimp [D, G_iso, Digraph.comap, equalLegPairEquiv, isoPairGadget, spiderGraph]
      simp
    · have hi₁0 : i₁ = 0 := by simp at hi₁; omega
      have hi₂0 : i₂ = 0 := by simp at hi₂; omega
      subst hi₁0; subst hi₂0
      dsimp [D, G_iso, Digraph.comap, equalLegPairEquiv, isoPairGadget, spiderGraph, dirPath]
      simp

/-- **Equal-Length Leg Pair Reduction (`IsTAS` preservation)**:
Attaching two equal-length legs `(L, L)` at the hub of any spider admitting a TAS orientation
yields a spider admitting a TAS orientation! -/
theorem spider_attach_equal_pair_hasTASOrientation (L : ℕ) {legs : List ℕ}
    (h : HasTASOrientation (spiderGraph legs)) :
    HasTASOrientation (spiderGraph (L :: L :: legs)) := by
  obtain ⟨D_pair, _, hori_pair, hstr_pair⟩ := spiderEqualPair_exists_stronglyTASAt L
  obtain ⟨D_base, _, hori_base, htas_base⟩ := h
  have hgl_tas : (Digraph.glueAt D_pair none D_base none).IsTAS :=
    stronglyTAS_glue_isTAS hstr_pair htas_base none
  have hori_gl :
      ((Digraph.glueAt D_pair none D_base none).comap (spiderAppendEquiv [L, L] legs)).IsOrientation
        (spiderGraph ([L, L] ++ legs)) :=
    glueAt_comap_spiderAppendEquiv_isOrientation hori_pair hori_base
  exact ⟨(Digraph.glueAt D_pair none D_base none).comap (spiderAppendEquiv [L, L] legs),
    inferInstance, hori_gl,
    (isTAS_comap_iff _ (spiderAppendEquiv [L, L] legs)).mpr hgl_tas⟩

/-- Toggle insertion: removes `x` if already present, otherwise prepends `x`. -/
def toggleInsert (x : ℕ) (l : List ℕ) : List ℕ :=
  if x ∈ l then l.erase x else x :: l

/-- Duplicate-free list of leg lengths occurring with odd multiplicity in `legs`. -/
def oddCore : List ℕ → List ℕ
  | [] => []
  | x :: xs => toggleInsert x (oddCore xs)

lemma nodup_oddCore : (legs : List ℕ) → (oddCore legs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    have ih := nodup_oddCore xs
    unfold oddCore toggleInsert
    split_ifs with hx
    · exact ih.erase x
    · exact List.nodup_cons.mpr ⟨hx, ih⟩

lemma mem_oddCore_iff (legs : List ℕ) (a : ℕ) :
    a ∈ oddCore legs ↔ legs.count a % 2 = 1 := by
  induction legs generalizing a with
  | nil => simp [oddCore]
  | cons x xs ih =>
    have hnodup := nodup_oddCore xs
    unfold oddCore toggleInsert
    by_cases hax : a = x
    · subst hax
      rw [List.count_cons_self]
      by_cases hx : a ∈ oddCore xs
      · simp only [hx, ↓reduceIte, hnodup.not_mem_erase, false_iff]
        have hc := (ih a).mp hx
        omega
      · simp only [hx, ↓reduceIte, List.mem_cons_self, true_iff]
        have hc : ¬ (xs.count a % 2 = 1) := mt (ih a).mpr hx
        omega
    · rw [List.count_cons_of_ne (Ne.symm hax)]
      split_ifs with hx
      · rw [List.mem_erase_of_ne hax, ih a]
      · simp [hax, ih a]

lemma mem_of_mem_oddCore {legs : List ℕ} {a : ℕ} (h : a ∈ oddCore legs) : a ∈ legs := by
  have hc := (mem_oddCore_iff legs a).mp h
  exact List.count_pos_iff.mp (by omega)

lemma oddCore_eq_self_of_nodup : {legs : List ℕ} → legs.Nodup → oddCore legs = legs
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    have hx' : x ∉ oddCore xs := fun hm => hx (mem_of_mem_oddCore hm)
    simp [oddCore, toggleInsert, oddCore_eq_self_of_nodup hxs, hx]

lemma exists_pair_perm_of_not_nodup : {legs : List ℕ} → ¬ legs.Nodup →
    ∃ L legs', List.Perm legs (L :: L :: legs')
  | [], h => False.elim (h List.nodup_nil)
  | x :: xs, h => by
    by_cases hx : x ∈ xs
    · exact ⟨x, xs.erase x, List.Perm.cons x (List.perm_cons_erase hx)⟩
    · have hxs : ¬ xs.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨hx, hnd⟩)
      obtain ⟨L, legs', hp⟩ := exists_pair_perm_of_not_nodup hxs
      refine ⟨L, x :: legs', ?_⟩
      exact (List.Perm.cons x hp).trans
        ((List.Perm.swap L x (L :: legs')).trans
          (List.Perm.cons L (List.Perm.swap L x legs')))

lemma perm_oddCore_of_perm_pair {legs legs' : List ℕ} {L : ℕ}
    (hp : List.Perm legs (L :: L :: legs')) :
    List.Perm (oddCore legs') (oddCore legs) := by
  rw [List.perm_ext_iff_of_nodup (nodup_oddCore legs') (nodup_oddCore legs)]
  intro a
  rw [mem_oddCore_iff, mem_oddCore_iff, hp.count_eq]
  by_cases ha : a = L
  · subst ha; simp only [List.count_cons_self]; omega
  · simp [List.count_cons_of_ne (Ne.symm ha)]

/-- **Master Odd-Multiplicity Core Reduction Theorem**:
Every spider `spiderGraph legs` reduces via equal-length leg pair pruning to its duplicate-free
odd-multiplicity core `spiderGraph (oddCore legs)`! -/
theorem hasTASOrientation_of_oddCore : (legs : List ℕ) →
    HasTASOrientation (spiderGraph (oddCore legs)) →
    HasTASOrientation (spiderGraph legs) := by
  intro legs
  suffices ∀ n : ℕ, ∀ l : List ℕ, l.length = n →
      HasTASOrientation (spiderGraph (oddCore l)) → HasTASOrientation (spiderGraph l) by
    exact this legs.length legs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hlen hcore
    by_cases hnd : l.Nodup
    · rwa [oddCore_eq_self_of_nodup hnd] at hcore
    · obtain ⟨L, l', hp⟩ := exists_pair_perm_of_not_nodup hnd
      have hlen_eq : l.length = l'.length + 2 := by
        have := hp.length_eq
        simpa using this
      have hcore' : HasTASOrientation (spiderGraph (oddCore l')) :=
        hcore.perm (perm_oddCore_of_perm_pair hp).symm
      have hl'_tas : HasTASOrientation (spiderGraph l') :=
        ih l'.length (by omega) l' rfl hcore'
      exact (spider_attach_equal_pair_hasTASOrientation L hl'_tas).perm hp.symm

/-- Every spider in which all leg lengths occur with even multiplicity (`oddCore legs = []`)
admits a TAS orientation! -/
theorem spider_even_multiplicity_hasTASOrientation {legs : List ℕ}
    (heven : oddCore legs = []) : HasTASOrientation (spiderGraph legs) := by
  refine hasTASOrientation_of_oddCore legs ?_
  rw [heven]
  exact HasHubSandwich.nil.hasTASOrientation

/-! ### 6. Master Reductions for 3-Spiders, Universal 4-Spiders & `≤ 4`-Odd `k`-Spiders -/

/-- Degenerate leg of length `0` adds no vertices or edges to `spiderGraph`. -/
lemma spider_cons_zero_hasTASOrientation {legs : List ℕ}
    (h : HasTASOrientation (spiderGraph legs)) :
    HasTASOrientation (spiderGraph (0 :: legs)) := by
  let e : SpiderV (0 :: legs) ≃ SpiderV legs :=
    { toFun
        | none => none
        | some ⟨⟨0, _⟩, ⟨j, hj⟩⟩ => False.elim (by simp at hj)
        | some ⟨⟨k + 1, hk⟩, ⟨j, hj⟩⟩ =>
          some ⟨⟨k, by simpa using hk⟩, ⟨j, by simpa using hj⟩⟩
      invFun
        | none => none
        | some ⟨⟨k, hk⟩, ⟨j, hj⟩⟩ =>
          some ⟨⟨k + 1, by simp [hk]⟩, ⟨j, by simpa using hj⟩⟩
      left_inv := by
        rintro (_ | ⟨⟨_ | k, hk⟩, ⟨j, hj⟩⟩)
        · rfl
        · simp at hj
        · exact spiderVert_eq rfl rfl
      right_inv := by
        rintro (_ | ⟨⟨k, hk⟩, ⟨j, hj⟩⟩)
        · rfl
        · exact spiderVert_eq rfl rfl }
  obtain ⟨D, _, hori, htas⟩ := h
  refine ⟨D.comap e, inferInstance, ?_, (isTAS_comap_iff D e).mpr htas⟩
  refine ⟨fun u v h1 h2 => hori.1 (e u) (e v) h1 h2, ?_⟩
  rintro (_ | ⟨⟨_ | k₁, hk₁⟩, ⟨j₁, hj₁⟩⟩) (_ | ⟨⟨_ | k₂, hk₂⟩, ⟨j₂, hj₂⟩⟩)
  · simp [Digraph.comap, e, spiderGraph, D.loopless]
  · simp at hj₂
  · exact hori.2 none (some ⟨⟨k₂, by simpa using hk₂⟩, ⟨j₂, by simpa using hj₂⟩⟩)
  · simp at hj₁
  · simp at hj₁
  · simp at hj₁
  · exact hori.2 (some ⟨⟨k₁, by simpa using hk₁⟩, ⟨j₁, by simpa using hj₁⟩⟩) none
  · simp at hj₂
  · simp [Digraph.comap, e, ← hori.2 (some ⟨⟨k₁, by simpa using hk₁⟩, ⟨j₁, by simpa using hj₁⟩⟩)
      (some ⟨⟨k₂, by simpa using hk₂⟩, ⟨j₂, by simpa using hj₂⟩⟩), spiderGraph, Fin.ext_iff]

lemma length_oddCore_le : (legs : List ℕ) → (oddCore legs).length ≤ legs.length
  | [] => by simp [oddCore]
  | x :: xs => by
    have ih := length_oddCore_le xs
    unfold oddCore toggleInsert
    split_ifs with hx
    · have hle := List.length_erase_le (a := x) (l := oddCore xs)
      simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

/-- The two genuine two-legged path center-`1/2` exceptions: `{1, 3}` and `{2, 3}`. -/
def IsCenterHalfException (a b : ℕ) : Prop :=
  (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)

/-- Strict-order 3-spider sandwich gluing: for any `1 ≤ x < y < z`, pairing either
`[1, 2] + [3]` (when `z = 3`) or `[x, z] + [y]` (when `z ≥ 4`, avoiding `{1,3}` and `{2,3}`!)
gives `HasHubSandwich [x, y, z] 1`. -/
lemma strict_three_spider_hasHubSandwich
    (h1leg : ∀ L : ℕ, 2 ≤ L → HasHubSandwich [L] (1 / 2))
    (h2leg : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsCenterHalfException a b → HasHubSandwich [a, b] (1 / 2))
    {x y z : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) :
    HasHubSandwich [x, y, z] 1 := by
  by_cases hz : z = 3
  · have hx1 : x = 1 := by omega
    have hy2 : y = 2 := by omega
    subst hx1; subst hy2; subst hz
    have h12 : HasHubSandwich [1, 2] (1 / 2) :=
      h2leg 1 2 (by omega) (by omega) (by unfold IsCenterHalfException; omega)
    have h3 : HasHubSandwich [3] (1 / 2) := h1leg 3 (by omega)
    have happ := h12.append h3 (by norm_num)
    norm_num at happ
    exact happ
  · have hz4 : 4 ≤ z := by omega
    have hy2 : 2 ≤ y := by omega
    have hxz : HasHubSandwich [x, z] (1 / 2) :=
      h2leg x z hx (by omega) (by unfold IsCenterHalfException; omega)
    have hy : HasHubSandwich [y] (1 / 2) := h1leg y hy2
    have happ := hxz.append hy (by norm_num)
    norm_num at happ
    have hp : List.Perm [x, z, y] [x, y, z] := List.Perm.cons x (List.Perm.swap y z [])
    exact happ.perm hp

/-- Strict-order 4-spider sandwich gluing: for any `1 ≤ x < y < z < w`, pairing either
`[x, z] + [y, w]` (when `y = 3`, so `z ≥ 4` and `w ≥ 5` both avoid `{1,3}` and `{2,3}`!) or
`[x, y] + [z, w]` (when `y ≠ 3`, so `{x, y}` and `{z, w}` both avoid `{1,3}` and `{2,3}`!)
gives `HasHubSandwich [x, y, z, w] 1`. -/
lemma strict_four_spider_hasHubSandwich
    (h2leg : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsCenterHalfException a b → HasHubSandwich [a, b] (1 / 2))
    {x y z w : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) (hzw : z < w) :
    HasHubSandwich [x, y, z, w] 1 := by
  by_cases hy3 : y = 3
  · have hz4 : 4 ≤ z := by omega
    have hw5 : 5 ≤ w := by omega
    have hxz : HasHubSandwich [x, z] (1 / 2) :=
      h2leg x z hx (by omega) (by unfold IsCenterHalfException; omega)
    have hyw : HasHubSandwich [y, w] (1 / 2) :=
      h2leg y w (by omega) (by omega) (by unfold IsCenterHalfException; omega)
    have happ := hxz.append hyw (by norm_num)
    norm_num at happ
    have hp : List.Perm [x, z, y, w] [x, y, z, w] :=
      List.Perm.cons x (List.Perm.swap y z [w])
    exact happ.perm hp
  · have hw4 : 4 ≤ w := by omega
    have h1 : HasHubSandwich [x, y] (1 / 2) :=
      h2leg x y hx (by omega) (by unfold IsCenterHalfException; omega)
    have h2 : HasHubSandwich [z, w] (1 / 2) :=
      h2leg z w (by omega) (by omega) (by unfold IsCenterHalfException; omega)
    have happ := h1.append h2 (by norm_num)
    norm_num at happ
    exact happ

/-- Helper: sorting any duplicate-free list `l` into a strictly increasing permutation `l'`. -/
lemma exists_strict_sorted_perm (l : List ℕ) (hnd : l.Nodup) :
    ∃ l' : List ℕ, List.Perm l' l ∧ l'.Pairwise (· < ·) := by
  let l' := l.insertionSort (· ≤ ·)
  have hp : List.Perm l' l := List.perm_insertionSort (· ≤ ·) l
  have hle : l'.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) l
  have hnd' : l'.Pairwise (· ≠ ·) := hp.nodup_iff.mpr hnd
  refine ⟨l', hp, ?_⟩
  rw [List.pairwise_iff_getElem] at hle hnd' ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd' i j hi hj hij)

/-- Any duplicate-free spider `core` of length `≤ 4` admits a TAS orientation. -/
lemma nodup_le_four_spider_hasTASOrientation
    (h1leg : ∀ L : ℕ, 2 ≤ L → HasHubSandwich [L] (1 / 2))
    (h2leg : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsCenterHalfException a b → HasHubSandwich [a, b] (1 / 2))
    (core : List ℕ) (hnd : core.Nodup) (hlen : core.length ≤ 4) :
    HasTASOrientation (spiderGraph core) := by
  obtain ⟨s, hp, hlt⟩ := exists_strict_sorted_perm core hnd
  have hs_len : s.length ≤ 4 := by rw [hp.length_eq]; exact hlen
  suffices HasTASOrientation (spiderGraph s) from this.perm hp
  rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | _⟩⟩⟩⟩
  · exact HasHubSandwich.nil.hasTASOrientation
  · exact spiderOneLeg_hasTASOrientation x
  · exact spiderTwoLegs_hasTASOrientation x y
  · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true] at hlt
    obtain ⟨⟨hxy, _⟩, hyz, _⟩ := hlt
    by_cases hx0 : x = 0
    · subst hx0
      exact spider_cons_zero_hasTASOrientation (spiderTwoLegs_hasTASOrientation y z)
    · exact (strict_three_spider_hasHubSandwich h1leg h2leg (by omega) hxy hyz).hasTASOrientation
  · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true] at hlt
    obtain ⟨⟨hxy, _, _⟩, ⟨hyz, _⟩, hzw, _⟩ := hlt
    by_cases hx0 : x = 0
    · subst hx0
      have hy1 : 1 ≤ y := by omega
      exact spider_cons_zero_hasTASOrientation
        (strict_three_spider_hasHubSandwich h1leg h2leg hy1 hyz hzw).hasTASOrientation
    · exact (strict_four_spider_hasHubSandwich h2leg (by omega) hxy hyz hzw).hasTASOrientation
  · simp only [List.length_cons] at hs_len
    omega

/-- Parametric `≤ 4`-odd-multiplicity `k`-spider theorem. -/
theorem k_spider_le_four_odd_of_center_half
    (h1leg : ∀ L : ℕ, 2 ≤ L → HasHubSandwich [L] (1 / 2))
    (h2leg : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsCenterHalfException a b → HasHubSandwich [a, b] (1 / 2))
    (legs : List ℕ) (hodd : (oddCore legs).length ≤ 4) :
    HasTASOrientation (spiderGraph legs) :=
  hasTASOrientation_of_oddCore legs
    (nodup_le_four_spider_hasTASOrientation h1leg h2leg (oddCore legs) (nodup_oddCore legs) hodd)

/-! ### 7. Finite Certificates (`S_{1,2,4}` & Open 5-Spider `S_{4,4,4,4,4}`) & 5-Spider Families -/

section FiveSpiders

/-- Exact integer-scaled sandwich certificate on the 3-spider `(1, 2, 4)` (`n = 8`, `denom = 9`,
hub `0` coverage `= 4/9 ≤ 1/2`). -/
def cert_S3_124 : RawCert where
  n := 8
  arcs := [(0, 1), (2, 0), (3, 2), (4, 0), (5, 4), (6, 5), (7, 6)]
  denom := 9
  unatt := [
    ⟨.P2, [7, 6, 5], 1⟩,
    ⟨.P11_snk, [2, 3, 3], 1⟩,
    ⟨.P12_a, [5, 4, 5, 6], 1⟩,
    ⟨.P13_a, [5, 4, 5, 6, 7], 1⟩
  ]
  pairs := [
    ⟨.P0, 0, 0, [2], [1], 3⟩,
    ⟨.P0, 0, 0, [4], [1], 6⟩,
    ⟨.P0, 0, 2, [3], [0], 1⟩,
    ⟨.P1, 1, 5, [7, 6], [5, 4], 1⟩,
    ⟨.P22_a, 2, 4, [7, 6, 5, 6, 7], [3, 2, 0, 2, 3], 2⟩,
    ⟨.S21, 3, 4, [6, 7, 7, 5], [2, 3, 3, 0], 1⟩
  ]

lemma cert_S3_124_valid : cert_S3_124.checkValid 0 4 = true := by decide

def spider124ToFin : SpiderV [1, 2, 4] → Fin cert_S3_124.n
  | none => ⟨0, by decide⟩
  | some ⟨⟨0, _⟩, _⟩ => ⟨1, by decide⟩
  | some ⟨⟨1, _⟩, ⟨0, _⟩⟩ => ⟨2, by decide⟩
  | some ⟨⟨1, _⟩, ⟨_, _⟩⟩ => ⟨3, by decide⟩
  | some ⟨⟨_, _⟩, ⟨0, _⟩⟩ => ⟨4, by decide⟩
  | some ⟨⟨_, _⟩, ⟨1, _⟩⟩ => ⟨5, by decide⟩
  | some ⟨⟨_, _⟩, ⟨2, _⟩⟩ => ⟨6, by decide⟩
  | some ⟨⟨_, _⟩, ⟨_, _⟩⟩ => ⟨7, by decide⟩

def fin8ToSpider124 (x : Fin cert_S3_124.n) : SpiderV [1, 2, 4] :=
  match x.1 with
  | 0 => none
  | 1 => some ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  | 2 => some ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  | 3 => some ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
  | 4 => some ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
  | 5 => some ⟨⟨2, by decide⟩, ⟨1, by decide⟩⟩
  | 6 => some ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩
  | _ => some ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩

def spider124Equiv : SpiderV [1, 2, 4] ≃ Fin cert_S3_124.n where
  toFun := spider124ToFin
  invFun := fin8ToSpider124
  left_inv := by
    rintro (_ | ⟨i, j⟩)
    · rfl
    · fin_cases i <;> fin_cases j <;> exact spiderVert_eq rfl rfl
  right_inv := by
    intro x
    have hx : x.1 < 8 := x.2
    rcases x with ⟨xv, _⟩
    interval_cases xv <;> rfl

/-- **3-Spider `(1, 2, 4)` Hub-Half Lemma**:
`spiderGraph [1, 2, 4]` admits a valid sandwich with hub vertex coverage `≤ 4/9 ≤ 1/2`. -/
theorem hasHubSandwich_1_2_4 : HasHubSandwich [1, 2, 4] (1 / 2) := by
  obtain ⟨S₀, hval₀, hcov₀⟩ :=
    RawCert.checkValid_sound cert_S3_124 0 4 cert_S3_124_valid (by decide)
  obtain ⟨S, hval, hvert⟩ := exists_validSandwich_comap spider124Equiv hval₀
  have hori₀ : cert_S3_124.digraph.IsOriented := by
    unfold Digraph.IsOriented
    decide
  have hadj : ∀ u v : SpiderV [1, 2, 4],
      (spiderGraph [1, 2, 4]).Adj u v ↔
        cert_S3_124.digraph.Adj (spider124Equiv u) (spider124Equiv v) ∨
        cert_S3_124.digraph.Adj (spider124Equiv v) (spider124Equiv u) := by
    rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩)
    · dsimp [spiderGraph, spider124Equiv, spider124ToFin, RawCert.digraph, cert_S3_124]; decide
    · fin_cases i₂ <;> fin_cases j₂ <;>
        (dsimp [spiderGraph, spider124Equiv, spider124ToFin, RawCert.digraph, cert_S3_124]; decide)
    · fin_cases i₁ <;> fin_cases j₁ <;>
        (dsimp [spiderGraph, spider124Equiv, spider124ToFin, RawCert.digraph, cert_S3_124]; decide)
    · fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        (dsimp [spiderGraph, spider124Equiv, spider124ToFin, RawCert.digraph, cert_S3_124]; decide)
  refine ⟨cert_S3_124.digraph.comap spider124Equiv, inferInstance, S, ?_, hval, ?_⟩
  · exact ⟨fun u v h1 h2 => hori₀ _ _ h1 h2, hadj⟩
  · rw [hvert none]
    change S₀.vertCov ⟨0, by decide⟩ ≤ 1 / 2
    have h49 : ((4 : ℕ) : ℝ) / ((9 : ℕ) : ℝ) ≤ 1 / 2 := by norm_num
    exact le_trans hcov₀ h49

/-- Gluing `HasHubSandwich [1, 2, 4] (1/2)` and `HasHubSandwich [3, 5] (1/2)` proves the
smallest all-distinct 5-spider `(1, 2, 3, 4, 5)` has a TAS orientation! -/
theorem five_spider_1_2_3_4_5_of_3_5 (h35 : HasHubSandwich [3, 5] (1 / 2)) :
    HasTASOrientation (spiderGraph [1, 2, 3, 4, 5]) := by
  have happ := hasHubSandwich_1_2_4.append h35 (by norm_num)
  norm_num at happ
  have hp : List.Perm [1, 2, 4, 3, 5] [1, 2, 3, 4, 5] := by decide
  exact (happ.perm hp).hasTASOrientation

/-- Exact integer-scaled open-interface certificate on the 5-spider `(4, 4, 4, 4, 4)` (`n = 21`,
`denom = 290`, hub `0` coverage `= 28/29 < 1`) with five `B_{5/29}` boundaries. -/
def cert_S5_44444_B5_29 : RawCert where
  n := 21
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (5, 0), (6, 5), (7, 6), (8, 7),
           (0, 9), (9, 10), (10, 11), (11, 12), (0, 13), (13, 14), (14, 15), (15, 16),
           (0, 17), (18, 17), (19, 18), (20, 19)]
  denom := 290
  unatt := [
    ⟨.P12_a, [3, 2, 3, 4], 20⟩,
    ⟨.P22_a, [4, 3, 2, 3, 4], 1⟩,
    ⟨.P22_a, [8, 7, 6, 7, 8], 9⟩
  ]
  pairs := [
    ⟨.P0, 0, 3, [4], [2], 40⟩,
    ⟨.P0, 0, 7, [8], [6], 5⟩,
    ⟨.P0, 0, 11, [10], [12], 40⟩,
    ⟨.P0, 0, 15, [14], [16], 40⟩,
    ⟨.P0, 0, 19, [20], [18], 13⟩,
    ⟨.P1, 0, 10, [9, 10], [11, 12], 6⟩,
    ⟨.P1, 0, 14, [13, 14], [15, 16], 20⟩,
    ⟨.P1, 1, 2, [4, 3], [2, 1], 29⟩,
    ⟨.P1, 1, 18, [20, 19], [18, 17], 3⟩,
    ⟨.P2, 1, 1, [3, 2, 1], [1, 0, 13], 10⟩,
    ⟨.P2, 2, 0, [3, 2, 1], [19, 18, 17], 16⟩,
    ⟨.P2, 2, 5, [8, 7, 6], [2, 1, 0], 8⟩,
    ⟨.P3, 3, 0, [4, 3, 2, 1], [2, 1, 0, 9], 7⟩,
    ⟨.P3, 3, 0, [4, 3, 2, 1], [20, 19, 18, 17], 48⟩,
    ⟨.P3, 3, 0, [8, 7, 6, 5], [20, 19, 18, 17], 96⟩,
    ⟨.P11_src, 0, 10, [9, 10, 10], [11, 12, 12], 24⟩,
    ⟨.P11_src, 0, 14, [13, 14, 14], [15, 16, 16], 10⟩,
    ⟨.P13_a, 1, 0, [2, 1, 2, 3, 4], [18, 17, 18, 19, 20], 20⟩,
    ⟨.P13_a, 1, 0, [6, 5, 6, 7, 8], [0, 17, 0, 1, 2], 17⟩,
    ⟨.P22_a, 1, 6, [8, 7, 6, 7, 8], [6, 5, 0, 1, 2], 8⟩,
    ⟨.P22_a, 2, 1, [4, 3, 2, 3, 4], [6, 5, 0, 5, 6], 7⟩,
    ⟨.P22_a, 2, 5, [8, 7, 6, 7, 8], [6, 5, 0, 5, 6], 10⟩,
    ⟨.P22_b, 0, 0, [5, 6, 7, 6, 5], [17, 18, 19, 18, 17], 27⟩,
    ⟨.P22_b, 2, 9, [10, 9, 0, 9, 10], [12, 11, 10, 11, 12], 18⟩,
    ⟨.P22_b, 2, 9, [14, 13, 0, 13, 14], [12, 11, 10, 11, 12], 25⟩,
    ⟨.P22_b, 2, 13, [10, 9, 0, 13, 14], [16, 15, 14, 15, 16], 50⟩,
    ⟨.S12, 1, 0, [0, 1, 9, 13], [14, 13, 15, 15], 34⟩,
    ⟨.S12, 1, 0, [0, 1, 13, 13], [10, 9, 11, 11], 20⟩,
    ⟨.S12, 1, 0, [0, 5, 9, 9], [10, 9, 11, 11], 27⟩,
    ⟨.S12, 1, 0, [0, 5, 13, 13], [14, 13, 15, 15], 6⟩,
    ⟨.S22, 3, 0, [2, 3, 3, 1, 1], [0, 1, 5, 17, 9], 12⟩,
    ⟨.S22, 3, 0, [6, 7, 7, 5, 5], [0, 5, 5, 17, 13], 4⟩
  ]

def edgeProf_S5_44444 : List Nat :=
  [290, 260, 250, 180, 290, 260, 250, 180,
   290, 260, 250, 180, 290, 260, 250, 180,
   290, 260, 250, 180]

def vertProf_S5_44444 : List Nat :=
  [280, 270, 270, 210, 180, 270, 270, 210, 180,
   270, 270, 210, 180, 270, 270, 210, 180,
   270, 270, 210, 180]

lemma cert_S5_44444_profile :
    cert_S5_44444_B5_29.checkProfile edgeProf_S5_44444 vertProf_S5_44444 0 = true := by decide

/-- Left-boundary edge profile `eL = [3/29, 4/29, 11/29, 1, …]` of `B_{5/29}`. -/
noncomputable def b529EdgeL (m : ℕ) : ℝ :=
  if m = 0 then 3 / 29 else if m = 1 then 4 / 29 else if m = 2 then 11 / 29 else 1

/-- Left-boundary vertex profile `vL = [2/29, 2/29, 8/29, 11/29, 1, …]` of `B_{5/29}`. -/
noncomputable def b529VertL (x : ℕ) : ℝ :=
  if x = 0 then 2 / 29 else if x = 1 then 2 / 29 else if x = 2 then 8 / 29
  else if x = 3 then 11 / 29 else 1

lemma b529EdgeL_of_ge_three {m : ℕ} (hm : 3 ≤ m) : b529EdgeL m = 1 := by
  unfold b529EdgeL; split_ifs <;> [omega; omega; omega; rfl]

lemma b529VertL_of_ge_four {x : ℕ} (hx : 4 ≤ x) : b529VertL x = 1 := by
  unfold b529VertL; split_ifs <;> [omega; omega; omega; omega; rfl]

/-- Existence of a capped `t`-iterated `B_{5/29}` sandwich on `dirPath (7 + 4 * t)`. -/
def HasB529OpenCap (t : ℕ) : Prop :=
  ∃ S : Sandwich (dirPath (7 + 4 * t)),
    S.p11Balanced ∧
    (∀ m : ℕ, (hm : m < 7 + 4 * t) →
      S.edgeCov ⟨m, by omega⟩ ⟨m + 1, by omega⟩ = b529EdgeL m) ∧
    (∀ x : Fin (7 + 4 * t + 1), S.vertCov x ≤ b529VertL x.1)

/-- Leg-length list `[(7 + 4 t₀) + 1, …, (7 + 4 t₄) + 1]`, definitionally matching `dirPath`! -/
abbrev fiveSpiderLegs (t₀ t₁ t₂ t₃ t₄ : ℕ) : List ℕ :=
  [7 + 4 * t₀ + 1, 7 + 4 * t₁ + 1, 7 + 4 * t₂ + 1, 7 + 4 * t₃ + 1, 7 + 4 * t₄ + 1]

lemma fiveSpiderLegs_eq (t₀ t₁ t₂ t₃ t₄ : ℕ) :
    fiveSpiderLegs t₀ t₁ t₂ t₃ t₄ =
      [8 + 4 * t₀, 8 + 4 * t₁, 8 + 4 * t₂, 8 + 4 * t₃, 8 + 4 * t₄] := by
  refine List.ext_getElem (by simp [fiveSpiderLegs]) fun i h₁ _ => ?_
  have hi5 : i < 5 := by simpa [fiveSpiderLegs] using h₁
  interval_cases i <;> simp [fiveSpiderLegs] <;> omega

lemma four_lt_fiveSpiderLegs (t₀ t₁ t₂ t₃ t₄ : ℕ) (i : Fin 5) :
    4 < (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[i.1]'(by simp [fiveSpiderLegs]) := by
  fin_cases i <;> simp [fiveSpiderLegs] <;> omega

/-- Explicit orientation of `spiderGraph (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)` matching
`cert_S5_44444_B5_29` at the hub and monotone outward/inward rays on the five legs. -/
def fiveSpiderMod4Dir (t₀ t₁ t₂ t₃ t₄ : ℕ) :
    Digraph (SpiderV (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some ⟨i, j⟩ => (i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4) ∧ j.1 = 0
    | some ⟨i, j⟩, none => (i.1 = 0 ∨ i.1 = 1) ∧ j.1 = 0
    | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
        i₁ = i₂ ∧ if i₁.1 = 2 ∨ i₁.1 = 3 then j₂.1 = j₁.1 + 1 else j₁.1 = j₂.1 + 1
  loopless := by
    rintro (_ | ⟨i, j⟩)
    · exact id
    · dsimp; rintro ⟨_, h⟩; split_ifs at h <;> omega

instance instDecidableRelFiveSpiderMod4Dir (t₀ t₁ t₂ t₃ t₄ : ℕ) :
    DecidableRel (fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄).Adj :=
  fun u v => by
    cases u <;> cases v <;> dsimp [fiveSpiderMod4Dir] <;> infer_instance

lemma fiveSpiderMod4Dir_isOrientation (t₀ t₁ t₂ t₃ t₄ : ℕ) :
    (fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄).IsOrientation
      (spiderGraph (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) h1 h2
    · exact h1
    · dsimp [fiveSpiderMod4Dir] at h1 h2; omega
    · dsimp [fiveSpiderMod4Dir] at h1 h2; omega
    · dsimp [fiveSpiderMod4Dir] at h1 h2
      rcases h1 with ⟨rfl, h1⟩
      rcases h2 with ⟨_, h2⟩
      split_ifs at h1 h2 <;> omega
  · rintro (_ | ⟨⟨i₁, hi₁⟩, j₁⟩) (_ | ⟨⟨i₂, hi₂⟩, j₂⟩)
    · simp [spiderGraph, fiveSpiderMod4Dir]
    · simp only [fiveSpiderLegs, List.length_cons, List.length_nil] at hi₂
      dsimp [spiderGraph, fiveSpiderMod4Dir]; omega
    · simp only [fiveSpiderLegs, List.length_cons, List.length_nil] at hi₁
      dsimp [spiderGraph, fiveSpiderMod4Dir]; omega
    · dsimp [spiderGraph, fiveSpiderMod4Dir]
      constructor
      · rintro ⟨heq, hstep⟩
        cases heq
        by_cases hc : i₁ = 2 ∨ i₁ = 3
        · rcases hstep with h | h
          · exact Or.inl ⟨rfl, by simp [hc, h]⟩
          · exact Or.inr ⟨rfl, by simp [hc, h]⟩
        · rcases hstep with h | h
          · exact Or.inr ⟨rfl, by simp [hc, h]⟩
          · exact Or.inl ⟨rfl, by simp [hc, h]⟩
      · rintro (⟨heq, hstep⟩ | ⟨heq, hstep⟩)
        · cases heq
          refine ⟨rfl, ?_⟩
          split_ifs at hstep <;> omega
        · cases heq
          refine ⟨rfl, ?_⟩
          split_ifs at hstep <;> omega

/-- Embedding of the 21-vertex open base `cert_S5_44444_B5_29.digraph` into `fiveSpiderMod4Dir`. -/
def embFiveBase (t₀ t₁ t₂ t₃ t₄ : ℕ) (x : Fin cert_S5_44444_B5_29.n) :
    SpiderV (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄) :=
  if _ : x.1 = 0 then none
  else
    have hx21 : x.1 < 21 := x.2
    let k : Fin 5 := ⟨(x.1 - 1) / 4, by omega⟩
    have hmod : (x.1 - 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    have h4 : 4 < (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[k.1]'(by simp [fiveSpiderLegs]) :=
      four_lt_fiveSpiderLegs t₀ t₁ t₂ t₃ t₄ k
    some ⟨⟨k.1, by simp [fiveSpiderLegs]⟩, ⟨(x.1 - 1) % 4, lt_trans hmod h4⟩⟩

lemma embFiveBase_injective (t₀ t₁ t₂ t₃ t₄ : ℕ) :
    Function.Injective (embFiveBase t₀ t₁ t₂ t₃ t₄) := by
  intro a b hab
  have ha21 : a.1 < 21 := a.2
  have hb21 : b.1 < 21 := b.2
  unfold embFiveBase at hab
  by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
  · ext; omega
  · simp [ha, hb] at hab
  · simp [ha, hb] at hab
  · simp only [ha, hb, ↓reduceDIte, Option.some.injEq] at hab
    have hk : (a.1 - 1) / 4 = (b.1 - 1) / 4 := congrArg (fun s => s.1.1) hab
    have hr : (a.1 - 1) % 4 = (b.1 - 1) % 4 := congrArg (fun s => s.2.1) hab
    ext; omega

lemma embFiveBase_isHom (t₀ t₁ t₂ t₃ t₄ : ℕ) :
    cert_S5_44444_B5_29.digraph.IsHom (fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄)
      (embFiveBase t₀ t₁ t₂ t₃ t₄) := by
  intro a b hab
  have hmem : a.1 ≠ b.1 ∧ (a.1, b.1) ∈ cert_S5_44444_B5_29.arcs := hab
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd hmem (by decide)
    | (dsimp [embFiveBase, fiveSpiderMod4Dir]; simp)

lemma embFiveBase_mk (t₀ t₁ t₂ t₃ t₄ : ℕ) (k : Fin 5) (r : Fin 4) :
    embFiveBase t₀ t₁ t₂ t₃ t₄ ⟨4 * k.1 + 1 + r.1, show 4 * k.1 + 1 + r.1 < 21 by omega⟩ =
      some ⟨⟨k.1, by simp [fiveSpiderLegs]⟩,
        ⟨r.1, lt_trans r.2 (four_lt_fiveSpiderLegs t₀ t₁ t₂ t₃ t₄ k)⟩⟩ := by
  fin_cases k <;> fin_cases r <;> exact spiderVert_eq rfl rfl

lemma embFiveBase_snd_lt_four (t₀ t₁ t₂ t₃ t₄ : ℕ) (z : Fin cert_S5_44444_B5_29.n)
    {i : Fin (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄).length}
    {j : Fin ((fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[i.1]'i.2)}
    (hz : embFiveBase t₀ t₁ t₂ t₃ t₄ z = some ⟨i, j⟩) : j.1 < 4 := by
  unfold embFiveBase at hz
  split_ifs at hz with hz0
  have heq : (z.1 - 1) % 4 = j.1 :=
    congrArg (fun w => match w with | none => 0 | some s => s.2.1) hz
  rw [← heq]
  exact Nat.mod_lt _ (by decide)

/-- Helper packaging a mapped single-leg cap sandwich onto leg `k` of `fiveSpiderMod4Dir`. -/
private lemma exists_mapped_leg_cap (t₀ t₁ t₂ t₃ t₄ : ℕ)
    (hcap : ∀ t : ℕ, HasB529OpenCap t) (k : Fin 5) :
    ∃ S_k : Sandwich (fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄),
      S_k.p11Balanced ∧
      S_k.vertCov none = 0 ∧
      (∀ (i : Fin (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄).length)
          (j : Fin ((fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[i.1]'i.2)),
        S_k.vertCov (some ⟨i, j⟩) ≤ if i.1 = k.1 then b529VertL j.1 else 0) ∧
      (∀ u v : SpiderV (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄),
        (fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄).Adj u v →
        S_k.edgeCov u v =
          match u, v with
          | some ⟨i₁, j₁⟩, some ⟨_, j₂⟩ =>
              if i₁.1 = k.1 then b529EdgeL (min j₁.1 j₂.1) else 0
          | _, _ => 0) := by
  let tk : ℕ := match k.1 with | 0 => t₀ | 1 => t₁ | 2 => t₂ | 3 => t₃ | _ => t₄
  have hlen_eq : (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[k.1]'(by simp [fiveSpiderLegs]) =
      7 + 4 * tk + 1 := by
    fin_cases k <;> rfl
  obtain ⟨Sc, hbal, hedge, hvert⟩ := hcap tk
  by_cases hfwd : k.1 = 2 ∨ k.1 = 3
  · -- Forward leg (`k = 2` or `k = 3`)
    let f : Fin (7 + 4 * tk + 1) → SpiderV (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄) :=
      fun m => some ⟨⟨k.1, by simp [fiveSpiderLegs]⟩, ⟨m.1, by rw [hlen_eq]; exact m.2⟩⟩
    have hfinj : Function.Injective f := fun a b h => by
      have hval : a.1 = b.1 := congrArg (fun z => match z with | none => 0 | some s => s.2.1) h
      exact Fin.ext hval
    have hfhom : (dirPath (7 + 4 * tk)).IsHom (fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄) f := by
      intro a b hab
      dsimp [f, fiveSpiderMod4Dir]
      exact ⟨rfl, by simp [hfwd]; exact hab⟩
    let S_k := Sc.map f hfhom
    refine ⟨S_k, ?_, ?_, ?_, ?_⟩
    · unfold Sandwich.p11Balanced; simp only [S_k, Sandwich.kindWeight_map]; exact hbal
    · exact Sandwich.vertCov_map_eq_zero f hfhom hfinj Sc (by rintro ⟨m, h⟩; cases h)
    · intro i j
      by_cases hik : i.1 = k.1
      · simp only [hik, ↓reduceIte]
        let m : Fin (7 + 4 * tk + 1) := ⟨j.1, by
          have hi_eq : (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[i.1]'i.2 =
              (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[k.1]'(by simp [fiveSpiderLegs]) := by
            congr 1
          exact lt_of_lt_of_eq j.2 (hi_eq.trans hlen_eq)⟩
        have hfm : f m = some ⟨i, j⟩ := spiderVert_eq hik.symm rfl
        rw [← hfm, Sandwich.vertCov_map_apply f hfhom hfinj Sc m]
        exact hvert m
      · simp only [hik, ↓reduceIte]
        rw [Sandwich.vertCov_map_eq_zero f hfhom hfinj Sc]
        rintro ⟨m, hm⟩
        have : k.1 = i.1 := congrArg (fun z => match z with | none => 0 | some s => s.1.1) hm
        exact hik this.symm
    · intro u v hadj
      rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
      · exact False.elim hadj
      · exact Sandwich.edgeCov_map_eq_zero f hfhom hfinj Sc (by rintro ⟨a, _, h⟩; cases h.1)
      · exact Sandwich.edgeCov_map_eq_zero f hfhom hfinj Sc (by rintro ⟨_, b, h⟩; cases h.2)
      · dsimp only
        rcases hadj with ⟨rfl, hstep⟩
        by_cases hik : i₁.1 = k.1
        · simp only [hik, ↓reduceIte]
          have hfwd' : i₁.1 = 2 ∨ i₁.1 = 3 := hik ▸ hfwd
          simp only [hfwd', ↓reduceIte] at hstep
          have hi_eq : (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[i₁.1]'i₁.2 = 7 + 4 * tk + 1 := by
            rw [← hlen_eq]; congr 1
          have hj₂_lt : j₂.1 < 7 + 4 * tk + 1 := lt_of_lt_of_eq j₂.2 hi_eq
          have hj₁_lt : j₁.1 < 7 + 4 * tk := by omega
          let ma : Fin (7 + 4 * tk + 1) := ⟨j₁.1, by omega⟩
          let mb : Fin (7 + 4 * tk + 1) := ⟨j₁.1 + 1, by omega⟩
          have hfa : f ma = some ⟨i₁, j₁⟩ := spiderVert_eq hik.symm rfl
          have hfb : f mb = some ⟨i₁, j₂⟩ := spiderVert_eq hik.symm hstep.symm
          rw [← hfa, ← hfb, Sandwich.edgeCov_map_apply f hfhom hfinj Sc ma mb]
          rw [hedge j₁.1 hj₁_lt]
          have hmin : min j₁.1 j₂.1 = j₁.1 := by omega
          rw [hmin]
        · simp only [hik, ↓reduceIte]
          refine Sandwich.edgeCov_map_eq_zero f hfhom hfinj Sc ?_
          rintro ⟨a, _, h⟩
          have : k.1 = i₁.1 := congrArg (fun z => match z with | none => 0 | some s => s.1.1) h.1
          exact hik this.symm
  · -- Reversed leg (`k = 0`, `k = 1`, or `k = 4`)
    let f : Fin (7 + 4 * tk + 1) → SpiderV (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄) :=
      fun m => some ⟨⟨k.1, by simp [fiveSpiderLegs]⟩, ⟨m.1, by rw [hlen_eq]; exact m.2⟩⟩
    have hfinj : Function.Injective f := fun a b h => by
      have hval : a.1 = b.1 := congrArg (fun z => match z with | none => 0 | some s => s.2.1) h
      exact Fin.ext hval
    have hfhom : (dirPath (7 + 4 * tk)).reverse.IsHom (fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄) f := by
      intro a b hab
      dsimp [f, fiveSpiderMod4Dir]
      exact ⟨rfl, by simp [hfwd]; exact hab⟩
    let S_k := Sc.reverse.map f hfhom
    refine ⟨S_k, ?_, ?_, ?_, ?_⟩
    · unfold Sandwich.p11Balanced
      simp only [S_k, Sandwich.kindWeight_map]
      exact Sandwich.p11Balanced_reverse hbal
    · exact Sandwich.vertCov_map_eq_zero f hfhom hfinj Sc.reverse (by rintro ⟨m, h⟩; cases h)
    · intro i j
      by_cases hik : i.1 = k.1
      · simp only [hik, ↓reduceIte]
        let m : Fin (7 + 4 * tk + 1) := ⟨j.1, by
          have hi_eq : (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[i.1]'i.2 =
              (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[k.1]'(by simp [fiveSpiderLegs]) := by
            congr 1
          exact lt_of_lt_of_eq j.2 (hi_eq.trans hlen_eq)⟩
        have hfm : f m = some ⟨i, j⟩ := spiderVert_eq hik.symm rfl
        rw [← hfm, Sandwich.vertCov_map_apply f hfhom hfinj Sc.reverse m,
          Sandwich.vertCov_reverse]
        exact hvert m
      · simp only [hik, ↓reduceIte]
        rw [Sandwich.vertCov_map_eq_zero f hfhom hfinj Sc.reverse]
        rintro ⟨m, hm⟩
        have : k.1 = i.1 := congrArg (fun z => match z with | none => 0 | some s => s.1.1) hm
        exact hik this.symm
    · intro u v hadj
      rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
      · exact False.elim hadj
      · exact Sandwich.edgeCov_map_eq_zero f hfhom hfinj Sc.reverse (by rintro ⟨a, _, h⟩; cases h.1)
      · exact Sandwich.edgeCov_map_eq_zero f hfhom hfinj Sc.reverse (by rintro ⟨_, b, h⟩; cases h.2)
      · dsimp only
        rcases hadj with ⟨rfl, hstep⟩
        by_cases hik : i₁.1 = k.1
        · simp only [hik, ↓reduceIte]
          have hfwd' : ¬ (i₁.1 = 2 ∨ i₁.1 = 3) := hik ▸ hfwd
          simp only [hfwd', ↓reduceIte] at hstep
          have hi_eq : (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[i₁.1]'i₁.2 = 7 + 4 * tk + 1 := by
            rw [← hlen_eq]; congr 1
          have hj₁_lt : j₁.1 < 7 + 4 * tk + 1 := lt_of_lt_of_eq j₁.2 hi_eq
          have hj₂_lt : j₂.1 < 7 + 4 * tk := by omega
          let ma : Fin (7 + 4 * tk + 1) := ⟨j₂.1 + 1, by omega⟩
          let mb : Fin (7 + 4 * tk + 1) := ⟨j₂.1, by omega⟩
          have hfa : f ma = some ⟨i₁, j₁⟩ := spiderVert_eq hik.symm hstep.symm
          have hfb : f mb = some ⟨i₁, j₂⟩ := spiderVert_eq hik.symm rfl
          rw [← hfa, ← hfb, Sandwich.edgeCov_map_apply f hfhom hfinj Sc.reverse ma mb,
            Sandwich.edgeCov_reverse, hedge j₂.1 hj₂_lt]
          have hmin : min j₁.1 j₂.1 = j₂.1 := by omega
          rw [hmin]
        · simp only [hik, ↓reduceIte]
          refine Sandwich.edgeCov_map_eq_zero f hfhom hfinj Sc.reverse ?_
          rintro ⟨a, _, h⟩
          have : k.1 = i₁.1 := congrArg (fun z => match z with | none => 0 | some s => s.1.1) h.1
          exact hik this.symm

/-- Helper characterizing the mapped base sandwich `S_base.map embFiveBase` on `fiveSpiderMod4Dir`. -/
private lemma exists_mapped_five_base (t₀ t₁ t₂ t₃ t₄ : ℕ) :
    ∃ S_b : Sandwich (fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄),
      S_b.p11Balanced ∧
      S_b.vertCov none ≤ 28 / 29 ∧
      (∀ (i : Fin (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄).length)
          (j : Fin ((fiveSpiderLegs t₀ t₁ t₂ t₃ t₄)[i.1]'i.2)),
        S_b.vertCov (some ⟨i, j⟩) ≤ 1 - b529VertL j.1) ∧
      (∀ u v : SpiderV (fiveSpiderLegs t₀ t₁ t₂ t₃ t₄),
        (fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄).Adj u v →
        S_b.edgeCov u v =
          match u, v with
          | some ⟨_, j₁⟩, some ⟨_, j₂⟩ => 1 - b529EdgeL (min j₁.1 j₂.1)
          | _, _ => 1) := by
  obtain ⟨Sb₀, hedge₀, hvert₀, hbal₀⟩ :=
    RawCert.checkProfile_sound cert_S5_44444_B5_29 edgeProf_S5_44444 vertProf_S5_44444 0
      cert_S5_44444_profile
  let fb := embFiveBase t₀ t₁ t₂ t₃ t₄
  have hbinj := embFiveBase_injective t₀ t₁ t₂ t₃ t₄
  have hbhom := embFiveBase_isHom t₀ t₁ t₂ t₃ t₄
  let S_b := Sb₀.map fb hbhom
  have hden : (cert_S5_44444_B5_29.denom : ℝ) = 290 := by norm_num [cert_S5_44444_B5_29]
  -- Concrete vertex bounds on `Fin 5 × Fin 4`
  have hv_grid : ∀ (k : Fin 5) (r : Fin 4),
      Sb₀.vertCov ⟨4 * k.1 + 1 + r.1, show 4 * k.1 + 1 + r.1 < 21 by omega⟩ ≤
        1 - b529VertL r.1 := by
    intro k r
    have hle := hvert₀ ⟨4 * k.1 + 1 + r.1, show 4 * k.1 + 1 + r.1 < 21 by omega⟩
    rw [hden] at hle
    fin_cases k <;> fin_cases r <;>
      (dsimp [vertProf_S5_44444, List.getD, b529VertL] at hle ⊢; norm_num at hle ⊢; linarith)
  -- Concrete hub edge identities on `Fin 5`
  have he_hub_out : ∀ k : Fin 5, (k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4) →
      Sb₀.edgeCov ⟨0, by decide⟩ ⟨4 * k.1 + 1, show 4 * k.1 + 1 < 21 by omega⟩ = 1 := by
    intro k hk
    fin_cases k
    · simp at hk
    · simp at hk
    · have h := hedge₀ 8 (by decide) (by decide) (by decide)
      dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD] at h; norm_num at h; exact h
    · have h := hedge₀ 12 (by decide) (by decide) (by decide)
      dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD] at h; norm_num at h; exact h
    · have h := hedge₀ 16 (by decide) (by decide) (by decide)
      dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD] at h; norm_num at h; exact h
  have he_hub_in : ∀ k : Fin 5, (k.1 = 0 ∨ k.1 = 1) →
      Sb₀.edgeCov ⟨4 * k.1 + 1, show 4 * k.1 + 1 < 21 by omega⟩ ⟨0, by decide⟩ = 1 := by
    intro k hk
    fin_cases k
    · have h := hedge₀ 0 (by decide) (by decide) (by decide)
      dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD] at h; norm_num at h; exact h
    · have h := hedge₀ 4 (by decide) (by decide) (by decide)
      dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD] at h; norm_num at h; exact h
    · simp at hk
    · simp at hk
    · simp at hk
  -- Concrete internal leg edge identities on `Fin 5 × Fin 3`
  have he_leg_fwd : ∀ (k : Fin 5) (r : Fin 3), (k.1 = 2 ∨ k.1 = 3) →
      Sb₀.edgeCov ⟨4 * k.1 + 1 + r.1, show 4 * k.1 + 1 + r.1 < 21 by omega⟩
        ⟨4 * k.1 + 2 + r.1, show 4 * k.1 + 2 + r.1 < 21 by omega⟩ =
        1 - b529EdgeL r.1 := by
    intro k r hk
    fin_cases k
    · simp at hk
    · simp at hk
    · fin_cases r
      · have h := hedge₀ 9 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 10 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 11 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
    · fin_cases r
      · have h := hedge₀ 13 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 14 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 15 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
    · simp at hk
  have he_leg_rev : ∀ (k : Fin 5) (r : Fin 3), ¬ (k.1 = 2 ∨ k.1 = 3) →
      Sb₀.edgeCov ⟨4 * k.1 + 2 + r.1, show 4 * k.1 + 2 + r.1 < 21 by omega⟩
        ⟨4 * k.1 + 1 + r.1, show 4 * k.1 + 1 + r.1 < 21 by omega⟩ =
        1 - b529EdgeL r.1 := by
    intro k r hk
    fin_cases k
    · fin_cases r
      · have h := hedge₀ 1 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 2 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 3 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
    · fin_cases r
      · have h := hedge₀ 5 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 6 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 7 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
    · simp at hk
    · simp at hk
    · fin_cases r
      · have h := hedge₀ 17 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 18 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
      · have h := hedge₀ 19 (by decide) (by decide) (by decide)
        dsimp [cert_S5_44444_B5_29, edgeProf_S5_44444, List.getD, b529EdgeL] at h ⊢
        norm_num at h ⊢; exact h
  refine ⟨S_b, ?_, ?_, ?_, ?_⟩
  · unfold Sandwich.p11Balanced
    dsimp only [S_b]
    rw [Sandwich.kindWeight_map, Sandwich.kindWeight_map, Sandwich.kindWeight_map]
    rw [hden] at hbal₀
    linarith
  · have hf0 : fb ⟨0, by decide⟩ = none := rfl
    rw [← hf0, Sandwich.vertCov_map_apply fb hbhom hbinj Sb₀ ⟨0, by decide⟩]
    have hle := hvert₀ ⟨0, by decide⟩
    dsimp [vertProf_S5_44444, List.getD, cert_S5_44444_B5_29] at hle
    norm_num at hle
    exact hle
  · intro i j
    have hi5 : i.1 < 5 := i.2
    by_cases hj4 : j.1 < 4
    · let k : Fin 5 := ⟨i.1, hi5⟩
      let r : Fin 4 := ⟨j.1, hj4⟩
      have hfz : fb ⟨4 * k.1 + 1 + r.1, show 4 * k.1 + 1 + r.1 < 21 by omega⟩ = some ⟨i, j⟩ :=
        (embFiveBase_mk t₀ t₁ t₂ t₃ t₄ k r).trans (spiderVert_eq rfl rfl)
      rw [← hfz, Sandwich.vertCov_map_apply fb hbhom hbinj Sb₀]
      exact hv_grid k r
    · have hj_ge : 4 ≤ j.1 := Nat.le_of_not_lt hj4
      rw [b529VertL_of_ge_four hj_ge, sub_self]
      rw [Sandwich.vertCov_map_eq_zero fb hbhom hbinj Sb₀]
      rintro ⟨z, hz⟩
      exact hj4 (embFiveBase_snd_lt_four t₀ t₁ t₂ t₃ t₄ z hz)
  · intro u v hadj
    rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
    · exact False.elim hadj
    · dsimp [fiveSpiderMod4Dir] at hadj
      rcases hadj with ⟨hi₂, hj₂0⟩
      have hi₂5 : i₂.1 < 5 := by omega
      let k : Fin 5 := ⟨i₂.1, hi₂5⟩
      have hfb1 : fb ⟨0, by decide⟩ = none := rfl
      have hfb2 : fb ⟨4 * k.1 + 1, show 4 * k.1 + 1 < 21 by omega⟩ = some ⟨i₂, j₂⟩ :=
        (embFiveBase_mk t₀ t₁ t₂ t₃ t₄ k ⟨0, by decide⟩).trans
          (spiderVert_eq rfl hj₂0.symm)
      change S_b.edgeCov none (some ⟨i₂, j₂⟩) = 1
      rw [← hfb1, ← hfb2, Sandwich.edgeCov_map_apply fb hbhom hbinj Sb₀]
      exact he_hub_out k hi₂
    · dsimp [fiveSpiderMod4Dir] at hadj
      rcases hadj with ⟨hi₁, hj₁0⟩
      have hi₁5 : i₁.1 < 5 := by omega
      let k : Fin 5 := ⟨i₁.1, hi₁5⟩
      have hfb1 : fb ⟨4 * k.1 + 1, show 4 * k.1 + 1 < 21 by omega⟩ = some ⟨i₁, j₁⟩ :=
        (embFiveBase_mk t₀ t₁ t₂ t₃ t₄ k ⟨0, by decide⟩).trans
          (spiderVert_eq rfl hj₁0.symm)
      have hfb2 : fb ⟨0, by decide⟩ = none := rfl
      change S_b.edgeCov (some ⟨i₁, j₁⟩) none = 1
      rw [← hfb1, ← hfb2, Sandwich.edgeCov_map_apply fb hbhom hbinj Sb₀]
      exact he_hub_in k hi₁
    · dsimp only
      dsimp [fiveSpiderMod4Dir] at hadj
      rcases hadj with ⟨rfl, hstep⟩
      have hi5 : i₁.1 < 5 := i₁.2
      let k : Fin 5 := ⟨i₁.1, hi5⟩
      by_cases hm3 : min j₁.1 j₂.1 < 3
      · let r : Fin 3 := ⟨min j₁.1 j₂.1, hm3⟩
        let r0 : Fin 4 := ⟨r.1, by omega⟩
        let r1 : Fin 4 := ⟨r.1 + 1, by omega⟩
        by_cases hfwd : i₁.1 = 2 ∨ i₁.1 = 3
        · simp only [hfwd, ↓reduceIte] at hstep
          have hfb1 : fb ⟨4 * k.1 + 1 + r.1, show 4 * k.1 + 1 + r.1 < 21 by omega⟩ =
              some ⟨i₁, j₁⟩ :=
            (embFiveBase_mk t₀ t₁ t₂ t₃ t₄ k r0).trans
              (spiderVert_eq rfl (by dsimp [r0, r]; omega))
          have hfb2 : fb ⟨4 * k.1 + 2 + r.1, show 4 * k.1 + 2 + r.1 < 21 by omega⟩ =
              some ⟨i₁, j₂⟩ := by
            have heq_idx : (⟨4 * k.1 + 2 + r.1, show 4 * k.1 + 2 + r.1 < 21 by omega⟩ :
                Fin cert_S5_44444_B5_29.n) =
              ⟨4 * k.1 + 1 + r1.1, show 4 * k.1 + 1 + r1.1 < 21 by omega⟩ := by
              ext; dsimp [r1]; omega
            rw [heq_idx]
            exact (embFiveBase_mk t₀ t₁ t₂ t₃ t₄ k r1).trans
              (spiderVert_eq rfl (by dsimp [r1, r]; omega))
          rw [← hfb1, ← hfb2, Sandwich.edgeCov_map_apply fb hbhom hbinj Sb₀]
          exact he_leg_fwd k r hfwd
        · simp only [hfwd, ↓reduceIte] at hstep
          have hfb1 : fb ⟨4 * k.1 + 2 + r.1, show 4 * k.1 + 2 + r.1 < 21 by omega⟩ =
              some ⟨i₁, j₁⟩ := by
            have heq_idx : (⟨4 * k.1 + 2 + r.1, show 4 * k.1 + 2 + r.1 < 21 by omega⟩ :
                Fin cert_S5_44444_B5_29.n) =
              ⟨4 * k.1 + 1 + r1.1, show 4 * k.1 + 1 + r1.1 < 21 by omega⟩ := by
              ext; dsimp [r1]; omega
            rw [heq_idx]
            exact (embFiveBase_mk t₀ t₁ t₂ t₃ t₄ k r1).trans
              (spiderVert_eq rfl (by dsimp [r1, r]; omega))
          have hfb2 : fb ⟨4 * k.1 + 1 + r.1, show 4 * k.1 + 1 + r.1 < 21 by omega⟩ =
              some ⟨i₁, j₂⟩ :=
            (embFiveBase_mk t₀ t₁ t₂ t₃ t₄ k r0).trans
              (spiderVert_eq rfl (by dsimp [r0, r]; omega))
          rw [← hfb1, ← hfb2, Sandwich.edgeCov_map_apply fb hbhom hbinj Sb₀]
          exact he_leg_rev k r hfwd
      · have hm_ge : 3 ≤ min j₁.1 j₂.1 := Nat.le_of_not_lt hm3
        rw [b529EdgeL_of_ge_three hm_ge, sub_self]
        refine Sandwich.edgeCov_map_eq_zero fb hbhom hbinj Sb₀ ?_
        rintro ⟨za, zb, hza, hzb⟩
        split_ifs at hstep with hfwd
        · have hj₂_lt : j₂.1 < 4 := embFiveBase_snd_lt_four t₀ t₁ t₂ t₃ t₄ zb hzb
          have hle : min j₁.1 j₂.1 ≤ j₁.1 := Nat.min_le_left _ _
          omega
        · have hj₁_lt : j₁.1 < 4 := embFiveBase_snd_lt_four t₀ t₁ t₂ t₃ t₄ za hza
          have hle : min j₁.1 j₂.1 ≤ j₂.1 := Nat.min_le_right _ _
          omega

/-- **Parametric Infinite 5-Spider Family Theorem (`B_{5/29}`)**:
Given `B_{5/29}` open-left caps `HasB529OpenCap t` for all `t : ℕ`, every 5-spider
`spiderGraph [8 + 4 t₀, 8 + 4 t₁, 8 + 4 t₂, 8 + 4 t₃, 8 + 4 t₄]` admits a TAS orientation! -/
theorem five_spider_mod4_family_of_B5_29_cap
    (hcap : ∀ t : ℕ, HasB529OpenCap t) (t₀ t₁ t₂ t₃ t₄ : ℕ) :
    HasTASOrientation (spiderGraph [8 + 4 * t₀, 8 + 4 * t₁, 8 + 4 * t₂, 8 + 4 * t₃, 8 + 4 * t₄]) := by
  rw [← fiveSpiderLegs_eq t₀ t₁ t₂ t₃ t₄]
  obtain ⟨Sb, hbal_b, hhub_b, hvert_b, hedge_b⟩ := exists_mapped_five_base t₀ t₁ t₂ t₃ t₄
  obtain ⟨S0, hbal0, hhub0, hvert0, hedge0⟩ := exists_mapped_leg_cap t₀ t₁ t₂ t₃ t₄ hcap 0
  obtain ⟨S1, hbal1, hhub1, hvert1, hedge1⟩ := exists_mapped_leg_cap t₀ t₁ t₂ t₃ t₄ hcap 1
  obtain ⟨S2, hbal2, hhub2, hvert2, hedge2⟩ := exists_mapped_leg_cap t₀ t₁ t₂ t₃ t₄ hcap 2
  obtain ⟨S3, hbal3, hhub3, hvert3, hedge3⟩ := exists_mapped_leg_cap t₀ t₁ t₂ t₃ t₄ hcap 3
  obtain ⟨S4, hbal4, hhub4, hvert4, hedge4⟩ := exists_mapped_leg_cap t₀ t₁ t₂ t₃ t₄ hcap 4
  let D := fiveSpiderMod4Dir t₀ t₁ t₂ t₃ t₄
  let S_tot : Sandwich D := ((((Sb.add S0).add S1).add S2).add S3).add S4
  have hori := fiveSpiderMod4Dir_isOrientation t₀ t₁ t₂ t₃ t₄
  have hval : IsValidSandwich D S_tot :=
    { edge_eq_one := by
        rintro ⟨u, v⟩ he
        have hadj : D.Adj u v := (mem_arcFinset _ _).mp he
        simp only [S_tot, Sandwich.edgeCov_add]
        rw [hedge_b u v hadj, hedge0 u v hadj, hedge1 u v hadj,
            hedge2 u v hadj, hedge3 u v hadj, hedge4 u v hadj]
        rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
        · exact False.elim hadj
        · ring
        · ring
        · dsimp only
          fin_cases i₁ <;> simp
      vert_le_one := by
        rintro (_ | ⟨i, j⟩)
        · simp only [S_tot, Sandwich.vertCov_add, hhub0, hhub1, hhub2, hhub3, hhub4]
          linarith
        · simp only [S_tot, Sandwich.vertCov_add]
          have hb := hvert_b i j
          have h0 := hvert0 i j
          have h1 := hvert1 i j
          have h2 := hvert2 i j
          have h3 := hvert3 i j
          have h4 := hvert4 i j
          fin_cases i <;> simp at hb h0 h1 h2 h3 h4 ⊢ <;> linarith
      p11_bal :=
        Sandwich.p11Balanced_add
          (Sandwich.p11Balanced_add
            (Sandwich.p11Balanced_add
              (Sandwich.p11Balanced_add
                (Sandwich.p11Balanced_add hbal_b hbal0) hbal1) hbal2) hbal3) hbal4 }
  exact ⟨D, inferInstance, hori, hval.isTAS (isForest_of_isOrientation_spiderGraph hori)⟩

end FiveSpiders

/-! ### 8. Unconditional Spider Headline Theorems -/

section HeadlineTheorems

/-- Every single leg of length `L ≥ 2` admits a valid hub sandwich with hub coverage `≤ 1 / 2`. -/
theorem spiderOneLeg_center_half (L : ℕ) (hL : 2 ≤ L) :
    HasHubSandwich [L] (1 / 2) := by
  obtain ⟨S, hval, hcov⟩ := dirPath_has_sandwich_endpoint_half L hL
  have h0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 :=
    Fin.ext (Nat.zero_mod _).symm
  refine spiderOneLeg_hasHubSandwich_of_dirPath L hval ?_
  rw [h0]
  exact hcov

/-- Every two-legged spider `[a, b]` (`a, b ≥ 1`, `{a, b} ∉ {{1, 3}, {2, 3}}`) admits a valid
hub sandwich with hub coverage `≤ 1 / 2`. -/
theorem spiderTwoLegs_center_half (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hne : ¬ IsCenterHalfException a b) :
    HasHubSandwich [a, b] (1 / 2) := by
  obtain ⟨dirs, _, S, hval, hcov⟩ := hasPathCenterHalf_of_not_exception ha hb hne
  exact spiderTwoLegs_hasHubSandwich a b
    (pathDigraph_isOriented (a + b) dirs)
    (pathDigraph_isOrientation (a + b) dirs).2
    hval hcov

/-- Every `t : ℕ` admits a `B_{5/29}` open-left cap sandwich on `dirPath (7 + 4 * t)`. -/
theorem hasB529OpenCap_all (t : ℕ) : HasB529OpenCap t := by
  have hex : ∃ S : Sandwich (dirPath (7 + 4 * t)),
      IsOpenLeftTail BlockKind.b5_29 (7 + 4 * t) S :=
    exists_openLeftTail BlockKind.b5_29 t
  obtain ⟨S, hS⟩ := hex
  refine ⟨S, hS.p11_bal, ?_, ?_⟩
  · intro m hm
    rw [hS.edge_eq m hm]
    rcases m with _ | _ | _ | m
    · norm_num [BlockKind.r, BlockKind.eL, BlockKind.eLNum, BlockKind.ifaceDenom, b529EdgeL]
    · norm_num [BlockKind.r, BlockKind.eL, BlockKind.eLNum, BlockKind.ifaceDenom, b529EdgeL]
    · norm_num [BlockKind.r, BlockKind.eL, BlockKind.eLNum, BlockKind.ifaceDenom, b529EdgeL]
    · rw [b529EdgeL_of_ge_three (by omega)]
      have hlt : ¬ (m + 3 < BlockKind.b5_29.r) := by dsimp [BlockKind.r]; omega
      simp [hlt]
  · intro x
    refine le_trans (hS.vert_le x) (le_of_eq ?_)
    rcases hx : x.1 with _ | _ | _ | _ | k
    · norm_num [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom, b529VertL]
    · norm_num [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom, b529VertL]
    · norm_num [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom, b529VertL]
    · norm_num [BlockKind.r, BlockKind.vL, BlockKind.vLNum, BlockKind.ifaceDenom, b529VertL]
    · rw [b529VertL_of_ge_four (by omega)]
      have hle : ¬ (k + 4 ≤ BlockKind.b5_29.r) := by dsimp [BlockKind.r]; omega
      simp [hle]

/-- **Master `≤ 4`-Odd-Multiplicity `k`-Spider Theorem**:
Every `k`-spider `spiderGraph legs` in which at most `4` distinct leg lengths appear with odd
multiplicity admits a TAS orientation. -/
theorem k_spider_le_four_odd_has_tas_orientation (legs : List ℕ)
    (hodd : (oddCore legs).length ≤ 4) :
    HasTASOrientation (spiderGraph legs) :=
  k_spider_le_four_odd_of_center_half spiderOneLeg_center_half spiderTwoLegs_center_half legs hodd

/-- **All 3-Spiders Are TAS (Chen–Clemen–Noel Theorem 1.7)**:
Every 3-spider `spiderGraph [a, b, c]` admits a TAS orientation. -/
theorem three_spider_has_tas_orientation (a b c : ℕ) :
    HasTASOrientation (spiderGraph [a, b, c]) :=
  k_spider_le_four_odd_has_tas_orientation [a, b, c]
    (le_trans (length_oddCore_le [a, b, c]) (by simp))

/-- Explicit orientation form of **Chen–Clemen–Noel Theorem 1.7** for positive leg lengths. -/
theorem ccn_all_three_spiders_tas {a b c : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hc : 1 ≤ c) :
    ∃ (D : Digraph (SpiderV [a, b, c])) (_ : DecidableRel D.Adj),
      D.IsOrientation (spiderGraph [a, b, c]) ∧ D.IsTAS :=
  three_spider_has_tas_orientation a b c

/-- **Universal 4-Spider Theorem**:
Every 4-spider `spiderGraph [a, b, c, d]` admits a TAS orientation — with zero exceptions! -/
theorem four_spider_has_tas_orientation (a b c d : ℕ) :
    HasTASOrientation (spiderGraph [a, b, c, d]) :=
  k_spider_le_four_odd_has_tas_orientation [a, b, c, d]
    (le_trans (length_oddCore_le [a, b, c, d]) (by simp))

/-- Explicit orientation form of the **Universal 4-Spider Theorem** for positive leg lengths. -/
theorem universal_four_spider_tas {a b c d : ℕ}
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hc : 1 ≤ c) (_hd : 1 ≤ d) :
    ∃ (D : Digraph (SpiderV [a, b, c, d])) (_ : DecidableRel D.Adj),
      D.IsOrientation (spiderGraph [a, b, c, d]) ∧ D.IsTAS :=
  four_spider_has_tas_orientation a b c d

/-- **Smallest All-Distinct 5-Spider Theorem (`(1, 2, 3, 4, 5)`)**:
The 5-spider `spiderGraph [1, 2, 3, 4, 5]` admits a TAS orientation (obtained by hub-gluing the
denominator-9 certificate on `[1, 2, 4]` with hub coverage `4/9 ≤ 1/2` and the `[3, 5]` path
sandwich with center coverage `≤ 1/2`). -/
theorem five_spider_1_2_3_4_5_has_tas_orientation :
    HasTASOrientation (spiderGraph [1, 2, 3, 4, 5]) :=
  five_spider_1_2_3_4_5_of_3_5
    (spiderTwoLegs_center_half 3 5 (by decide) (by decide)
      (by unfold IsCenterHalfException; omega))

/-- Every `k`-spider whose odd-multiplicity leg lengths are `{1, 2, 3, 4, 5}` admits a TAS
orientation. -/
theorem k_spider_oddCore_1_2_3_4_5_has_tas_orientation {legs : List ℕ}
    (hp : List.Perm (oddCore legs) [1, 2, 3, 4, 5]) :
    HasTASOrientation (spiderGraph legs) :=
  hasTASOrientation_of_oddCore legs (five_spider_1_2_3_4_5_has_tas_orientation.perm hp.symm)

/-- **Infinite 5-Spider Mod-4 Family Theorem**:
For all `t₀, t₁, t₂, t₃, t₄ : ℕ`, the 5-spider
`spiderGraph [8 + 4 * t₀, 8 + 4 * t₁, 8 + 4 * t₂, 8 + 4 * t₃, 8 + 4 * t₄]`
admits a TAS orientation (via the `B_{5/29}` open-block interface, `5 × 5/29 = 25/29 < 1`,
hub coverage `28/29 < 1`). -/
theorem five_spider_mod4_family_has_tas_orientation (t₀ t₁ t₂ t₃ t₄ : ℕ) :
    HasTASOrientation (spiderGraph [8 + 4 * t₀, 8 + 4 * t₁, 8 + 4 * t₂, 8 + 4 * t₃, 8 + 4 * t₄]) :=
  five_spider_mod4_family_of_B5_29_cap hasB529OpenCap_all t₀ t₁ t₂ t₃ t₄

/-- Every `k`-spider whose odd-multiplicity leg lengths have the form
`[8 + 4 * t₀, 8 + 4 * t₁, 8 + 4 * t₂, 8 + 4 * t₃, 8 + 4 * t₄]` admits a TAS orientation. -/
theorem k_spider_oddCore_mod4_five_has_tas_orientation {legs : List ℕ}
    {t₀ t₁ t₂ t₃ t₄ : ℕ}
    (hp : List.Perm (oddCore legs)
      [8 + 4 * t₀, 8 + 4 * t₁, 8 + 4 * t₂, 8 + 4 * t₃, 8 + 4 * t₄]) :
    HasTASOrientation (spiderGraph legs) :=
  hasTASOrientation_of_oddCore legs
    ((five_spider_mod4_family_has_tas_orientation t₀ t₁ t₂ t₃ t₄).perm hp.symm)

end HeadlineTheorems

end Digraph
end TasTrees
