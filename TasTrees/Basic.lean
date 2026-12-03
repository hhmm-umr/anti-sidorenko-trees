import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Tournament Anti-Sidorenko Trees: Core Definitions and Elementary Properties

This module defines finite directed graphs (`Digraph`), tournaments (`IsTournament`),
orientations of simple graphs (`IsOrientation`), homomorphism counts and densities,
and the Tournament Anti-Sidorenko (`IsTAS`) and Strongly Tournament Anti-Sidorenko
(`IsStronglyTASAt`) properties.
-/

open Finset BigOperators

namespace TasTrees

/-- A simple loopless directed graph on vertex type `V`. -/
structure Digraph (V : Type*) where
  Adj : V → V → Prop
  loopless : ∀ v, ¬ Adj v v

namespace Digraph

variable {V W U : Type*}

/-- A digraph is oriented if between any two vertices there is at most one arc. -/
def IsOriented (D : Digraph V) : Prop :=
  ∀ u v, D.Adj u v → ¬ D.Adj v u

/-- A digraph is a tournament if between any two distinct vertices there is exactly one arc. -/
def IsTournament (G : Digraph W) : Prop :=
  ∀ u v, u ≠ v → (G.Adj u v ∧ ¬ G.Adj v u) ∨ (G.Adj v u ∧ ¬ G.Adj u v)

lemma IsTournament.isOriented {G : Digraph W} (hG : G.IsTournament) : G.IsOriented := by
  intro u v huv hvu
  have hne : u ≠ v := fun h => G.loopless u (h ▸ huv)
  rcases hG u v hne with ⟨_, h⟩ | ⟨_, h⟩
  · exact h hvu
  · exact h huv

lemma IsTournament.adj_or_adj {G : Digraph W} (hG : G.IsTournament) {u v : W} (hne : u ≠ v) :
    G.Adj u v ∨ G.Adj v u := by
  rcases hG u v hne with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

/-- `D` is an orientation of a simple graph `T` if `D.Adj u v ∨ D.Adj v u ↔ T.Adj u v`
and `D` has no bidirectional arcs. -/
def IsOrientation (D : Digraph V) (T : SimpleGraph V) : Prop :=
  D.IsOriented ∧ ∀ u v, T.Adj u v ↔ D.Adj u v ∨ D.Adj v u

/-- Reversing all arcs of a digraph. -/
def reverse (D : Digraph V) : Digraph V where
  Adj u v := D.Adj v u
  loopless v := D.loopless v

instance instDecidableRelReverse (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel D.reverse.Adj :=
  fun u v => inferInstanceAs (Decidable (D.Adj v u))

lemma reverse_reverse (D : Digraph V) : D.reverse.reverse = D := by
  cases D; rfl

lemma IsTournament.reverse {G : Digraph W} (hG : G.IsTournament) : G.reverse.IsTournament := by
  intro u v hne
  rcases hG u v hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

lemma IsOrientation.reverse {D : Digraph V} {T : SimpleGraph V} (h : D.IsOrientation T) :
    D.reverse.IsOrientation T := by
  refine ⟨fun u v h1 h2 => h.1 v u h1 h2, fun u v => ?_⟩
  rw [h.2 u v, or_comm]
  rfl

/-- A digraph homomorphism `f : D → G` maps arcs to arcs. -/
def IsHom (D : Digraph V) (G : Digraph W) (f : V → W) : Prop :=
  ∀ u v, D.Adj u v → G.Adj (f u) (f v)

/-- The finite set of arcs of `D`. -/
def arcFinset [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Finset (V × V) :=
  Finset.univ.filter (fun p => D.Adj p.1 p.2)

/-- Number of arcs of `D`. -/
def arcCount [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : ℕ :=
  (D.arcFinset).card

@[simp]
lemma mem_arcFinset [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (p : V × V) :
    p ∈ D.arcFinset ↔ D.Adj p.1 p.2 := by
  simp [arcFinset]

lemma arcCount_reverse [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    D.reverse.arcCount = D.arcCount := by
  unfold arcCount
  refine Finset.card_bij (fun (p : V × V) _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; rw [mem_arcFinset] at hp ⊢; exact hp
  · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩; rw [mem_arcFinset] at hp ⊢; exact hp

/-- If `D` is an orientation of `T`, the number of arcs of `D` equals the number of edges of `T`. -/
lemma IsOrientation.arcCount_eq_edgeFinset_card [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {T : SimpleGraph V} [DecidableRel T.Adj]
    (h : D.IsOrientation T) :
    D.arcCount = T.edgeFinset.card := by
  unfold arcCount
  refine Finset.card_bij (fun (p : V × V) _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_arcFinset] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (h.2 p.1 p.2).mpr (Or.inl hp)
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_arcFinset] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (h.1 p₁.1 p₁.2 hp₁ (h1 ▸ h2 ▸ hp₂))
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases (h.2 u v).mp he with huv | hvu
      · exact ⟨(u, v), by rw [mem_arcFinset]; exact huv, rfl⟩
      · exact ⟨(v, u), by rw [mem_arcFinset]; exact hvu, Sym2.eq_swap⟩

/-- The finite set of all homomorphisms `D → G`. -/
def homFinset [Fintype V] [DecidableEq V] [Fintype W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj] :
    Finset (V → W) :=
  Finset.univ.filter (fun f => ∀ u v, D.Adj u v → G.Adj (f u) (f v))

/-- The number of homomorphisms from `D` to `G`. -/
def homCount [Fintype V] [DecidableEq V] [Fintype W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj] : ℕ :=
  (D.homFinset G).card

/-- The homomorphism density `t_D(G) = hom(D, G) / |W|^{|V|}`. -/
noncomputable def homDensity [Fintype V] [DecidableEq V] [Fintype W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj] : ℝ :=
  (D.homCount G : ℝ) / ((Fintype.card W : ℝ) ^ (Fintype.card V))

@[simp]
lemma mem_homFinset [Fintype V] [DecidableEq V] [Fintype W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj] (f : V → W) :
    f ∈ D.homFinset G ↔ D.IsHom G f := by
  simp [homFinset, IsHom]

lemma homCount_reverse [Fintype V] [DecidableEq V] [Fintype W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj] :
    D.reverse.homCount G.reverse = D.homCount G := by
  unfold homCount
  congr 1
  ext f
  rw [mem_homFinset, mem_homFinset]
  constructor
  · intro h u v huv; exact h v u huv
  · intro h u v huv; exact h v u huv

lemma homCount_reverse_left [Fintype V] [DecidableEq V] [Fintype W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj] :
    D.reverse.homCount G = D.homCount G.reverse := by
  unfold homCount
  congr 1
  ext f
  rw [mem_homFinset, mem_homFinset]
  constructor
  · intro h u v huv; exact h v u huv
  · intro h u v huv; exact h v u huv

lemma homDensity_reverse [Fintype V] [DecidableEq V] [Fintype W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj] :
    D.reverse.homDensity G.reverse = D.homDensity G := by
  unfold homDensity
  rw [homCount_reverse]

lemma homDensity_reverse_left [Fintype V] [DecidableEq V] [Fintype W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj] :
    D.reverse.homDensity G = D.homDensity G.reverse := by
  unfold homDensity
  rw [homCount_reverse_left]

/-- An oriented graph `D` is Tournament Anti-Sidorenko (TAS) if for every finite nonempty
tournament `G`, `t_D(G) ≤ (1/2)^{e(D)}`. -/
def IsTAS [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj],
    G.IsTournament → D.homDensity G ≤ (1 / 2 : ℝ) ^ D.arcCount

/-- Universe-polymorphic form of `IsTAS`. -/
lemma IsTAS.homDensity_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsTAS)
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) :
    D.homDensity G ≤ (1 / 2 : ℝ) ^ D.arcCount := by
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let G' : Digraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => G.Adj (e i) (e j)
      loopless := fun i => G.loopless (e i) }
  let _ : DecidableRel G'.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (e i) (e j)))
  have : Nonempty (Fin (Fintype.card W)) := ⟨e.symm (Classical.arbitrary W)⟩
  have hG' : G'.IsTournament := fun i j hij => hG (e i) (e j) (fun h => hij (e.injective h))
  have hcard : D.homCount G = D.homCount G' := by
    unfold homCount
    refine Finset.card_bij (fun f _ => fun v => e.symm (f v)) ?_ ?_ ?_
    · intro f hf
      rw [mem_homFinset] at hf ⊢
      intro u v huv
      change G.Adj (e (e.symm (f u))) (e (e.symm (f v)))
      simp [hf u v huv]
    · intro f₁ _ f₂ _ h
      funext v
      exact e.symm.injective (congrFun h v)
    · intro g hg
      rw [mem_homFinset] at hg
      refine ⟨fun v => e (g v), ?_, by funext v; simp⟩
      rw [mem_homFinset]
      exact hg
  have hdens : D.homDensity G = D.homDensity G' := by
    unfold homDensity
    rw [hcard, Fintype.card_fin]
  rw [hdens]
  exact hD G' hG'

lemma IsTAS.homCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsTAS)
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) :
    (D.homCount G : ℝ) ≤ (1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ Fintype.card V := by
  have h := hD.homDensity_le G hG
  unfold homDensity at h
  have hpos : (0 : ℝ) < (Fintype.card W : ℝ) ^ Fintype.card V :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  exact (div_le_iff₀ hpos).mp h

lemma isTAS_iff_homCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] :
    D.IsTAS ↔
    ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (G : Digraph W) [DecidableRel G.Adj],
      G.IsTournament →
      (D.homCount G : ℝ) ≤ (1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ Fintype.card V := by
  constructor
  · intro hD W _ _ _ G _ hG
    exact hD.homCount_le G hG
  · intro h W _ _ _ G _ hG
    unfold homDensity
    have hpos : (0 : ℝ) < (Fintype.card W : ℝ) ^ Fintype.card V :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
    exact (div_le_iff₀ hpos).mpr (h G hG)

lemma isTAS_reverse_iff [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] :
    D.reverse.IsTAS ↔ D.IsTAS := by
  constructor
  · intro h W _ _ _ G _ hG
    have h1 := h G.reverse hG.reverse
    rw [homDensity_reverse, arcCount_reverse] at h1
    exact h1
  · intro h W _ _ _ G _ hG
    rw [homDensity_reverse_left, arcCount_reverse]
    exact h G.reverse hG.reverse

/-- Relabeling a digraph along an equivalence preserves `homCount`, `arcCount`, and `IsTAS`. -/
def comap (D : Digraph V) (e : U ≃ V) : Digraph U where
  Adj u₁ u₂ := D.Adj (e u₁) (e u₂)
  loopless u := D.loopless (e u)

instance instDecidableRelComap (D : Digraph V) [DecidableRel D.Adj] (e : U ≃ V) :
    DecidableRel (D.comap e).Adj :=
  fun u₁ u₂ => inferInstanceAs (Decidable (D.Adj (e u₁) (e u₂)))

lemma arcCount_comap [Fintype V] [Fintype U] (D : Digraph V) [DecidableRel D.Adj] (e : U ≃ V) :
    (D.comap e).arcCount = D.arcCount := by
  unfold arcCount
  refine Finset.card_bij (fun (p : U × U) _ => (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp; rw [mem_arcFinset] at hp ⊢; exact hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro p hp
    rw [mem_arcFinset] at hp
    refine ⟨(e.symm p.1, e.symm p.2), ?_, by simp⟩
    rw [mem_arcFinset]
    change D.Adj (e (e.symm p.1)) (e (e.symm p.2))
    simpa using hp

lemma homCount_comap [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype W]
    (D : Digraph V) [DecidableRel D.Adj] (e : U ≃ V)
    (G : Digraph W) [DecidableRel G.Adj] :
    (D.comap e).homCount G = D.homCount G := by
  unfold homCount
  refine Finset.card_bij (fun f _ => fun v => f (e.symm v)) ?_ ?_ ?_
  · intro f hf
    rw [mem_homFinset] at hf ⊢
    intro u v huv
    exact hf (e.symm u) (e.symm v) (by change D.Adj (e (e.symm u)) (e (e.symm v)); simpa using huv)
  · intro f₁ _ f₂ _ h
    funext u
    have := congrFun h (e u)
    simpa using this
  · intro g hg
    rw [mem_homFinset] at hg
    refine ⟨fun u => g (e u), ?_, by funext v; simp⟩
    rw [mem_homFinset]
    intro u v huv
    exact hg (e u) (e v) huv

lemma isTAS_comap_iff [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (D : Digraph V) [DecidableRel D.Adj] (e : U ≃ V) :
    (D.comap e).IsTAS ↔ D.IsTAS := by
  have hc : Fintype.card U = Fintype.card V := Fintype.card_congr e
  simp only [IsTAS, homDensity, homCount_comap, arcCount_comap, hc]

/-- Vertex-disjoint union of two digraphs on `V₁ ⊕ V₂`. -/
def disjointUnion {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂) : Digraph (V₁ ⊕ V₂) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => D₁.Adj u v
    | Sum.inr u, Sum.inr v => D₂.Adj u v
    | _, _ => False
  loopless x := by cases x with
    | inl u => exact D₁.loopless u
    | inr u => exact D₂.loopless u

instance instDecidableRelDisjointUnion {V₁ V₂ : Type*} (D₁ : Digraph V₁) [DecidableRel D₁.Adj]
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] :
    DecidableRel (disjointUnion D₁ D₂).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [disjointUnion] <;> infer_instance

lemma arcCount_disjointUnion {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (D₂ : Digraph V₂) [DecidableRel D₂.Adj] :
    (disjointUnion D₁ D₂).arcCount = D₁.arcCount + D₂.arcCount := by
  let emb₁ : (V₁ × V₁) ↪ ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) :=
    ⟨fun p => (Sum.inl p.1, Sum.inl p.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2⟩
  let emb₂ : (V₂ × V₂) ↪ ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) :=
    ⟨fun p => (Sum.inr p.1, Sum.inr p.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2⟩
  have hdisj : Disjoint (D₁.arcFinset.map emb₁) (D₂.arcFinset.map emb₂) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, h⟩
    cases h
  have heq : (disjointUnion D₁ D₂).arcFinset =
      D₁.arcFinset.map emb₁ ∪ D₂.arcFinset.map emb₂ := by
    ext ⟨x, y⟩
    rw [mem_arcFinset, mem_union, mem_map, mem_map]
    cases x <;> cases y
    · constructor
      · intro h; exact Or.inl ⟨(_, _), by rw [mem_arcFinset]; exact h, rfl⟩
      · rintro (⟨⟨a, b⟩, hab, heq⟩ | ⟨⟨a, b⟩, _, heq⟩)
        · rw [mem_arcFinset] at hab
          change (Sum.inl a, Sum.inl b) = _ at heq
          cases heq; exact hab
        · change (Sum.inr a, Sum.inr b) = _ at heq
          cases heq
    · constructor
      · intro h; exact False.elim h
      · rintro (⟨⟨a, b⟩, _, heq⟩ | ⟨⟨a, b⟩, _, heq⟩)
        · change (Sum.inl a, Sum.inl b) = _ at heq; cases heq
        · change (Sum.inr a, Sum.inr b) = _ at heq; cases heq
    · constructor
      · intro h; exact False.elim h
      · rintro (⟨⟨a, b⟩, _, heq⟩ | ⟨⟨a, b⟩, _, heq⟩)
        · change (Sum.inl a, Sum.inl b) = _ at heq; cases heq
        · change (Sum.inr a, Sum.inr b) = _ at heq; cases heq
    · constructor
      · intro h; exact Or.inr ⟨(_, _), by rw [mem_arcFinset]; exact h, rfl⟩
      · rintro (⟨⟨a, b⟩, _, heq⟩ | ⟨⟨a, b⟩, hab, heq⟩)
        · change (Sum.inl a, Sum.inl b) = _ at heq; cases heq
        · rw [mem_arcFinset] at hab
          change (Sum.inr a, Sum.inr b) = _ at heq
          cases heq; exact hab
  unfold arcCount
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

lemma homCount_disjointUnion {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype W]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (D₂ : Digraph V₂) [DecidableRel D₂.Adj]
    (G : Digraph W) [DecidableRel G.Adj] :
    (disjointUnion D₁ D₂).homCount G = D₁.homCount G * D₂.homCount G := by
  unfold homCount
  rw [← Finset.card_product]
  refine Finset.card_bij (fun f _ => (fun v => f (Sum.inl v), fun v => f (Sum.inr v))) ?_ ?_ ?_
  · intro f hf
    rw [mem_homFinset] at hf
    rw [mem_product, mem_homFinset, mem_homFinset]
    exact ⟨fun u v huv => hf (Sum.inl u) (Sum.inl v) huv,
           fun u v huv => hf (Sum.inr u) (Sum.inr v) huv⟩
  · intro f₁ _ f₂ _ h
    funext x
    cases x with
    | inl u => exact congrFun (congrArg Prod.fst h) u
    | inr u => exact congrFun (congrArg Prod.snd h) u
  · intro p hp
    rw [mem_product, mem_homFinset, mem_homFinset] at hp
    refine ⟨Sum.elim p.1 p.2, ?_, ?_⟩
    · rw [mem_homFinset]
      intro x y hxy
      cases x <;> cases y
      · exact hp.1 _ _ hxy
      · exact False.elim hxy
      · exact False.elim hxy
      · exact hp.2 _ _ hxy
    · ext <;> rfl

lemma homDensity_disjointUnion {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype W]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (D₂ : Digraph V₂) [DecidableRel D₂.Adj]
    (G : Digraph W) [DecidableRel G.Adj] :
    (disjointUnion D₁ D₂).homDensity G = D₁.homDensity G * D₂.homDensity G := by
  unfold homDensity
  rw [homCount_disjointUnion, Fintype.card_sum, pow_add, Nat.cast_mul, div_mul_div_comm]

lemma isTAS_disjointUnion {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {D₁ : Digraph V₁} [DecidableRel D₁.Adj] {D₂ : Digraph V₂} [DecidableRel D₂.Adj]
    (h₁ : D₁.IsTAS) (h₂ : D₂.IsTAS) :
    (disjointUnion D₁ D₂).IsTAS := by
  intro W _ _ _ G _ hG
  rw [homDensity_disjointUnion, arcCount_disjointUnion, pow_add]
  exact mul_le_mul (h₁ G hG) (h₂ G hG) (by unfold homDensity; positivity) (by positivity)

/-- Homomorphisms from `D` to `G` with `v` pinned to `t`. -/
def homCountPin [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj]
    (v : V) (t : W) : ℕ :=
  ((D.homFinset G).filter (fun f => f v = t)).card

/-- A digraph `D` is strongly TAS at a single root vertex `v` if for every finite nonempty
tournament `G` and every `t ∈ W`, `hom_{v ↦ t}(D, G) ≤ 2^{-e(D)} |W|^{|V| - 1}`. -/
def IsStronglyTASAt [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj],
    G.IsTournament → ∀ t : W,
      (D.homCountPin G v t : ℝ) ≤
        (1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V - 1)

lemma sum_homCountPin [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj] (v : V) :
    ∑ t : W, D.homCountPin G v t = D.homCount G := by
  unfold homCountPin homCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext f
    simp
  · intro t₁ _ t₂ _ hne
    change Disjoint ((D.homFinset G).filter (fun f => f v = t₁))
      ((D.homFinset G).filter (fun f => f v = t₂))
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [mem_filter] at hf₁ hf₂
    exact hne (hf₁.2.symm.trans hf₂.2)

/-- Universe-polymorphic form of `IsStronglyTASAt`. -/
lemma IsStronglyTASAt.homCountPin_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {v : V} (hD : D.IsStronglyTASAt v)
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) (t : W) :
    (D.homCountPin G v t : ℝ) ≤
      (1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V - 1) := by
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let G' : Digraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => G.Adj (e i) (e j)
      loopless := fun i => G.loopless (e i) }
  let _ : DecidableRel G'.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (e i) (e j)))
  have : Nonempty (Fin (Fintype.card W)) := ⟨e.symm t⟩
  have hG' : G'.IsTournament := fun i j hij => hG (e i) (e j) (fun h => hij (e.injective h))
  have hcard : D.homCountPin G v t = D.homCountPin G' v (e.symm t) := by
    unfold homCountPin
    refine Finset.card_bij (fun f _ => fun x => e.symm (f x)) ?_ ?_ ?_
    · intro f hf
      rw [mem_filter, mem_homFinset] at hf ⊢
      refine ⟨fun u w huw => ?_, by simp [hf.2]⟩
      change G.Adj (e (e.symm (f u))) (e (e.symm (f w)))
      simp [hf.1 u w huw]
    · intro f₁ _ f₂ _ h
      funext x
      exact e.symm.injective (congrFun h x)
    · intro g hg
      rw [mem_filter, mem_homFinset] at hg
      refine ⟨fun x => e (g x), ?_, by funext x; simp⟩
      rw [mem_filter, mem_homFinset]
      exact ⟨fun u w huw => hg.1 u w huw, by simp [hg.2]⟩
  have hbound := hD G' hG' (e.symm t)
  rw [Fintype.card_fin] at hbound
  rw [hcard]
  exact hbound

/-- Strongly TAS at a root `v` implies TAS. -/
lemma IsStronglyTASAt.isTAS [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {v : V} (hD : D.IsStronglyTASAt v) :
    D.IsTAS := by
  rw [isTAS_iff_homCount_le]
  intro W _ _ _ G _ hG
  rw [← sum_homCountPin D G v, Nat.cast_sum]
  calc
    ∑ t : W, (D.homCountPin G v t : ℝ)
        ≤ ∑ _t : W, ((1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V - 1)) :=
      Finset.sum_le_sum fun t _ => hD G hG t
    _ = (Fintype.card W : ℝ) *
        ((1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V - 1)) := by
      simp
    _ = (1 / 2 : ℝ) ^ D.arcCount *
        ((Fintype.card W : ℝ) * (Fintype.card W : ℝ) ^ (Fintype.card V - 1)) := by
      ring
    _ = (1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ Fintype.card V := by
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      rw [← pow_succ', Nat.sub_add_cancel hpos]

end Digraph
end TasTrees
