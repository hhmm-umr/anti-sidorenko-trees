import TasTrees.Components

/-!
# Direct Real-Weighted Entropy Sandwich Theorem, Gluing, Slack Conservation & Zero-Coverage Obstruction

Core theorems formalized in this module:
1. `sandwich_slack_conservation`: exact identity
   `∑ x, vertCov S x = ∑ e ∈ D.arcFinset, edgeCov S e.1 e.2 + S.unattWeight`.
2. `sandwich_entropy_identity` & `sandwich_entropy_bound`.
3. `IsValidSandwich.isTAS`: **Direct Real-Weighted Entropy Sandwich Theorem** (with automatic
   `P₂`–`P₁,₁` pairing across all 17 building blocks in `CompKind`).
4. `IsValidSandwich.isStronglyTASAt_of_vertCov_zero`: **Zero-Coverage = Strongly-TAS Theorem**.
5. `Sandwich.glueAt` & `isTAS_of_glued_sandwiches`: **Sandwich Gluing Theorem**
   (`cov(r₁) + cov(r₂) ≤ 1 → (glueAt D₁ r₁ D₂ r₂).IsTAS`).
-/

open Finset

namespace TasTrees
open Entropy
namespace Digraph

/-! ### Sandwich terms and coverage functionals -/

/-- An unattached weighted component `(C, ψ, w)` mapping `C = kind.digraph` homomorphically into `D`. -/
structure UnattTerm {V : Type*} (D : Digraph V) where
  kind : CompKind
  ψ : Fin kind.verts → V
  hψ : kind.digraph.IsHom D ψ
  w : ℝ
  hw : 0 ≤ w

/-- An attached isomorphic pair `(C, r, h, ψ_in, ψ_out, w)` attached at vertex `h` of `D`,
with `D.Adj (ψ_in r) h` and `D.Adj h (ψ_out r)`. -/
structure PairTerm {V : Type*} (D : Digraph V) where
  kind : CompKind
  r : Fin kind.verts
  h : V
  ψ_in : Fin kind.verts → V
  ψ_out : Fin kind.verts → V
  hψ_in : kind.digraph.IsHom D ψ_in
  hψ_out : kind.digraph.IsHom D ψ_out
  hatt_in : D.Adj (ψ_in r) h
  hatt_out : D.Adj h (ψ_out r)
  w : ℝ
  hw : 0 ≤ w

/-- A real-weighted sandwich on a digraph `D`. -/
structure Sandwich {V : Type*} (D : Digraph V) where
  unatt : List (UnattTerm D)
  pairs : List (PairTerm D)

section Counts

variable {V : Type*} [DecidableEq V] {D : Digraph V}

def UnattTerm.edgeCount (t : UnattTerm D) (u v : V) : ℕ :=
  (t.kind.digraph.arcFinset.filter (fun e => t.ψ e.1 = u ∧ t.ψ e.2 = v)).card

def UnattTerm.vertCount (t : UnattTerm D) (x : V) : ℕ :=
  (Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ a = x)).card

def PairTerm.edgeCount (t : PairTerm D) (u v : V) : ℕ :=
  (t.kind.digraph.arcFinset.filter (fun e => t.ψ_in e.1 = u ∧ t.ψ_in e.2 = v)).card +
  (t.kind.digraph.arcFinset.filter (fun e => t.ψ_out e.1 = u ∧ t.ψ_out e.2 = v)).card +
  (if t.ψ_in t.r = u ∧ t.h = v then 1 else 0) +
  (if t.h = u ∧ t.ψ_out t.r = v then 1 else 0)

def PairTerm.vertCount (t : PairTerm D) (x : V) : ℕ :=
  (Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_in a = x)).card +
  (Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_out a = x)).card

def Sandwich.edgeCov (S : Sandwich D) (u v : V) : ℝ :=
  (S.unatt.map (fun t => t.w * (t.edgeCount u v : ℝ))).sum +
  (S.pairs.map (fun t => t.w * (t.edgeCount u v : ℝ))).sum

def Sandwich.vertCov (S : Sandwich D) (x : V) : ℝ :=
  (S.unatt.map (fun t => t.w * (t.vertCount x : ℝ))).sum +
  (S.pairs.map (fun t => t.w * (t.vertCount x : ℝ))).sum

def Sandwich.kindWeight (S : Sandwich D) (k : CompKind) : ℝ :=
  (S.unatt.map (fun t => if t.kind = k then t.w else 0)).sum +
  (S.pairs.map (fun t => if t.kind = k then 2 * t.w else 0)).sum

def Sandwich.unattWeight (S : Sandwich D) : ℝ :=
  (S.unatt.map (fun t => t.w)).sum

def Sandwich.p11Balanced (S : Sandwich D) : Prop :=
  S.kindWeight .P11_snk + S.kindWeight .P11_src ≤ S.kindWeight .P2

omit [DecidableEq V] in
lemma Sandwich.kindWeight_nonneg (S : Sandwich D) (k : CompKind) : 0 ≤ S.kindWeight k := by
  unfold kindWeight
  refine add_nonneg (List.sum_nonneg ?_) (List.sum_nonneg ?_)
  · intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨t, _, rfl⟩
    split_ifs <;> [exact t.hw; exact le_rfl]
  · intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨t, _, rfl⟩
    split_ifs <;> [linarith [t.hw]; exact le_rfl]

lemma Sandwich.vertCov_nonneg (S : Sandwich D) (x : V) : 0 ≤ S.vertCov x := by
  unfold vertCov
  refine add_nonneg (List.sum_nonneg ?_) (List.sum_nonneg ?_)
  · intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨t, _, rfl⟩
    exact mul_nonneg t.hw (Nat.cast_nonneg _)
  · intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨t, _, rfl⟩
    exact mul_nonneg t.hw (Nat.cast_nonneg _)

/-- A valid sandwich on `D`: covers every arc to weight `1`, every vertex to weight `≤ 1`,
and balances `P11_snk + P11_src ≤ P2`. -/
structure IsValidSandwich [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (S : Sandwich D) : Prop where
  edge_eq_one : ∀ e ∈ D.arcFinset, S.edgeCov e.1 e.2 = 1
  vert_le_one : ∀ x : V, S.vertCov x ≤ 1
  p11_bal : S.p11Balanced

end Counts

/-! ### Algebraic operations: empty, add, scale, map, reverse -/

private lemma list_sum_map_mul {α : Type*} (c : ℝ) (l : List α) (f : α → ℝ) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons a tl ih => simp [ih, mul_add]

private lemma list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with | nil => simp | cons a tl ih => simp [ih]; ring

private lemma sum_list_map_swap {α β : Type*} (s : Finset α) (l : List β) (f : β → α → ℝ) :
    ∑ a ∈ s, (l.map (fun b => f b a)).sum = (l.map (fun b => ∑ a ∈ s, f b a)).sum := by
  induction l with | nil => simp | cons b tl ih => simp [Finset.sum_add_distrib, ih]

section Ops

def Sandwich.empty {V : Type*} (D : Digraph V) : Sandwich D := ⟨[], []⟩

def Sandwich.add {V : Type*} {D : Digraph V} (S₁ S₂ : Sandwich D) : Sandwich D :=
  ⟨S₁.unatt ++ S₂.unatt, S₁.pairs ++ S₂.pairs⟩

def Sandwich.scale {V : Type*} {D : Digraph V} (c : ℝ) (hc : 0 ≤ c) (S : Sandwich D) : Sandwich D where
  unatt := S.unatt.map fun t => ⟨t.kind, t.ψ, t.hψ, c * t.w, mul_nonneg hc t.hw⟩
  pairs := S.pairs.map fun t =>
    ⟨t.kind, t.r, t.h, t.ψ_in, t.ψ_out, t.hψ_in, t.hψ_out, t.hatt_in, t.hatt_out,
     c * t.w, mul_nonneg hc t.hw⟩

def Sandwich.map {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : V₁ → V₂) (hφ : D₁.IsHom D₂ φ) (S : Sandwich D₁) : Sandwich D₂ where
  unatt := S.unatt.map fun t =>
    ⟨t.kind, φ ∘ t.ψ, fun a b hab => hφ _ _ (t.hψ a b hab), t.w, t.hw⟩
  pairs := S.pairs.map fun t =>
    ⟨t.kind, t.r, φ t.h, φ ∘ t.ψ_in, φ ∘ t.ψ_out,
     fun a b hab => hφ _ _ (t.hψ_in a b hab),
     fun a b hab => hφ _ _ (t.hψ_out a b hab),
     hφ _ _ t.hatt_in, hφ _ _ t.hatt_out, t.w, t.hw⟩

def Sandwich.reverse {V : Type*} {D : Digraph V} (S : Sandwich D) : Sandwich D.reverse where
  unatt := S.unatt.map fun t =>
    ⟨t.kind.rev, t.ψ ∘ t.kind.revPerm,
     fun a b hab => t.hψ _ _ ((t.kind.adj_rev_iff a b).mp hab), t.w, t.hw⟩
  pairs := S.pairs.map fun t =>
    ⟨t.kind.rev, t.kind.revPerm.symm t.r, t.h,
     t.ψ_out ∘ t.kind.revPerm, t.ψ_in ∘ t.kind.revPerm,
     fun a b hab => t.hψ_out _ _ ((t.kind.adj_rev_iff a b).mp hab),
     fun a b hab => t.hψ_in _ _ ((t.kind.adj_rev_iff a b).mp hab),
     by change D.Adj t.h (t.ψ_out (t.kind.revPerm (t.kind.revPerm.symm t.r)))
        rw [Equiv.apply_symm_apply]; exact t.hatt_out,
     by change D.Adj (t.ψ_in (t.kind.revPerm (t.kind.revPerm.symm t.r))) t.h
        rw [Equiv.apply_symm_apply]; exact t.hatt_in,
     t.w, t.hw⟩

lemma Sandwich.edgeCov_add {V : Type*} [DecidableEq V] {D : Digraph V}
    (S₁ S₂ : Sandwich D) (u v : V) :
    (S₁.add S₂).edgeCov u v = S₁.edgeCov u v + S₂.edgeCov u v := by
  simp only [Sandwich.add, Sandwich.edgeCov, List.map_append, List.sum_append]; ring

lemma Sandwich.vertCov_add {V : Type*} [DecidableEq V] {D : Digraph V}
    (S₁ S₂ : Sandwich D) (x : V) :
    (S₁.add S₂).vertCov x = S₁.vertCov x + S₂.vertCov x := by
  simp only [Sandwich.add, Sandwich.vertCov, List.map_append, List.sum_append]; ring

lemma Sandwich.kindWeight_add {V : Type*} {D : Digraph V}
    (S₁ S₂ : Sandwich D) (k : CompKind) :
    (S₁.add S₂).kindWeight k = S₁.kindWeight k + S₂.kindWeight k := by
  simp only [Sandwich.add, Sandwich.kindWeight, List.map_append, List.sum_append]; ring

lemma Sandwich.p11Balanced_add {V : Type*} {D : Digraph V}
    {S₁ S₂ : Sandwich D} (h₁ : S₁.p11Balanced) (h₂ : S₂.p11Balanced) :
    (S₁.add S₂).p11Balanced := by
  unfold p11Balanced at h₁ h₂ ⊢
  rw [kindWeight_add, kindWeight_add, kindWeight_add]; linarith

lemma Sandwich.edgeCov_scale {V : Type*} [DecidableEq V] {D : Digraph V}
    (c : ℝ) (hc : 0 ≤ c) (S : Sandwich D) (u v : V) :
    (S.scale c hc).edgeCov u v = c * S.edgeCov u v := by
  unfold Sandwich.scale Sandwich.edgeCov
  rw [List.map_map, List.map_map]
  have hf1 : ((fun t : UnattTerm D => t.w * (t.edgeCount u v : ℝ)) ∘
      (fun t : UnattTerm D => ⟨t.kind, t.ψ, t.hψ, c * t.w, mul_nonneg hc t.hw⟩)) =
      (fun t : UnattTerm D => c * (t.w * (t.edgeCount u v : ℝ))) := by
    funext t; dsimp [UnattTerm.edgeCount]; ring
  have hf2 : ((fun t : PairTerm D => t.w * (t.edgeCount u v : ℝ)) ∘
      (fun t : PairTerm D => ⟨t.kind, t.r, t.h, t.ψ_in, t.ψ_out, t.hψ_in, t.hψ_out,
        t.hatt_in, t.hatt_out, c * t.w, mul_nonneg hc t.hw⟩)) =
      (fun t : PairTerm D => c * (t.w * (t.edgeCount u v : ℝ))) := by
    funext t; dsimp [PairTerm.edgeCount]; ring
  rw [hf1, hf2, list_sum_map_mul, list_sum_map_mul, ← mul_add]

lemma Sandwich.vertCov_scale {V : Type*} [DecidableEq V] {D : Digraph V}
    (c : ℝ) (hc : 0 ≤ c) (S : Sandwich D) (x : V) :
    (S.scale c hc).vertCov x = c * S.vertCov x := by
  unfold Sandwich.scale Sandwich.vertCov
  rw [List.map_map, List.map_map]
  have hf1 : ((fun t : UnattTerm D => t.w * (t.vertCount x : ℝ)) ∘
      (fun t : UnattTerm D => ⟨t.kind, t.ψ, t.hψ, c * t.w, mul_nonneg hc t.hw⟩)) =
      (fun t : UnattTerm D => c * (t.w * (t.vertCount x : ℝ))) := by
    funext t; dsimp [UnattTerm.vertCount]; ring
  have hf2 : ((fun t : PairTerm D => t.w * (t.vertCount x : ℝ)) ∘
      (fun t : PairTerm D => ⟨t.kind, t.r, t.h, t.ψ_in, t.ψ_out, t.hψ_in, t.hψ_out,
        t.hatt_in, t.hatt_out, c * t.w, mul_nonneg hc t.hw⟩)) =
      (fun t : PairTerm D => c * (t.w * (t.vertCount x : ℝ))) := by
    funext t; dsimp [PairTerm.vertCount]; ring
  rw [hf1, hf2, list_sum_map_mul, list_sum_map_mul, ← mul_add]

lemma Sandwich.kindWeight_scale {V : Type*} {D : Digraph V}
    (c : ℝ) (hc : 0 ≤ c) (S : Sandwich D) (k : CompKind) :
    (S.scale c hc).kindWeight k = c * S.kindWeight k := by
  unfold Sandwich.scale Sandwich.kindWeight
  rw [List.map_map, List.map_map]
  have hf1 : ((fun t : UnattTerm D => if t.kind = k then t.w else 0) ∘
      (fun t : UnattTerm D => ⟨t.kind, t.ψ, t.hψ, c * t.w, mul_nonneg hc t.hw⟩)) =
      (fun t : UnattTerm D => c * (if t.kind = k then t.w else 0)) := by
    funext t; dsimp; split_ifs <;> ring
  have hf2 : ((fun t : PairTerm D => if t.kind = k then 2 * t.w else 0) ∘
      (fun t : PairTerm D => ⟨t.kind, t.r, t.h, t.ψ_in, t.ψ_out, t.hψ_in, t.hψ_out,
        t.hatt_in, t.hatt_out, c * t.w, mul_nonneg hc t.hw⟩)) =
      (fun t : PairTerm D => c * (if t.kind = k then 2 * t.w else 0)) := by
    funext t; dsimp; split_ifs <;> ring
  rw [hf1, hf2, list_sum_map_mul, list_sum_map_mul, ← mul_add]

lemma Sandwich.kindWeight_map {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : V₁ → V₂) (hφ : D₁.IsHom D₂ φ) (S : Sandwich D₁) (k : CompKind) :
    (S.map φ hφ).kindWeight k = S.kindWeight k := by
  unfold Sandwich.map Sandwich.kindWeight
  simp [List.map_map, Function.comp_def]

lemma Sandwich.edgeCov_map_apply {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : V₁ → V₂) (hφ : D₁.IsHom D₂ φ) (hinj : Function.Injective φ)
    (S : Sandwich D₁) (u v : V₁) :
    (S.map φ hφ).edgeCov (φ u) (φ v) = S.edgeCov u v := by
  unfold Sandwich.map Sandwich.edgeCov
  rw [List.map_map, List.map_map]
  congr 1
  · congr 1; apply List.map_congr_left; intro t _
    dsimp only [Function.comp_def, UnattTerm.edgeCount]
    have h0 : t.kind.digraph.arcFinset.filter (fun e => φ (t.ψ e.1) = φ u ∧ φ (t.ψ e.2) = φ v) =
        t.kind.digraph.arcFinset.filter (fun e => t.ψ e.1 = u ∧ t.ψ e.2 = v) := by
      ext e; simp only [mem_filter, hinj.eq_iff]
    rw [h0]
  · congr 1; apply List.map_congr_left; intro t _
    dsimp only [Function.comp_def, PairTerm.edgeCount]
    have h1 : t.kind.digraph.arcFinset.filter (fun e => φ (t.ψ_in e.1) = φ u ∧ φ (t.ψ_in e.2) = φ v) =
        t.kind.digraph.arcFinset.filter (fun e => t.ψ_in e.1 = u ∧ t.ψ_in e.2 = v) := by
      ext e; simp only [mem_filter, hinj.eq_iff]
    have h2 : t.kind.digraph.arcFinset.filter (fun e => φ (t.ψ_out e.1) = φ u ∧ φ (t.ψ_out e.2) = φ v) =
        t.kind.digraph.arcFinset.filter (fun e => t.ψ_out e.1 = u ∧ t.ψ_out e.2 = v) := by
      ext e; simp only [mem_filter, hinj.eq_iff]
    rw [h1, h2]; simp only [hinj.eq_iff]

lemma Sandwich.edgeCov_map_eq_zero {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : V₁ → V₂) (hφ : D₁.IsHom D₂ φ) (_hinj : Function.Injective φ)
    (S : Sandwich D₁) {u v : V₂} (hno : ¬ ∃ u₁ v₁, φ u₁ = u ∧ φ v₁ = v) :
    (S.map φ hφ).edgeCov u v = 0 := by
  unfold Sandwich.map Sandwich.edgeCov
  rw [List.map_map, List.map_map]
  have hzero1 : (S.unatt.map ((fun t : UnattTerm D₂ => t.w * (t.edgeCount u v : ℝ)) ∘
      fun t => ⟨t.kind, φ ∘ t.ψ, fun a b hab => hφ _ _ (t.hψ a b hab), t.w, t.hw⟩)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    rw [List.mem_map] at hx; rcases hx with ⟨t, _, rfl⟩
    dsimp only [Function.comp_def, UnattTerm.edgeCount]
    have he : t.kind.digraph.arcFinset.filter (fun e => φ (t.ψ e.1) = u ∧ φ (t.ψ e.2) = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _ ⟨h1, h2⟩; exact hno ⟨t.ψ e.1, t.ψ e.2, h1, h2⟩
    rw [he, Finset.card_empty, Nat.cast_zero, mul_zero]
  have hzero2 : (S.pairs.map ((fun t : PairTerm D₂ => t.w * (t.edgeCount u v : ℝ)) ∘
      fun t => ⟨t.kind, t.r, φ t.h, φ ∘ t.ψ_in, φ ∘ t.ψ_out,
        fun a b hab => hφ _ _ (t.hψ_in a b hab), fun a b hab => hφ _ _ (t.hψ_out a b hab),
        hφ _ _ t.hatt_in, hφ _ _ t.hatt_out, t.w, t.hw⟩)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    rw [List.mem_map] at hx; rcases hx with ⟨t, _, rfl⟩
    dsimp only [Function.comp_def, PairTerm.edgeCount]
    have he1 : t.kind.digraph.arcFinset.filter (fun e => φ (t.ψ_in e.1) = u ∧ φ (t.ψ_in e.2) = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _ ⟨h1, h2⟩; exact hno ⟨t.ψ_in e.1, t.ψ_in e.2, h1, h2⟩
    have he2 : t.kind.digraph.arcFinset.filter (fun e => φ (t.ψ_out e.1) = u ∧ φ (t.ψ_out e.2) = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _ ⟨h1, h2⟩; exact hno ⟨t.ψ_out e.1, t.ψ_out e.2, h1, h2⟩
    have h3 : ¬ (φ (t.ψ_in t.r) = u ∧ φ t.h = v) := fun ⟨a, b⟩ => hno ⟨t.ψ_in t.r, t.h, a, b⟩
    have h4 : ¬ (φ t.h = u ∧ φ (t.ψ_out t.r) = v) := fun ⟨a, b⟩ => hno ⟨t.h, t.ψ_out t.r, a, b⟩
    rw [he1, he2]; simp [h3, h4]
  rw [hzero1, hzero2, add_zero]

lemma Sandwich.vertCov_map_of_injective {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : V₁ → V₂) (hφ : D₁.IsHom D₂ φ) (hinj : Function.Injective φ)
    (S : Sandwich D₁) (x : V₂) :
    (S.map φ hφ).vertCov x =
      @dite _ (∃ x₁, φ x₁ = x) (Classical.propDecidable _)
        (fun h => S.vertCov (Classical.choose h)) (fun _ => 0) := by
  classical
  unfold Sandwich.map Sandwich.vertCov
  rw [List.map_map, List.map_map]
  split_ifs with h
  · have hx := Classical.choose_spec h
    let x₁ := Classical.choose h
    congr 1
    · congr 1; apply List.map_congr_left; intro t _
      dsimp only [Function.comp_def, UnattTerm.vertCount]
      have h0 : Finset.univ.filter (fun a : Fin t.kind.verts => φ (t.ψ a) = x) =
          Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ a = x₁) := by
        ext a; simp only [mem_filter, mem_univ, true_and]; rw [← hx, hinj.eq_iff]
      rw [h0]
    · congr 1; apply List.map_congr_left; intro t _
      dsimp only [Function.comp_def, PairTerm.vertCount]
      have h1 : Finset.univ.filter (fun a : Fin t.kind.verts => φ (t.ψ_in a) = x) =
          Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_in a = x₁) := by
        ext a; simp only [mem_filter, mem_univ, true_and]; rw [← hx, hinj.eq_iff]
      have h2 : Finset.univ.filter (fun a : Fin t.kind.verts => φ (t.ψ_out a) = x) =
          Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_out a = x₁) := by
        ext a; simp only [mem_filter, mem_univ, true_and]; rw [← hx, hinj.eq_iff]
      rw [h1, h2]
  · have hzero1 : (S.unatt.map ((fun t : UnattTerm D₂ => t.w * (t.vertCount x : ℝ)) ∘
        fun t => ⟨t.kind, φ ∘ t.ψ, fun a b hab => hφ _ _ (t.hψ a b hab), t.w, t.hw⟩)).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      rw [List.mem_map] at hy; rcases hy with ⟨t, _, rfl⟩
      dsimp only [Function.comp_def, UnattTerm.vertCount]
      have he : Finset.univ.filter (fun a : Fin t.kind.verts => φ (t.ψ a) = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro a _ ha; exact h ⟨t.ψ a, ha⟩
      rw [he, Finset.card_empty, Nat.cast_zero, mul_zero]
    have hzero2 : (S.pairs.map ((fun t : PairTerm D₂ => t.w * (t.vertCount x : ℝ)) ∘
        fun t => ⟨t.kind, t.r, φ t.h, φ ∘ t.ψ_in, φ ∘ t.ψ_out,
          fun a b hab => hφ _ _ (t.hψ_in a b hab), fun a b hab => hφ _ _ (t.hψ_out a b hab),
          hφ _ _ t.hatt_in, hφ _ _ t.hatt_out, t.w, t.hw⟩)).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      rw [List.mem_map] at hy; rcases hy with ⟨t, _, rfl⟩
      dsimp only [Function.comp_def, PairTerm.vertCount]
      have he1 : Finset.univ.filter (fun a : Fin t.kind.verts => φ (t.ψ_in a) = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro a _ ha; exact h ⟨t.ψ_in a, ha⟩
      have he2 : Finset.univ.filter (fun a : Fin t.kind.verts => φ (t.ψ_out a) = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro a _ ha; exact h ⟨t.ψ_out a, ha⟩
      rw [he1, he2]; simp
    rw [hzero1, hzero2, add_zero]

lemma Sandwich.vertCov_map_apply {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : V₁ → V₂) (hφ : D₁.IsHom D₂ φ) (hinj : Function.Injective φ)
    (S : Sandwich D₁) (x : V₁) :
    (S.map φ hφ).vertCov (φ x) = S.vertCov x := by
  rw [vertCov_map_of_injective φ hφ hinj]
  have h : ∃ x₁, φ x₁ = φ x := ⟨x, rfl⟩
  simp only [h, ↓reduceDIte, hinj (Classical.choose_spec h)]

lemma Sandwich.vertCov_map_eq_zero {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : V₁ → V₂) (hφ : D₁.IsHom D₂ φ) (hinj : Function.Injective φ)
    (S : Sandwich D₁) {x : V₂} (hno : ¬ ∃ x₁, φ x₁ = x) :
    (S.map φ hφ).vertCov x = 0 := by
  rw [vertCov_map_of_injective φ hφ hinj]; simp only [hno, ↓reduceDIte]

lemma Sandwich.edgeCov_reverse {V : Type*} [DecidableEq V] {D : Digraph V}
    (S : Sandwich D) (u v : V) :
    S.reverse.edgeCov u v = S.edgeCov v u := by
  unfold Sandwich.reverse Sandwich.edgeCov
  rw [List.map_map, List.map_map]
  have hbij : ∀ (k : CompKind) (ψ : Fin k.verts → V),
      (k.rev.digraph.arcFinset.filter (fun e => ψ (k.revPerm e.1) = u ∧ ψ (k.revPerm e.2) = v)).card =
      (k.digraph.arcFinset.filter (fun e => ψ e.1 = v ∧ ψ e.2 = u)).card := by
    intro k ψ
    refine Finset.card_bij (fun e _ => (k.revPerm e.2, k.revPerm e.1)) ?_ ?_ ?_
    · intro e he; simp only [mem_filter, mem_arcFinset] at he ⊢
      exact ⟨(k.adj_rev_iff e.1 e.2).mp he.1, he.2.2, he.2.1⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext (k.revPerm.injective h.2) (k.revPerm.injective h.1)
    · intro e he; simp only [mem_filter, mem_arcFinset] at he
      refine ⟨(k.revPerm.symm e.2, k.revPerm.symm e.1), ?_, by simp⟩
      simp only [mem_filter, mem_arcFinset]
      exact ⟨(k.adj_rev_iff _ _).mpr (by simpa using he.1), by simpa using he.2.2, by simpa using he.2.1⟩
  congr 1
  · congr 1; apply List.map_congr_left; intro t _
    dsimp only [Function.comp_def, UnattTerm.edgeCount]; rw [hbij t.kind t.ψ]
  · congr 1; apply List.map_congr_left; intro t _
    dsimp only [Function.comp_def, PairTerm.edgeCount]
    rw [hbij t.kind t.ψ_out, hbij t.kind t.ψ_in]
    simp only [Equiv.apply_symm_apply, and_comm]; push_cast; ring

lemma Sandwich.vertCov_reverse {V : Type*} [DecidableEq V] {D : Digraph V}
    (S : Sandwich D) (x : V) :
    S.reverse.vertCov x = S.vertCov x := by
  unfold Sandwich.reverse Sandwich.vertCov
  rw [List.map_map, List.map_map]
  have hbij : ∀ (k : CompKind) (ψ : Fin k.verts → V),
      (Finset.univ.filter (fun a : Fin k.rev.verts => ψ (k.revPerm a) = x)).card =
      (Finset.univ.filter (fun a : Fin k.verts => ψ a = x)).card := by
    intro k ψ
    refine Finset.card_bij (fun a _ => k.revPerm a) ?_ ?_ ?_
    · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ha
    · intro a _ b _ h; exact k.revPerm.injective h
    · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
      exact ⟨k.revPerm.symm b, by simp [hb], by simp⟩
  congr 1
  · congr 1; apply List.map_congr_left; intro t _
    dsimp only [Function.comp_def, UnattTerm.vertCount]; rw [hbij t.kind t.ψ]
  · congr 1; apply List.map_congr_left; intro t _
    dsimp only [Function.comp_def, PairTerm.vertCount]
    rw [hbij t.kind t.ψ_out, hbij t.kind t.ψ_in, add_comm]

lemma Sandwich.p11Balanced_reverse {V : Type*} {D : Digraph V}
    {S : Sandwich D} (h : S.p11Balanced) : S.reverse.p11Balanced := by
  have hkw : ∀ k : CompKind, S.reverse.kindWeight k.rev = S.kindWeight k := by
    intro k
    unfold Sandwich.reverse Sandwich.kindWeight
    rw [List.map_map, List.map_map]
    have hrev_inj : ∀ a b : CompKind, a.rev = b.rev ↔ a = b := by
      intro a b; cases a <;> cases b <;> decide
    congr 1
    · congr 1; apply List.map_congr_left; intro t _; simp [hrev_inj]
    · congr 1; apply List.map_congr_left; intro t _; simp [hrev_inj]
  unfold p11Balanced at h ⊢
  rw [show S.reverse.kindWeight .P11_snk = S.kindWeight .P11_src from hkw .P11_src,
      show S.reverse.kindWeight .P11_src = S.kindWeight .P11_snk from hkw .P11_snk,
      show S.reverse.kindWeight .P2 = S.kindWeight .P2 from hkw .P2]
  linarith

end Ops

/-! ### Exact Term Identities & Slack Conservation Law -/

section TermIdentities

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]

lemma UnattTerm.sum_edgeCount (t : UnattTerm D) :
    ∑ e ∈ D.arcFinset, (t.edgeCount e.1 e.2 : ℝ) = (t.kind.digraph.arcCount : ℝ) := by
  unfold edgeCount arcCount
  rw [← Nat.cast_sum]; congr 1; rw [← Finset.card_biUnion]
  · congr 1; ext a; simp only [mem_biUnion, mem_filter, mem_arcFinset]
    constructor
    · rintro ⟨_, _, ha, _, _⟩; exact ha
    · intro ha; exact ⟨(t.ψ a.1, t.ψ a.2), t.hψ a.1 a.2 ha, ha, rfl, rfl⟩
  · intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_filter] at h1 h2
    exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))

omit [DecidableRel D.Adj] in
lemma UnattTerm.sum_vertCount (t : UnattTerm D) :
    ∑ x : V, (t.vertCount x : ℝ) = (t.kind.verts : ℝ) := by
  unfold vertCount
  rw [← Nat.cast_sum]; congr 1; rw [← Finset.card_biUnion]
  · have hEq : Finset.univ.biUnion (fun x : V => Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ a = x)) =
        Finset.univ := by ext a; simp
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  · intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

lemma PairTerm.sum_edgeCount (t : PairTerm D) :
    ∑ e ∈ D.arcFinset, (t.edgeCount e.1 e.2 : ℝ) = 2 * ((t.kind.digraph.arcCount : ℝ) + 1) := by
  have hsum_hom : ∀ (ψ : Fin t.kind.verts → V) (hψ : t.kind.digraph.IsHom D ψ),
      ∑ e ∈ D.arcFinset, ((t.kind.digraph.arcFinset.filter (fun a => ψ a.1 = e.1 ∧ ψ a.2 = e.2)).card : ℝ) =
      (t.kind.digraph.arcCount : ℝ) := fun ψ hψ =>
    UnattTerm.sum_edgeCount ⟨t.kind, ψ, hψ, 0, le_rfl⟩
  have hsum_pt : ∀ (u v : V) (huv : D.Adj u v),
      ∑ e ∈ D.arcFinset, (if u = e.1 ∧ v = e.2 then (1 : ℝ) else 0) = 1 := by
    intro u v huv
    have hmem : (u, v) ∈ D.arcFinset := (mem_arcFinset _ _).mpr huv
    have hpt : ∀ e ∈ D.arcFinset,
        (if u = e.1 ∧ v = e.2 then (1 : ℝ) else 0) = (if e = (u, v) then (1 : ℝ) else 0) := by
      intro e _; by_cases he : e = (u, v)
      · subst he; simp
      · have hne : ¬ (u = e.1 ∧ v = e.2) := fun ⟨h1, h2⟩ => he (Prod.ext h1.symm h2.symm)
        simp [he, hne]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']; simp only [hmem, ↓reduceIte]
  unfold PairTerm.edgeCount
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_add_distrib]
  rw [hsum_hom t.ψ_in t.hψ_in, hsum_hom t.ψ_out t.hψ_out,
    hsum_pt _ _ t.hatt_in, hsum_pt _ _ t.hatt_out]
  ring

omit [DecidableRel D.Adj] in
lemma PairTerm.sum_vertCount (t : PairTerm D) :
    ∑ x : V, (t.vertCount x : ℝ) = 2 * (t.kind.verts : ℝ) := by
  have hsum_v : ∀ (ψ : Fin t.kind.verts → V),
      ∑ x : V, ((Finset.univ.filter (fun a : Fin t.kind.verts => ψ a = x)).card : ℝ) =
      (t.kind.verts : ℝ) := fun ψ => by
    rw [← Nat.cast_sum]; congr 1; rw [← Finset.card_biUnion]
    · have hEq : Finset.univ.biUnion (fun x : V => Finset.univ.filter (fun a : Fin t.kind.verts => ψ a = x)) =
          Finset.univ := by ext a; simp
      rw [hEq, Finset.card_univ, Fintype.card_fin]
    · intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  unfold PairTerm.vertCount
  simp only [Nat.cast_add, Finset.sum_add_distrib]
  rw [hsum_v t.ψ_in, hsum_v t.ψ_out]; ring

/-- **Exact Slack Conservation Law**:
`∑ x, vertCov S x = (∑ e ∈ D.arcFinset, edgeCov S e.1 e.2) + S.unattWeight`. -/
theorem sandwich_slack_conservation (S : Sandwich D) :
    ∑ x : V, S.vertCov x = (∑ e ∈ D.arcFinset, S.edgeCov e.1 e.2) + S.unattWeight := by
  unfold Sandwich.vertCov Sandwich.edgeCov Sandwich.unattWeight
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_list_map_swap, sum_list_map_swap, sum_list_map_swap, sum_list_map_swap]
  have hu : (S.unatt.map (fun t => ∑ x : V, t.w * (t.vertCount x : ℝ))).sum =
      (S.unatt.map (fun t => ∑ e ∈ D.arcFinset, t.w * (t.edgeCount e.1 e.2 : ℝ))).sum +
      (S.unatt.map (fun t => t.w)).sum := by
    induction S.unatt with
    | nil => simp
    | cons t tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← Finset.mul_sum, ← Finset.mul_sum, t.sum_vertCount, t.sum_edgeCount]
      have htree : (t.kind.verts : ℝ) = (t.kind.digraph.arcCount : ℝ) + 1 := by
        exact_mod_cast t.kind.arcCount_add_one.symm
      rw [htree]; linarith
  have hp : (S.pairs.map (fun t => ∑ x : V, t.w * (t.vertCount x : ℝ))).sum =
      (S.pairs.map (fun t => ∑ e ∈ D.arcFinset, t.w * (t.edgeCount e.1 e.2 : ℝ))).sum := by
    induction S.pairs with
    | nil => simp
    | cons t tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← Finset.mul_sum, ← Finset.mul_sum, t.sum_vertCount, t.sum_edgeCount]
      have htree : (t.kind.verts : ℝ) = (t.kind.digraph.arcCount : ℝ) + 1 := by
        exact_mod_cast t.kind.arcCount_add_one.symm
      rw [htree]; linarith
  linarith

section EntropyDecomp

variable {W : Type*} [Fintype W] [DecidableEq W]

private lemma sum_udeg_fiber_eq_inc (k : CompKind) (ψ : Fin k.verts → V)
    (hψ : k.digraph.IsHom D ψ) (x : V) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin k.verts => ψ a = x), (k.digraph.udeg a : ℝ) =
      ∑ e ∈ D.arcFinset,
        ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
        ((k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)).card : ℝ) := by
  have hC_ori : k.digraph.IsOriented := k.isOriented
  have h1 : ∀ a : Fin k.verts, (k.digraph.udeg a : ℝ) =
      ((k.digraph.arcFinset.filter (fun p => p.1 = a)).card : ℝ) +
      ((k.digraph.arcFinset.filter (fun p => p.2 = a)).card : ℝ) := by
    intro a; unfold udeg
    have hdisj : Disjoint (Finset.univ.filter (fun y => k.digraph.Adj a y))
        (Finset.univ.filter (fun y => k.digraph.Adj y a)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2; exact hC_ori a y h1 h2
    have hU : Finset.univ.filter (fun y => k.digraph.Adj y a ∨ k.digraph.Adj a y) =
        Finset.univ.filter (fun y => k.digraph.Adj a y) ∪
        Finset.univ.filter (fun y => k.digraph.Adj y a) := by ext y; simp [or_comm]
    rw [hU, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    congr 1
    · congr 1
      refine Finset.card_bij (fun y _ => (a, y)) ?_ ?_ ?_
      · intro y hy; simp only [mem_filter, mem_univ, true_and, mem_arcFinset] at hy ⊢; exact ⟨hy, trivial⟩
      · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).2
      · rintro ⟨u, v⟩ hp; simp only [mem_filter, mem_arcFinset] at hp
        rcases hp with ⟨hadj, rfl⟩; exact ⟨v, by simp [hadj], rfl⟩
    · congr 1
      refine Finset.card_bij (fun y _ => (y, a)) ?_ ?_ ?_
      · intro y hy; simp only [mem_filter, mem_univ, true_and, mem_arcFinset] at hy ⊢; exact ⟨hy, trivial⟩
      · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).1
      · rintro ⟨u, v⟩ hp; simp only [mem_filter, mem_arcFinset] at hp
        rcases hp with ⟨hadj, rfl⟩; exact ⟨u, by simp [hadj], rfl⟩
  simp_rw [h1, Finset.sum_add_distrib, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Nat.cast_sum]
    have hL : (∑ a ∈ Finset.univ.filter (fun a => ψ a = x),
        (k.digraph.arcFinset.filter (fun p => p.1 = a)).card) =
        (k.digraph.arcFinset.filter (fun p => ψ p.1 = x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨a, ha, hp, hpa⟩ => ⟨hp, hpa ▸ ha⟩, fun ⟨hp, hpx⟩ => ⟨p.1, hpx, hp, rfl⟩⟩
      · intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hR : (∑ e ∈ D.arcFinset, (if e.1 = x then (1 : ℝ) else 0) *
        ((k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)).card : ℝ)) =
        ((k.digraph.arcFinset.filter (fun p => ψ p.1 = x)).card : ℝ) := by
      have hpt : ∀ e ∈ D.arcFinset,
          (if e.1 = x then (1 : ℝ) else 0) *
            ((k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)).card : ℝ) =
          if e.1 = x then ((k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)).card : ℝ) else 0 := by
        intro e _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, ← Nat.cast_sum]
      congr 1; rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [mem_biUnion, mem_filter, mem_arcFinset]
        exact ⟨fun ⟨e, ⟨_, he1⟩, hp, h1, _⟩ => ⟨hp, h1.trans he1⟩,
               fun ⟨hp, hpx⟩ => ⟨(ψ p.1, ψ p.2), ⟨hψ _ _ hp, hpx⟩, hp, rfl, rfl⟩⟩
      · intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_filter] at h1 h2
        exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
    rw [hL, hR]
  · rw [← Nat.cast_sum]
    have hL : (∑ a ∈ Finset.univ.filter (fun a => ψ a = x),
        (k.digraph.arcFinset.filter (fun p => p.2 = a)).card) =
        (k.digraph.arcFinset.filter (fun p => ψ p.2 = x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨a, ha, hp, hpa⟩ => ⟨hp, hpa ▸ ha⟩, fun ⟨hp, hpx⟩ => ⟨p.2, hpx, hp, rfl⟩⟩
      · intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hR : (∑ e ∈ D.arcFinset, (if e.2 = x then (1 : ℝ) else 0) *
        ((k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)).card : ℝ)) =
        ((k.digraph.arcFinset.filter (fun p => ψ p.2 = x)).card : ℝ) := by
      have hpt : ∀ e ∈ D.arcFinset,
          (if e.2 = x then (1 : ℝ) else 0) *
            ((k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)).card : ℝ) =
          if e.2 = x then ((k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)).card : ℝ) else 0 := by
        intro e _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, ← Nat.cast_sum]
      congr 1; rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [mem_biUnion, mem_filter, mem_arcFinset]
        exact ⟨fun ⟨e, ⟨_, he2⟩, hp, _, h2⟩ => ⟨hp, h2.trans he2⟩,
               fun ⟨hp, hpx⟩ => ⟨(ψ p.1, ψ p.2), ⟨hψ _ _ hp, hpx⟩, hp, rfl, rfl⟩⟩
      · intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_filter] at h1 h2
        exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
    rw [hL, hR]

private lemma sum_eEnt_hom_eq (μ : ProbDist (V → W)) (k : CompKind)
    (ψ : Fin k.verts → V) (hψ : k.digraph.IsHom D ψ) :
    ∑ p ∈ k.digraph.arcFinset, eEnt μ (ψ p.1) (ψ p.2) =
      ∑ e ∈ D.arcFinset,
        ((k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)).card : ℝ) *
        eEnt μ e.1 e.2 := by
  have hpart : k.digraph.arcFinset =
      D.arcFinset.biUnion (fun e => k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)) := by
    ext p; simp only [mem_biUnion, mem_filter, mem_arcFinset]
    exact ⟨fun hp => ⟨(ψ p.1, ψ p.2), hψ _ _ hp, hp, rfl, rfl⟩, fun ⟨_, _, hp, _, _⟩ => hp⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun e _ => ?_
    have hconst : ∀ p ∈ k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2),
        eEnt μ (ψ p.1) (ψ p.2) = eEnt μ e.1 e.2 := by
      intro p hp; simp only [mem_filter] at hp; rw [hp.2.1, hp.2.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  · intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_filter] at h1 h2
    exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))

private lemma sum_vEnt_hom_eq (μ : ProbDist (V → W)) (k : CompKind)
    (ψ : Fin k.verts → V) (hψ : k.digraph.IsHom D ψ) :
    ∑ a : Fin k.verts, ((k.digraph.udeg a : ℝ) - 1) * vEnt μ (ψ a) =
      ∑ x : V,
        ((∑ e ∈ D.arcFinset,
            ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            ((k.digraph.arcFinset.filter (fun p => ψ p.1 = e.1 ∧ ψ p.2 = e.2)).card : ℝ)) -
          ((Finset.univ.filter (fun a : Fin k.verts => ψ a = x)).card : ℝ)) * vEnt μ x := by
  have hpart : (Finset.univ : Finset (Fin k.verts)) =
      Finset.univ.biUnion (fun x : V => Finset.univ.filter (fun a : Fin k.verts => ψ a = x)) := by
    ext a; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : Fin k.verts => ψ a = x),
        ((k.digraph.udeg a : ℝ) - 1) * vEnt μ (ψ a) = ((k.digraph.udeg a : ℝ) - 1) * vEnt μ x := by
      intro a ha; simp only [mem_filter] at ha; rw [ha.2]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, sum_udeg_fiber_eq_inc k ψ hψ x]
  · intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

lemma UnattTerm.entropy_identity (μ : ProbDist (V → W)) (t : UnattTerm D) :
    forestEntVal μ t.kind.digraph t.ψ =
      (∑ e ∈ D.arcFinset, (t.edgeCount e.1 e.2 : ℝ) * eEnt μ e.1 e.2) -
      (∑ x : V, ((∑ e ∈ D.arcFinset,
          ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          (t.edgeCount e.1 e.2 : ℝ)) - (t.vertCount x : ℝ)) * vEnt μ x) := by
  unfold forestEntVal edgeCount vertCount
  rw [sum_eEnt_hom_eq μ t.kind t.ψ t.hψ, sum_vEnt_hom_eq μ t.kind t.ψ t.hψ]

lemma PairTerm.entropy_identity (μ : ProbDist (V → W)) (t : PairTerm D) :
    attEntVal μ t.kind.digraph t.r t.h t.ψ_in + attEntVal μ t.kind.digraph t.r t.h t.ψ_out =
      (∑ e ∈ D.arcFinset, (t.edgeCount e.1 e.2 : ℝ) * eEnt μ e.1 e.2) -
      (∑ x : V, ((∑ e ∈ D.arcFinset,
          ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          (t.edgeCount e.1 e.2 : ℝ)) - (t.vertCount x : ℝ)) * vEnt μ x) := by
  have hpt_e : ∀ (u v : V) (huv : D.Adj u v),
      ∑ e ∈ D.arcFinset, (if u = e.1 ∧ v = e.2 then (1 : ℝ) else 0) * eEnt μ e.1 e.2 =
      eEnt μ u v := by
    intro u v huv
    have hmem : (u, v) ∈ D.arcFinset := (mem_arcFinset _ _).mpr huv
    have h1 : ∀ e ∈ D.arcFinset,
        (if u = e.1 ∧ v = e.2 then (1 : ℝ) else 0) * eEnt μ e.1 e.2 =
        if e = (u, v) then eEnt μ e.1 e.2 else 0 := by
      intro e _; by_cases he : e = (u, v)
      · subst he; simp
      · have hne : ¬ (u = e.1 ∧ v = e.2) := fun ⟨a, b⟩ => he (Prod.ext a.symm b.symm)
        simp [he, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']; simp only [hmem, ↓reduceIte]
  have hpt_v : ∀ (u v : V) (huv : D.Adj u v) (x : V),
      ∑ e ∈ D.arcFinset,
        ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
        (if u = e.1 ∧ v = e.2 then (1 : ℝ) else 0) =
      (if u = x then (1 : ℝ) else 0) + (if v = x then (1 : ℝ) else 0) := by
    intro u v huv x
    have hmem : (u, v) ∈ D.arcFinset := (mem_arcFinset _ _).mpr huv
    have h1 : ∀ e ∈ D.arcFinset,
        ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          (if u = e.1 ∧ v = e.2 then (1 : ℝ) else 0) =
        if e = (u, v) then (if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0) else 0 := by
      intro e _; by_cases he : e = (u, v)
      · subst he; simp
      · have hne : ¬ (u = e.1 ∧ v = e.2) := fun ⟨a, b⟩ => he (Prod.ext a.symm b.symm)
        simp [he, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']; simp only [hmem, ↓reduceIte]
  have hsum_v_pt : ∀ (u : V), ∑ x : V, (if u = x then (1 : ℝ) else 0) * vEnt μ x = vEnt μ u := by
    intro u
    have h1 : ∀ x : V, (if u = x then (1 : ℝ) else 0) * vEnt μ x = if u = x then vEnt μ x else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_ite_eq Finset.univ u (fun x => vEnt μ x)]; simp only [mem_univ, ↓reduceIte]
  unfold attEntVal forestEntVal PairTerm.edgeCount PairTerm.vertCount
  rw [sum_eEnt_hom_eq μ t.kind t.ψ_in t.hψ_in, sum_eEnt_hom_eq μ t.kind t.ψ_out t.hψ_out,
    sum_vEnt_hom_eq μ t.kind t.ψ_in t.hψ_in, sum_vEnt_hom_eq μ t.kind t.ψ_out t.hψ_out]
  have hE_rhs : ∑ e ∈ D.arcFinset,
      (((t.kind.digraph.arcFinset.filter (fun p => t.ψ_in p.1 = e.1 ∧ t.ψ_in p.2 = e.2)).card +
        (t.kind.digraph.arcFinset.filter (fun p => t.ψ_out p.1 = e.1 ∧ t.ψ_out p.2 = e.2)).card +
        (if t.ψ_in t.r = e.1 ∧ t.h = e.2 then 1 else 0) +
        (if t.h = e.1 ∧ t.ψ_out t.r = e.2 then 1 else 0) : ℕ) : ℝ) * eEnt μ e.1 e.2 =
      (∑ e ∈ D.arcFinset, ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_in p.1 = e.1 ∧ t.ψ_in p.2 = e.2)).card : ℝ) * eEnt μ e.1 e.2) +
      (∑ e ∈ D.arcFinset, ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_out p.1 = e.1 ∧ t.ψ_out p.2 = e.2)).card : ℝ) * eEnt μ e.1 e.2) +
      eEnt μ (t.ψ_in t.r) t.h + eEnt μ t.h (t.ψ_out t.r) := by
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, Finset.sum_add_distrib]
    rw [hpt_e _ _ t.hatt_in, hpt_e _ _ t.hatt_out]
  have hV_rhs : ∑ x : V,
      ((∑ e ∈ D.arcFinset,
          ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          (((t.kind.digraph.arcFinset.filter (fun p => t.ψ_in p.1 = e.1 ∧ t.ψ_in p.2 = e.2)).card +
            (t.kind.digraph.arcFinset.filter (fun p => t.ψ_out p.1 = e.1 ∧ t.ψ_out p.2 = e.2)).card +
            (if t.ψ_in t.r = e.1 ∧ t.h = e.2 then 1 else 0) +
            (if t.h = e.1 ∧ t.ψ_out t.r = e.2 then 1 else 0) : ℕ) : ℝ)) -
        (((Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_in a = x)).card +
          (Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_out a = x)).card : ℕ) : ℝ)) * vEnt μ x =
      (∑ x : V, ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_in p.1 = e.1 ∧ t.ψ_in p.2 = e.2)).card : ℝ)) -
          ((Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_in a = x)).card : ℝ)) * vEnt μ x) +
      (∑ x : V, ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_out p.1 = e.1 ∧ t.ψ_out p.2 = e.2)).card : ℝ)) -
          ((Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_out a = x)).card : ℝ)) * vEnt μ x) +
      vEnt μ (t.ψ_in t.r) + vEnt μ t.h + vEnt μ t.h + vEnt μ (t.ψ_out t.r) := by
    have hinner : ∀ x : V,
        (∑ e ∈ D.arcFinset,
          ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          (((t.kind.digraph.arcFinset.filter (fun p => t.ψ_in p.1 = e.1 ∧ t.ψ_in p.2 = e.2)).card +
            (t.kind.digraph.arcFinset.filter (fun p => t.ψ_out p.1 = e.1 ∧ t.ψ_out p.2 = e.2)).card +
            (if t.ψ_in t.r = e.1 ∧ t.h = e.2 then 1 else 0) +
            (if t.h = e.1 ∧ t.ψ_out t.r = e.2 then 1 else 0) : ℕ) : ℝ)) =
        (∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_in p.1 = e.1 ∧ t.ψ_in p.2 = e.2)).card : ℝ)) +
        (∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_out p.1 = e.1 ∧ t.ψ_out p.2 = e.2)).card : ℝ)) +
        ((if t.ψ_in t.r = x then (1 : ℝ) else 0) + (if t.h = x then (1 : ℝ) else 0)) +
        ((if t.h = x then (1 : ℝ) else 0) + (if t.ψ_out t.r = x then (1 : ℝ) else 0)) := by
      intro x
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_add, Finset.sum_add_distrib]
      rw [hpt_v _ _ t.hatt_in x, hpt_v _ _ t.hatt_out x]
    simp_rw [hinner, Nat.cast_add]
    have hsplit : ∀ x : V,
        (((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_in p.1 = e.1 ∧ t.ψ_in p.2 = e.2)).card : ℝ)) +
          (∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_out p.1 = e.1 ∧ t.ψ_out p.2 = e.2)).card : ℝ)) +
          ((if t.ψ_in t.r = x then (1 : ℝ) else 0) + (if t.h = x then (1 : ℝ) else 0)) +
          ((if t.h = x then (1 : ℝ) else 0) + (if t.ψ_out t.r = x then (1 : ℝ) else 0))) -
          (((Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_in a = x)).card : ℝ) +
           ((Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_out a = x)).card : ℝ))) * vEnt μ x =
        (((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_in p.1 = e.1 ∧ t.ψ_in p.2 = e.2)).card : ℝ)) -
            ((Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_in a = x)).card : ℝ)) * vEnt μ x +
         ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            ((t.kind.digraph.arcFinset.filter (fun p => t.ψ_out p.1 = e.1 ∧ t.ψ_out p.2 = e.2)).card : ℝ)) -
            ((Finset.univ.filter (fun a : Fin t.kind.verts => t.ψ_out a = x)).card : ℝ)) * vEnt μ x) +
         (if t.ψ_in t.r = x then (1 : ℝ) else 0) * vEnt μ x +
         (if t.h = x then (1 : ℝ) else 0) * vEnt μ x +
         (if t.h = x then (1 : ℝ) else 0) * vEnt μ x +
         (if t.ψ_out t.r = x then (1 : ℝ) else 0) * vEnt μ x := fun x => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, hsum_v_pt]
  rw [hE_rhs, hV_rhs, eEnt_comm μ t.h (t.ψ_out t.r)]; ring

/-- **Global Sandwich Entropy Identity**:
Whenever `D` is oriented and `∀ e ∈ D.arcFinset, S.edgeCov e.1 e.2 = 1`,
`forestEntVal μ D id` decomposes identically as the weighted sum of component entropies
plus `∑ x, (1 - S.vertCov x) * vEnt μ x`. -/
theorem sandwich_entropy_identity (hD : D.IsOriented) (μ : ProbDist (V → W))
    (S : Sandwich D) (hedge : ∀ e ∈ D.arcFinset, S.edgeCov e.1 e.2 = 1) :
    forestEntVal μ D id =
      (S.unatt.map (fun t => t.w * forestEntVal μ t.kind.digraph t.ψ)).sum +
      (S.pairs.map (fun t => t.w * (attEntVal μ t.kind.digraph t.r t.h t.ψ_in +
        attEntVal μ t.kind.digraph t.r t.h t.ψ_out))).sum +
      ∑ x : V, (1 - S.vertCov x) * vEnt μ x := by
  have _unused : True := trivial
  have hU : (S.unatt.map (fun t => t.w * forestEntVal μ t.kind.digraph t.ψ)).sum =
      (∑ e ∈ D.arcFinset, (S.unatt.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum * eEnt μ e.1 e.2) -
      (∑ x : V, ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          (S.unatt.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum) -
          (S.unatt.map (fun t => t.w * (t.vertCount x : ℝ))).sum) * vEnt μ x) := by
    have hpt : ∀ t ∈ S.unatt, t.w * forestEntVal μ t.kind.digraph t.ψ =
        (∑ e ∈ D.arcFinset, (t.w * (t.edgeCount e.1 e.2 : ℝ)) * eEnt μ e.1 e.2) -
        (∑ x : V, ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            (t.w * (t.edgeCount e.1 e.2 : ℝ))) - (t.w * (t.vertCount x : ℝ))) * vEnt μ x) := by
      intro t _; rw [t.entropy_identity μ, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => by ring
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, mul_sub, Finset.mul_sum]; congr 1; congr 1
        refine Finset.sum_congr rfl fun e _ => by ring
    rw [List.map_congr_left hpt, list_sum_map_sub, ← sum_list_map_swap, ← sum_list_map_swap]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : ∀ (l : List (UnattTerm D)),
          (l.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ) * eEnt μ e.1 e.2)).sum =
          (l.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum * eEnt μ e.1 e.2 := by
        intro l; induction l with | nil => simp | cons a tl ih => simp [ih, add_mul]
      exact h1 S.unatt
    · refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : ∀ (l : List (UnattTerm D)),
          (l.map (fun t => ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            (t.w * (t.edgeCount e.1 e.2 : ℝ))) - t.w * (t.vertCount x : ℝ)) * vEnt μ x)).sum =
          ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            (l.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum) -
            (l.map (fun t => t.w * (t.vertCount x : ℝ))).sum) * vEnt μ x := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]; rw [ih]; ring
      exact h1 S.unatt
  have hP : (S.pairs.map (fun t => t.w * (attEntVal μ t.kind.digraph t.r t.h t.ψ_in +
        attEntVal μ t.kind.digraph t.r t.h t.ψ_out))).sum =
      (∑ e ∈ D.arcFinset, (S.pairs.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum * eEnt μ e.1 e.2) -
      (∑ x : V, ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          (S.pairs.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum) -
          (S.pairs.map (fun t => t.w * (t.vertCount x : ℝ))).sum) * vEnt μ x) := by
    have hpt : ∀ t ∈ S.pairs, t.w * (attEntVal μ t.kind.digraph t.r t.h t.ψ_in +
          attEntVal μ t.kind.digraph t.r t.h t.ψ_out) =
        (∑ e ∈ D.arcFinset, (t.w * (t.edgeCount e.1 e.2 : ℝ)) * eEnt μ e.1 e.2) -
        (∑ x : V, ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            (t.w * (t.edgeCount e.1 e.2 : ℝ))) - (t.w * (t.vertCount x : ℝ))) * vEnt μ x) := by
      intro t _; rw [t.entropy_identity μ, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => by ring
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, mul_sub, Finset.mul_sum]; congr 1; congr 1
        refine Finset.sum_congr rfl fun e _ => by ring
    rw [List.map_congr_left hpt, list_sum_map_sub, ← sum_list_map_swap, ← sum_list_map_swap]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : ∀ (l : List (PairTerm D)),
          (l.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ) * eEnt μ e.1 e.2)).sum =
          (l.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum * eEnt μ e.1 e.2 := by
        intro l; induction l with | nil => simp | cons a tl ih => simp [ih, add_mul]
      exact h1 S.pairs
    · refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : ∀ (l : List (PairTerm D)),
          (l.map (fun t => ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            (t.w * (t.edgeCount e.1 e.2 : ℝ))) - t.w * (t.vertCount x : ℝ)) * vEnt μ x)).sum =
          ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
            (l.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum) -
            (l.map (fun t => t.w * (t.vertCount x : ℝ))).sum) * vEnt μ x := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]; rw [ih]; ring
      exact h1 S.pairs
  have hudeg_eq : ∀ x : V,
      ∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) =
      (D.udeg x : ℝ) := by
    intro x; unfold udeg; rw [Finset.sum_add_distrib]
    have hdisj : Disjoint (Finset.univ.filter (fun y => D.Adj x y))
        (Finset.univ.filter (fun y => D.Adj y x)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2; exact hD x y h1 h2
    have hU : Finset.univ.filter (fun y => D.Adj y x ∨ D.Adj x y) =
        Finset.univ.filter (fun y => D.Adj x y) ∪ Finset.univ.filter (fun y => D.Adj y x) := by
      ext y; simp [or_comm]
    rw [hU, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hL1 : ∑ e ∈ D.arcFinset, (if e.1 = x then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun y => D.Adj x y)).card : ℝ) := by
      rw [Finset.sum_boole]; congr 1
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · intro e he; simp only [mem_filter, mem_arcFinset, mem_univ, true_and] at he ⊢
        rw [← he.2]; exact he.1
      · intro a ha b hb h; simp only [mem_filter] at ha hb; exact Prod.ext (ha.2.trans hb.2.symm) h
      · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
        exact ⟨(x, y), by simp [mem_arcFinset, hy], rfl⟩
    have hL2 : ∑ e ∈ D.arcFinset, (if e.2 = x then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun y => D.Adj y x)).card : ℝ) := by
      rw [Finset.sum_boole]; congr 1
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; simp only [mem_filter, mem_arcFinset, mem_univ, true_and] at he ⊢
        rw [← he.2]; exact he.1
      · intro a ha b hb h; simp only [mem_filter] at ha hb; exact Prod.ext h (ha.2.trans hb.2.symm)
      · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
        exact ⟨(y, x), by simp [mem_arcFinset, hy], rfl⟩
    rw [hL1, hL2]
  rw [hU, hP]
  have hE_comb :
      (∑ e ∈ D.arcFinset, (S.unatt.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum * eEnt μ e.1 e.2) +
      (∑ e ∈ D.arcFinset, (S.pairs.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum * eEnt μ e.1 e.2) =
      ∑ e ∈ D.arcFinset, eEnt μ e.1 e.2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e he => ?_
    rw [← add_mul]; change S.edgeCov e.1 e.2 * eEnt μ e.1 e.2 = eEnt μ e.1 e.2
    rw [hedge e he, one_mul]
  have hV_comb :
      (∑ x : V, ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          (S.unatt.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum) -
          (S.unatt.map (fun t => t.w * (t.vertCount x : ℝ))).sum) * vEnt μ x) +
      (∑ x : V, ((∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
          (S.pairs.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum) -
          (S.pairs.map (fun t => t.w * (t.vertCount x : ℝ))).sum) * vEnt μ x) =
      ∑ x : V, ((D.udeg x : ℝ) - S.vertCov x) * vEnt μ x := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_mul]; congr 1
    have hE1 : (∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
        (S.unatt.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum) +
        (∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
        (S.pairs.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum) = (D.udeg x : ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ e ∈ D.arcFinset,
              (((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
                (S.unatt.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum +
               ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) *
                (S.pairs.map (fun t => t.w * (t.edgeCount e.1 e.2 : ℝ))).sum)
          = ∑ e ∈ D.arcFinset, ((if e.1 = x then (1 : ℝ) else 0) + (if e.2 = x then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [← mul_add]; change _ * S.edgeCov e.1 e.2 = _; rw [hedge e he, mul_one]
        _ = (D.udeg x : ℝ) := hudeg_eq x
    unfold Sandwich.vertCov; linarith
  unfold forestEntVal; simp only [id_eq]
  have hfinal : (∑ x : V, ((D.udeg x : ℝ) - 1) * vEnt μ x) =
      (∑ x : V, ((D.udeg x : ℝ) - S.vertCov x) * vEnt μ x) -
      (∑ x : V, (1 - S.vertCov x) * vEnt μ x) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
  linarith

end EntropyDecomp
end TermIdentities

/-! ### Main Entropy Sandwich Theorem & Zero-Coverage = Strongly-TAS Theorem -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Key entropy upper bound for any valid sandwich `S` into a tournament `G`. -/
theorem sandwich_entropy_bound {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented)
    {S : Sandwich D} (hS : IsValidSandwich D S)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament)
    (μ : ProbDist (V → W)) (hμ : ∀ f, f ∉ D.homFinset G → μ.p f = 0) :
    forestEntVal μ D id ≤
      (∑ x : V, S.vertCov x) * Real.log (Fintype.card W : ℝ) -
      (D.arcCount : ℝ) * Real.log 2 +
      ∑ x : V, (1 - S.vertCov x) * vEnt μ x := by
  let L : CompKind → ℝ := fun k => Real.log (k.digraph.homCount G : ℝ)
  let B : CompKind → ℝ := fun k =>
    (k.verts : ℝ) * Real.log (Fintype.card W : ℝ) - (k.digraph.arcCount : ℝ) * Real.log 2
  have hposW : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_hom : ∀ (k : CompKind), 0 < (k.digraph.homCount G : ℝ) →
      k ≠ .P11_snk → k ≠ .P11_src → L k ≤ B k := by
    intro k hpos h1 h2
    have htas := (isTAS_iff_homCount_le _).mp (CompKind.isTAS_of_ne_p11 h1 h2) G hG
    show Real.log (k.digraph.homCount G : ℝ) ≤ _
    calc Real.log (k.digraph.homCount G : ℝ)
        ≤ Real.log ((1 / 2 : ℝ) ^ k.digraph.arcCount * (Fintype.card W : ℝ) ^ k.verts) := by
          refine Real.log_le_log hpos ?_; simpa [Fintype.card_fin] using htas
      _ = B k := by
          dsimp only [B]
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            one_div, Real.log_inv]; ring
  have hlog_p2_snk : 0 < (CompKind.P2.digraph.homCount G : ℝ) →
      0 < (CompKind.P11_snk.digraph.homCount G : ℝ) →
      L .P2 + L .P11_snk ≤ B .P2 + B .P11_snk := by
    intro hp2 hsnk
    have htas := (isTAS_iff_homCount_le _).mp CompKind.isTAS_P2_disjointUnion_P11_snk G hG
    rw [homCount_disjointUnion, arcCount_disjointUnion] at htas
    have harc : CompKind.P2.digraph.arcCount + CompKind.P11_snk.digraph.arcCount = 4 := by decide
    have hcard : Fintype.card (Fin CompKind.P2.verts ⊕ Fin CompKind.P11_snk.verts) = 6 := by decide
    rw [harc, hcard, Nat.cast_mul] at htas
    show Real.log _ + Real.log _ ≤ _
    rw [← Real.log_mul (ne_of_gt hp2) (ne_of_gt hsnk)]
    have hBsum : B .P2 + B .P11_snk = 6 * Real.log (Fintype.card W : ℝ) - 4 * Real.log 2 := by
      have h3 : CompKind.P2.digraph.arcCount = 2 := by decide
      have h4 : CompKind.P11_snk.digraph.arcCount = 2 := by decide
      dsimp only [B]; rw [h3, h4]; change ((3 : ℕ) : ℝ) * _ - _ + (((3 : ℕ) : ℝ) * _ - _) = _
      push_cast; ring
    rw [hBsum]
    calc Real.log ((CompKind.P2.digraph.homCount G : ℝ) * (CompKind.P11_snk.digraph.homCount G : ℝ))
        ≤ Real.log ((1 / 2 : ℝ) ^ 4 * (Fintype.card W : ℝ) ^ 6) :=
          Real.log_le_log (mul_pos hp2 hsnk) htas
      _ = 6 * Real.log (Fintype.card W : ℝ) - 4 * Real.log 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            one_div, Real.log_inv]; ring
  have hlog_p2_src : 0 < (CompKind.P2.digraph.homCount G : ℝ) →
      0 < (CompKind.P11_src.digraph.homCount G : ℝ) →
      L .P2 + L .P11_src ≤ B .P2 + B .P11_src := by
    intro hp2 hsrc
    have htas := (isTAS_iff_homCount_le _).mp CompKind.isTAS_P2_disjointUnion_P11_src G hG
    rw [homCount_disjointUnion, arcCount_disjointUnion] at htas
    have harc : CompKind.P2.digraph.arcCount + CompKind.P11_src.digraph.arcCount = 4 := by decide
    have hcard : Fintype.card (Fin CompKind.P2.verts ⊕ Fin CompKind.P11_src.verts) = 6 := by decide
    rw [harc, hcard, Nat.cast_mul] at htas
    show Real.log _ + Real.log _ ≤ _
    rw [← Real.log_mul (ne_of_gt hp2) (ne_of_gt hsrc)]
    have hBsum : B .P2 + B .P11_src = 6 * Real.log (Fintype.card W : ℝ) - 4 * Real.log 2 := by
      have h3 : CompKind.P2.digraph.arcCount = 2 := by decide
      have h4 : CompKind.P11_src.digraph.arcCount = 2 := by decide
      dsimp only [B]; rw [h3, h4]; change ((3 : ℕ) : ℝ) * _ - _ + (((3 : ℕ) : ℝ) * _ - _) = _
      push_cast; ring
    rw [hBsum]
    calc Real.log ((CompKind.P2.digraph.homCount G : ℝ) * (CompKind.P11_src.digraph.homCount G : ℝ))
        ≤ Real.log ((1 / 2 : ℝ) ^ 4 * (Fintype.card W : ℝ) ^ 6) :=
          Real.log_le_log (mul_pos hp2 hsrc) htas
      _ = 6 * Real.log (Fintype.card W : ℝ) - 4 * Real.log 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            one_div, Real.log_inv]; ring
  -- Existence of a homomorphism in `D.homFinset G` gives positivity of `homCount` for any appearing kind.
  have hex_f : ∃ f ∈ D.homFinset G, True := by
    by_contra hnone
    have hzero : ∀ f : V → W, μ.p f = 0 := fun f => hμ f (fun hf => hnone ⟨f, hf, trivial⟩)
    have h1 := μ.sum_eq_one; simp [hzero] at h1
  obtain ⟨f₀, hf₀, _⟩ := hex_f
  rw [mem_homFinset] at hf₀
  have hpos_of_kw : ∀ k : CompKind, 0 < S.kindWeight k → 0 < (k.digraph.homCount G : ℝ) := by
    intro k hk
    by_contra hle
    have hzero_hom : k.digraph.homCount G = 0 := by
      have : (k.digraph.homCount G : ℝ) ≤ 0 := le_of_not_gt hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hno_u : ∀ t ∈ S.unatt, t.kind ≠ k := by
      intro t _ htk
      have hne : (k.digraph.homFinset G).Nonempty := by
        subst htk
        exact ⟨f₀ ∘ t.ψ, (mem_homFinset _ _ _).mpr fun a b hab => hf₀ _ _ (t.hψ a b hab)⟩
      exact absurd hzero_hom (ne_of_gt hne.card_pos)
    have hno_p : ∀ t ∈ S.pairs, t.kind ≠ k := by
      intro t _ htk
      have hne : (k.digraph.homFinset G).Nonempty := by
        subst htk
        exact ⟨f₀ ∘ t.ψ_in, (mem_homFinset _ _ _).mpr fun a b hab => hf₀ _ _ (t.hψ_in a b hab)⟩
      exact absurd hzero_hom (ne_of_gt hne.card_pos)
    have hkw0 : S.kindWeight k = 0 := by
      unfold Sandwich.kindWeight
      have h1 : (S.unatt.map (fun t => if t.kind = k then t.w else 0)).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨t, ht, rfl⟩; simp [hno_u t ht]
      have h2 : (S.pairs.map (fun t => if t.kind = k then 2 * t.w else 0)).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨t, ht, rfl⟩; simp [hno_p t ht]
      rw [h1, h2, add_zero]
    linarith
  -- Step 1: Bound `forestEntVal` and `attEntVal` terms by `L`.
  have hU_le : (S.unatt.map (fun t => t.w * forestEntVal μ t.kind.digraph t.ψ)).sum ≤
      (S.unatt.map (fun t => t.w * L t.kind)).sum := by
    refine list_sum_map_le S.unatt _ _ fun t _ => ?_
    exact mul_le_mul_of_nonneg_left (forestEntVal_le_log_homCount μ hμ t.kind.digraph t.kind.isForest t.ψ t.hψ).2 t.hw
  have hP_le : (S.pairs.map (fun t => t.w * (attEntVal μ t.kind.digraph t.r t.h t.ψ_in +
        attEntVal μ t.kind.digraph t.r t.h t.ψ_out))).sum ≤
      (S.pairs.map (fun t => t.w * (2 * L t.kind - 2 * Real.log 2))).sum := by
    refine list_sum_map_le S.pairs _ _ fun t _ => ?_
    exact mul_le_mul_of_nonneg_left
      (attEntVal_pair_le_log_homCount
        (fun u v huv hvu => by
          rcases hG u v (fun h => by subst h; exact G.loopless u huv) with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 hvu
          · exact h2 huv) μ hμ t.kind.digraph t.kind.isForest t.r t.h
        t.ψ_in t.ψ_out t.hψ_in t.hψ_out t.hatt_in t.hatt_out).2 t.hw
  -- Step 2: Replace `L` by `B` across all terms using `P2`–`P11` pairing!
  have hLB : (S.unatt.map (fun t => t.w * L t.kind)).sum +
      (S.pairs.map (fun t => t.w * (2 * L t.kind))).sum ≤
      (S.unatt.map (fun t => t.w * B t.kind)).sum +
      (S.pairs.map (fun t => t.w * (2 * B t.kind))).sum := by
    -- Split any `f : CompKind → ℝ` into non-{P2, P11_snk, P11_src} terms plus the 3 special kinds!
    let isSpec : CompKind → Bool := fun k => k == .P2 || k == .P11_snk || k == .P11_src
    have hsplit_u : ∀ (f : CompKind → ℝ) (l : List (UnattTerm D)),
        (l.map (fun t => t.w * f t.kind)).sum =
          (l.map (fun t => if isSpec t.kind then 0 else t.w * f t.kind)).sum +
          (l.map (fun t => if t.kind = .P2 then t.w else 0)).sum * f .P2 +
          (l.map (fun t => if t.kind = .P11_snk then t.w else 0)).sum * f .P11_snk +
          (l.map (fun t => if t.kind = .P11_src then t.w else 0)).sum * f .P11_src := by
      intro f l; induction l with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        cases hk : t.kind <;> simp [isSpec] <;> ring
    have hsplit_p : ∀ (f : CompKind → ℝ) (l : List (PairTerm D)),
        (l.map (fun t => t.w * (2 * f t.kind))).sum =
          (l.map (fun t => if isSpec t.kind then 0 else t.w * (2 * f t.kind))).sum +
          (l.map (fun t => if t.kind = .P2 then 2 * t.w else 0)).sum * f .P2 +
          (l.map (fun t => if t.kind = .P11_snk then 2 * t.w else 0)).sum * f .P11_snk +
          (l.map (fun t => if t.kind = .P11_src then 2 * t.w else 0)).sum * f .P11_src := by
      intro f l; induction l with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        cases hk : t.kind <;> simp [isSpec] <;> ring
    rw [hsplit_u L S.unatt, hsplit_p L S.pairs, hsplit_u B S.unatt, hsplit_p B S.pairs]
    -- Non-special terms satisfy `L t.kind ≤ B t.kind` individually!
    have hnon_u : (S.unatt.map (fun t => if isSpec t.kind then 0 else t.w * L t.kind)).sum ≤
        (S.unatt.map (fun t => if isSpec t.kind then 0 else t.w * B t.kind)).sum := by
      refine list_sum_map_le S.unatt _ _ fun t _ => ?_
      split_ifs with hs
      · exact le_rfl
      · have hne1 : t.kind ≠ .P11_snk := by intro h; rw [h] at hs; simp [isSpec] at hs
        have hne2 : t.kind ≠ .P11_src := by intro h; rw [h] at hs; simp [isSpec] at hs
        have hpos : 0 < (t.kind.digraph.homCount G : ℝ) := by
          have hne : (t.kind.digraph.homFinset G).Nonempty :=
            ⟨f₀ ∘ t.ψ, (mem_homFinset _ _ _).mpr fun a b hab => hf₀ _ _ (t.hψ a b hab)⟩
          exact Nat.cast_pos.mpr hne.card_pos
        exact mul_le_mul_of_nonneg_left (hlog_hom t.kind hpos hne1 hne2) t.hw
    have hnon_p : (S.pairs.map (fun t => if isSpec t.kind then 0 else t.w * (2 * L t.kind))).sum ≤
        (S.pairs.map (fun t => if isSpec t.kind then 0 else t.w * (2 * B t.kind))).sum := by
      refine list_sum_map_le S.pairs _ _ fun t _ => ?_
      split_ifs with hs
      · exact le_rfl
      · have hne1 : t.kind ≠ .P11_snk := by intro h; rw [h] at hs; simp [isSpec] at hs
        have hne2 : t.kind ≠ .P11_src := by intro h; rw [h] at hs; simp [isSpec] at hs
        have hpos : 0 < (t.kind.digraph.homCount G : ℝ) := by
          have hne : (t.kind.digraph.homFinset G).Nonempty :=
            ⟨f₀ ∘ t.ψ_in, (mem_homFinset _ _ _).mpr fun a b hab => hf₀ _ _ (t.hψ_in a b hab)⟩
          exact Nat.cast_pos.mpr hne.card_pos
        exact mul_le_mul_of_nonneg_left (by linarith [hlog_hom t.kind hpos hne1 hne2]) t.hw
    -- Special terms `{P2, P11_snk, P11_src}` satisfy `wP2 * L .P2 + wSnk * L .P11_snk + wSrc * L .P11_src ≤ ...`!
    have hspec : S.kindWeight .P2 * L .P2 + S.kindWeight .P11_snk * L .P11_snk +
        S.kindWeight .P11_src * L .P11_src ≤
        S.kindWeight .P2 * B .P2 + S.kindWeight .P11_snk * B .P11_snk +
        S.kindWeight .P11_src * B .P11_src := by
      have hbal : S.kindWeight .P11_snk + S.kindWeight .P11_src ≤ S.kindWeight .P2 := hS.p11_bal
      have hrem_nn : 0 ≤ S.kindWeight .P2 - S.kindWeight .P11_snk - S.kindWeight .P11_src := by linarith
      have hsnk_nn := S.kindWeight_nonneg .P11_snk
      have hsrc_nn := S.kindWeight_nonneg .P11_src
      have h1 : S.kindWeight .P11_snk * (L .P2 + L .P11_snk) ≤
          S.kindWeight .P11_snk * (B .P2 + B .P11_snk) := by
        rcases eq_or_lt_of_le hsnk_nn with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left
            (hlog_p2_snk (hpos_of_kw .P2 (by linarith)) (hpos_of_kw .P11_snk hpos)) (le_of_lt hpos)
      have h2 : S.kindWeight .P11_src * (L .P2 + L .P11_src) ≤
          S.kindWeight .P11_src * (B .P2 + B .P11_src) := by
        rcases eq_or_lt_of_le hsrc_nn with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left
            (hlog_p2_src (hpos_of_kw .P2 (by linarith)) (hpos_of_kw .P11_src hpos)) (le_of_lt hpos)
      have h3 : (S.kindWeight .P2 - S.kindWeight .P11_snk - S.kindWeight .P11_src) * L .P2 ≤
          (S.kindWeight .P2 - S.kindWeight .P11_snk - S.kindWeight .P11_src) * B .P2 := by
        rcases eq_or_lt_of_le hrem_nn with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left
            (hlog_hom .P2 (hpos_of_kw .P2 (by linarith)) (by decide) (by decide)) (le_of_lt hpos)
      linarith
    unfold Sandwich.kindWeight at hspec
    linarith
  -- Step 3: Evaluate the `B` sum explicitly in terms of `∑ x, S.vertCov x` and `D.arcCount`!
  have hB_eval : (S.unatt.map (fun t => t.w * B t.kind)).sum +
      (S.pairs.map (fun t => t.w * (2 * B t.kind - 2 * Real.log 2))).sum =
      (∑ x : V, S.vertCov x) * Real.log (Fintype.card W : ℝ) -
      (D.arcCount : ℝ) * Real.log 2 := by
    have hV_id : ∑ x : V, S.vertCov x =
        (S.unatt.map (fun t => t.w * (t.kind.verts : ℝ))).sum +
        (S.pairs.map (fun t => t.w * (2 * (t.kind.verts : ℝ)))).sum := by
      unfold Sandwich.vertCov
      rw [Finset.sum_add_distrib, sum_list_map_swap, sum_list_map_swap]
      congr 1
      · congr 1; apply List.map_congr_left; intro t _
        rw [← Finset.mul_sum, t.sum_vertCount]
      · congr 1; apply List.map_congr_left; intro t _
        rw [← Finset.mul_sum, t.sum_vertCount]
    have hE_id : (D.arcCount : ℝ) =
        (S.unatt.map (fun t => t.w * (t.kind.digraph.arcCount : ℝ))).sum +
        (S.pairs.map (fun t => t.w * (2 * ((t.kind.digraph.arcCount : ℝ) + 1)))).sum := by
      have h1 : (D.arcCount : ℝ) = ∑ e ∈ D.arcFinset, S.edgeCov e.1 e.2 := by
        rw [Finset.sum_congr rfl fun e he => hS.edge_eq_one e he, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [h1]; unfold Sandwich.edgeCov
      rw [Finset.sum_add_distrib, sum_list_map_swap, sum_list_map_swap]
      congr 1
      · congr 1; apply List.map_congr_left; intro t _
        rw [← Finset.mul_sum, t.sum_edgeCount]
      · congr 1; apply List.map_congr_left; intro t _
        rw [← Finset.mul_sum, t.sum_edgeCount]
    have hBu : (S.unatt.map (fun t => t.w * B t.kind)).sum =
        (S.unatt.map (fun t => t.w * (t.kind.verts : ℝ))).sum * Real.log (Fintype.card W : ℝ) -
        (S.unatt.map (fun t => t.w * (t.kind.digraph.arcCount : ℝ))).sum * Real.log 2 := by
      induction S.unatt with
      | nil => simp
      | cons t tl ih => simp only [List.map_cons, List.sum_cons, ih]; dsimp only [B]; ring
    have hBp : (S.pairs.map (fun t => t.w * (2 * B t.kind - 2 * Real.log 2))).sum =
        (S.pairs.map (fun t => t.w * (2 * (t.kind.verts : ℝ)))).sum * Real.log (Fintype.card W : ℝ) -
        (S.pairs.map (fun t => t.w * (2 * ((t.kind.digraph.arcCount : ℝ) + 1)))).sum * Real.log 2 := by
      induction S.pairs with
      | nil => simp
      | cons t tl ih => simp only [List.map_cons, List.sum_cons, ih]; dsimp only [B]; ring
    rw [hBu, hBp, hV_id, hE_id]; ring
  -- Step 4: Combine everything with `sandwich_entropy_identity`!
  have hP_split : ∀ (f : CompKind → ℝ),
      (S.pairs.map (fun t => t.w * (2 * f t.kind - 2 * Real.log 2))).sum =
      (S.pairs.map (fun t => t.w * (2 * f t.kind))).sum -
      (S.pairs.map (fun t => t.w * (2 * Real.log 2))).sum := by
    intro f; induction S.pairs with
    | nil => simp
    | cons t tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [sandwich_entropy_identity hD μ S hS.edge_eq_one]
  rw [hP_split L] at hP_le
  rw [hP_split B] at hB_eval
  linarith

/-- **Direct Real-Weighted Entropy Sandwich Theorem**:
Every finite oriented forest `D` admitting a valid sandwich `S` is Tournament Anti-Sidorenko. -/
theorem IsValidSandwich.isTAS {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsForest) {S : Sandwich D} (hS : IsValidSandwich D S) : D.IsTAS := by
  rw [isTAS_iff_homCount_le]
  intro W _ _ _ G _ hG
  by_cases hemp : (D.homFinset G).card = 0
  · change ((D.homFinset G).card : ℝ) ≤ _; rw [hemp, Nat.cast_zero]; positivity
  · have hne : (D.homFinset G).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
    let μ := ProbDist.uniform hne
    have hμ : ∀ f, f ∉ D.homFinset G → μ.p f = 0 := fun f hf => by
      dsimp [μ, ProbDist.uniform]; simp [hf]
    have hpos_hom : (0 : ℝ) < (D.homCount G : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hpos_W : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hent_eq : Real.log (D.homCount G : ℝ) = forestEntVal μ D id := by
      have h1 := ent_uniform_hom_forest D hD G hne
      rw [ProbDist.ent_uniform] at h1
      exact h1
    have hbd := sandwich_entropy_bound hD.1 hS G hG μ hμ
    have hslack : ∑ x : V, (1 - S.vertCov x) * vEnt μ x ≤
        ((Fintype.card V : ℝ) - ∑ x : V, S.vertCov x) * Real.log (Fintype.card W : ℝ) := by
      calc ∑ x : V, (1 - S.vertCov x) * vEnt μ x
          ≤ ∑ x : V, (1 - S.vertCov x) * Real.log (Fintype.card W : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact mul_le_mul_of_nonneg_left (vEnt_le_log_card μ x) (sub_nonneg.mpr (hS.vert_le_one x))
        _ = (∑ x : V, (1 - S.vertCov x)) * Real.log (Fintype.card W : ℝ) := by rw [Finset.sum_mul]
        _ = ((Fintype.card V : ℝ) - ∑ x : V, S.vertCov x) * Real.log (Fintype.card W : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hlog_le : Real.log (D.homCount G : ℝ) ≤
        Real.log ((1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ Fintype.card V) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        one_div, Real.log_inv]
      linarith
    exact (Real.log_le_log_iff hpos_hom (by positivity)).mp hlog_le

/-- **Zero-Coverage = Strongly-TAS Obstruction Theorem**:
If a finite oriented forest `D` admits a valid sandwich `S` with `S.vertCov v₀ = 0`,
then `D` is **strongly TAS at `v₀`** (every vertex `t` of every tournament `G` extends to at most
`2^{-e(D)} |W|^{|V|-1}` homomorphisms mapping `v₀ ↦ t`). -/
theorem IsValidSandwich.isStronglyTASAt_of_vertCov_zero {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsForest) {S : Sandwich D} (hS : IsValidSandwich D S)
    {v₀ : V} (hv₀ : S.vertCov v₀ = 0) : D.IsStronglyTASAt v₀ := by
  intro W _ _ _ G _ hG t
  let Spin := (D.homFinset G).filter (fun f => f v₀ = t)
  by_cases hemp : Spin.card = 0
  · change (Spin.card : ℝ) ≤ _; rw [hemp, Nat.cast_zero]; positivity
  · have hne : Spin.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
    -- Use `ent_factorized_forest` with `α v w := if v = v₀ then (if w = t then 1 else 0) else 1`!
    let α : V → W → ℝ := fun v w => if v = v₀ then (if w = t then 1 else 0) else 1
    have hα_nn : ∀ v w, 0 ≤ α v w := fun v w => by dsimp [α]; split_ifs <;> norm_num
    have hprod : ∀ f : V → W, (∏ v : V, α v (f v)) = if f v₀ = t then 1 else 0 := by
      intro f
      have h1 : ∏ v : V, α v (f v) = α v₀ (f v₀) * ∏ v ∈ Finset.univ.erase v₀, α v (f v) :=
        (Finset.mul_prod_erase Finset.univ (fun v => α v (f v)) (mem_univ v₀)).symm
      rw [h1]
      have h2 : ∏ v ∈ Finset.univ.erase v₀, α v (f v) = 1 := by
        refine Finset.prod_eq_one fun v hv => ?_
        have hne_v : v ≠ v₀ := (mem_erase.mp hv).1
        simp [α, hne_v]
      rw [h2, mul_one]; simp [α]
    have hZeq : (∑ f ∈ D.homFinset G, ∏ v : V, α v (f v)) = (Spin.card : ℝ) := by
      simp_rw [hprod]; rw [Finset.sum_boole]
    have hZ : 0 < ∑ f ∈ D.homFinset G, ∏ v : V, α v (f v) := by
      rw [hZeq]; exact Nat.cast_pos.mpr hne.card_pos
    have hfac := ent_factorized_forest (G := G) D hD α hα_nn hZ
    let μ := ProbDist.uniform hne
    have hμ_eq : μ =
        { p := fun f => if f ∈ D.homFinset G then (∏ v : V, α v (f v)) / (∑ f ∈ D.homFinset G, ∏ v : V, α v (f v)) else 0
          nonneg := fun f => by
            split_ifs
            · exact div_nonneg (Finset.prod_nonneg fun v _ => hα_nn v (f v)) (le_of_lt hZ)
            · exact le_rfl
          sum_eq_one := by
            have hp : ∀ f, (if f ∈ D.homFinset G then (∏ v : V, α v (f v)) / (∑ f ∈ D.homFinset G, ∏ v : V, α v (f v)) else 0) =
                μ.p f := fun f => by
              rw [hZeq, hprod f]; dsimp only [μ, ProbDist.uniform, Spin]
              by_cases hf : f ∈ D.homFinset G <;> by_cases hft : f v₀ = t <;> simp [hf, hft]
            simp_rw [hp]; exact μ.sum_eq_one } := by
      dsimp only [μ, ProbDist.uniform]; congr 1; funext f
      rw [hZeq, hprod f]; dsimp only [Spin]
      by_cases hf : f ∈ D.homFinset G <;> by_cases hft : f v₀ = t <;> simp [hf, hft]
    have hent_eq : Real.log (Spin.card : ℝ) = forestEntVal μ D id := by
      rw [← ProbDist.ent_uniform hne, show ProbDist.uniform hne = μ from rfl, hμ_eq]; exact hfac
    have hμ_supp : ∀ f, f ∉ D.homFinset G → μ.p f = 0 := fun f hf => by
      dsimp only [μ, ProbDist.uniform, Spin]
      have hnot : f ∉ (D.homFinset G).filter (fun f => f v₀ = t) := fun h => hf (mem_filter.mp h).1
      simp [hnot]
    -- At `v₀`, the marginal `μ.push (fun f => f v₀)` is the Dirac delta at `t`, so `vEnt μ v₀ = 0`!
    have hvEnt0 : vEnt μ v₀ = 0 := by
      unfold vEnt ProbDist.ent
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun w _ => ?_)
      by_cases hw : w = t
      · subst hw
        have hp1 : (μ.push (fun f => f v₀)).p w = 1 := by
          unfold ProbDist.push
          have h1 : ∀ f : V → W, (if f v₀ = w then μ.p f else 0) = μ.p f := fun f => by
            by_cases hfw : f v₀ = w
            · simp [hfw]
            · simp only [hfw, ↓reduceIte]
              dsimp only [μ, ProbDist.uniform, Spin]
              have hnot : f ∉ (D.homFinset G).filter (fun f => f v₀ = w) := fun h => hfw (mem_filter.mp h).2
              simp [hnot]
          have hsum_eq : ∑ f ∈ Finset.univ.filter (fun f : V → W => f v₀ = w), μ.p f =
              ∑ f : V → W, μ.p f := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun f _ => h1 f
          change ∑ f ∈ Finset.univ.filter (fun f : V → W => f v₀ = w), μ.p f = 1
          rw [hsum_eq, μ.sum_eq_one]
        rw [hp1, Real.log_one, mul_zero]
      · have hp0 : (μ.push (fun f => f v₀)).p w = 0 := by
          unfold ProbDist.push
          refine Finset.sum_eq_zero fun f hf => ?_
          have hfw : f v₀ = w := (mem_filter.mp hf).2
          dsimp only [μ, ProbDist.uniform, Spin]
          have hnot : f ∉ (D.homFinset G).filter (fun f => f v₀ = t) := fun h => hw (hfw.symm.trans (mem_filter.mp h).2)
          simp [hnot]
        rw [hp0, zero_mul]
    have hbd := sandwich_entropy_bound hD.1 hS G hG μ hμ_supp
    have hslack : ∑ x : V, (1 - S.vertCov x) * vEnt μ x ≤
        (((Fintype.card V - 1 : ℕ) : ℝ) - ∑ x : V, S.vertCov x) * Real.log (Fintype.card W : ℝ) := by
      have hsplit : ∑ x : V, (1 - S.vertCov x) * vEnt μ x =
          (1 - S.vertCov v₀) * vEnt μ v₀ + ∑ x ∈ Finset.univ.erase v₀, (1 - S.vertCov x) * vEnt μ x :=
        (Finset.add_sum_erase Finset.univ (fun x => (1 - S.vertCov x) * vEnt μ x) (mem_univ v₀)).symm
      rw [hsplit, hvEnt0, mul_zero, zero_add]
      calc ∑ x ∈ Finset.univ.erase v₀, (1 - S.vertCov x) * vEnt μ x
          ≤ ∑ x ∈ Finset.univ.erase v₀, (1 - S.vertCov x) * Real.log (Fintype.card W : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact mul_le_mul_of_nonneg_left (vEnt_le_log_card μ x) (sub_nonneg.mpr (hS.vert_le_one x))
        _ = (∑ x ∈ Finset.univ.erase v₀, (1 - S.vertCov x)) * Real.log (Fintype.card W : ℝ) := by
            rw [Finset.sum_mul]
        _ = (((Fintype.card V - 1 : ℕ) : ℝ) - ∑ x : V, S.vertCov x) * Real.log (Fintype.card W : ℝ) := by
            congr 1
            have hsum_v : ∑ x : V, S.vertCov x = S.vertCov v₀ + ∑ x ∈ Finset.univ.erase v₀, S.vertCov x :=
              (Finset.add_sum_erase Finset.univ S.vertCov (mem_univ v₀)).symm
            have hcard_er : (Finset.univ.erase v₀).card = Fintype.card V - 1 := by
              rw [Finset.card_erase_of_mem (mem_univ v₀), Finset.card_univ]
            rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_er, nsmul_eq_mul, mul_one, hsum_v, hv₀, zero_add]
    have hpos_W : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpos_pin : (0 : ℝ) < (Spin.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hlog_le : Real.log (Spin.card : ℝ) ≤
        Real.log ((1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V - 1)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        one_div, Real.log_inv]
      linarith
    exact (Real.log_le_log_iff hpos_pin (by positivity)).mp hlog_le

end MainTheorems

/-! ### Sandwich Gluing Theorem -/

section Gluing

/-- Canonical injective embedding of `D₁` into `glueAt D₁ r₁ D₂ r₂`, sending `r₁ ↦ Sum.inl r₂`. -/
def glueIn₁ {V₁ V₂ : Type*} [DecidableEq V₁] (r₁ : V₁) (r₂ : V₂) (x : V₁) :
    V₂ ⊕ {y : V₁ // y ≠ r₁} :=
  if h : x = r₁ then Sum.inl r₂ else Sum.inr ⟨x, h⟩

lemma glueIn₁_injective {V₁ V₂ : Type*} [DecidableEq V₁] (r₁ : V₁) (r₂ : V₂) :
    Function.Injective (glueIn₁ r₁ r₂) := by
  intro x y hxy
  by_cases hx : x = r₁ <;> by_cases hy : y = r₁ <;> simp [glueIn₁, hx, hy] at hxy
  · exact hx.trans hy.symm
  · exact hxy

lemma glueIn₁_isHom {V₁ V₂ : Type*} [DecidableEq V₁]
    (D₁ : Digraph V₁) (r₁ : V₁) (D₂ : Digraph V₂) (r₂ : V₂) :
    D₁.IsHom (glueAt D₁ r₁ D₂ r₂) (glueIn₁ r₁ r₂) := by
  intro x y hxy
  by_cases hx : x = r₁ <;> by_cases hy : y = r₁
  · subst hx; subst hy; exact absurd hxy (D₁.loopless _)
  · subst hx; simp [glueIn₁, glueAt, hy, hxy]
  · subst hy; simp [glueIn₁, glueAt, hx, hxy]
  · simp [glueIn₁, glueAt, hx, hy, hxy]

lemma glueIn₂_isHom {V₁ V₂ : Type*} [DecidableEq V₁]
    (D₁ : Digraph V₁) (r₁ : V₁) (D₂ : Digraph V₂) (r₂ : V₂) :
    D₂.IsHom (glueAt D₁ r₁ D₂ r₂) (Sum.inl : V₂ → V₂ ⊕ {y : V₁ // y ≠ r₁}) :=
  fun _ _ hxy => hxy

/-- Glue two sandwiches `S₁` on `D₁` and `S₂` on `D₂` into a sandwich on `glueAt D₁ r₁ D₂ r₂`. -/
def Sandwich.glueAt {V₁ V₂ : Type*} [DecidableEq V₁]
    {D₁ : Digraph V₁} (r₁ : V₁) {D₂ : Digraph V₂} (r₂ : V₂)
    (S₁ : Sandwich D₁) (S₂ : Sandwich D₂) : Sandwich (Digraph.glueAt D₁ r₁ D₂ r₂) :=
  (S₁.map (glueIn₁ r₁ r₂) (glueIn₁_isHom D₁ r₁ D₂ r₂)).add
    (S₂.map Sum.inl (glueIn₂_isHom D₁ r₁ D₂ r₂))

/-- **Exact Root Coverage Formula for Glued Sandwiches**:
- At the glued vertex `Sum.inl r₂`: `vertCov = S₁.vertCov r₁ + S₂.vertCov r₂`.
- At any other `Sum.inl y` (`y ≠ r₂`): `vertCov = S₂.vertCov y`.
- At any `Sum.inr x` (`x ≠ r₁`): `vertCov = S₁.vertCov x.1`. -/
theorem Sandwich.vertCov_glueAt {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} (r₁ : V₁) {D₂ : Digraph V₂} (r₂ : V₂)
    (S₁ : Sandwich D₁) (S₂ : Sandwich D₂) (z : V₂ ⊕ {y : V₁ // y ≠ r₁}) :
    (S₁.glueAt r₁ r₂ S₂).vertCov z =
      match z with
      | Sum.inl y => (if y = r₂ then S₁.vertCov r₁ else 0) + S₂.vertCov y
      | Sum.inr x => S₁.vertCov x.1 := by
  unfold Sandwich.glueAt
  rw [Sandwich.vertCov_add]
  cases z with
  | inl y =>
    rw [Sandwich.vertCov_map_apply Sum.inl _ Sum.inl_injective]
    by_cases hy : y = r₂
    · subst hy
      have h1 : (S₁.map (glueIn₁ r₁ y) (glueIn₁_isHom D₁ r₁ D₂ y)).vertCov (Sum.inl y) = S₁.vertCov r₁ := by
        have heq : (Sum.inl y : V₂ ⊕ {x : V₁ // x ≠ r₁}) = glueIn₁ r₁ y r₁ := by simp [glueIn₁]
        rw [heq, Sandwich.vertCov_map_apply (glueIn₁ r₁ y) _ (glueIn₁_injective r₁ y)]
      rw [h1]; simp only [↓reduceIte]
    · have hno : ¬ ∃ x₁, glueIn₁ r₁ r₂ x₁ = Sum.inl y := by
        rintro ⟨x₁, hx₁⟩; by_cases hx : x₁ = r₁ <;> simp [glueIn₁, hx] at hx₁
        exact hy hx₁.symm
      rw [Sandwich.vertCov_map_eq_zero (glueIn₁ r₁ r₂) _ (glueIn₁_injective r₁ r₂) S₁ hno]; simp [hy]
  | inr x =>
    have h1 : (S₁.map (glueIn₁ r₁ r₂) (glueIn₁_isHom D₁ r₁ D₂ r₂)).vertCov (Sum.inr x) = S₁.vertCov x.1 := by
      have heq : (Sum.inr x : V₂ ⊕ {y : V₁ // y ≠ r₁}) = glueIn₁ r₁ r₂ x.1 := by simp [glueIn₁, x.2]
      rw [heq, Sandwich.vertCov_map_apply (glueIn₁ r₁ r₂) _ (glueIn₁_injective r₁ r₂)]
    have hno : ¬ ∃ y, (Sum.inl y : V₂ ⊕ {y : V₁ // y ≠ r₁}) = Sum.inr x := by rintro ⟨y, h⟩; cases h
    rw [h1, Sandwich.vertCov_map_eq_zero Sum.inl _ Sum.inl_injective S₂ hno, add_zero]

/-- **Exact Arc Coverage Formula for Glued Sandwiches**:
every arc of `glueAt D₁ r₁ D₂ r₂` gets exact weight `1` whenever `S₁` and `S₂` cover all arcs to `1`. -/
theorem Sandwich.edgeCov_glueAt {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} (r₁ : V₁) {D₂ : Digraph V₂} (r₂ : V₂)
    (S₁ : Sandwich D₁) (S₂ : Sandwich D₂)
    (a b : V₂ ⊕ {y : V₁ // y ≠ r₁}) (hab : (Digraph.glueAt D₁ r₁ D₂ r₂).Adj a b) :
    (S₁.glueAt r₁ r₂ S₂).edgeCov a b =
      match a, b with
      | Sum.inl x, Sum.inl y => S₂.edgeCov x y
      | Sum.inl _, Sum.inr y => S₁.edgeCov r₁ y.1
      | Sum.inr x, Sum.inl _ => S₁.edgeCov x.1 r₁
      | Sum.inr x, Sum.inr y => S₁.edgeCov x.1 y.1 := by
  unfold Sandwich.glueAt
  rw [Sandwich.edgeCov_add]
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      have hne : x ≠ y := fun h => by subst h; exact D₂.loopless x hab
      have hno : ¬ ∃ u₁ v₁, glueIn₁ r₁ r₂ u₁ = Sum.inl x ∧ glueIn₁ r₁ r₂ v₁ = Sum.inl y := by
        rintro ⟨u₁, v₁, hu, hv⟩
        by_cases h1 : u₁ = r₁ <;> by_cases h2 : v₁ = r₁ <;> simp [glueIn₁, h1, h2] at hu hv
        exact hne (hu.symm.trans hv)
      rw [Sandwich.edgeCov_map_eq_zero (glueIn₁ r₁ r₂) _ (glueIn₁_injective r₁ r₂) S₁ hno,
        Sandwich.edgeCov_map_apply Sum.inl _ Sum.inl_injective, zero_add]
    | inr y =>
      rcases hab with ⟨hx, _⟩; subst hx
      have h1 : (S₁.map (glueIn₁ r₁ x) (glueIn₁_isHom D₁ r₁ D₂ x)).edgeCov (Sum.inl x) (Sum.inr y) =
          S₁.edgeCov r₁ y.1 := by
        have ha : (Sum.inl x : V₂ ⊕ {y : V₁ // y ≠ r₁}) = glueIn₁ r₁ x r₁ := by simp [glueIn₁]
        have hb : (Sum.inr y : V₂ ⊕ {y : V₁ // y ≠ r₁}) = glueIn₁ r₁ x y.1 := by simp [glueIn₁, y.2]
        rw [ha, hb, Sandwich.edgeCov_map_apply (glueIn₁ r₁ x) _ (glueIn₁_injective r₁ x)]
      have hno : ¬ ∃ u₂ v₂, (Sum.inl u₂ : V₂ ⊕ {y : V₁ // y ≠ r₁}) = Sum.inl x ∧ (Sum.inl v₂ : V₂ ⊕ {y : V₁ // y ≠ r₁}) = Sum.inr y := by
        rintro ⟨_, _, _, h⟩; cases h
      rw [h1, Sandwich.edgeCov_map_eq_zero Sum.inl _ Sum.inl_injective S₂ hno, add_zero]
  | inr x =>
    cases b with
    | inl y =>
      rcases hab with ⟨hy, _⟩; subst hy
      have h1 : (S₁.map (glueIn₁ r₁ y) (glueIn₁_isHom D₁ r₁ D₂ y)).edgeCov (Sum.inr x) (Sum.inl y) =
          S₁.edgeCov x.1 r₁ := by
        have ha : (Sum.inr x : V₂ ⊕ {y : V₁ // y ≠ r₁}) = glueIn₁ r₁ y x.1 := by simp [glueIn₁, x.2]
        have hb : (Sum.inl y : V₂ ⊕ {y : V₁ // y ≠ r₁}) = glueIn₁ r₁ y r₁ := by simp [glueIn₁]
        rw [ha, hb, Sandwich.edgeCov_map_apply (glueIn₁ r₁ y) _ (glueIn₁_injective r₁ y)]
      have hno : ¬ ∃ u₂ v₂, (Sum.inl u₂ : V₂ ⊕ {y : V₁ // y ≠ r₁}) = Sum.inr x ∧ (Sum.inl v₂ : V₂ ⊕ {y : V₁ // y ≠ r₁}) = Sum.inl y := by
        rintro ⟨_, _, h, _⟩; cases h
      rw [h1, Sandwich.edgeCov_map_eq_zero Sum.inl _ Sum.inl_injective S₂ hno, add_zero]
    | inr y =>
      have h1 : (S₁.map (glueIn₁ r₁ r₂) (glueIn₁_isHom D₁ r₁ D₂ r₂)).edgeCov (Sum.inr x) (Sum.inr y) =
          S₁.edgeCov x.1 y.1 := by
        have ha : (Sum.inr x : V₂ ⊕ {y : V₁ // y ≠ r₁}) = glueIn₁ r₁ r₂ x.1 := by simp [glueIn₁, x.2]
        have hb : (Sum.inr y : V₂ ⊕ {y : V₁ // y ≠ r₁}) = glueIn₁ r₁ r₂ y.1 := by simp [glueIn₁, y.2]
        rw [ha, hb, Sandwich.edgeCov_map_apply (glueIn₁ r₁ r₂) _ (glueIn₁_injective r₁ r₂)]
      have hno : ¬ ∃ u₂ v₂, (Sum.inl u₂ : V₂ ⊕ {y : V₁ // y ≠ r₁}) = Sum.inr x ∧ (Sum.inl v₂ : V₂ ⊕ {y : V₁ // y ≠ r₁}) = Sum.inr y := by
        rintro ⟨_, _, h, _⟩; cases h
      rw [h1, Sandwich.edgeCov_map_eq_zero Sum.inl _ Sum.inl_injective S₂ hno, add_zero]

/-- **Valid Glued Sandwich Theorem**:
If `S₁` is a valid sandwich on `D₁` and `S₂` is a valid sandwich on `D₂` with
`S₁.vertCov r₁ + S₂.vertCov r₂ ≤ 1`, then `S₁.glueAt r₁ r₂ S₂` is a valid sandwich
on `Digraph.glueAt D₁ r₁ D₂ r₂` with root coverage `S₁.vertCov r₁ + S₂.vertCov r₂`. -/
theorem IsValidSandwich.glueAt {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {D₁ : Digraph V₁} [DecidableRel D₁.Adj] (r₁ : V₁)
    {D₂ : Digraph V₂} [DecidableRel D₂.Adj] (r₂ : V₂)
    {S₁ : Sandwich D₁} (h₁ : IsValidSandwich D₁ S₁)
    {S₂ : Sandwich D₂} (h₂ : IsValidSandwich D₂ S₂)
    (hroot : S₁.vertCov r₁ + S₂.vertCov r₂ ≤ 1) :
    IsValidSandwich (Digraph.glueAt D₁ r₁ D₂ r₂) (S₁.glueAt r₁ r₂ S₂) where
  edge_eq_one := by
    rintro ⟨a, b⟩ he
    have hadj : (Digraph.glueAt D₁ r₁ D₂ r₂).Adj a b := (mem_arcFinset _ _).mp he
    rw [Sandwich.edgeCov_glueAt r₁ r₂ S₁ S₂ a b hadj]
    cases a with
    | inl x =>
      cases b with
      | inl y => exact h₂.edge_eq_one (x, y) ((mem_arcFinset _ _).mpr hadj)
      | inr y => exact h₁.edge_eq_one (r₁, y.1) ((mem_arcFinset _ _).mpr hadj.2)
    | inr x =>
      cases b with
      | inl y => exact h₁.edge_eq_one (x.1, r₁) ((mem_arcFinset _ _).mpr hadj.2)
      | inr y => exact h₁.edge_eq_one (x.1, y.1) ((mem_arcFinset _ _).mpr hadj)
  vert_le_one := by
    intro z
    rw [Sandwich.vertCov_glueAt r₁ r₂ S₁ S₂ z]
    cases z with
    | inl y =>
      by_cases hy : y = r₂
      · subst hy; simpa using hroot
      · simp [hy, h₂.vert_le_one y]
    | inr x => exact h₁.vert_le_one x.1
  p11_bal := by
    unfold Sandwich.glueAt
    refine Sandwich.p11Balanced_add ?_ ?_
    · unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact h₁.p11_bal
    · unfold Sandwich.p11Balanced; simp only [Sandwich.kindWeight_map]; exact h₂.p11_bal

private lemma exists_cycle_of_map_on_support {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {v : α} (p : G₁.Walk v v) (hp : p.IsCycle) (f : α → β)
    (hinj : ∀ a ∈ p.support, ∀ b ∈ p.support, f a = f b → a = b)
    (hhom : ∀ a ∈ p.support, ∀ b ∈ p.support, G₁.Adj a b → G₂.Adj (f a) (f b)) :
    ∃ p₂ : G₂.Walk (f v) (f v), p₂.IsCycle := by
  have hmap : ∀ {a b : α} (q : G₁.Walk a b),
      (∀ z ∈ q.support, z ∈ p.support) →
      ∃ q₂ : G₂.Walk (f a) (f b),
        q₂.support = q.support.map f ∧ q₂.edges = q.edges.map (Sym2.map f) ∧ q₂.length = q.length := by
    intro a b q hq
    induction q with
    | nil => exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons u w z huw q' ih =>
      obtain ⟨q₂', hsup', hedg', hlen'⟩ := ih fun x hx => hq x (List.mem_cons_of_mem _ hx)
      have hadj : G₂.Adj (f u) (f w) :=
        hhom u (hq u (List.mem_cons_self ..))
          w (hq w (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))) huw
      exact ⟨.cons hadj q₂', by simp [hsup'], by simp [hedg'], by simp [hlen']⟩
  obtain ⟨p₂, hsup₂, hedg₂, hlen₂⟩ := hmap p fun _ h => h
  have hsym_inj : ∀ e₁ ∈ p.edges, ∀ e₂ ∈ p.edges, Sym2.map f e₁ = Sym2.map f e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    refine Sym2.ind (fun a b => Sym2.ind (fun c d => ?_) e₂) e₁ he₁ he₂ heq
    intro h1 h2 hmap_eq
    have ha : a ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p h1
    have hb : b ∈ p.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p h1
    have hc : c ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p h2
    have hd : d ∈ p.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p h2
    simp only [Sym2.map_mk, Sym2.eq_iff] at hmap_eq
    rcases hmap_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [hinj a ha c hc h1', hinj b hb d hd h2']
    · rw [hinj a ha d hd h1', hinj b hb c hc h2', Sym2.eq_swap]
  refine ⟨p₂, (SimpleGraph.Walk.isCycle_def p₂).mpr ⟨?_, ?_, ?_⟩⟩
  · refine ⟨?_⟩; rw [hedg₂]; exact hp.edges_nodup.map_on hsym_inj
  · intro hnil; have h3 := hp.three_le_length; rw [← hlen₂, hnil] at h3; simp at h3
  · rw [show p₂.support.tail = p.support.tail.map f by rw [hsup₂, List.map_tail]]
    exact hp.support_nodup.map_on fun a ha b hb hab =>
      hinj a (List.mem_of_mem_tail ha) b (List.mem_of_mem_tail hb) hab

/-- Gluing two finite oriented forests at a single vertex yields a finite oriented forest. -/
theorem IsForest.glueAt {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {D₁ : Digraph V₁} (h₁ : D₁.IsForest) (r₁ : V₁)
    {D₂ : Digraph V₂} (h₂ : D₂.IsForest) (r₂ : V₂) :
    (Digraph.glueAt D₁ r₁ D₂ r₂).IsForest := by
  refine ⟨?_, ?_⟩
  · intro a b hab hba
    cases a with
    | inl x => cases b with
      | inl y => exact h₂.1 x y hab hba
      | inr y => exact h₁.1 r₁ y.1 hab.2 hba.2
    | inr x => cases b with
      | inl y => exact h₁.1 x.1 r₁ hab.2 hba.2
      | inr y => exact h₁.1 x.1 y.1 hab hba
  · intro v p hp
    have hpass : ∀ {a b : V₂ ⊕ {y : V₁ // y ≠ r₁}}
        (q : (Digraph.glueAt D₁ r₁ D₂ r₂).underlying.Walk a b),
        (∀ x, a = Sum.inr x → (∀ y, b = Sum.inl y → Sum.inl r₂ ∈ q.support)) := by
      intro a b q
      induction q with
      | nil => intro x ha y hb; rw [ha] at hb; cases hb
      | @cons u w z huw q' ih =>
        intro x hu y hz; subst hu
        cases w with
        | inl y' =>
          have hy' : y' = r₂ := by rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
          subst hy'
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q')
        | inr x' => exact List.mem_cons_of_mem _ (ih x' rfl y hz)
    have hnot_both : ¬ ((∃ y, y ≠ r₂ ∧ Sum.inl y ∈ p.support) ∧ (∃ x, Sum.inr x ∈ p.support)) := by
      rintro ⟨⟨y, hy, hmem_y⟩, ⟨x, hmem_x⟩⟩
      let p' := p.rotate (Sum.inr x) hmem_x
      have hp' : p'.IsCycle := hp.rotate hmem_x
      have hy' : Sum.inl y ∈ p'.support := by
        rw [SimpleGraph.Walk.mem_support_rotate_iff]; exact hmem_y
      let q₁ := p'.takeUntil (Sum.inl y) hy'
      let q₂ := p'.dropUntil (Sum.inl y) hy'
      have hmem1 : Sum.inl r₂ ∈ q₁.support := hpass q₁ x rfl y rfl
      have hmem2 : Sum.inl r₂ ∈ q₂.support := by
        have := hpass q₂.reverse x rfl y rfl
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
      have happ : q₁.append q₂ = p' := SimpleGraph.Walk.take_spec p' hy'
      have hsup : p'.support = q₁.support ++ q₂.support.tail := by
        rw [← happ, SimpleGraph.Walk.support_append]
      have hnodup : p'.support.tail.Nodup := hp'.support_nodup
      have hr2_ne_x : (Sum.inl r₂ : V₂ ⊕ {y : V₁ // y ≠ r₁}) ≠ Sum.inr x := by intro h; cases h
      have hr2_ne_y : (Sum.inl r₂ : V₂ ⊕ {y : V₁ // y ≠ r₁}) ≠ Sum.inl y := fun h => hy (Sum.inl.inj h).symm
      have h1_tail : Sum.inl r₂ ∈ q₁.support.tail := by
        cases hq : q₁.support with
        | nil => exact absurd (SimpleGraph.Walk.support_ne_nil q₁) (by simp [hq])
        | cons a tl =>
          have ha : a = Sum.inr x := by simpa [hq] using SimpleGraph.Walk.head_support q₁
          rw [hq] at hmem1
          rcases List.mem_cons.mp hmem1 with rfl | htl
          · exact absurd ha hr2_ne_x
          · exact htl
      have h2_tail : Sum.inl r₂ ∈ q₂.support.tail := by
        cases hq : q₂.support with
        | nil => exact absurd (SimpleGraph.Walk.support_ne_nil q₂) (by simp [hq])
        | cons a tl =>
          have ha : a = Sum.inl y := by simpa [hq] using SimpleGraph.Walk.head_support q₂
          rw [hq] at hmem2
          rcases List.mem_cons.mp hmem2 with rfl | htl
          · exact absurd ha hr2_ne_y
          · exact htl
      have htail_eq : p'.support.tail = q₁.support.tail ++ q₂.support.tail := by
        rw [hsup, List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil q₁)]
      rw [htail_eq, List.nodup_append] at hnodup
      exact hnodup.2.2 _ h1_tail _ h2_tail rfl
    by_cases hex_r : ∃ x, Sum.inr x ∈ p.support
    · let proj₁ : V₂ ⊕ {y : V₁ // y ≠ r₁} → V₁ := fun z =>
        match z with | Sum.inl _ => r₁ | Sum.inr x => x.1
      have hall₁ : ∀ z ∈ p.support, z = Sum.inl r₂ ∨ ∃ x, z = Sum.inr x := by
        intro z hz; cases z with
        | inl y =>
          by_cases hy : y = r₂
          · left; rw [hy]
          · exfalso; exact hnot_both ⟨⟨y, hy, hz⟩, hex_r⟩
        | inr x => right; exact ⟨x, rfl⟩
      obtain ⟨p₁, hp₁⟩ := exists_cycle_of_map_on_support (G₂ := D₁.underlying) p hp proj₁
        (fun a ha b hb hab => by
          rcases hall₁ a ha with rfl | ⟨xa, rfl⟩ <;> rcases hall₁ b hb with rfl | ⟨xb, rfl⟩
          · rfl
          · exact absurd hab.symm xb.2
          · exact absurd hab xa.2
          · exact congrArg Sum.inr (Subtype.ext hab))
        (fun a ha b hb hab => by
          cases a with
          | inl x => cases b with
            | inl y =>
              have hx : x = r₂ := by rcases hall₁ (Sum.inl x) ha with h | ⟨_, h⟩; exact Sum.inl.inj h; cases h
              have hy : y = r₂ := by rcases hall₁ (Sum.inl y) hb with h | ⟨_, h⟩; exact Sum.inl.inj h; cases h
              rw [hx, hy] at hab; exact absurd hab ((Digraph.glueAt D₁ r₁ D₂ r₂).underlying.loopless.irrefl _)
            | inr y => rcases hab with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h
          | inr x => cases b with
            | inl y => rcases hab with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h
            | inr y => exact hab)
      exact h₁.2 p₁ hp₁
    · let proj₂ : V₂ ⊕ {y : V₁ // y ≠ r₁} → V₂ := fun z =>
        match z with | Sum.inl y => y | Sum.inr _ => r₂
      have hall₂ : ∀ z ∈ p.support, ∃ y, z = Sum.inl y := by
        intro z hz; cases z with
        | inl y => exact ⟨y, rfl⟩
        | inr x => exfalso; exact hex_r ⟨x, hz⟩
      obtain ⟨p₂, hp₂⟩ := exists_cycle_of_map_on_support (G₂ := D₂.underlying) p hp proj₂
        (fun a ha b hb hab => by
          obtain ⟨ya, rfl⟩ := hall₂ a ha
          obtain ⟨yb, rfl⟩ := hall₂ b hb
          exact congrArg Sum.inl hab)
        (fun a ha b hb hab => by
          obtain ⟨ya, rfl⟩ := hall₂ a ha
          obtain ⟨yb, rfl⟩ := hall₂ b hb
          exact hab)
      exact h₂.2 p₂ hp₂

/-- **Glued Sandwich TAS Corollary**:
Gluing two forests with valid sandwiches whose root coverages satisfy `S₁.vertCov r₁ + S₂.vertCov r₂ ≤ 1`
produces a TAS forest! -/
theorem isTAS_of_glued_sandwiches {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {D₁ : Digraph V₁} [DecidableRel D₁.Adj] (h₁ : D₁.IsForest) (r₁ : V₁)
    {D₂ : Digraph V₂} [DecidableRel D₂.Adj] (h₂ : D₂.IsForest) (r₂ : V₂)
    {S₁ : Sandwich D₁} (hv₁ : IsValidSandwich D₁ S₁)
    {S₂ : Sandwich D₂} (hv₂ : IsValidSandwich D₂ S₂)
    (hroot : S₁.vertCov r₁ + S₂.vertCov r₂ ≤ 1) :
    (Digraph.glueAt D₁ r₁ D₂ r₂).IsTAS :=
  (hv₁.glueAt r₁ r₂ hv₂ hroot).isTAS (h₁.glueAt r₁ h₂ r₂)

end Gluing

end Digraph
end TasTrees
