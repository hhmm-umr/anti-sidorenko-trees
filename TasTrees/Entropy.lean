import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Measure-Theory-Free Finite Shannon Entropy

This module provides finite-support discrete Shannon entropy (`ent`, in nats using `Real.log`),
marginal pushforwards (`push`), conditional distributions (`condDist`), and Markov extensions
(`markovExtend`), together with:
- `ent_nonneg`: nonnegativity for probability distributions,
- `ent_le_log_card`: maximality of the uniform distribution (`ent μ ≤ log |S|`),
- `ent_uniform`: exact value `ent (uniform hS) = log |S|`,
- `ent_prod_chain`: exact chain rule `H(X, Y) = H(X) + ∑_x P(X=x) H(Y | X=x)`,
- `ent_prod_sub_le_sum_log`: upper bound on conditional entropy from fiber support sizes,
- `ent_markovExtend`: exact entropy `H(X, Y) = H(X) + H(f(X), Y) - H(f(X))` for Markov extensions.
-/

open Finset BigOperators

namespace TasTrees
namespace Entropy

variable {α β γ : Type*}

/-- A finite probability distribution on `α`. -/
structure ProbDist (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ x, 0 ≤ p x
  sum_eq_one : ∑ x : α, p x = 1

namespace ProbDist

variable [Fintype α] [Fintype β] [Fintype γ]

lemma le_one (μ : ProbDist α) (x : α) : μ.p x ≤ 1 := by
  rw [← μ.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => μ.nonneg y) (mem_univ x)

/-- Shannon entropy (in nats): `H(μ) = - ∑ x, μ(x) log μ(x)`. -/
noncomputable def ent (μ : ProbDist α) : ℝ :=
  - ∑ x : α, μ.p x * Real.log (μ.p x)

lemma ent_nonneg (μ : ProbDist α) : 0 ≤ μ.ent := by
  unfold ent
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun x _ => ?_
  by_cases h0 : μ.p x = 0
  · simp [h0]
  · have hpos : 0 < μ.p x := lt_of_le_of_ne (μ.nonneg x) (Ne.symm h0)
    have hlog : Real.log (μ.p x) ≤ 0 := Real.log_nonpos (le_of_lt hpos) (μ.le_one x)
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hlog

/-- Maximality of the uniform distribution: if `μ` is supported on `S`, then `H(μ) ≤ log |S|`. -/
theorem ent_le_log_card (μ : ProbDist α) {S : Finset α} (hS : S.Nonempty)
    (hsupp : ∀ x, x ∉ S → μ.p x = 0) :
    μ.ent ≤ Real.log (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsumS : ∑ x ∈ S, μ.p x = 1 := by
    rw [← μ.sum_eq_one]
    exact Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hsupp x hx)
  have hentS : μ.ent = - ∑ x ∈ S, μ.p x * Real.log (μ.p x) := by
    unfold ent
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hsupp x hx])).symm
  have hpt : ∀ x ∈ S, - (μ.p x * Real.log (μ.p x)) - μ.p x * Real.log (S.card : ℝ) ≤
      (1 : ℝ) / (S.card : ℝ) - μ.p x := by
    intro x _
    by_cases h0 : μ.p x = 0
    · simp only [h0, zero_mul, neg_zero, sub_zero]
      exact div_nonneg zero_le_one (le_of_lt hSpos)
    · have hp : 0 < μ.p x := lt_of_le_of_ne (μ.nonneg x) (Ne.symm h0)
      have harg : 0 < 1 / ((S.card : ℝ) * μ.p x) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
      have hlog_eq : Real.log (1 / ((S.card : ℝ) * μ.p x)) =
          - Real.log (S.card : ℝ) - Real.log (μ.p x) := by
        rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hSpos) (ne_of_gt hp)]
        ring
      have hrhs : μ.p x * (1 / ((S.card : ℝ) * μ.p x) - 1) = (1 : ℝ) / (S.card : ℝ) - μ.p x := by
        field_simp [ne_of_gt hp, ne_of_gt hSpos]
      rw [hlog_eq, hrhs] at hmul
      linarith
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul] at hsum
  rw [hsumS, one_mul, mul_one_div_cancel (ne_of_gt hSpos), sub_self] at hsum
  rw [hentS]
  linarith

/-- Uniform distribution on a nonempty `Finset S`. -/
noncomputable def uniform {S : Finset α} [DecidableEq α] (hS : S.Nonempty) : ProbDist α where
  p x := if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
  nonneg x := by split_ifs <;> positivity
  sum_eq_one := by
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hS.card_pos)
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos]

lemma ent_uniform {S : Finset α} [DecidableEq α] (hS : S.Nonempty) :
    (uniform hS).ent = Real.log (S.card : ℝ) := by
  have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hS.card_pos)
  unfold ent uniform
  dsimp
  have hsum : ∑ x : α, (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) *
      Real.log (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) =
      ∑ x ∈ S, ((1 : ℝ) / (S.card : ℝ)) * Real.log ((1 : ℝ) / (S.card : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun x hx => by simp [hx]
    · intro x _ hx; simp [hx]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hpos, one_mul,
    one_div, Real.log_inv, neg_neg]

/-- Pushforward (marginal) of `μ` along `f : α → β`. -/
def push [DecidableEq β] (μ : ProbDist α) (f : α → β) : ProbDist β where
  p y := ∑ x ∈ Finset.univ.filter (fun x => f x = y), μ.p x
  nonneg y := Finset.sum_nonneg fun x _ => μ.nonneg x
  sum_eq_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => mem_univ _) μ.p
    rw [h, μ.sum_eq_one]

lemma push_p_eq_zero_iff [DecidableEq β] (μ : ProbDist α) (f : α → β) (y : β) :
    (μ.push f).p y = 0 ↔ ∀ x, f x = y → μ.p x = 0 := by
  dsimp [push]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => μ.nonneg x)]
  simp

lemma push_p_pos_iff [DecidableEq β] (μ : ProbDist α) (f : α → β) (y : β) :
    0 < (μ.push f).p y ↔ ∃ x, f x = y ∧ 0 < μ.p x := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hz : (μ.push f).p y = 0 := (push_p_eq_zero_iff μ f y).mpr fun x hx =>
      le_antisymm (hnone x hx) (μ.nonneg x)
    linarith
  · rintro ⟨x, rfl, hx⟩
    dsimp [push]
    exact lt_of_lt_of_le hx (Finset.single_le_sum (fun z _ => μ.nonneg z) (by simp))

lemma push_comp [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : ProbDist α) (f : α → β) (g : β → γ) :
    (μ.push f).push g = μ.push (g ∘ f) := by
  have hp : ∀ z : γ, ((μ.push f).push g).p z = (μ.push (g ∘ f)).p z := by
    intro z
    dsimp [push, Function.comp]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp
    · intro y₁ _ y₂ _ hne
      change Disjoint (Finset.univ.filter (fun x => f x = y₁))
        (Finset.univ.filter (fun x => f x = y₂))
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  cases h1 : (μ.push f).push g
  cases h2 : μ.push (g ∘ f)
  congr 1
  funext z
  have := hp z
  rw [h1, h2] at this
  exact this

lemma ent_push_equiv [DecidableEq β] (μ : ProbDist α) (e : α ≃ β) :
    (μ.push e).ent = μ.ent := by
  unfold ent
  congr 1
  have hp : ∀ y : β, (μ.push e).p y = μ.p (e.symm y) := by
    intro y
    dsimp [push]
    have hfilt : Finset.univ.filter (fun x => e x = y) = {e.symm y} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact (e.eq_symm_apply).symm
    rw [hfilt, Finset.sum_singleton]
  simp_rw [hp]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma ent_push_prod_swap [DecidableEq α] [DecidableEq β] (μ : ProbDist (α × β)) :
    (μ.push Prod.swap).ent = μ.ent :=
  ent_push_equiv μ (Equiv.prodComm α β)

lemma push_fst_p [DecidableEq α] (μ : ProbDist (α × β)) (x : α) :
    (μ.push Prod.fst).p x = ∑ y : β, μ.p (x, y) := by
  dsimp [push]
  refine (Finset.sum_bij (fun y _ => (x, y)) ?_ ?_ ?_ ?_).symm
  · intro y _; simp
  · intro y₁ _ y₂ _ h; exact congrArg Prod.snd h
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    exact ⟨p.2, mem_univ _, Prod.ext hp.symm rfl⟩
  · intro _ _; rfl

/-- Conditional distribution of `Y` given `X = x` for a joint distribution `μ` on `α × β`. -/
noncomputable def condDist [DecidableEq α] (μ : ProbDist (α × β)) (x : α)
    (hx : 0 < (μ.push Prod.fst).p x) : ProbDist β where
  p y := μ.p (x, y) / (μ.push Prod.fst).p x
  nonneg y := div_nonneg (μ.nonneg (x, y)) (le_of_lt hx)
  sum_eq_one := by
    rw [← Finset.sum_div, ← push_fst_p, div_self (ne_of_gt hx)]

/-- Exact chain rule for a joint distribution on `α × β`:
`H(X, Y) = H(X) + ∑_{x : P(X=x)>0} P(X=x) H(Y | X=x)`. -/
theorem ent_prod_chain [DecidableEq α] (μ : ProbDist (α × β)) :
    μ.ent = (μ.push Prod.fst).ent +
      ∑ x : α, if hx : 0 < (μ.push Prod.fst).p x
        then (μ.push Prod.fst).p x * (μ.condDist x hx).ent else 0 := by
  have hpt : ∀ x : α,
      - (∑ y : β, μ.p (x, y) * Real.log (μ.p (x, y))) =
      - ((μ.push Prod.fst).p x * Real.log ((μ.push Prod.fst).p x)) +
      (if hx : 0 < (μ.push Prod.fst).p x
        then (μ.push Prod.fst).p x * (μ.condDist x hx).ent else 0) := by
    intro x
    by_cases hx : 0 < (μ.push Prod.fst).p x
    · simp only [hx, ↓reduceDIte]
      unfold ent condDist
      dsimp
      rw [mul_neg, Finset.mul_sum]
      have hterm : ∀ y : β, μ.p (x, y) * Real.log (μ.p (x, y)) =
          μ.p (x, y) * Real.log ((μ.push Prod.fst).p x) +
          (μ.push Prod.fst).p x * ((μ.p (x, y) / (μ.push Prod.fst).p x) *
            Real.log (μ.p (x, y) / (μ.push Prod.fst).p x)) := by
        intro y
        by_cases hy : μ.p (x, y) = 0
        · simp [hy]
        · have hypos : 0 < μ.p (x, y) := lt_of_le_of_ne (μ.nonneg _) (Ne.symm hy)
          rw [Real.log_div (ne_of_gt hypos) (ne_of_gt hx)]
          field_simp [ne_of_gt hx]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← push_fst_p]
      ring
    · simp only [hx, ↓reduceDIte]
      have hx0 : (μ.push Prod.fst).p x = 0 :=
        le_antisymm (not_lt.mp hx) ((μ.push Prod.fst).nonneg x)
      have hy0 : ∀ y : β, μ.p (x, y) = 0 := fun y =>
        ((push_p_eq_zero_iff μ Prod.fst x).mp hx0) (x, y) rfl
      simp [hx0, hy0]
  have hlhs : μ.ent = ∑ x : α, - ∑ y : β, μ.p (x, y) * Real.log (μ.p (x, y)) := by
    unfold ent; rw [Fintype.sum_prod_type, Finset.sum_neg_distrib]
  have hrhs1 : (μ.push Prod.fst).ent =
      ∑ x : α, - ((μ.push Prod.fst).p x * Real.log ((μ.push Prod.fst).p x)) := by
    unfold ent; rw [Finset.sum_neg_distrib]
  rw [hlhs, hrhs1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => hpt x

/-- Upper bound on conditional entropy from fiber support sizes:
`H(X, Y) - H(X) ≤ ∑_{x : P(X=x)>0} P(X=x) log |S(x)|`. -/
theorem ent_prod_sub_le_sum_log [DecidableEq α] (μ : ProbDist (α × β))
    (S : α → Finset β)
    (hS : ∀ x, 0 < (μ.push Prod.fst).p x → (S x).Nonempty)
    (hsupp : ∀ x y, 0 < μ.p (x, y) → y ∈ S x) :
    μ.ent - (μ.push Prod.fst).ent ≤
      ∑ x : α, if 0 < (μ.push Prod.fst).p x
        then (μ.push Prod.fst).p x * Real.log ((S x).card : ℝ) else 0 := by
  rw [ent_prod_chain μ, add_sub_cancel_left]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : 0 < (μ.push Prod.fst).p x
  · simp only [hx, ↓reduceDIte, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hx)
    refine ent_le_log_card (μ.condDist x hx) (hS x hx) ?_
    intro y hy
    dsimp [condDist]
    by_contra hne
    have hpy : 0 < μ.p (x, y) := by
      rcases eq_or_lt_of_le (μ.nonneg (x, y)) with h0 | hpos
      · exact False.elim (hne (by simp [← h0]))
      · exact hpos
    exact hy (hsupp x y hpy)
  · simp only [hx, ↓reduceDIte, ↓reduceIte, le_rfl]

/-- Markov extension of `μ` on `α` by a kernel `q` on `γ × β` along `f : α → γ`
with `μ.push f = q.push Prod.fst`. -/
noncomputable def markovExtend [DecidableEq γ] [DecidableEq β]
    (μ : ProbDist α) (f : α → γ) (q : ProbDist (γ × β))
    (hmarg : μ.push f = q.push Prod.fst) : ProbDist (α × β) where
  p p := if (q.push Prod.fst).p (f p.1) = 0 then 0
         else μ.p p.1 * (q.p (f p.1, p.2) / (q.push Prod.fst).p (f p.1))
  nonneg p := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (μ.nonneg p.1) (div_nonneg (q.nonneg _) ((q.push Prod.fst).nonneg _))
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : α,
        ∑ y : β, (if (q.push Prod.fst).p (f x) = 0 then 0
          else μ.p x * (q.p (f x, y) / (q.push Prod.fst).p (f x))) = μ.p x := by
      intro x
      by_cases h0 : (q.push Prod.fst).p (f x) = 0
      · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
        have hf0 : (μ.push f).p (f x) = 0 := by rw [hmarg]; exact h0
        exact ((push_p_eq_zero_iff μ f (f x)).mp hf0 x rfl).symm
      · simp only [h0, ↓reduceIte]
        rw [← Finset.mul_sum, ← Finset.sum_div, ← push_fst_p, div_self h0, mul_one]
    simp_rw [hinner]
    exact μ.sum_eq_one

lemma markovExtend_push_fst [DecidableEq α] [DecidableEq γ] [DecidableEq β]
    (μ : ProbDist α) (f : α → γ) (q : ProbDist (γ × β))
    (hmarg : μ.push f = q.push Prod.fst) :
    (markovExtend μ f q hmarg).push Prod.fst = μ := by
  have hp : ∀ x : α, ((markovExtend μ f q hmarg).push Prod.fst).p x = μ.p x := by
    intro x
    rw [push_fst_p]
    dsimp only [markovExtend]
    by_cases h0 : (q.push Prod.fst).p (f x) = 0
    · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
      have hf0 : (μ.push f).p (f x) = 0 := by rw [hmarg]; exact h0
      exact ((push_p_eq_zero_iff μ f (f x)).mp hf0 x rfl).symm
    · simp only [h0, ↓reduceIte]
      rw [← Finset.mul_sum, ← Finset.sum_div, ← push_fst_p, div_self h0, mul_one]
  cases h1 : (markovExtend μ f q hmarg).push Prod.fst
  cases μ
  congr 1
  funext x
  have := hp x
  rw [h1] at this
  exact this

lemma markovExtend_push_pair [DecidableEq γ] [DecidableEq β]
    (μ : ProbDist α) (f : α → γ) (q : ProbDist (γ × β))
    (hmarg : μ.push f = q.push Prod.fst) :
    (markovExtend μ f q hmarg).push (fun p => (f p.1, p.2)) = q := by
  have hp : ∀ z : γ × β, ((markovExtend μ f q hmarg).push (fun p => (f p.1, p.2))).p z = q.p z := by
    rintro ⟨c, y⟩
    change ∑ p ∈ Finset.univ.filter (fun p : α × β => (f p.1, p.2) = (c, y)),
      (markovExtend μ f q hmarg).p p = q.p (c, y)
    have hsum : ∑ p ∈ Finset.univ.filter (fun p : α × β => (f p.1, p.2) = (c, y)),
        (markovExtend μ f q hmarg).p p =
        ∑ x ∈ Finset.univ.filter (fun x : α => f x = c),
          (if (q.push Prod.fst).p c = 0 then 0
           else μ.p x * (q.p (c, y) / (q.push Prod.fst).p c)) := by
      refine (Finset.sum_bij (fun x _ => (x, y)) ?_ ?_ ?_ ?_).symm
      · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact Prod.ext hx rfl
      · intro x₁ _ x₂ _ h; exact congrArg Prod.fst h
      · intro p hp
        simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp
        exact ⟨p.1, by simp [hp.1], Prod.ext rfl hp.2.symm⟩
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        dsimp only [markovExtend]
        rw [hx]
    rw [hsum]
    by_cases h0 : (q.push Prod.fst).p c = 0
    · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
      exact ((push_p_eq_zero_iff q Prod.fst c).mp h0 (c, y) rfl).symm
    · simp only [h0, ↓reduceIte, ← Finset.sum_mul]
      have hfx : ∑ x ∈ Finset.univ.filter (fun x : α => f x = c), μ.p x = (q.push Prod.fst).p c := by
        change (μ.push f).p c = (q.push Prod.fst).p c
        rw [hmarg]
      rw [hfx, mul_div_cancel₀ _ h0]
  cases h1 : (markovExtend μ f q hmarg).push (fun p => (f p.1, p.2))
  cases q
  congr 1
  funext z
  have := hp z
  rw [h1] at this
  exact this

/-- Exact entropy of a Markov extension:
`H(X, Y) = H(X) + H(f(X), Y) - H(f(X))`. -/
theorem ent_markovExtend [DecidableEq α] [DecidableEq γ] [DecidableEq β]
    (μ : ProbDist α) (f : α → γ) (q : ProbDist (γ × β))
    (hmarg : μ.push f = q.push Prod.fst) :
    (markovExtend μ f q hmarg).ent = μ.ent + q.ent - (q.push Prod.fst).ent := by
  have h1 := ent_prod_chain (markovExtend μ f q hmarg)
  have h2 := ent_prod_chain q
  have hcond :
      (∑ x : α, if hx : 0 < ((markovExtend μ f q hmarg).push Prod.fst).p x
        then ((markovExtend μ f q hmarg).push Prod.fst).p x *
          ((markovExtend μ f q hmarg).condDist x hx).ent else 0) =
      (∑ c : γ, if hc : 0 < (q.push Prod.fst).p c
        then (q.push Prod.fst).p c * (q.condDist c hc).ent else 0) := by
    have hfx : ∀ x : α, ((markovExtend μ f q hmarg).push Prod.fst).p x = μ.p x := fun x => by
      rw [markovExtend_push_fst]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : 0 < (q.push Prod.fst).p c
    · simp only [hc, ↓reduceDIte]
      have hsumc : ∑ x ∈ Finset.univ.filter (fun x => f x = c), μ.p x = (q.push Prod.fst).p c := by
        change (μ.push f).p c = (q.push Prod.fst).p c; rw [hmarg]
      trans (∑ x ∈ Finset.univ.filter (fun x => f x = c), μ.p x) * (q.condDist c hc).ent
      swap
      · rw [hsumc]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and] at hx
      by_cases hxp : 0 < ((markovExtend μ f q hmarg).push Prod.fst).p x
      · rw [dite_eq_left_of_eq_true (eq_true hxp)]
        refine congrArg₂ (· * ·) (hfx x) ?_
        unfold ent
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [condDist]
        have hxpos : 0 < μ.p x := hfx x ▸ hxp
        have hfx_ne : (q.push Prod.fst).p (f x) ≠ 0 := by rw [hx]; exact ne_of_gt hc
        have h1' : (markovExtend μ f q hmarg).p (x, y) /
            ((markovExtend μ f q hmarg).push Prod.fst).p x =
            q.p (c, y) / (q.push Prod.fst).p c := by
          rw [hfx x]
          dsimp only [markovExtend]
          simp only [hx, ne_of_gt hc, ↓reduceIte]
          exact mul_div_cancel_left₀ _ (ne_of_gt hxpos)
        rw [h1']
      · simp only [hxp, ↓reduceDIte]
        have hx0 : μ.p x = 0 := le_antisymm (by rw [← hfx x]; exact not_lt.mp hxp) (μ.nonneg x)
        rw [hx0, zero_mul]
    · simp only [hc, ↓reduceDIte]
      have hc0 : (q.push Prod.fst).p c = 0 := le_antisymm (not_lt.mp hc) ((q.push Prod.fst).nonneg c)
      have hf0 : (μ.push f).p c = 0 := by rw [hmarg]; exact hc0
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and] at hx
      have hx0 : μ.p x = 0 := (push_p_eq_zero_iff μ f c).mp hf0 x hx
      have hnot : ¬ 0 < ((markovExtend μ f q hmarg).push Prod.fst).p x := by
        rw [hfx x, hx0]; exact lt_irrefl 0
      simp [hnot]
  rw [hcond] at h1
  have hfste : ((markovExtend μ f q hmarg).push Prod.fst).ent = μ.ent := by
    rw [markovExtend_push_fst]
  linarith

end ProbDist
end Entropy
end TasTrees
