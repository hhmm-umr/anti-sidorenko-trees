import TasTrees.SmallGraphs

/-!
# Elementary Cauchy–Schwarz Proof that `P_{2,2}` is Tournament Anti-Sidorenko

We prove Proposition 3.14 of Chen–Clemen–Noel (2026) — that the 2-block path
`P_{2,2}` (`0 → 1 → 2 ← 3 ← 4`) and its reverse (`0 ← 1 ← 2 → 3 → 4`) are
Tournament Anti-Sidorenko — by an entirely elementary finite-sum argument with
zero spectral theory:

For `U(x, y) = A*(x, y) - 1/2` (skew-symmetric with `U(x, y)^2 ≤ 1/4`),
setting `v(x) = ∑_y U(y, x)` and `w(x) = ∑_y v(y) U(y, x)`, we establish the exact
identity:
  `hom(P_{2,2}, A*) = (1/16) n^5 - (1/4) n^2 ∑_x v(x)^2 + ∑_x w(x)^2`,
and bound `∑_x w(x)^2 ≤ (1/4) n^2 ∑_x v(x)^2` directly by Cauchy–Schwarz.
-/

open Finset BigOperators

namespace TasTrees
namespace Digraph

/-- `P_{2,2}` (`P22_a`): `0 → 1 → 2 ← 3 ← 4` on `Fin 5`. -/
def pathP22 : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 3)
  loopless v h := by fin_cases v <;> simp at h

instance : DecidableRel pathP22.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 3)))

lemma arcCount_pathP22 : pathP22.arcCount = 4 := by decide

/-- `P22_b`: `0 ← 1 ← 2 → 3 → 4` on `Fin 5` (reverse of `pathP22`). -/
def pathP22Rev : Digraph (Fin 5) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
  loopless v h := by fin_cases v <;> simp at h

instance : DecidableRel pathP22Rev.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)))

lemma sum_skew_eq_zero {W : Type*} [Fintype W] (f : W → W → ℝ)
    (hf : ∀ x y, f y x = - f x y) :
    ∑ x : W, ∑ y : W, f x y = 0 := by
  have h1 : ∑ x : W, ∑ y : W, f x y = ∑ x : W, ∑ y : W, f y x := Finset.sum_comm
  have h2 : ∑ x : W, ∑ y : W, f y x = - ∑ x : W, ∑ y : W, f x y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => hf x y
  linarith

/-- Elementary Cauchy–Schwarz proof that `P_{2,2}` (`0 → 1 → 2 ← 3 ← 4`) is TAS. -/
theorem pathP22_isTAS : pathP22.IsTAS := by
  rw [isTAS_iff_homCount_le]
  intro W _ _ _ G _ hG
  rw [arcCount_pathP22, Fintype.card_fin]
  let n : ℝ := (Fintype.card W : ℝ)
  let A : W → W → ℝ := fun x y => if G.Adj x y then 1 else if x = y then (1 / 2 : ℝ) else 0
  let U : W → W → ℝ := fun x y => A x y - 1 / 2
  have hA_nonneg : ∀ x y, 0 ≤ A x y := by
    intro x y; dsimp [A]; split_ifs <;> norm_num
  have hA_ge_ind : ∀ x y, (if G.Adj x y then (1 : ℝ) else 0) ≤ A x y := by
    intro x y; dsimp [A]; split_ifs <;> norm_num
  have hA_eq : ∀ x y, A x y = 1 / 2 + U x y := fun x y => by dsimp [U]; ring
  have hU_skew : ∀ x y, U y x = - U x y := by
    intro x y
    dsimp [U, A]
    by_cases hxy : x = y
    · subst hxy
      have hnl : ¬ G.Adj x x := G.loopless x
      simp [hnl]
    · have hyx : y ≠ x := Ne.symm hxy
      rcases hG x y hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, hyx]; ring
      · simp [h1, h2, hxy]; ring
  have hU_sq : ∀ x y, U x y ^ 2 ≤ 1 / 4 := by
    intro x y
    dsimp [U, A]
    split_ifs <;> norm_num
  -- Step 1: Express `homCount pathP22 G` as `∑ z, (∑ x, ∑ y, 1_{x→y} 1_{y→z})^2 ≤ ∑ z, S(z)^2`.
  let S0 : W → ℝ := fun z =>
    ∑ x : W, ∑ y : W, (if G.Adj x y then (1 : ℝ) else 0) * (if G.Adj y z then (1 : ℝ) else 0)
  let S : W → ℝ := fun z => ∑ x : W, ∑ y : W, A x y * A y z
  have hhom_eq : (pathP22.homCount G : ℝ) = ∑ z : W, S0 z ^ 2 := by
    have hnat : pathP22.homCount G =
        ∑ z : W, ((Finset.univ : Finset (W × W)).filter (fun p => G.Adj p.1 p.2 ∧ G.Adj p.2 z)).card ^ 2 := by
      unfold homCount
      have hpart : pathP22.homFinset G =
          Finset.univ.biUnion (fun z : W => (pathP22.homFinset G).filter (fun f => f 2 = z)) := by
        ext f; simp
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [sq, ← Finset.card_product]
        refine Finset.card_bij
          (fun f _ => ((f 0, f 1), (f 4, f 3))) ?_ ?_ ?_
        · intro f hf
          rw [mem_filter, mem_homFinset] at hf
          rw [mem_product, mem_filter, mem_filter]
          refine ⟨⟨mem_univ _, hf.1 0 1 (by decide), hf.2 ▸ hf.1 1 2 (by decide)⟩,
                  ⟨mem_univ _, hf.1 4 3 (by decide), hf.2 ▸ hf.1 3 2 (by decide)⟩⟩
        · intro f₁ h₁ f₂ h₂ h
          rw [mem_filter] at h₁ h₂
          funext i; fin_cases i
          · exact congrArg (fun p => p.1.1) h
          · exact congrArg (fun p => p.1.2) h
          · exact h₁.2.trans h₂.2.symm
          · exact congrArg (fun p => p.2.2) h
          · exact congrArg (fun p => p.2.1) h
        · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
          rw [mem_product, mem_filter, mem_filter] at hp
          refine ⟨![a, b, z, d, c], ?_, rfl⟩
          rw [mem_filter, mem_homFinset]
          refine ⟨?_, rfl⟩
          intro u v huv
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hp.1.2.1
          · exact hp.1.2.2
          · exact hp.2.2.2
          · exact hp.2.2.1
      · intro z₁ _ z₂ _ hne
        change Disjoint ((pathP22.homFinset G).filter (fun f => f 2 = z₁))
          ((pathP22.homFinset G).filter (fun f => f 2 = z₂))
        rw [Finset.disjoint_left]
        intro f h1 h2
        rw [mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Nat.cast_pow]
    congr 1
    have hcard : (((Finset.univ : Finset (W × W)).filter (fun p => G.Adj p.1 p.2 ∧ G.Adj p.2 z)).card : ℝ) =
        S0 z := by
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj y z <;> simp [h1, h2]
    exact hcard
  have hS0_le_S : ∀ z, S0 z ≤ S z := fun z =>
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul (hA_ge_ind x y) (hA_ge_ind y z) (by split_ifs <;> norm_num) (hA_nonneg x y)
  have hS0_nonneg : ∀ z, 0 ≤ S0 z := fun z =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num
  have hhom_le : (pathP22.homCount G : ℝ) ≤ ∑ z : W, S z ^ 2 := by
    rw [hhom_eq]
    exact Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (hS0_nonneg z) (hS0_le_S z) 2
  -- Step 2: Expand `S z = (1/4) n^2 + (1/2) n v(z) + w(z)`.
  let v : W → ℝ := fun z => ∑ y : W, U y z
  let w : W → ℝ := fun z => ∑ y : W, v y * U y z
  have hv_sum : ∑ z : W, v z = 0 := sum_skew_eq_zero (fun z y => U y z) (fun x y => hU_skew y x)
  have hw_sum : ∑ z : W, w z = - ∑ y : W, v y ^ 2 := by
    calc
      ∑ z : W, ∑ y : W, v y * U y z
          = ∑ y : W, ∑ z : W, v y * U y z := Finset.sum_comm
      _ = ∑ y : W, v y * (∑ z : W, U y z) := by
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
      _ = ∑ y : W, v y * (- v y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        have : ∑ z : W, U y z = ∑ z : W, - U z y :=
          Finset.sum_congr rfl fun z _ => by rw [← hU_skew z y]
        rw [this, Finset.sum_neg_distrib]
      _ = - ∑ y : W, v y ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
  have hvw_sum : ∑ z : W, v z * w z = 0 := by
    have h1 : ∑ z : W, v z * w z = ∑ z : W, ∑ y : W, (v z * v y * U y z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp [w]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    exact sum_skew_eq_zero (fun z y => v z * v y * U y z) (fun z y => by rw [hU_skew z y]; ring)
  have hS_expand : ∀ z : W, S z = (1 / 4 : ℝ) * n ^ 2 + (1 / 2 : ℝ) * n * v z + w z := by
    intro z
    have hU0 : ∑ x : W, ∑ y : W, U x y = 0 := sum_skew_eq_zero U hU_skew
    have h1 : S z = ∑ x : W, ∑ y : W,
        ((1 / 4 : ℝ) + (1 / 2 : ℝ) * U x y + (1 / 2 : ℝ) * U y z + U x y * U y z) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hA_eq x y, hA_eq y z]; ring
    rw [h1]
    simp_rw [Finset.sum_add_distrib]
    have ht1 : ∑ _x : W, ∑ _y : W, (1 / 4 : ℝ) = (1 / 4 : ℝ) * n ^ 2 := by
      simp [n]; ring
    have ht2 : ∑ x : W, ∑ y : W, (1 / 2 : ℝ) * U x y = 0 := by
      simp_rw [← Finset.mul_sum]; rw [hU0, mul_zero]
    have ht3 : ∑ _x : W, ∑ y : W, (1 / 2 : ℝ) * U y z = (1 / 2 : ℝ) * n * v z := by
      simp_rw [← Finset.mul_sum]; simp [n, v]; ring
    have ht4 : ∑ x : W, ∑ y : W, U x y * U y z = w z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul]
    rw [ht1, ht2, ht3, ht4, add_zero]
  -- Step 3: Sum `S z ^ 2` over `z : W`.
  have hS_sq_sum : ∑ z : W, S z ^ 2 =
      (1 / 16 : ℝ) * n ^ 5 - (1 / 4 : ℝ) * n ^ 2 * (∑ z : W, v z ^ 2) + ∑ z : W, w z ^ 2 := by
    have hexp : ∀ z : W, S z ^ 2 =
        (1 / 16 : ℝ) * n ^ 4 + (1 / 4 : ℝ) * n ^ 3 * v z + (1 / 2 : ℝ) * n ^ 2 * w z +
        (1 / 4 : ℝ) * n ^ 2 * v z ^ 2 + n * (v z * w z) + w z ^ 2 := by
      intro z; rw [hS_expand z]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hs1 : ∑ _z : W, (1 / 16 : ℝ) * n ^ 4 = (1 / 16 : ℝ) * n ^ 5 := by
      simp [n]; ring
    have hs2 : ∑ z : W, (1 / 4 : ℝ) * n ^ 3 * v z = 0 := by
      rw [← Finset.mul_sum, hv_sum, mul_zero]
    have hs3 : ∑ z : W, (1 / 2 : ℝ) * n ^ 2 * w z = - (1 / 2 : ℝ) * n ^ 2 * (∑ z : W, v z ^ 2) := by
      rw [← Finset.mul_sum, hw_sum]; ring
    have hs4 : ∑ z : W, (1 / 4 : ℝ) * n ^ 2 * v z ^ 2 = (1 / 4 : ℝ) * n ^ 2 * (∑ z : W, v z ^ 2) := by
      rw [← Finset.mul_sum]
    have hs5 : ∑ z : W, n * (v z * w z) = 0 := by
      rw [← Finset.mul_sum, hvw_sum, mul_zero]
    rw [hs1, hs2, hs3, hs4, hs5]
    ring
  -- Step 4: Cauchy–Schwarz: `∑ z, w z ^ 2 ≤ (1/4) n^2 ∑ y, v y ^ 2`.
  have hw_sq_le : ∑ z : W, w z ^ 2 ≤ (1 / 4 : ℝ) * n ^ 2 * (∑ y : W, v y ^ 2) := by
    have hpt : ∀ z : W, w z ^ 2 ≤ (1 / 4 : ℝ) * n * (∑ y : W, v y ^ 2) := by
      intro z
      have hcs : (∑ y : W, v y * U y z) ^ 2 ≤ (∑ y : W, v y ^ 2) * (∑ y : W, U y z ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun y => U y z)
      have hUsum : ∑ y : W, U y z ^ 2 ≤ (1 / 4 : ℝ) * n := by
        calc
          ∑ y : W, U y z ^ 2 ≤ ∑ _y : W, (1 / 4 : ℝ) := Finset.sum_le_sum fun y _ => hU_sq y z
          _ = (1 / 4 : ℝ) * n := by simp [n]; ring
      calc
        w z ^ 2 ≤ (∑ y : W, v y ^ 2) * (∑ y : W, U y z ^ 2) := hcs
        _ ≤ (∑ y : W, v y ^ 2) * ((1 / 4 : ℝ) * n) :=
          mul_le_mul_of_nonneg_left hUsum (Finset.sum_nonneg fun y _ => sq_nonneg _)
        _ = (1 / 4 : ℝ) * n * (∑ y : W, v y ^ 2) := by ring
    calc
      ∑ z : W, w z ^ 2 ≤ ∑ _z : W, ((1 / 4 : ℝ) * n * (∑ y : W, v y ^ 2)) :=
        Finset.sum_le_sum fun z _ => hpt z
      _ = (1 / 4 : ℝ) * n ^ 2 * (∑ y : W, v y ^ 2) := by simp [n]; ring
  -- Combine Steps 1–4!
  have hfinal : ∑ z : W, S z ^ 2 ≤ (1 / 16 : ℝ) * n ^ 5 := by
    rw [hS_sq_sum]; linarith
  have hpow : (1 / 2 : ℝ) ^ 4 * n ^ 5 = (1 / 16 : ℝ) * n ^ 5 := by norm_num
  linarith

/-- Reversal dual: `P22_b` (`0 ← 1 ← 2 → 3 → 4`) is also TAS. -/
theorem pathP22Rev_isTAS : pathP22Rev.IsTAS := by
  have hrev : pathP22.reverse.IsTAS := (isTAS_reverse_iff pathP22).mpr pathP22_isTAS
  have hadj : ∀ u v, pathP22Rev.Adj u v ↔ pathP22.reverse.Adj u v := by
    intro u v; fin_cases u <;> fin_cases v <;> decide
  rw [isTAS_congr hadj]
  exact hrev

end Digraph
end TasTrees
