/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TasTrees.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Tournamentons, Weighted Tournaments, and Limit Equivalences for TAS Digraphs

This module establishes the limit-object equivalences for Tournament Anti-Sidorenko (`IsTAS`)
oriented digraphs and simple-graph orientations:

1. **Zero-Diagonal Weighted Tournaments (`ZeroDiagWTournament U`)**:
   Finite kernels `W : U → U → ℝ` satisfying `0 ≤ W x y`, `W x x = 0`, and
   `W x y + W y x = 1` for `x ≠ y`. Every finite tournament `G` embeds with exact
   homomorphism density `zHomDensity D (ofTournament G) = D.homDensity G`.

2. **Full Weighted Tournaments (`WTournament U`)**:
   Finite fractional tournament / step-tournamenton kernels `W : U → U → ℝ` satisfying
   `0 ≤ W x y` and `W x y + W y x = 1` for all `x, y` (so `W x x = 1/2`).
   Using independent coin-flip sampling on `N`-fold blow-ups `U × Fin N` as `N → ∞`,
   we prove `isTAS_iff_wHomDensity_le`: an oriented digraph `D` (`D.IsOriented`) is TAS
   if and only if `wHomDensity D W ≤ (1 / 2) ^ D.arcCount` for all finite nonempty `W`.
   (Note that `D.IsOriented` is genuinely necessary: a loopless digraph containing a 2-cycle
   has zero homomorphisms into every finite tournament yet positive density in `W ≡ 1/2`.)

3. **Measurable Tournamentons on `[0, 1]` (`Tournamenton`)**:
   Borel-measurable kernels `W : ℝ × ℝ → ℝ` satisfying `0 ≤ W(x, y)` on `[0, 1]²` and
   `W(x, y) + W(y, x) = 1` for all distinct `x ≠ y` in `[0, 1]`, with Lebesgue homomorphism
   density `tHomDensity D T = ∫ x in [0, 1]^V, ∏_{(u, v) ∈ E(D)} T.W (x u, x v)`.
   We construct canonical tournamentons (`Tournamenton.half`, `Tournamenton.transitive`,
   `Tournamenton.reverse`, and step-tournamentons `WTournament.toTournamenton`), prove exact
   density preservation `tHomDensity D W.toTournamenton = wHomDensity D W`, and establish
   the fundamental limit equivalence `isTAS_iff_tournamenton`:
     `D.IsTAS ↔ ∀ T : Tournamenton, tHomDensity D T ≤ (1 / 2) ^ D.arcCount`
   equivalently (`isTAS_iff_tournamenton_le_half`), the quasirandom kernel `W ≡ 1/2` maximizes
   `tHomDensity D` over all measurable tournamentons on `[0, 1]`.
-/

open Finset BigOperators MeasureTheory

namespace TasTrees
namespace Digraph

/-! ### 1. Injective-map counting and asymptotic polynomial comparison -/

/-- Elementary Bernoulli inequality `1 - k * t ≤ (1 - t)^k` for `t ∈ [0, 1]`. -/
lemma one_sub_nsmul_le_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * t ≤ (1 - t) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_nsmul_le_pow ht0 ht1 k
    have hmul : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (k : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)
    push_cast
    rw [pow_succ]
    linarith

/-- Lower bound on the number of injective maps `Fin k → Fin N` for `k ≤ N`. -/
lemma card_inj_fin_ge_pow_sub :
    ∀ (k N : ℕ), k ≤ N →
      (N - k) ^ k ≤
        (Finset.univ.filter (Function.Injective : (Fin k → Fin N) → Prop)).card
  | 0, N, _ => by
    rw [pow_zero]
    refine Finset.card_pos.mpr ⟨fun x => Fin.elim0 x, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun x => Fin.elim0 x⟩
  | k + 1, N, hkN => by
    have hkN' : k ≤ N := Nat.le_of_succ_le hkN
    let Ik : Finset (Fin k → Fin N) :=
      Finset.univ.filter (Function.Injective : (Fin k → Fin N) → Prop)
    let Ik1 : Finset (Fin (k + 1) → Fin N) :=
      Finset.univ.filter (Function.Injective : (Fin (k + 1) → Fin N) → Prop)
    let avail : (Fin k → Fin N) → Finset (Fin N) :=
      fun g => Finset.univ \ Finset.univ.image g
    let S : Finset (Σ _ : Fin k → Fin N, Fin N) := Ik.sigma avail
    have havail_card : ∀ g ∈ Ik, (avail g).card = N - k := by
      intro g hg
      rw [Finset.mem_filter] at hg
      dsimp [avail]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hg.2, Finset.card_univ, Fintype.card_fin]
    have hS_card : S.card = Ik.card * (N - k) := by
      dsimp [S]
      rw [Finset.card_sigma, Finset.sum_congr rfl havail_card, Finset.sum_const, smul_eq_mul]
    have hS_le : S.card ≤ Ik1.card := by
      refine Finset.card_le_card_of_injOn (fun p => Fin.cons p.2 p.1) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp
        rcases hp with ⟨⟨_, hg_inj⟩, hy⟩
        dsimp [avail] at hy
        rw [Finset.mem_sdiff, Finset.mem_image] at hy
        have hy_ne : ∀ i : Fin k, p.1 i ≠ p.2 := fun i h => hy.2 ⟨i, Finset.mem_univ i, h⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact False.elim (hy_ne j' hij.symm)
        · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
          · simp only [Fin.cons_zero, Fin.cons_succ] at hij
            exact False.elim (hy_ne i' hij)
          · simp only [Fin.cons_succ] at hij
            exact congrArg Fin.succ (hg_inj hij)
      · intro p₁ _ p₂ _ heq
        have h2 : p₁.2 = p₂.2 := by
          have := congrFun heq 0
          simpa using this
        have h1 : p₁.1 = p₂.1 := by
          funext i
          have := congrFun heq i.succ
          simpa using this
        cases p₁; cases p₂
        dsimp at h1 h2
        subst h1; subst h2; rfl
    have ih := card_inj_fin_ge_pow_sub k N hkN'
    have hmono1 : (N - (k + 1)) ^ k ≤ (N - k) ^ k :=
      Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.le_succ k) N) k
    have hmono2 : N - (k + 1) ≤ N - k := Nat.sub_le_sub_left (Nat.le_succ k) N
    calc
      (N - (k + 1)) ^ (k + 1)
          = (N - (k + 1)) ^ k * (N - (k + 1)) := pow_succ _ _
      _ ≤ (N - k) ^ k * (N - k) := Nat.mul_le_mul hmono1 hmono2
      _ ≤ Ik.card * (N - k) := Nat.mul_le_mul_right _ ih
      _ = S.card := hS_card.symm
      _ ≤ Ik1.card := hS_le

/-- Lower bound on the number of injective maps `V → Fin N` for `|V| ≤ N`. -/
lemma card_inj_ge_pow_sub {V : Type*} [Fintype V] [DecidableEq V] (N : ℕ)
    (hN : Fintype.card V ≤ N) :
    (N - Fintype.card V) ^ Fintype.card V ≤
      (Finset.univ.filter (Function.Injective : (V → Fin N) → Prop)).card := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hcard :
      (Finset.univ.filter (Function.Injective : (Fin (Fintype.card V) → Fin N) → Prop)).card =
      (Finset.univ.filter (Function.Injective : (V → Fin N) → Prop)).card := by
    refine Finset.card_bij (fun g _ => g ∘ e) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ _, hg.2.comp e.injective⟩
    · intro g₁ _ g₂ _ h
      funext i
      have := congrFun h (e.symm i)
      simpa [Function.comp] using this
    · intro f hf
      rw [Finset.mem_filter] at hf
      refine ⟨f ∘ e.symm, ?_, by funext v; simp [Function.comp]⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hf.2.comp e.symm.injective⟩
  rw [← hcard]
  exact card_inj_fin_ge_pow_sub (Fintype.card V) N hN

/-- If `(N - k)^k * X ≤ C * N^k` for all `N ≥ k + 1` and `0 ≤ X`, then `X ≤ C`. -/
lemma le_of_pow_sub_mul_le (k : ℕ) {X C : ℝ} (hX : 0 ≤ X)
    (h : ∀ N : ℕ, k + 1 ≤ N → (((N - k : ℕ) : ℝ) ^ k) * X ≤ C * (N : ℝ) ^ k) :
    X ≤ C := by
  by_contra hlt
  have hCX : C < X := lt_of_not_ge hlt
  have hsub_pos : 0 < X - C := sub_pos.mpr hCX
  let M : ℕ := Nat.ceil ((k : ℝ) ^ 2 * X / (X - C))
  let N : ℕ := M + k + 1
  have hk1N : k + 1 ≤ N := by omega
  have hkN : k ≤ N := by omega
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hNk_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN
  have hN_ineq := h N hk1N
  rw [hNk_cast] at hN_ineq
  let t : ℝ := (k : ℝ) / (N : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have ht1 : t ≤ 1 := (div_le_one₀ hN_pos).mpr (Nat.cast_le.mpr hkN)
  have h1t : (1 - t) * (N : ℝ) = (N : ℝ) - (k : ℝ) := by
    dsimp [t]
    field_simp [hN_pos.ne']
  have hpow_eq : (1 - t) ^ k * (N : ℝ) ^ k = ((N : ℝ) - (k : ℝ)) ^ k := by
    rw [← mul_pow, h1t]
  have hpow_le : (1 - t) ^ k * X ≤ C := by
    have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hN_pos k
    refine le_of_mul_le_mul_right ?_ hNk_pos
    calc
      (1 - t) ^ k * X * (N : ℝ) ^ k
          = ((1 - t) ^ k * (N : ℝ) ^ k) * X := by ring
      _ = ((N : ℝ) - (k : ℝ)) ^ k * X := by rw [hpow_eq]
      _ ≤ C * (N : ℝ) ^ k := hN_ineq
  have hbern : (1 - (k : ℝ) * t) * X ≤ (1 - t) ^ k * X :=
    mul_le_mul_of_nonneg_right (one_sub_nsmul_le_pow ht0 ht1 k) hX
  have hlin : X - C ≤ (k : ℝ) ^ 2 * X / (N : ℝ) := by
    have h1 : (1 - (k : ℝ) * ((k : ℝ) / (N : ℝ))) * X ≤ C := le_trans hbern hpow_le
    have h2 : X - (k : ℝ) ^ 2 * X / (N : ℝ) = (1 - (k : ℝ) * ((k : ℝ) / (N : ℝ))) * X := by ring
    linarith
  have hmulN : (N : ℝ) * (X - C) ≤ (k : ℝ) ^ 2 * X := by
    have := mul_le_mul_of_nonneg_left hlin hN_pos.le
    have hdiv : (N : ℝ) * ((k : ℝ) ^ 2 * X / (N : ℝ)) = (k : ℝ) ^ 2 * X := by
      field_simp [hN_pos.ne']
    linarith
  have hM_ge : (k : ℝ) ^ 2 * X / (X - C) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt_N : (M : ℝ) < (N : ℝ) := by
    dsimp [N]
    push_cast
    linarith
  have hgt : (k : ℝ) ^ 2 * X / (X - C) < (N : ℝ) := lt_of_le_of_lt hM_ge hM_lt_N
  have hmulN_gt : (k : ℝ) ^ 2 * X < (N : ℝ) * (X - C) := (div_lt_iff₀ hsub_pos).mp hgt
  linarith

/-! ### 2. Weighted Tournaments (`ZeroDiagWTournament` and `WTournament`) -/

/-- A zero-diagonal weighted tournament on vertex type `U`: `0 ≤ W x y`, `W x x = 0`,
and `W x y + W y x = 1` for all `x ≠ y`. -/
structure ZeroDiagWTournament (U : Type*) where
  W : U → U → ℝ
  nonneg : ∀ x y, 0 ≤ W x y
  diag_zero : ∀ x, W x x = 0
  add_symm_offDiag : ∀ x y, x ≠ y → W x y + W y x = 1

/-- Homomorphism density of a digraph `D` into a `ZeroDiagWTournament`. -/
noncomputable def zHomDensity {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (D : Digraph V) [DecidableRel D.Adj] (W : ZeroDiagWTournament U) : ℝ :=
  (∑ f : V → U, ∏ e ∈ D.arcFinset, W.W (f e.1) (f e.2)) /
    ((Fintype.card U : ℝ) ^ Fintype.card V)

/-- Exact zero-diagonal weighted tournament associated to a finite tournament `G`. -/
def ZeroDiagWTournament.ofTournament {U : Type*} (G : Digraph U) [DecidableRel G.Adj]
    (hG : G.IsTournament) : ZeroDiagWTournament U where
  W x y := if G.Adj x y then 1 else 0
  nonneg x y := by split_ifs <;> norm_num
  diag_zero x := by simp [G.loopless x]
  add_symm_offDiag x y hne := by
    rcases hG x y hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- The zero-diagonal weighted homomorphism density of `ofTournament G` equals `D.homDensity G`. -/
theorem zHomDensity_ofTournament {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph U) [DecidableRel G.Adj]
    (hG : G.IsTournament) :
    zHomDensity D (ZeroDiagWTournament.ofTournament G hG) = D.homDensity G := by
  classical
  unfold zHomDensity homDensity homCount ZeroDiagWTournament.ofTournament
  congr 1
  have hterm : ∀ f : V → U,
      (∏ e ∈ D.arcFinset, (if G.Adj (f e.1) (f e.2) then (1 : ℝ) else 0)) =
        if f ∈ D.homFinset G then 1 else 0 := by
    intro f
    by_cases hf : f ∈ D.homFinset G
    · simp only [hf, ↓reduceIte]
      rw [mem_homFinset] at hf
      refine Finset.prod_eq_one fun e he => ?_
      rw [mem_arcFinset] at he
      simp [hf e.1 e.2 he]
    · simp only [hf, ↓reduceIte]
      rw [mem_homFinset, IsHom] at hf
      have hex : ∃ u v, D.Adj u v ∧ ¬ G.Adj (f u) (f v) := by
        by_contra hall
        exact hf fun u v huv => by
          by_contra hn
          exact hall ⟨u, v, huv, hn⟩
      rcases hex with ⟨u, v, huv, hnadj⟩
      refine Finset.prod_eq_zero (i := (u, v)) (by rw [mem_arcFinset]; exact huv) ?_
      simp [hnadj]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- A full weighted tournament (fractional tournament / step-tournamenton kernel) on `U`:
`0 ≤ W x y` and `W x y + W y x = 1` for all `x, y : U` (which forces `W x x = 1/2`). -/
structure WTournament (U : Type*) where
  W : U → U → ℝ
  nonneg : ∀ x y, 0 ≤ W x y
  add_symm : ∀ x y, W x y + W y x = 1

namespace WTournament

lemma diag_eq_half {U : Type*} (W : WTournament U) (x : U) : W.W x x = 1 / 2 := by
  have := W.add_symm x x
  linarith

lemma le_one {U : Type*} (W : WTournament U) (x y : U) : W.W x y ≤ 1 := by
  have h1 := W.add_symm x y
  have h2 := W.nonneg y x
  linarith

/-- The quasirandom constant-`1/2` weighted tournament on `U`. -/
noncomputable def half (U : Type*) : WTournament U where
  W _ _ := 1 / 2
  nonneg _ _ := by norm_num
  add_symm _ _ := by norm_num

/-- Upgrade a `ZeroDiagWTournament` to a `WTournament` by placing `1/2` on the diagonal. -/
noncomputable def ofZeroDiag {U : Type*} [DecidableEq U] (W : ZeroDiagWTournament U) :
    WTournament U where
  W x y := if x = y then 1 / 2 else W.W x y
  nonneg x y := by
    split_ifs
    · norm_num
    · exact W.nonneg x y
  add_symm x y := by
    by_cases hxy : x = y
    · subst hxy; simp; norm_num
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx, W.add_symm_offDiag x y hxy]

/-- Weighted tournament associated to a finite tournament `G` (with `1/2` on the diagonal). -/
noncomputable def ofTournament {U : Type*} [DecidableEq U] (G : Digraph U) [DecidableRel G.Adj]
    (hG : G.IsTournament) : WTournament U :=
  ofZeroDiag (ZeroDiagWTournament.ofTournament G hG)

/-- Pull back a weighted tournament along any map `g : U' → U`. -/
def comap {U U' : Type*} (W : WTournament U) (g : U' → U) : WTournament U' where
  W x y := W.W (g x) (g y)
  nonneg x y := W.nonneg (g x) (g y)
  add_symm x y := W.add_symm (g x) (g y)

end WTournament

/-- Weighted homomorphism density `wHomDensity D W = |U|^{-|V|} ∑_{f : V → U} ∏_{e ∈ E(D)} W(f u, f v)`. -/
noncomputable def wHomDensity {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (D : Digraph V) [DecidableRel D.Adj] (W : WTournament U) : ℝ :=
  (∑ f : V → U, ∏ e ∈ D.arcFinset, W.W (f e.1) (f e.2)) /
    ((Fintype.card U : ℝ) ^ Fintype.card V)

lemma wHomDensity_nonneg {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (D : Digraph V) [DecidableRel D.Adj] (W : WTournament U) :
    0 ≤ wHomDensity D W := by
  unfold wHomDensity
  refine div_nonneg ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  exact Finset.sum_nonneg fun f _ => Finset.prod_nonneg fun e _ => W.nonneg _ _

/-- In the quasirandom weighted tournament `WTournament.half U` (`U` nonempty), every digraph `D`
has exact weighted homomorphism density `(1 / 2) ^ D.arcCount`. -/
theorem wHomDensity_half {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty U]
    (D : Digraph V) [DecidableRel D.Adj] :
    wHomDensity D (WTournament.half U) = (1 / 2 : ℝ) ^ D.arcCount := by
  unfold wHomDensity WTournament.half arcCount
  have hpos : (0 : ℝ) < (Fintype.card U : ℝ) ^ Fintype.card V :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hcard : ((Finset.univ : Finset (V → U)).card : ℝ) =
      (Fintype.card U : ℝ) ^ Fintype.card V := by
    rw [Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
  simp only [Finset.prod_const, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [mul_comm, mul_div_cancel_right₀ _ hpos.ne']

/-- Upgrading a `ZeroDiagWTournament` to `WTournament` (putting `1/2` on the diagonal) can only
increase homomorphism density. -/
theorem zHomDensity_le_wHomDensity {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (D : Digraph V) [DecidableRel D.Adj]
    (W : ZeroDiagWTournament U) :
    zHomDensity D W ≤ wHomDensity D (WTournament.ofZeroDiag W) := by
  unfold zHomDensity wHomDensity
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  refine Finset.sum_le_sum fun f _ => ?_
  gcongr with e _
  · exact fun i _ => W.nonneg _ _
  · dsimp [WTournament.ofZeroDiag]
    by_cases h : f e.1 = f e.2
    · simp only [h, ↓reduceIte, W.diag_zero]
      norm_num
    · simp only [h, ↓reduceIte]
      exact le_rfl

/-- For every finite tournament `G`, `D.homDensity G ≤ wHomDensity D (WTournament.ofTournament G hG)`. -/
theorem homDensity_le_wHomDensity_ofTournament {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (D : Digraph V) [DecidableRel D.Adj]
    (G : Digraph U) [DecidableRel G.Adj] (hG : G.IsTournament) :
    D.homDensity G ≤ wHomDensity D (WTournament.ofTournament G hG) := by
  rw [← zHomDensity_ofTournament D G hG]
  exact zHomDensity_le_wHomDensity D (ZeroDiagWTournament.ofTournament G hG)

/-- Relabeling the target tournament along an equivalence preserves `homDensity`. -/
lemma homDensity_comap_right {V U U' : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [Fintype U'] (D : Digraph V) [DecidableRel D.Adj]
    (G : Digraph U) [DecidableRel G.Adj] (e : U' ≃ U) :
    D.homDensity (G.comap e) = D.homDensity G := by
  unfold homDensity
  have hcardU : Fintype.card U' = Fintype.card U := Fintype.card_congr e
  have hhom : D.homCount (G.comap e) = D.homCount G := by
    unfold homCount
    refine Finset.card_bij (fun f _ => e ∘ f) ?_ ?_ ?_
    · intro f hf
      rw [mem_homFinset] at hf ⊢
      intro u v huv
      exact hf u v huv
    · intro f₁ _ f₂ _ h
      funext v
      exact e.injective (congrFun h v)
    · intro g hg
      rw [mem_homFinset] at hg
      refine ⟨e.symm ∘ g, ?_, by funext v; simp [Function.comp]⟩
      rw [mem_homFinset]
      intro u v huv
      change G.Adj (e (e.symm (g u))) (e (e.symm (g v)))
      simpa using hg u v huv
  rw [hhom, hcardU]

/-! ### 3. Random Tournament Sampling & Blow-Up Equivalence -/

/-- Strict upper-triangular vertex pairs on `Fin m`, indexing the independent coin flips
of a random tournament. -/
abbrev UpperPair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

/-- Deterministic tournament on `Fin m` corresponding to coin-flip outcome `ω : UpperPair m → Bool`. -/
def randTournament {m : ℕ} (ω : UpperPair m → Bool) : Digraph (Fin m) where
  Adj i j := (∃ h : i < j, ω ⟨(i, j), h⟩ = true) ∨ (∃ h : j < i, ω ⟨(j, i), h⟩ = false)
  loopless i h := by
    rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact lt_irrefl i hi

instance instDecidableRelRandTournament {m : ℕ} (ω : UpperPair m → Bool) :
    DecidableRel (randTournament ω).Adj := fun i j =>
  inferInstanceAs (Decidable
    ((∃ h : i < j, ω ⟨(i, j), h⟩ = true) ∨ (∃ h : j < i, ω ⟨(j, i), h⟩ = false)))

lemma randTournament_isTournament {m : ℕ} (ω : UpperPair m → Bool) :
    (randTournament ω).IsTournament := by
  intro i j hne
  rcases lt_trichotomy i j with hij | rfl | hji
  · cases hω : ω ⟨(i, j), hij⟩
    · right
      refine ⟨Or.inr ⟨hij, hω⟩, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · have : ⟨(i, j), h1⟩ = (⟨(i, j), hij⟩ : UpperPair m) := Subtype.ext rfl
        rw [this, hω] at h2; cases h2
      · exact lt_asymm hij h1
    · left
      refine ⟨Or.inl ⟨hij, hω⟩, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact lt_asymm hij h1
      · have : ⟨(i, j), h1⟩ = (⟨(i, j), hij⟩ : UpperPair m) := Subtype.ext rfl
        rw [this, hω] at h2; cases h2
  · exact False.elim (hne rfl)
  · cases hω : ω ⟨(j, i), hji⟩
    · left
      refine ⟨Or.inr ⟨hji, hω⟩, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · have : ⟨(j, i), h1⟩ = (⟨(j, i), hji⟩ : UpperPair m) := Subtype.ext rfl
        rw [this, hω] at h2; cases h2
      · exact lt_asymm hji h1
    · right
      refine ⟨Or.inl ⟨hji, hω⟩, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact lt_asymm hji h1
      · have : ⟨(j, i), h1⟩ = (⟨(j, i), hji⟩ : UpperPair m) := Subtype.ext rfl
        rw [this, hω] at h2; cases h2

/-- Product probability weight of coin-flip outcome `ω` under `W : WTournament (Fin m)`. -/
noncomputable def randProb {m : ℕ} (W : WTournament (Fin m)) (ω : UpperPair m → Bool) : ℝ :=
  ∏ p : UpperPair m, if ω p then W.W p.1.1 p.1.2 else W.W p.1.2 p.1.1

lemma randProb_nonneg {m : ℕ} (W : WTournament (Fin m)) (ω : UpperPair m → Bool) :
    0 ≤ randProb W ω :=
  Finset.prod_nonneg fun p _ => by split_ifs <;> exact W.nonneg _ _

lemma sum_randProb_eq_one {m : ℕ} (W : WTournament (Fin m)) :
    ∑ ω : UpperPair m → Bool, randProb W ω = 1 := by
  unfold randProb
  rw [← Fintype.prod_sum (f := fun (p : UpperPair m) (b : Bool) =>
    if b then W.W p.1.1 p.1.2 else W.W p.1.2 p.1.1)]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [Fintype.sum_bool]
  simp [W.add_symm]

/-- For an oriented digraph `D` and an injective map `F : V → Fin m`, the expected indicator
that `F` is a homomorphism into `randTournament ω` equals `∏_{e ∈ E(D)} W(F u, F v)`. -/
lemma sum_randProb_hom_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented)
    {m : ℕ} (W : WTournament (Fin m)) {F : V → Fin m} (hF : Function.Injective F) :
    (∑ ω : UpperPair m → Bool,
        randProb W ω * (if F ∈ D.homFinset (randTournament ω) then (1 : ℝ) else 0)) =
      ∏ e ∈ D.arcFinset, W.W (F e.1) (F e.2) := by
  classical
  have hne : ∀ e : D.arcFinset, F e.1.1 ≠ F e.1.2 := by
    intro e hEq
    have := hF hEq
    have he := (mem_arcFinset D e.1).mp e.2
    exact D.loopless e.1.1 (this ▸ he)
  let pairOf : D.arcFinset → UpperPair m := fun e =>
    if hlt : F e.1.1 < F e.1.2 then
      ⟨(F e.1.1, F e.1.2), hlt⟩
    else
      ⟨(F e.1.2, F e.1.1), lt_of_le_of_ne (not_lt.mp hlt) (hne e).symm⟩
  let dirOf : D.arcFinset → Bool := fun e => decide (F e.1.1 < F e.1.2)
  have hpair_inj : Function.Injective pairOf := by
    intro e₁ e₂ heq
    have hval := congrArg Subtype.val heq
    dsimp [pairOf] at hval
    split_ifs at hval with h1 h2 h2
    · injection hval with ha hb
      exact Subtype.ext (Prod.ext (hF ha) (hF hb))
    · injection hval with ha hb
      have ha1 := (mem_arcFinset D e₁.1).mp e₁.2
      have ha2 := (mem_arcFinset D e₂.1).mp e₂.2
      have hu : e₁.1.1 = e₂.1.2 := hF ha
      have hv : e₁.1.2 = e₂.1.1 := hF hb
      rw [← hu, ← hv] at ha2
      exact False.elim (hD _ _ ha1 ha2)
    · injection hval with ha hb
      have ha1 := (mem_arcFinset D e₁.1).mp e₁.2
      have ha2 := (mem_arcFinset D e₂.1).mp e₂.2
      have hu : e₁.1.2 = e₂.1.1 := hF ha
      have hv : e₁.1.1 = e₂.1.2 := hF hb
      rw [← hv, ← hu] at ha2
      exact False.elim (hD _ _ ha1 ha2)
    · injection hval with ha hb
      exact Subtype.ext (Prod.ext (hF hb) (hF ha))
  have hhom_iff : ∀ ω : UpperPair m → Bool,
      F ∈ D.homFinset (randTournament ω) ↔ ∀ e : D.arcFinset, ω (pairOf e) = dirOf e := by
    intro ω
    rw [mem_homFinset]
    constructor
    · intro hf ⟨⟨u, v⟩, he⟩
      rw [mem_arcFinset] at he
      have hadj := hf u v he
      dsimp [randTournament, pairOf, dirOf] at hadj ⊢
      split_ifs with hlt
      · simp only [hlt, decide_true]
        rcases hadj with ⟨_, hω⟩ | ⟨hji, _⟩
        · exact hω
        · exact False.elim (lt_asymm hlt hji)
      · simp only [hlt, decide_false]
        rcases hadj with ⟨hij, _⟩ | ⟨_, hω⟩
        · exact False.elim (hlt hij)
        · exact hω
    · intro hω u v huv
      let e : D.arcFinset := ⟨(u, v), by rw [mem_arcFinset]; exact huv⟩
      have he := hω e
      dsimp [pairOf, dirOf] at he
      dsimp [randTournament]
      split_ifs at he with hlt
      · simp only [hlt, decide_true] at he
        exact Or.inl ⟨hlt, he⟩
      · simp only [hlt, decide_false] at he
        have hgt : F v < F u := lt_of_le_of_ne (not_lt.mp hlt) (hne e).symm
        exact Or.inr ⟨hgt, he⟩
  let baseWt : UpperPair m → Bool → ℝ := fun p b =>
    if b then W.W p.1.1 p.1.2 else W.W p.1.2 p.1.1
  let factor : UpperPair m → Bool → ℝ := fun p b =>
    if h : ∃ e : D.arcFinset, pairOf e = p then
      if b = dirOf h.choose then baseWt p b else 0
    else
      baseWt p b
  have hprod_eq : ∀ ω : UpperPair m → Bool,
      randProb W ω * (if F ∈ D.homFinset (randTournament ω) then (1 : ℝ) else 0) =
        ∏ p : UpperPair m, factor p (ω p) := by
    intro ω
    by_cases hmem : F ∈ D.homFinset (randTournament ω)
    · have hall : ∀ e : D.arcFinset, ω (pairOf e) = dirOf e := (hhom_iff ω).mp hmem
      simp only [hmem, ↓reduceIte, mul_one]
      change (∏ p : UpperPair m, baseWt p (ω p)) = ∏ p : UpperPair m, factor p (ω p)
      refine Finset.prod_congr rfl fun p _ => ?_
      dsimp [factor]
      by_cases hp : ∃ e : D.arcFinset, pairOf e = p
      · have hdir : ω p = dirOf hp.choose :=
          (congrArg ω hp.choose_spec.symm).trans (hall hp.choose)
        simp [hp, hdir]
      · simp [hp]
    · have hnotall : ¬ ∀ e : D.arcFinset, ω (pairOf e) = dirOf e :=
        fun hall => hmem ((hhom_iff ω).mpr hall)
      simp only [hmem, ↓reduceIte, mul_zero]
      have hex : ∃ e : D.arcFinset, ω (pairOf e) ≠ dirOf e := by
        by_contra hc
        exact hnotall fun e => by by_contra hne'; exact hc ⟨e, hne'⟩
      rcases hex with ⟨e, he⟩
      symm
      refine Finset.prod_eq_zero (i := pairOf e) (Finset.mem_univ _) ?_
      have hp : ∃ e' : D.arcFinset, pairOf e' = pairOf e := ⟨e, rfl⟩
      have hchoose : hp.choose = e := hpair_inj hp.choose_spec
      dsimp [factor]
      simp [hp, hchoose, he]
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum (f := factor)]
  have hsum_factor : ∀ p : UpperPair m,
      (∑ b : Bool, factor p b) =
        if h : ∃ e : D.arcFinset, pairOf e = p then
          W.W (F h.choose.1.1) (F h.choose.1.2)
        else 1 := by
    intro p
    rw [Fintype.sum_bool]
    dsimp [factor]
    by_cases hp : ∃ e : D.arcFinset, pairOf e = p
    · simp only [hp, ↓reduceDIte]
      let e := hp.choose
      have he : pairOf e = p := hp.choose_spec
      change (if true = dirOf e then baseWt p true else 0) +
          (if false = dirOf e then baseWt p false else 0) =
        W.W (F e.1.1) (F e.1.2)
      rw [← he]
      dsimp [pairOf, dirOf, baseWt]
      by_cases hlt : F e.1.1 < F e.1.2 <;> simp [hlt]
    · simp only [hp, ↓reduceDIte]
      dsimp [baseWt]
      exact W.add_symm p.1.1 p.1.2
  simp_rw [hsum_factor]
  let emb : D.arcFinset ↪ UpperPair m := ⟨pairOf, hpair_inj⟩
  rw [← Finset.prod_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
  · rw [Finset.prod_map]
    rw [← Finset.prod_attach D.arcFinset (fun x => W.W (F x.1) (F x.2))]
    refine Finset.prod_congr rfl fun e _ => ?_
    dsimp [emb]
    have hp : ∃ e' : D.arcFinset, pairOf e' = pairOf e := ⟨e, rfl⟩
    have hch : hp.choose = e := hpair_inj hp.choose_spec
    simp [hp, hch]
  · intro p _ hp_not_mem
    rw [Finset.mem_map] at hp_not_mem
    have hno : ¬ ∃ e : D.arcFinset, pairOf e = p := by
      rintro ⟨e, rfl⟩
      exact hp_not_mem ⟨e, Finset.mem_univ e, rfl⟩
    simp [hno]

/-- **Weighted Tournament TAS Theorem**: every finite oriented TAS digraph satisfies
`wHomDensity D W ≤ (1 / 2) ^ D.arcCount` for every finite nonempty weighted tournament `W`. -/
theorem IsTAS.wHomDensity_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented) (hTAS : D.IsTAS)
    {U : Type*} [Fintype U] [Nonempty U] (W : WTournament U) :
    wHomDensity D W ≤ (1 / 2 : ℝ) ^ D.arcCount := by
  let k := Fintype.card V
  let u := Fintype.card U
  have hu_pos : 0 < u := Fintype.card_pos
  have hu_pow_pos : (0 : ℝ) < (u : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hu_pos) k
  refine le_of_pow_sub_mul_le k (wHomDensity_nonneg D W) ?_
  intro N hk1N
  have hkN : k ≤ N := Nat.le_of_succ_le hk1N
  have hN_pos : 0 < N := by omega
  let m : ℕ := u * N
  have hm_pos : 0 < m := Nat.mul_pos hu_pos hN_pos
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let eUN : (U × Fin N) ≃ Fin m :=
    (Fintype.equivFin (U × Fin N)).trans
      (finCongr (by rw [Fintype.card_prod, Fintype.card_fin]))
  let WN : WTournament (Fin m) := W.comap (fun i => (eUN.symm i).1)
  have hexp_le :
      (∑ ω : UpperPair m → Bool, randProb WN ω * (D.homCount (randTournament ω) : ℝ)) ≤
        (1 / 2 : ℝ) ^ D.arcCount * (m : ℝ) ^ k := by
    calc
      ∑ ω : UpperPair m → Bool, randProb WN ω * (D.homCount (randTournament ω) : ℝ)
          ≤ ∑ ω : UpperPair m → Bool,
              randProb WN ω * ((1 / 2 : ℝ) ^ D.arcCount * (m : ℝ) ^ k) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (randProb_nonneg WN ω)
            have hbound := hTAS.homCount_le (randTournament ω) (randTournament_isTournament ω)
            simpa [Fintype.card_fin] using hbound
      _ = (∑ ω : UpperPair m → Bool, randProb WN ω) *
            ((1 / 2 : ℝ) ^ D.arcCount * (m : ℝ) ^ k) := by
            rw [Finset.sum_mul]
      _ = (1 / 2 : ℝ) ^ D.arcCount * (m : ℝ) ^ k := by
            rw [sum_randProb_eq_one, one_mul]
  have hexp_rewrite :
      (∑ ω : UpperPair m → Bool, randProb WN ω * (D.homCount (randTournament ω) : ℝ)) =
        ∑ F : V → Fin m, ∑ ω : UpperPair m → Bool,
          randProb WN ω * (if F ∈ D.homFinset (randTournament ω) then (1 : ℝ) else 0) := by
    have hcard : ∀ ω : UpperPair m → Bool,
        (D.homCount (randTournament ω) : ℝ) =
          ∑ F : V → Fin m, (if F ∈ D.homFinset (randTournament ω) then (1 : ℝ) else 0) := by
      intro ω
      unfold homCount
      symm
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
  let injG : Finset (V → Fin N) :=
    Finset.univ.filter (Function.Injective : (V → Fin N) → Prop)
  let embFG : ((V → U) × (V → Fin N)) ↪ (V → Fin m) :=
    ⟨fun p v => eUN (p.1 v, p.2 v), by
      intro p₁ p₂ h
      have h1 : ∀ v, (p₁.1 v, p₁.2 v) = (p₂.1 v, p₂.2 v) :=
        fun v => eUN.injective (congrFun h v)
      exact Prod.ext (funext fun v => congrArg Prod.fst (h1 v))
        (funext fun v => congrArg Prod.snd (h1 v))⟩
  have hWN_emb : ∀ (p : (V → U) × (V → Fin N)) (u₁ u₂ : V),
      WN.W (embFG p u₁) (embFG p u₂) = W.W (p.1 u₁) (p.1 u₂) := by
    intro p u₁ u₂
    change W.W (eUN.symm (eUN (p.1 u₁, p.2 u₁))).1 (eUN.symm (eUN (p.1 u₂, p.2 u₂))).1 = _
    simp only [Equiv.symm_apply_apply]
  have hlower :
      ((injG.card : ℝ) * ∑ f : V → U, ∏ e ∈ D.arcFinset, W.W (f e.1) (f e.2)) ≤
        ∑ F : V → Fin m, ∑ ω : UpperPair m → Bool,
          randProb WN ω * (if F ∈ D.homFinset (randTournament ω) then (1 : ℝ) else 0) := by
    let prodSet : Finset ((V → U) × (V → Fin N)) :=
      (Finset.univ : Finset (V → U)) ×ˢ injG
    let subS : Finset (V → Fin m) := prodSet.map embFG
    have hnonneg : ∀ F : V → Fin m,
        0 ≤ ∑ ω : UpperPair m → Bool,
          randProb WN ω * (if F ∈ D.homFinset (randTournament ω) then (1 : ℝ) else 0) := by
      intro F
      refine Finset.sum_nonneg fun ω _ => mul_nonneg (randProb_nonneg WN ω) ?_
      split_ifs <;> norm_num
    calc
      ((injG.card : ℝ) * ∑ f : V → U, ∏ e ∈ D.arcFinset, W.W (f e.1) (f e.2))
          = ∑ p ∈ prodSet, ∏ e ∈ D.arcFinset, W.W (p.1 e.1) (p.1 e.2) := by
            dsimp [prodSet]
            rw [Finset.sum_product, Finset.sum_comm]
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ prodSet,
            ∑ ω : UpperPair m → Bool,
              randProb WN ω *
                (if embFG p ∈ D.homFinset (randTournament ω) then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            dsimp [prodSet] at hp
            rw [Finset.mem_product, Finset.mem_filter] at hp
            have hF_inj : Function.Injective (embFG p) := by
              intro v₁ v₂ hv
              have hprod := eUN.injective hv
              exact hp.2.2 (congrArg Prod.snd hprod)
            rw [sum_randProb_hom_eq_prod hD WN hF_inj]
            refine Finset.prod_congr rfl fun e _ => (hWN_emb p e.1 e.2).symm
      _ = ∑ F ∈ subS, ∑ ω : UpperPair m → Bool,
            randProb WN ω * (if F ∈ D.homFinset (randTournament ω) then (1 : ℝ) else 0) := by
            dsimp [subS]
            rw [Finset.sum_map]
      _ ≤ ∑ F : V → Fin m, ∑ ω : UpperPair m → Bool,
            randProb WN ω * (if F ∈ D.homFinset (randTournament ω) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun F _ _ => hnonneg F
  have hm_pow : (m : ℝ) ^ k = (u : ℝ) ^ k * (N : ℝ) ^ k := by
    dsimp [m]
    rw [Nat.cast_mul, mul_pow]
  rw [hm_pow] at hexp_le
  have hcomb :
      (injG.card : ℝ) * (∑ f : V → U, ∏ e ∈ D.arcFinset, W.W (f e.1) (f e.2)) ≤
        (1 / 2 : ℝ) ^ D.arcCount * ((u : ℝ) ^ k * (N : ℝ) ^ k) := by
    linarith [hexp_le, hexp_rewrite, hlower]
  have hinj_ge : (((N - k : ℕ) : ℝ) ^ k) ≤ (injG.card : ℝ) := by
    exact_mod_cast card_inj_ge_pow_sub (V := V) N hkN
  have hsum_eq :
      (∑ f : V → U, ∏ e ∈ D.arcFinset, W.W (f e.1) (f e.2)) =
        wHomDensity D W * (u : ℝ) ^ k := by
    unfold wHomDensity
    exact (div_mul_cancel₀ _ hu_pow_pos.ne').symm
  rw [hsum_eq] at hcomb
  have hstep1 : (injG.card : ℝ) * wHomDensity D W ≤ (1 / 2 : ℝ) ^ D.arcCount * (N : ℝ) ^ k := by
    refine le_of_mul_le_mul_right ?_ hu_pow_pos
    calc
      (injG.card : ℝ) * wHomDensity D W * (u : ℝ) ^ k
          = (injG.card : ℝ) * (wHomDensity D W * (u : ℝ) ^ k) := by ring
      _ ≤ (1 / 2 : ℝ) ^ D.arcCount * ((u : ℝ) ^ k * (N : ℝ) ^ k) := hcomb
      _ = (1 / 2 : ℝ) ^ D.arcCount * (N : ℝ) ^ k * (u : ℝ) ^ k := by ring
  calc
    (((N - k : ℕ) : ℝ) ^ k) * wHomDensity D W
        ≤ (injG.card : ℝ) * wHomDensity D W :=
          mul_le_mul_of_nonneg_right hinj_ge (wHomDensity_nonneg D W)
    _ ≤ (1 / 2 : ℝ) ^ D.arcCount * (N : ℝ) ^ k := hstep1

/-- Every finite oriented TAS digraph satisfies `zHomDensity D W ≤ (1 / 2) ^ D.arcCount`
for every finite nonempty zero-diagonal weighted tournament `W`. -/
theorem IsTAS.zHomDensity_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented) (hTAS : D.IsTAS)
    {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U] (W : ZeroDiagWTournament U) :
    zHomDensity D W ≤ (1 / 2 : ℝ) ^ D.arcCount :=
  le_trans (zHomDensity_le_wHomDensity D W) (hTAS.wHomDensity_le hD (WTournament.ofZeroDiag W))

/-- **Equivalence between `IsTAS` and Weighted Tournament Density Bound**:
an oriented digraph `D` is TAS iff `wHomDensity D W ≤ (1 / 2) ^ D.arcCount` for all
weighted tournaments `W` on `Fin n` (`n ≥ 1`). -/
theorem isTAS_iff_wHomDensity_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented) :
    D.IsTAS ↔
      ∀ (n : ℕ) [NeZero n] (W : WTournament (Fin n)),
        wHomDensity D W ≤ (1 / 2 : ℝ) ^ D.arcCount := by
  constructor
  · intro hTAS n _ W
    exact hTAS.wHomDensity_le hD W
  · intro h U _ _ _ G _ hG
    let n : ℕ := Fintype.card U
    have hn : 0 < n := Fintype.card_pos
    have : NeZero n := ⟨hn.ne'⟩
    let e : Fin n ≃ U := (Fintype.equivFin U).symm
    let G' : Digraph (Fin n) := G.comap e
    have hG' : G'.IsTournament := fun i j hij => hG (e i) (e j) (fun heq => hij (e.injective heq))
    rw [← homDensity_comap_right D G e]
    exact le_trans (homDensity_le_wHomDensity_ofTournament D G' hG')
      (h n (WTournament.ofTournament G' hG'))

/-- **Equivalence between `IsTAS` and Zero-Diagonal Weighted Tournament Density Bound**. -/
theorem isTAS_iff_zHomDensity_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented) :
    D.IsTAS ↔
      ∀ (n : ℕ) [NeZero n] (W : ZeroDiagWTournament (Fin n)),
        zHomDensity D W ≤ (1 / 2 : ℝ) ^ D.arcCount := by
  constructor
  · intro hTAS n _ W
    exact hTAS.zHomDensity_le hD W
  · intro h U _ _ _ G _ hG
    let n : ℕ := Fintype.card U
    have hn : 0 < n := Fintype.card_pos
    have : NeZero n := ⟨hn.ne'⟩
    let e : Fin n ≃ U := (Fintype.equivFin U).symm
    let G' : Digraph (Fin n) := G.comap e
    have hG' : G'.IsTournament := fun i j hij => hG (e i) (e j) (fun heq => hij (e.injective heq))
    rw [← homDensity_comap_right D G e, ← zHomDensity_ofTournament D G' hG']
    exact h n (ZeroDiagWTournament.ofTournament G' hG')

/-! ### 4. Measurable Tournamentons on `[0, 1]` and Homomorphism Density -/

/-- A measurable **Tournamenton** on `[0, 1]`: a Borel-measurable kernel `W : ℝ × ℝ → ℝ`
satisfying `0 ≤ W(x, y)` on `[0, 1]²` and `W(x, y) + W(y, x) = 1` for all distinct
`x ≠ y` in `[0, 1]`. -/
structure Tournamenton where
  W : ℝ × ℝ → ℝ
  measurable_W : Measurable W
  nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ W (x, y)
  add_symm : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y → W (x, y) + W (y, x) = 1

/-- The standard unit hypercube `[0, 1]^V ⊆ (V → ℝ)`. -/
def unitCube (V : Type*) : Set (V → ℝ) :=
  Set.pi Set.univ (fun _ : V => Set.Icc (0 : ℝ) 1)

/-- Lebesgue homomorphism density of a finite digraph `D` in a tournamenton `T`:
`tHomDensity D T = ∫ x in [0, 1]^V, ∏_{(u, v) ∈ E(D)} T.W (x u, x v)`. -/
noncomputable def tHomDensity {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (T : Tournamenton) : ℝ :=
  ∫ x in unitCube V, ∏ e ∈ D.arcFinset, T.W (x e.1, x e.2)

namespace Tournamenton

/-- Off-diagonal upper bound `T.W (x, y) ≤ 1` on `[0, 1]²`. -/
lemma le_one_offDiag (T : Tournamenton) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ y) :
    T.W (x, y) ≤ 1 := by
  have h1 := T.add_symm x hx y hy hne
  have h2 := T.nonneg y hy x hx
  linarith

/-- The quasirandom constant-`1/2` tournamenton (limit of uniform random tournaments). -/
noncomputable def half : Tournamenton where
  W _ := 1 / 2
  measurable_W := measurable_const
  nonneg _ _ _ _ := by norm_num
  add_symm _ _ _ _ _ := by norm_num

/-- The transitive tournamenton `W(x, y) = 1` for `x < y`, `1/2` for `x = y`, `0` for `x > y`
(limit of finite transitive tournaments). -/
noncomputable def transitive : Tournamenton where
  W p := if p.1 < p.2 then 1 else if p.1 = p.2 then 1 / 2 else 0
  measurable_W := by
    have hlt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      isOpen_lt continuous_fst continuous_snd |>.measurableSet
    have heq : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    exact Measurable.ite hlt measurable_const (Measurable.ite heq measurable_const measurable_const)
  nonneg x _ y _ := by split_ifs <;> norm_num
  add_symm x _ y _ hne := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hnyx : ¬ y < x := lt_asymm hxy
      simp [hxy, hnyx, hne.symm]
    · exact False.elim (hne rfl)
    · have hnxy : ¬ x < y := lt_asymm hyx
      simp [hyx, hnxy, hne]

/-- Reversing a tournamenton (`W_rev(x, y) = W(y, x)`). -/
def reverse (T : Tournamenton) : Tournamenton where
  W p := T.W p.swap
  measurable_W := T.measurable_W.comp measurable_swap
  nonneg x hx y hy := T.nonneg y hy x hx
  add_symm x hx y hy hne := by
    dsimp [Prod.swap]
    rw [add_comm]
    exact T.add_symm x hx y hy hne

/-- Diagonal-normalized kernel on `unitInterval`: sets `normW a a = 1 / 2` and `normW a b = T.W(a, b)`
for `a ≠ b`. Since singletons are null in `unitInterval`, replacing `T.W` by `normW` preserves
all loopless digraph integrals. -/
noncomputable def normW (T : Tournamenton) (a b : unitInterval) : ℝ :=
  if a = b then 1 / 2 else T.W (a, b)

lemma normW_nonneg (T : Tournamenton) (a b : unitInterval) : 0 ≤ T.normW a b := by
  unfold normW
  split_ifs
  · norm_num
  · exact T.nonneg a.1 a.2 b.1 b.2

lemma normW_add_symm (T : Tournamenton) (a b : unitInterval) :
    T.normW a b + T.normW b a = 1 := by
  unfold normW
  by_cases hab : a = b
  · subst hab; simp; norm_num
  · have hba : b ≠ a := Ne.symm hab
    have hval : (a : ℝ) ≠ (b : ℝ) := fun h => hab (Subtype.ext h)
    simp [hab, hba, T.add_symm a.1 a.2 b.1 b.2 hval]

lemma normW_le_one (T : Tournamenton) (a b : unitInterval) : T.normW a b ≤ 1 := by
  have h1 := T.normW_add_symm a b
  have h2 := T.normW_nonneg b a
  linarith

lemma measurable_uncurry_normW (T : Tournamenton) :
    Measurable (fun p : unitInterval × unitInterval => T.normW p.1 p.2) := by
  have hdiag : MeasurableSet {p : unitInterval × unitInterval | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hW : Measurable (fun p : unitInterval × unitInterval => T.W (p.1, p.2)) :=
    T.measurable_W.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  exact Measurable.ite hdiag measurable_const hW

/-- Sample a finite weighted tournament `WTournament (Fin N)` from `T` at coordinates
`x : Fin N → unitInterval`. -/
noncomputable def sample (T : Tournamenton) {N : ℕ} (x : Fin N → unitInterval) :
    WTournament (Fin N) where
  W i j := T.normW (x i) (x j)
  nonneg i j := T.normW_nonneg (x i) (x j)
  add_symm i j := T.normW_add_symm (x i) (x j)

end Tournamenton

/-! ### 5. Unit-interval bridge, step-tournamenton embedding, and `IsTAS` equivalence -/

section UnitIntervalBridge

/-- Clamp a real number into `unitInterval = Set.Icc (0 : ℝ) 1`. -/
def clampUnit (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampUnit_coe (z : unitInterval) : clampUnit (z : ℝ) = z := by
  ext
  dsimp [clampUnit]
  rw [min_eq_right z.2.2, max_eq_right z.2.1]

lemma measurableEmbedding_coePi (V : Type*) [Fintype V] :
    MeasurableEmbedding (fun (y : V → unitInterval) (v : V) => (y v : ℝ)) where
  injective y₁ y₂ h := funext fun v => Subtype.ext (congrFun h v)
  measurable := Measurable.of_eval fun v => measurable_subtype_coe.comp (measurable_pi_apply v)
  measurableSet_image' s hs := by
    let ret : (V → ℝ) → (V → unitInterval) := fun x v => clampUnit (x v)
    have hret_meas : Measurable ret :=
      Measurable.of_eval fun v => continuous_clampUnit.measurable.comp (measurable_pi_apply v)
    have himg : (fun (y : V → unitInterval) (v : V) => (y v : ℝ)) '' s =
        unitCube V ∩ ret ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun v _ => (y v).2, ?_⟩
        show (fun v => clampUnit (y v : ℝ)) ∈ s
        simpa [clampUnit_coe] using hy
      · rintro ⟨hx, hxs⟩
        refine ⟨ret x, hxs, ?_⟩
        funext v
        dsimp [ret, clampUnit]
        have hv := hx v (Set.mem_univ v)
        rw [min_eq_right hv.2, max_eq_right hv.1]
    rw [himg]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).inter (hret_meas hs)

lemma measurePreserving_coePi (V : Type*) [Fintype V] :
    MeasurePreserving (fun (y : V → unitInterval) (v : V) => (y v : ℝ))
      (volume : Measure (V → unitInterval))
      ((volume : Measure (V → ℝ)).restrict (unitCube V)) := by
  have hrest : Measure.pi (fun _ : V => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) =
      (volume : Measure (V → ℝ)).restrict (unitCube V) := by
    unfold unitCube
    exact (MeasureTheory.Measure.restrict_pi_pi
      (fun _ : V => (volume : Measure ℝ))
      (fun _ : V => Set.Icc (0 : ℝ) 1)).symm
  rw [← hrest]
  exact MeasureTheory.measurePreserving_pi _ _ (fun _ => unitInterval.measurePreserving_coe)

/-- Rewrite a set integral over `unitCube V` as an expectation over `V → unitInterval`. -/
lemma setIntegral_unitCube_eq_integral_unitInterval {V : Type*} [Fintype V]
    (f : (V → ℝ) → ℝ) :
    (∫ x in unitCube V, f x) =
      ∫ y : V → unitInterval, f (fun v => (y v : ℝ)) :=
  ((measurePreserving_coePi V).integral_comp (measurableEmbedding_coePi V) f).symm

/-- `tHomDensity` written as an integral on the probability space `V → unitInterval`. -/
lemma tHomDensity_eq_integral_unitInterval {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] (T : Tournamenton) :
    tHomDensity D T =
      ∫ y : V → unitInterval, ∏ e ∈ D.arcFinset, T.W ((y e.1 : ℝ), (y e.2 : ℝ)) :=
  setIntegral_unitCube_eq_integral_unitInterval _

/-- In the quasirandom tournamenton `Tournamenton.half`, every finite digraph `D` has exact
homomorphism density `(1 / 2) ^ D.arcCount`. -/
theorem tHomDensity_half {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    tHomDensity D Tournamenton.half = (1 / 2 : ℝ) ^ D.arcCount := by
  rw [tHomDensity_eq_integral_unitInterval]
  unfold Tournamenton.half arcCount
  simp [Finset.prod_const]

/-- Reversing `D` and `T` preserves tournamenton homomorphism density. -/
theorem tHomDensity_reverse_left {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] (T : Tournamenton) :
    tHomDensity D.reverse T = tHomDensity D T.reverse := by
  unfold tHomDensity
  congr 1
  ext x
  refine Finset.prod_bij (fun (e : V × V) _ => e.swap) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_arcFinset] at he ⊢
    exact he
  · intro e₁ _ e₂ _ h
    exact Prod.swap_injective h
  · intro e he
    refine ⟨e.swap, ?_, Prod.swap_swap e⟩
    rw [mem_arcFinset] at he ⊢
    exact he
  · intro e _
    rfl

/-- `tHomDensity` is multiplicative over vertex-disjoint unions. -/
theorem tHomDensity_disjointUnion {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (D₂ : Digraph V₂) [DecidableRel D₂.Adj]
    (T : Tournamenton) :
    tHomDensity (disjointUnion D₁ D₂) T = tHomDensity D₁ T * tHomDensity D₂ T := by
  rw [tHomDensity_eq_integral_unitInterval, tHomDensity_eq_integral_unitInterval,
    tHomDensity_eq_integral_unitInterval]
  let emb₁ : (V₁ × V₁) ↪ ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) :=
    ⟨fun p => (Sum.inl p.1, Sum.inl p.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2⟩
  let emb₂ : (V₂ × V₂) ↪ ((V₁ ⊕ V₂) × (V₁ ⊕ V₂)) :=
    ⟨fun p => (Sum.inr p.1, Sum.inr p.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2⟩
  have hdisj : Disjoint (D₁.arcFinset.map emb₁) (D₂.arcFinset.map emb₂) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, h⟩
    cases h
  have harcs : (disjointUnion D₁ D₂).arcFinset =
      D₁.arcFinset.map emb₁ ∪ D₂.arcFinset.map emb₂ := by
    ext ⟨x, y⟩
    rw [mem_arcFinset, Finset.mem_union, Finset.mem_map, Finset.mem_map]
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
  have mp := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
    (fun _ : V₁ ⊕ V₂ => (volume : Measure unitInterval))
  have hlhs :
      (∫ y : V₁ ⊕ V₂ → unitInterval,
        ∏ e ∈ (disjointUnion D₁ D₂).arcFinset, T.W ((y e.1 : ℝ), (y e.2 : ℝ))) =
      ∫ z : (V₁ → unitInterval) × (V₂ → unitInterval),
        ((∏ e ∈ D₁.arcFinset, T.W ((z.1 e.1 : ℝ), (z.1 e.2 : ℝ))) *
          (∏ e ∈ D₂.arcFinset, T.W ((z.2 e.1 : ℝ), (z.2 e.2 : ℝ))))
        ∂((Measure.pi fun _ : V₁ => (volume : Measure unitInterval)).prod
          (Measure.pi fun _ : V₂ => (volume : Measure unitInterval))) := by
    change (∫ y : V₁ ⊕ V₂ → unitInterval,
      ∏ e ∈ (disjointUnion D₁ D₂).arcFinset, T.W ((y e.1 : ℝ), (y e.2 : ℝ))
      ∂(Measure.pi fun _ : V₁ ⊕ V₂ => (volume : Measure unitInterval))) = _
    rw [← mp.integral_comp']
    congr 1
    funext z
    rw [harcs, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    rfl
  rw [hlhs]
  exact integral_prod_mul (L := ℝ)
    (fun z₁ : V₁ → unitInterval => ∏ e ∈ D₁.arcFinset, T.W ((z₁ e.1 : ℝ), (z₁ e.2 : ℝ)))
    (fun z₂ : V₂ → unitInterval => ∏ e ∈ D₂.arcFinset, T.W ((z₂ e.1 : ℝ), (z₂ e.2 : ℝ)))

/-! #### Step-tournamenton embedding of finite weighted tournaments -/

/-- Half-open uniform interval `[i / n, (i + 1) / n) ⊆ [0, 1)`. -/
noncomputable def binSet (n : ℕ) (i : Fin n) : Set ℝ :=
  Set.Ico ((i.val : ℝ) / (n : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ))

/-- Index of the interval `[i / n, (i + 1) / n)` containing `x ∈ [0, 1)` (defaulting to `0` outside). -/
noncomputable def binIdx (n : ℕ) [NeZero n] (x : ℝ) : Fin n :=
  if hx : 0 ≤ x ∧ x < 1 then
    ⟨Nat.floor (x * (n : ℝ)), by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hmul_nonneg : 0 ≤ x * (n : ℝ) := mul_nonneg hx.1 hn_pos.le
      have hmul_lt : x * (n : ℝ) < (n : ℝ) := by nlinarith [hx.2, hn_pos]
      exact (Nat.floor_lt hmul_nonneg).mpr hmul_lt⟩
  else
    ⟨0, NeZero.pos n⟩

lemma mem_binSet_iff {n : ℕ} [NeZero n] {x : ℝ} {i : Fin n} :
    x ∈ binSet n i ↔ (0 ≤ x ∧ x < 1) ∧ binIdx n x = i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  unfold binSet binIdx
  constructor
  · rintro ⟨hlo, hhi⟩
    have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hlo
    have hi_le : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hx1 : x < 1 := lt_of_lt_of_le hhi ((div_le_one₀ hn_pos).mpr hi_le)
    have hx : 0 ≤ x ∧ x < 1 := ⟨hx0, hx1⟩
    refine ⟨hx, ?_⟩
    simp only [hx]
    ext
    dsimp
    have hmul_nonneg : 0 ≤ x * (n : ℝ) := mul_nonneg hx0 hn_pos.le
    rw [Nat.floor_eq_iff hmul_nonneg]
    exact ⟨(div_le_iff₀ hn_pos).mp hlo, (lt_div_iff₀ hn_pos).mp hhi⟩
  · rintro ⟨hx, hidx⟩
    simp only [hx] at hidx
    have hfl : Nat.floor (x * (n : ℝ)) = i.val := congrArg Fin.val hidx
    have hmul_nonneg : 0 ≤ x * (n : ℝ) := mul_nonneg hx.1 hn_pos.le
    rw [Nat.floor_eq_iff hmul_nonneg] at hfl
    exact ⟨(div_le_iff₀ hn_pos).mpr hfl.1, (lt_div_iff₀ hn_pos).mpr hfl.2⟩

lemma measurable_binIdx (n : ℕ) [NeZero n] : Measurable (binIdx n) := by
  refine measurable_to_countable' fun i => ?_
  by_cases hi0 : i = ⟨0, NeZero.pos n⟩
  · subst hi0
    have hpre : (binIdx n) ⁻¹' {⟨0, NeZero.pos n⟩} =
        binSet n ⟨0, NeZero.pos n⟩ ∪ (Set.Ico (0 : ℝ) 1)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_Ico]
      by_cases hx : 0 ≤ x ∧ x < 1
      · rw [mem_binSet_iff]
        simp [hx]
      · unfold binIdx
        simp [hx]
    rw [hpre]
    exact measurableSet_Ico.union measurableSet_Ico.compl
  · have hpre : (binIdx n) ⁻¹' {i} = binSet n i := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [mem_binSet_iff]
      by_cases hx : 0 ≤ x ∧ x < 1
      · simp [hx]
      · constructor
        · intro h
          unfold binIdx at h
          simp [hx] at h
          exact False.elim (hi0 h.symm)
        · rintro ⟨hx', _⟩
          exact False.elim (hx hx')
    rw [hpre]
    exact measurableSet_Ico

/-- Embed any weighted tournament `W : WTournament (Fin n)` (`n ≥ 1`) as a step `Tournamenton`
on `[0, 1]`. -/
noncomputable def _root_.TasTrees.Digraph.WTournament.toTournamenton
    {n : ℕ} [NeZero n] (W : WTournament (Fin n)) : Tournamenton where
  W p := W.W (binIdx n p.1) (binIdx n p.2)
  measurable_W := by
    have hm : Measurable (fun p : ℝ × ℝ => (binIdx n p.1, binIdx n p.2)) :=
      ((measurable_binIdx n).comp measurable_fst).prodMk ((measurable_binIdx n).comp measurable_snd)
    have hfin : Measurable (fun q : Fin n × Fin n => W.W q.1 q.2) :=
      fun s _ => (Set.toFinite ((fun q : Fin n × Fin n => W.W q.1 q.2) ⁻¹' s)).countable.measurableSet
    exact hfin.comp hm
  nonneg _ _ _ _ := W.nonneg _ _
  add_symm _ _ _ _ _ := W.add_symm _ _

/-- **Exact Step-Tournamenton Homomorphism Density Theorem**:
for every `W : WTournament (Fin n)` (`n ≥ 1`), `tHomDensity D W.toTournamenton = wHomDensity D W`. -/
theorem tHomDensity_toTournamenton {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {n : ℕ} [NeZero n] (W : WTournament (Fin n)) :
    tHomDensity D W.toTournamenton = wHomDensity D W := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let halfCube : Set (V → ℝ) := Set.pi Set.univ (fun _ : V => Set.Ico (0 : ℝ) 1)
  have hmeas_half : MeasurableSet halfCube :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hdiff_null : (volume : Measure (V → ℝ)) (unitCube V \ halfCube) = 0 := by
    have hsub : unitCube V \ halfCube ⊆ ⋃ v : V, {x : V → ℝ | x v = 1} := by
      intro x ⟨hx1, hx2⟩
      dsimp [halfCube] at hx2
      have hex : ∃ v : V, ¬ (0 ≤ x v ∧ x v < 1) := by
        by_contra hall
        exact hx2 fun v _ => by
          by_contra hnv
          exact hall ⟨v, hnv⟩
      rcases hex with ⟨v, hnv⟩
      have hv := hx1 v (Set.mem_univ v)
      have hv1 : x v = 1 := by
        rcases hv with ⟨h0, h1⟩
        by_contra hne1
        exact hnv ⟨h0, lt_of_le_of_ne h1 hne1⟩
      exact Set.mem_iUnion.mpr ⟨v, hv1⟩
    refine measure_mono_null hsub (measure_iUnion_null fun v => ?_)
    exact MeasureTheory.Measure.pi_hyperplane (fun _ : V => (volume : Measure ℝ)) v (1 : ℝ)
  have hae_set : halfCube =ᵐ[volume] unitCube V := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, hdiff_null⟩
    have hempty : halfCube \ unitCube V = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx1, hx2⟩
      exact hx2 fun v hv => ⟨(hx1 v hv).1, (hx1 v hv).2.le⟩
    rw [hempty, measure_empty]
  unfold tHomDensity
  rw [← Measure.restrict_congr_set hae_set, ← integral_indicator hmeas_half]
  let box : (V → Fin n) → Set (V → ℝ) := fun f =>
    Set.pi Set.univ (fun v : V => binSet n (f v))
  have hbox_meas : ∀ f : V → Fin n, MeasurableSet (box f) :=
    fun f => MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hbox_vol : ∀ f : V → Fin n,
      (volume : Measure (V → ℝ)) (box f) =
        ENNReal.ofReal ((1 / (n : ℝ)) ^ Fintype.card V) := by
    intro f
    have hbin_vol : ∀ i : Fin n, (volume : Measure ℝ) (binSet n i) = ENNReal.ofReal (1 / (n : ℝ)) := by
      intro i
      unfold binSet
      rw [Real.volume_Ico]
      congr 1
      field_simp [hn_pos.ne']
      ring
    change (Measure.pi fun _ : V => (volume : Measure ℝ)) (Set.pi Set.univ fun v => binSet n (f v)) = _
    rw [Measure.pi_pi]
    simp_rw [hbin_vol]
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity)]
  let wt : (V → Fin n) → ℝ := fun f => ∏ e ∈ D.arcFinset, W.W (f e.1) (f e.2)
  have hind_eq :
      halfCube.indicator (fun x : V → ℝ => ∏ e ∈ D.arcFinset, W.toTournamenton.W (x e.1, x e.2)) =
        fun x : V → ℝ => ∑ f : V → Fin n, (box f).indicator (fun _ => wt f) x := by
    funext x
    by_cases hx : x ∈ halfCube
    · rw [Set.indicator_of_mem hx]
      let f₀ : V → Fin n := fun v => binIdx n (x v)
      have hmem_f₀ : x ∈ box f₀ := by
        intro v _
        rw [mem_binSet_iff]
        exact ⟨hx v (Set.mem_univ v), rfl⟩
      rw [Finset.sum_eq_single f₀]
      · rw [Set.indicator_of_mem hmem_f₀]
        rfl
      · intro f _ hne
        have hnot : x ∉ box f := by
          intro hxf
          apply hne
          funext v
          have hv := (mem_binSet_iff.mp (hxf v (Set.mem_univ v))).2
          exact hv.symm
        exact Set.indicator_of_notMem hnot _
      · intro hf₀; exact False.elim (hf₀ (Finset.mem_univ f₀))
    · rw [Set.indicator_of_notMem hx]
      symm
      refine Finset.sum_eq_zero fun f _ => ?_
      have hnot : x ∉ box f := by
        intro hxf
        apply hx
        intro v _
        exact (mem_binSet_iff.mp (hxf v (Set.mem_univ v))).1
      exact Set.indicator_of_notMem hnot _
  rw [hind_eq, integral_finsetSum]
  · have hterm_int : ∀ f : V → Fin n,
        (∫ x : V → ℝ, (box f).indicator (fun _ => wt f) x) =
          ((1 / (n : ℝ)) ^ Fintype.card V) * wt f := by
      intro f
      rw [integral_indicator_const _ (hbox_meas f), smul_eq_mul]
      congr 1
      rw [Measure.real, hbox_vol f, ENNReal.toReal_ofReal (by positivity)]
    simp_rw [hterm_int, ← Finset.mul_sum]
    unfold wHomDensity
    rw [Fintype.card_fin, one_div, inv_pow, inv_mul_eq_div]
  · intro f _
    rw [integrable_indicator_iff (hbox_meas f), integrableOn_const_iff]
    right
    rw [hbox_vol f]
    exact ENNReal.ofReal_lt_top

/-- Embed any finite nonempty tournament `G` into `Tournamenton` via its weighted tournament. -/
noncomputable def toTournamenton {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (G : Digraph U) [DecidableRel G.Adj] (hG : G.IsTournament) : Tournamenton :=
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  have : NeZero (Fintype.card U) := ⟨(Fintype.card_pos (α := U)).ne'⟩
  let G' : Digraph (Fin (Fintype.card U)) := G.comap e
  have hG' : G'.IsTournament := fun i j hij => hG (e i) (e j) (fun heq => hij (e.injective heq))
  (WTournament.ofTournament G' hG').toTournamenton

/-- For every finite nonempty tournament `G`, `D.homDensity G ≤ tHomDensity D (G.toTournamenton hG)`. -/
theorem homDensity_le_tHomDensity_toTournamenton {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] [Nonempty U]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph U) [DecidableRel G.Adj]
    (hG : G.IsTournament) :
    D.homDensity G ≤ tHomDensity D (G.toTournamenton hG) := by
  unfold toTournamenton
  dsimp only
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  have : NeZero (Fintype.card U) := ⟨(Fintype.card_pos (α := U)).ne'⟩
  let G' : Digraph (Fin (Fintype.card U)) := G.comap e
  have hG' : G'.IsTournament := fun i j hij => hG (e i) (e j) (fun heq => hij (e.injective heq))
  rw [tHomDensity_toTournamenton, ← homDensity_comap_right D G e]
  exact homDensity_le_wHomDensity_ofTournament D G' hG'

/-! #### Coordinate projection, diagonal nullity, and the `IsTAS ↔ Tournamenton` theorem -/

/-- Marginal invariance on `unitInterval`: precomposing with an injective map `g : V → Fin N`
preserves expectation of any function `h : (V → unitInterval) → ℝ`. -/
lemma integral_comp_inj_unitInterval {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} {g : V → Fin N} (hg : Function.Injective g) (h : (V → unitInterval) → ℝ) :
    (∫ x : Fin N → unitInterval, h (fun v => x (g v))) =
      ∫ y : V → unitInterval, h y := by
  let s : Finset (Fin N) := Finset.univ.image g
  let W := {i : Fin N // i ∉ s}
  let toFin : V ⊕ W → Fin N
    | Sum.inl v => g v
    | Sum.inr w => w.1
  have hbij : Function.Bijective toFin := by
    refine ⟨?_, ?_⟩
    · rintro (v₁ | w₁) (v₂ | w₂) heq
      · dsimp [toFin] at heq; exact congrArg Sum.inl (hg heq)
      · dsimp [toFin] at heq; exact False.elim (w₂.2 (heq ▸ Finset.mem_image_of_mem g (Finset.mem_univ v₁)))
      · dsimp [toFin] at heq; exact False.elim (w₁.2 (heq.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ v₂)))
      · dsimp [toFin] at heq; exact congrArg Sum.inr (Subtype.ext heq)
    · intro i
      by_cases hi : i ∈ s
      · rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
        exact ⟨Sum.inl v, rfl⟩
      · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
  let eSum : V ⊕ W ≃ Fin N := Equiv.ofBijective toFin hbij
  let μN : Fin N → Measure unitInterval := fun _ => (volume : Measure unitInterval)
  let μVW : V ⊕ W → Measure unitInterval := fun _ => (volume : Measure unitInterval)
  let μV : V → Measure unitInterval := fun _ => (volume : Measure unitInterval)
  let μW : W → Measure unitInterval := fun _ => (volume : Measure unitInterval)
  have mp₁ := MeasureTheory.measurePreserving_piCongrLeft μN eSum
  have mp₂ := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm μVW
  let eTot : ((V → unitInterval) × (W → unitInterval)) ≃ᵐ (Fin N → unitInterval) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : V ⊕ W => unitInterval)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N => unitInterval) eSum)
  have mpTot : MeasurePreserving eTot ((Measure.pi μV).prod (Measure.pi μW)) (Measure.pi μN) :=
    mp₁.comp mp₂
  have heval : ∀ (z : (V → unitInterval) × (W → unitInterval)) (v : V),
      eTot z (g v) = z.1 v := by
    intro z v
    change Equiv.piCongrLeft (fun _ : Fin N => unitInterval) eSum (Sum.elim z.1 z.2)
      (eSum (Sum.inl v)) = z.1 v
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  change (∫ x : Fin N → unitInterval, h (fun v => x (g v)) ∂(Measure.pi μN)) = _
  rw [← mpTot.integral_comp']
  have hcongr :
      (fun z : (V → unitInterval) × (W → unitInterval) => h (fun v => eTot z (g v))) =
        fun z => h z.1 * (1 : ℝ) := by
    funext z
    have hz : (fun v => eTot z (g v)) = z.1 := funext (heval z)
    rw [hz, mul_one]
  rw [hcongr]
  rw [integral_prod_mul (L := ℝ) h (fun _ : W → unitInterval => (1 : ℝ))]
  have hone : (∫ _b : W → unitInterval, (1 : ℝ) ∂(Measure.pi μW)) = 1 := by
    rw [integral_const]
    have hprob : IsProbabilityMeasure (Measure.pi μW) := inferInstance
    simp [Measure.real, hprob.measure_univ]
  rw [hone, mul_one]
  rfl

/-- For distinct vertices `u ≠ v` in `V`, the diagonal hyperplane `{y : V → unitInterval | y u = y v}`
has measure zero. -/
lemma measure_eq_coord_zero {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    (volume : Measure (V → unitInterval)) {y : V → unitInterval | y u = y v} = 0 := by
  let W := {w : V // w ≠ u}
  let eSum : Unit ⊕ W ≃ V :=
    { toFun := fun x => match x with
        | Sum.inl () => u
        | Sum.inr w => w.1
      invFun := fun w => if hw : w = u then Sum.inl () else Sum.inr ⟨w, hw⟩
      left_inv := by
        rintro (⟨⟩ | ⟨w, hw⟩)
        · simp
        · simp [hw]
      right_inv := by
        intro w
        by_cases hw : w = u <;> simp [hw] }
  let μV : V → Measure unitInterval := fun _ => (volume : Measure unitInterval)
  let μUW : Unit ⊕ W → Measure unitInterval := fun _ => (volume : Measure unitInterval)
  let μU : Unit → Measure unitInterval := fun _ => (volume : Measure unitInterval)
  let μW : W → Measure unitInterval := fun _ => (volume : Measure unitInterval)
  have mp₁ := MeasureTheory.measurePreserving_piCongrLeft μV eSum
  have mp₂ := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm μUW
  let eTot : ((Unit → unitInterval) × (W → unitInterval)) ≃ᵐ (V → unitInterval) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ W => unitInterval)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : V => unitInterval) eSum)
  have mpTot : MeasurePreserving eTot ((Measure.pi μU).prod (Measure.pi μW)) (Measure.pi μV) :=
    mp₁.comp mp₂
  let vW : W := ⟨v, huv.symm⟩
  let S : Set ((Unit → unitInterval) × (W → unitInterval)) :=
    {z | z.2 vW = z.1 ()}
  have hpre : eTot ⁻¹' {y : V → unitInterval | y u = y v} = S := by
    ext z
    have hu : eTot z u = z.1 () := by
      change Equiv.piCongrLeft (fun _ : V => unitInterval) eSum (Sum.elim z.1 z.2)
        (eSum (Sum.inl ())) = z.1 ()
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    have hv : eTot z v = z.2 vW := by
      change Equiv.piCongrLeft (fun _ : V => unitInterval) eSum (Sum.elim z.1 z.2)
        (eSum (Sum.inr vW)) = z.2 vW
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    change (eTot z u = eTot z v) ↔ (z.2 vW = z.1 ())
    rw [hu, hv, eq_comm]
  have hS_meas : MeasurableSet S := by
    have hm1 : Measurable (fun z : (Unit → unitInterval) × (W → unitInterval) => z.2 vW) :=
      (measurable_pi_apply vW).comp measurable_snd
    have hm2 : Measurable (fun z : (Unit → unitInterval) × (W → unitInterval) => z.1 ()) :=
      (measurable_pi_apply ()).comp measurable_fst
    exact isClosed_diagonal.measurableSet.preimage (hm1.prodMk hm2)
  change Measure.pi μV {y : V → unitInterval | y u = y v} = 0
  rw [← mpTot.map_eq, Measure.map_apply eTot.measurable (by
    exact isClosed_diagonal.measurableSet.preimage
      ((measurable_pi_apply u).prodMk (measurable_pi_apply v)))]
  rw [hpre, Measure.prod_apply hS_meas]
  calc
    (∫⁻ a : Unit → unitInterval, Measure.pi μW (Prod.mk a ⁻¹' S) ∂Measure.pi μU)
        = ∫⁻ _a : Unit → unitInterval, 0 ∂Measure.pi μU :=
          lintegral_congr fun a => MeasureTheory.Measure.pi_hyperplane μW vW (a ())
    _ = 0 := lintegral_zero

/-- Because `D` is loopless and singletons in `unitInterval` have measure zero, replacing `T.W`
by the diagonal-normalized kernel `T.normW` leaves `tHomDensity D T` unchanged. -/
lemma tHomDensity_eq_integral_normW {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (T : Tournamenton) :
    tHomDensity D T =
      ∫ y : V → unitInterval, ∏ e ∈ D.arcFinset, T.normW (y e.1) (y e.2) := by
  rw [tHomDensity_eq_integral_unitInterval]
  refine integral_congr_ae ?_
  have hnull : (volume : Measure (V → unitInterval))
      (⋃ e ∈ (D.arcFinset : Set (V × V)), {y : V → unitInterval | y e.1 = y e.2}) = 0 := by
    rw [measure_biUnion_null_iff D.arcFinset.countable_toSet]
    intro e he
    rw [Finset.mem_coe, mem_arcFinset] at he
    have hne : e.1 ≠ e.2 := fun h => D.loopless e.1 (h ▸ he)
    exact measure_eq_coord_zero hne
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  refine Finset.prod_congr rfl fun e he => ?_
  have hne : y e.1 ≠ y e.2 := fun h =>
    hy (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_coe.mpr he, h⟩)
  unfold Tournamenton.normW
  rw [ite_eq_right_iff.mpr fun h => False.elim (hne h)]

/-- Helper bound: a finite product of reals in `[0, 1]` lies in `[0, 1]`. -/
lemma prod_unit_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Every product of `T.normW` factors along any map `g : V → Fin N` is integrable on
`Fin N → unitInterval`. -/
lemma integrable_prod_normW {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] (T : Tournamenton) {N : ℕ} (g : V → Fin N) :
    Integrable (fun x : Fin N → unitInterval =>
      ∏ e ∈ D.arcFinset, T.normW (x (g e.1)) (x (g e.2))) := by
  have hmeas : Measurable (fun x : Fin N → unitInterval =>
      ∏ e ∈ D.arcFinset, T.normW (x (g e.1)) (x (g e.2))) := by
    refine Finset.measurable_prod D.arcFinset fun e _ => ?_
    show Measurable ((fun p : unitInterval × unitInterval => T.normW p.1 p.2) ∘
      (fun x : Fin N → unitInterval => (x (g e.1), x (g e.2))))
    exact T.measurable_uncurry_normW.comp
      ((measurable_pi_apply (g e.1)).prodMk (measurable_pi_apply (g e.2)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ ∏ e ∈ D.arcFinset, T.normW (x (g e.1)) (x (g e.2)) :=
    Finset.prod_nonneg fun e _ => T.normW_nonneg _ _
  have h1 : (∏ e ∈ D.arcFinset, T.normW (x (g e.1)) (x (g e.2))) ≤ 1 :=
    prod_unit_le_one D.arcFinset (fun _ _ => T.normW_nonneg _ _) (fun _ _ => T.normW_le_one _ _)
  rw [Real.norm_of_nonneg h0]
  exact h1

lemma tHomDensity_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (T : Tournamenton) :
    0 ≤ tHomDensity D T := by
  rw [tHomDensity_eq_integral_normW]
  exact integral_nonneg fun y => Finset.prod_nonneg fun e _ => T.normW_nonneg _ _

/-- **Tournamenton TAS Theorem**: every finite oriented TAS digraph satisfies
`tHomDensity D T ≤ (1 / 2) ^ D.arcCount` for every measurable tournamenton `T` on `[0, 1]`. -/
theorem IsTAS.tHomDensity_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented) (hTAS : D.IsTAS)
    (T : Tournamenton) :
    tHomDensity D T ≤ (1 / 2 : ℝ) ^ D.arcCount := by
  let k := Fintype.card V
  refine le_of_pow_sub_mul_le k (tHomDensity_nonneg D T) ?_
  intro N hk1N
  have hkN : k ≤ N := Nat.le_of_succ_le hk1N
  have hN_pos_nat : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos_nat⟩⟩
  have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN_pos_nat) k
  let term : (V → Fin N) → (Fin N → unitInterval) → ℝ :=
    fun g x => ∏ e ∈ D.arcFinset, T.normW (x (g e.1)) (x (g e.2))
  have hterm_int : ∀ g : V → Fin N, Integrable (term g) :=
    fun g => integrable_prod_normW D T g
  have hpt : ∀ x : Fin N → unitInterval,
      (∑ g : V → Fin N, term g x) ≤ (1 / 2 : ℝ) ^ D.arcCount * (N : ℝ) ^ k := by
    intro x
    have hw := hTAS.wHomDensity_le hD (T.sample x)
    unfold wHomDensity at hw
    rw [Fintype.card_fin] at hw
    exact (div_le_iff₀ hN_pow_pos).mp hw
  have hint_sum_le :
      (∫ x : Fin N → unitInterval, ∑ g : V → Fin N, term g x) ≤
        (1 / 2 : ℝ) ^ D.arcCount * (N : ℝ) ^ k := by
    calc
      (∫ x : Fin N → unitInterval, ∑ g : V → Fin N, term g x)
          ≤ ∫ _x : Fin N → unitInterval, ((1 / 2 : ℝ) ^ D.arcCount * (N : ℝ) ^ k) := by
            refine integral_mono (integrable_finsetSum _ fun g _ => hterm_int g)
              (integrable_const _) hpt
      _ = (1 / 2 : ℝ) ^ D.arcCount * (N : ℝ) ^ k := by simp
  rw [integral_finsetSum _ fun g _ => hterm_int g] at hint_sum_le
  let injG : Finset (V → Fin N) :=
    Finset.univ.filter (Function.Injective : (V → Fin N) → Prop)
  have hinj_eval : ∀ g ∈ injG, (∫ x : Fin N → unitInterval, term g x) = tHomDensity D T := by
    intro g hg
    rw [Finset.mem_filter] at hg
    dsimp [term]
    rw [integral_comp_inj_unitInterval hg.2
      (fun y : V → unitInterval => ∏ e ∈ D.arcFinset, T.normW (y e.1) (y e.2))]
    exact (tHomDensity_eq_integral_normW D T).symm
  have hsub_le :
      (injG.card : ℝ) * tHomDensity D T ≤
        ∑ g : V → Fin N, ∫ x : Fin N → unitInterval, term g x := by
    calc
      (injG.card : ℝ) * tHomDensity D T
          = ∑ _g ∈ injG, tHomDensity D T := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ g ∈ injG, ∫ x : Fin N → unitInterval, term g x :=
          Finset.sum_congr rfl fun g hg => (hinj_eval g hg).symm
      _ ≤ ∑ g : V → Fin N, ∫ x : Fin N → unitInterval, term g x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ => ?_
          exact integral_nonneg fun x => Finset.prod_nonneg fun e _ => T.normW_nonneg _ _
  have hinj_ge : (((N - k : ℕ) : ℝ) ^ k) ≤ (injG.card : ℝ) := by
    exact_mod_cast card_inj_ge_pow_sub (V := V) N hkN
  calc
    (((N - k : ℕ) : ℝ) ^ k) * tHomDensity D T
        ≤ (injG.card : ℝ) * tHomDensity D T :=
          mul_le_mul_of_nonneg_right hinj_ge (tHomDensity_nonneg D T)
    _ ≤ ∑ g : V → Fin N, ∫ x : Fin N → unitInterval, term g x := hsub_le
    _ ≤ (1 / 2 : ℝ) ^ D.arcCount * (N : ℝ) ^ k := hint_sum_le

/-- **Fundamental Tournamenton Equivalence Theorem**:
a finite oriented digraph `D` (`D.IsOriented`) is Tournament Anti-Sidorenko (`D.IsTAS`) if and only
if `tHomDensity D T ≤ (1 / 2) ^ D.arcCount` for every measurable tournamenton `T` on `[0, 1]`. -/
theorem isTAS_iff_tournamenton {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented) :
    D.IsTAS ↔ ∀ T : Tournamenton, tHomDensity D T ≤ (1 / 2 : ℝ) ^ D.arcCount := by
  constructor
  · exact fun hTAS T => hTAS.tHomDensity_le hD T
  · intro h W _ _ _ G _ hG
    exact le_trans (homDensity_le_tHomDensity_toTournamenton D G hG) (h (G.toTournamenton hG))

/-- **Extremal Quasirandomness Characterization of `IsTAS`**:
a finite oriented digraph `D` is TAS if and only if the quasirandom tournamenton
`Tournamenton.half` (`W ≡ 1/2`) maximizes `tHomDensity D` among all measurable tournamentons. -/
theorem isTAS_iff_tournamenton_le_half {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented) :
    D.IsTAS ↔ ∀ T : Tournamenton, tHomDensity D T ≤ tHomDensity D Tournamenton.half := by
  rw [tHomDensity_half]
  exact isTAS_iff_tournamenton hD

/-- **Graph / Tree Orientation Tournamenton Equivalence**:
a finite simple graph `G₀` admits a Tournament Anti-Sidorenko orientation if and only if it admits
an orientation `D` satisfying `tHomDensity D T ≤ (1 / 2) ^ |E(G₀)|` for every measurable
tournamenton `T` on `[0, 1]`. -/
theorem hasTASOrientation_iff_tournamenton {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] :
    (∃ (D : Digraph V) (_ : DecidableRel D.Adj), D.IsOrientation G₀ ∧ D.IsTAS) ↔
      ∃ (D : Digraph V) (_ : DecidableRel D.Adj),
        D.IsOrientation G₀ ∧
        ∀ T : Tournamenton, tHomDensity D T ≤ (1 / 2 : ℝ) ^ G₀.edgeFinset.card := by
  constructor
  · rintro ⟨D, hdec, horient, hTAS⟩
    refine ⟨D, hdec, horient, fun T => ?_⟩
    rw [← @IsOrientation.arcCount_eq_edgeFinset_card V _ _ D hdec G₀ _ horient]
    exact @IsTAS.tHomDensity_le V _ _ D hdec horient.1 hTAS T
  · rintro ⟨D, hdec, horient, hT⟩
    refine ⟨D, hdec, horient, ?_⟩
    rw [@isTAS_iff_tournamenton V _ _ D hdec horient.1,
      @IsOrientation.arcCount_eq_edgeFinset_card V _ _ D hdec G₀ _ horient]
    exact hT

end UnitIntervalBridge

end Digraph
end TasTrees
