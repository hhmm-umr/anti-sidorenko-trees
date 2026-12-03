/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TasTrees.PathSandwiches

/-!
# Complete 10/10 Mod-4 Path Center-Half Theorem

This module proves that for **every** pair of positive leg lengths `(a, b)` (`a ≥ 1`, `b ≥ 1`)
except the two genuine small obstructions `{a, b} = {1, 3}` and `{a, b} = {2, 3}`, there exists
an orientation `pathDigraph (a + b) dirs` of the `(a + b)`-edge path `pathGraph (a + b)` admitting
a valid tree sandwich `S` with center vertex `a` coverage `S.vertCov ⟨a, _⟩ ≤ 1 / 2`.

## Proof Architecture
Using the open-block capping theorems (`IsOpenPathSandwich.capRight`, `IsOpenPathSandwich.capLeft`,
`IsOpenPathSandwich.toValid`) and path reflection (`validPathSandwich_reflect`) from
`TasTrees.PathSandwiches`, all infinitely many `(a, b)` pairs reduce to 50 kernel-checked
`RawCert` certificates verified via `checkOpenPathCert_sound` + `decide`:
- **10 two-sided open certificates (`B2S_ra_rb`, `0 ≤ ra ≤ rb ≤ 3`)**: cover all `(a, b)` with
  `8 ≤ a ≤ b` (and `a ∈ {6, 7}` with `b % 4 ∈ {0, 1}`).
- **24 one-sided right-open certificates (`B1S_a_rb`)**: cover all remaining `(a, b)` with
  `1 ≤ a ≤ 7` and `b ≥ min_b(a, b % 4)`.
- **16 closed base certificates (`B0_a_b`)**: cover all remaining small pairs `(a, b)` with
  `1 ≤ a ≤ b` except `(1, 3)` and `(2, 3)`.
-/

namespace TasTrees
namespace Digraph

/-- Existence of an orientation `pathDigraph (a + b) dirs` of the `(a, b)` path (`pathGraph (a + b)`)
admitting a valid sandwich `S` with center vertex `a` coverage `≤ 1 / 2`. -/
def HasPathCenterHalf (a b : ℕ) : Prop :=
  ∃ (dirs : List Bool) (_ : dirs.length = a + b)
    (S : Sandwich (pathDigraph (a + b) dirs)),
    IsValidSandwich (pathDigraph (a + b) dirs) S ∧
    S.vertCov ⟨a, by omega⟩ ≤ 1 / 2

/-- Graph-orientation form of `HasPathCenterHalf`: there exists an oriented digraph `D`
orienting `pathGraph (a + b)` and a valid sandwich `S` on `D` with `S.vertCov ⟨a, _⟩ ≤ 1 / 2`. -/
theorem HasPathCenterHalf.exists_orientation {a b : ℕ} (h : HasPathCenterHalf a b) :
    ∃ (D : Digraph (Fin (a + b + 1))) (_ : DecidableRel D.Adj) (S : Sandwich D),
      D.IsOrientation (pathGraph (a + b)) ∧
      IsValidSandwich D S ∧
      S.vertCov ⟨a, by omega⟩ ≤ 1 / 2 := by
  obtain ⟨dirs, _, S, hval, hcov⟩ := h
  exact ⟨pathDigraph (a + b) dirs, inferInstance, S,
    pathDigraph_isOrientation (a + b) dirs, hval, hcov⟩

/-- Path reflection symmetry: `HasPathCenterHalf b a → HasPathCenterHalf a b`. -/
theorem HasPathCenterHalf.symm {a b : ℕ} (h : HasPathCenterHalf b a) :
    HasPathCenterHalf a b := by
  obtain ⟨dirs, hlen, S, hval, hcov⟩ := h
  obtain ⟨S', hval', hcov'⟩ := validPathSandwich_reflect hlen hval hcov
  exact ⟨reflectDirs dirs, by rw [length_reflectDirs, hlen]; omega, S', hval', hcov'⟩

/-! ### Reusable Certificate-to-Family Combinators -/

private lemma hasPathCenterHalf_of_closed {L' a' a b : ℕ} {dirs : List Bool}
    {S : Sandwich (pathDigraph L' dirs)}
    (hS : IsOpenPathSandwich L' dirs a' (1 / 2) none none S)
    (hd : dirs.length = L') (hL : L' = a + b) (ha : a' = a) :
    HasPathCenterHalf a b := by
  subst hL; subst ha
  obtain ⟨hval, hcov⟩ := hS.toValid (by norm_num)
  exact ⟨dirs, hd, S, hval, hcov⟩

private lemma hasPathCenterHalf_of_B0 (c : RawCert) (dirs : List Bool) (a b rootCapNum : ℕ)
    (hok : checkOpenPathCert c dirs a rootCapNum none none = true)
    (hL : dirs.length = a + b) :
    HasPathCenterHalf a b := by
  obtain ⟨S, hS⟩ := checkOpenPathCert_sound c dirs a rootCapNum none none hok
  exact hasPathCenterHalf_of_closed hS rfl hL rfl

private lemma hasPathCenterHalf_of_B1S (c : RawCert) (dirs : List Bool)
    (L₀ a rootCapNum : ℕ) (bkR : BlockKind)
    (hok : checkOpenPathCert c dirs a rootCapNum none (some bkR) = true)
    (hL₀ : dirs.length = L₀)
    (b t : ℕ) (hL : L₀ + bkR.ext + 4 * t = a + b) :
    HasPathCenterHalf a b := by
  obtain ⟨S, hS⟩ := checkOpenPathCert_sound c dirs a rootCapNum none (some bkR) hok
  obtain ⟨S', hS', hd'⟩ := hS.capRight t rfl
  exact hasPathCenterHalf_of_closed hS' hd' (by rw [hL₀]; exact hL) rfl

private lemma hasPathCenterHalf_of_B2S (c : RawCert) (dirs : List Bool)
    (L₀ a₀ rootCapNum : ℕ) (bkL bkR : BlockKind)
    (hok : checkOpenPathCert c dirs a₀ rootCapNum (some bkL) (some bkR) = true)
    (hL₀ : dirs.length = L₀)
    (a b tL tR : ℕ)
    (hL : (bkL.ext + 4 * tL) + (L₀ + bkR.ext + 4 * tR) = a + b)
    (ha : (bkL.ext + 4 * tL) + a₀ = a) :
    HasPathCenterHalf a b := by
  obtain ⟨S, hS⟩ := checkOpenPathCert_sound c dirs a₀ rootCapNum (some bkL) (some bkR) hok
  obtain ⟨S₁, hS₁, hd₁⟩ := hS.capRight tR rfl
  obtain ⟨S₂, hS₂, hd₂⟩ := hS₁.capLeft tL hd₁
  exact hasPathCenterHalf_of_closed hS₂ hd₂ (by rw [hL₀]; exact hL) ha

/-! ### Part 1: 10 Two-Sided Open Mod-4 Families (`B2S`) -/

private def cert_b2s_0_0 : RawCert where
  n := 9
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
  denom := 242
  unatt := [
    ⟨.P12_a, [1, 2, 1, 0], 2⟩,
    ⟨.P12_b, [7, 6, 7, 8], 2⟩,
    ⟨.P22_a, [1, 2, 3, 2, 1], 14⟩,
    ⟨.P22_b, [7, 6, 5, 6, 7], 14⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 44⟩,
    ⟨.P0, 0, 4, [3], [5], 4⟩,
    ⟨.P0, 0, 7, [6], [8], 44⟩,
    ⟨.P1, 0, 6, [5, 6], [7, 8], 46⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 46⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 31⟩,
    ⟨.P22_b, 2, 5, [6, 5, 4, 5, 6], [8, 7, 6, 7, 8], 31⟩,
    ⟨.S12, 1, 4, [4, 3, 5, 5], [6, 5, 7, 7], 29⟩,
    ⟨.S21, 3, 4, [2, 1, 1, 3], [4, 3, 3, 5], 29⟩
  ]
private def dirs_b2s_0_0 : List Bool := [true, true, true, true, true, true, true, true]
private lemma ok_b2s_0_0 :
    checkOpenPathCert cert_b2s_0_0 dirs_b2s_0_0 4 121 (some .b2_11) (some .b2_11) = true := by decide
private lemma b2s_0_0_family (a b tL tR : ℕ) (ha : 8 + 4 * tL = a) (hb : 8 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_0_0 dirs_b2s_0_0 8 4 121 .b2_11 .b2_11 ok_b2s_0_0 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

private def cert_b2s_0_1 : RawCert where
  n := 11
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]
  denom := 176
  unatt := [
    ⟨.P11_src, [9, 10, 10], 12⟩
  ]
  pairs := [
    ⟨.P0, 0, 5, [4], [6], 6⟩,
    ⟨.P2, 0, 5, [4, 5, 6], [6, 7, 8], 3⟩,
    ⟨.P2, 2, 4, [1, 2, 3], [3, 4, 5], 3⟩,
    ⟨.P3, 0, 5, [4, 5, 6, 7], [6, 7, 8, 9], 38⟩,
    ⟨.P4, 4, 5, [0, 1, 2, 3, 4], [2, 3, 4, 5, 6], 41⟩,
    ⟨.P12_a, 0, 2, [1, 2, 1, 0], [3, 4, 3, 2], 41⟩,
    ⟨.P22_a, 1, 2, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 3⟩,
    ⟨.P22_b, 1, 8, [8, 7, 6, 7, 8], [10, 9, 8, 9, 10], 44⟩,
    ⟨.S12, 1, 6, [6, 5, 7, 7], [8, 7, 9, 9], 3⟩
  ]
private def dirs_b2s_0_1 : List Bool := [true, true, true, true, true, true, true, true, true, true]
private lemma ok_b2s_0_1 :
    checkOpenPathCert cert_b2s_0_1 dirs_b2s_0_1 5 88 (some .even) (some .b2_11) = true := by decide
private lemma b2s_0_1_family (a b tL tR : ℕ) (ha : 8 + 4 * tL = a) (hb : 9 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_0_1 dirs_b2s_0_1 10 5 88 .even .b2_11 ok_b2s_0_1 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

private def cert_b2s_0_2 : RawCert where
  n := 9
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (5, 4), (6, 5), (7, 6), (8, 7)]
  denom := 8
  unatt := []
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 2⟩,
    ⟨.P0, 0, 2, [1], [3], 2⟩,
    ⟨.P0, 0, 5, [6], [4], 2⟩,
    ⟨.P2, 1, 6, [8, 7, 6], [6, 5, 4], 2⟩,
    ⟨.P11_snk, 0, 3, [2, 1, 1], [4, 3, 3], 1⟩,
    ⟨.P11_snk, 0, 5, [6, 7, 7], [4, 5, 5], 1⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 1⟩,
    ⟨.P22_a, 2, 5, [8, 7, 6, 7, 8], [2, 3, 4, 3, 2], 1⟩
  ]
private def dirs_b2s_0_2 : List Bool := [true, true, true, true, false, false, false, false]
private lemma ok_b2s_0_2 :
    checkOpenPathCert cert_b2s_0_2 dirs_b2s_0_2 5 4 (some .even) (some .even) = true := by decide
private lemma b2s_0_2_family (a b tL tR : ℕ) (ha : 8 + 4 * tL = a) (hb : 6 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_0_2 dirs_b2s_0_2 8 5 4 .even .even ok_b2s_0_2 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

private def cert_b2s_0_3 : RawCert where
  n := 8
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 6), (6, 7)]
  denom := 44
  unatt := [
    ⟨.P11_src, [2, 1, 1], 2⟩,
    ⟨.P22_b, [6, 5, 4, 5, 6], 2⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [2], [0], 8⟩,
    ⟨.P0, 0, 4, [3], [5], 8⟩,
    ⟨.P1, 1, 5, [3, 4], [5, 6], 5⟩,
    ⟨.P2, 0, 4, [3, 2, 1], [5, 6, 7], 12⟩,
    ⟨.P11_src, 0, 2, [3, 2, 2], [1, 0, 0], 5⟩,
    ⟨.P11_src, 0, 2, [3, 4, 4], [1, 0, 0], 5⟩,
    ⟨.P11_src, 0, 4, [3, 2, 2], [5, 6, 6], 1⟩,
    ⟨.P22_b, 2, 4, [1, 2, 3, 2, 1], [7, 6, 5, 6, 7], 5⟩,
    ⟨.S12, 0, 5, [4, 3, 5, 5], [6, 5, 7, 7], 3⟩
  ]
private def dirs_b2s_0_3 : List Bool := [false, false, false, true, true, true, true]
private lemma ok_b2s_0_3 :
    checkOpenPathCert cert_b2s_0_3 dirs_b2s_0_3 4 22 (some .b2_11) (some .b2_11) = true := by decide
private lemma b2s_0_3_family (a b tL tR : ℕ) (ha : 8 + 4 * tL = a) (hb : 7 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_0_3 dirs_b2s_0_3 7 4 22 .b2_11 .b2_11 ok_b2s_0_3 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

private def cert_b2s_1_1 : RawCert where
  n := 11
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]
  denom := 66
  unatt := []
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 8⟩,
    ⟨.P0, 0, 5, [4], [6], 38⟩,
    ⟨.P0, 0, 9, [8], [10], 8⟩,
    ⟨.P1, 0, 8, [7, 8], [9, 10], 8⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 8⟩,
    ⟨.P4, 0, 5, [4, 5, 6, 7, 8], [6, 7, 8, 9, 10], 2⟩,
    ⟨.P4, 4, 5, [0, 1, 2, 3, 4], [2, 3, 4, 5, 6], 2⟩,
    ⟨.P22_a, 1, 2, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 4⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 8⟩,
    ⟨.P22_b, 1, 8, [8, 7, 6, 7, 8], [10, 9, 8, 9, 10], 4⟩,
    ⟨.P22_b, 2, 7, [8, 7, 6, 7, 8], [10, 9, 8, 9, 10], 8⟩,
    ⟨.S12, 1, 6, [6, 5, 7, 7], [8, 7, 9, 9], 10⟩,
    ⟨.S21, 3, 4, [2, 1, 1, 3], [4, 3, 3, 5], 10⟩
  ]
private def dirs_b2s_1_1 : List Bool := [true, true, true, true, true, true, true, true, true, true]
private lemma ok_b2s_1_1 :
    checkOpenPathCert cert_b2s_1_1 dirs_b2s_1_1 5 33 (some .b2_11) (some .b2_11) = true := by decide
private lemma b2s_1_1_family (a b tL tR : ℕ) (ha : 9 + 4 * tL = a) (hb : 9 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_1_1 dirs_b2s_1_1 10 5 33 .b2_11 .b2_11 ok_b2s_1_1 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

private def cert_b2s_1_2 : RawCert where
  n := 8
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (4, 5), (5, 6), (6, 7)]
  denom := 22
  unatt := [
    ⟨.P12_a, [2, 1, 2, 3], 2⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [2], [0], 2⟩,
    ⟨.P0, 0, 5, [4], [6], 6⟩,
    ⟨.P0, 0, 6, [5], [7], 4⟩,
    ⟨.P1, 0, 2, [3, 2], [1, 0], 4⟩,
    ⟨.P1, 0, 5, [4, 3], [6, 7], 10⟩,
    ⟨.P12_b, 1, 3, [5, 4, 3, 2], [1, 2, 1, 0], 4⟩,
    ⟨.P22_b, 2, 3, [2, 3, 4, 3, 2], [0, 1, 2, 1, 0], 1⟩,
    ⟨.P22_b, 2, 3, [6, 5, 4, 5, 6], [0, 1, 2, 1, 0], 1⟩
  ]
private def dirs_b2s_1_2 : List Bool := [false, false, false, false, true, true, true]
private lemma ok_b2s_1_2 :
    checkOpenPathCert cert_b2s_1_2 dirs_b2s_1_2 5 11 (some .b2_11) (some .b2_11) = true := by decide
private lemma b2s_1_2_family (a b tL tR : ℕ) (ha : 9 + 4 * tL = a) (hb : 6 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_1_2 dirs_b2s_1_2 7 5 11 .b2_11 .b2_11 ok_b2s_1_2 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

private def cert_b2s_1_3 : RawCert where
  n := 9
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (5, 4), (6, 5), (7, 6), (8, 7)]
  denom := 44
  unatt := [
    ⟨.P11_snk, [1, 0, 0], 6⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 2⟩,
    ⟨.P0, 0, 2, [1], [3], 1⟩,
    ⟨.P2, 2, 5, [8, 7, 6], [2, 3, 4], 14⟩,
    ⟨.P2, 2, 5, [8, 7, 6], [6, 5, 4], 2⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 2, 2], 1⟩,
    ⟨.P11_snk, 0, 3, [2, 1, 1], [4, 3, 3], 2⟩,
    ⟨.P11_snk, 0, 5, [6, 7, 7], [4, 3, 3], 6⟩,
    ⟨.P11_snk, 0, 6, [7, 8, 8], [5, 6, 6], 4⟩,
    ⟨.P12_a, 2, 2, [1, 2, 1, 0], [5, 4, 3, 2], 12⟩,
    ⟨.S12, 0, 6, [7, 8, 6, 6], [5, 6, 4, 4], 4⟩
  ]
private def dirs_b2s_1_3 : List Bool := [true, true, true, true, false, false, false, false]
private lemma ok_b2s_1_3 :
    checkOpenPathCert cert_b2s_1_3 dirs_b2s_1_3 5 22 (some .b2_11) (some .b2_11) = true := by decide
private lemma b2s_1_3_family (a b tL tR : ℕ) (ha : 9 + 4 * tL = a) (hb : 7 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_1_3 dirs_b2s_1_3 8 5 22 .b2_11 .b2_11 ok_b2s_1_3 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

private def cert_b2s_2_2 : RawCert where
  n := 15
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 6), (8, 7), (9, 8), (10, 9), (10, 11), (11, 12), (12, 13), (13, 14)]
  denom := 168
  unatt := []
  pairs := [
    ⟨.P0, 0, 12, [11], [13], 42⟩,
    ⟨.P0, 0, 13, [12], [14], 42⟩,
    ⟨.P2, 0, 9, [10, 9, 8], [8, 7, 6], 8⟩,
    ⟨.P4, 4, 5, [0, 1, 2, 3, 4], [2, 3, 4, 5, 6], 10⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 2, 2], 8⟩,
    ⟨.P12_a, 0, 2, [1, 2, 1, 0], [3, 4, 3, 2], 18⟩,
    ⟨.P12_a, 1, 3, [1, 2, 1, 0], [3, 4, 3, 2], 8⟩,
    ⟨.P12_a, 1, 7, [9, 8, 9, 10], [5, 6, 7, 8], 23⟩,
    ⟨.P12_b, 1, 11, [11, 10, 11, 12], [13, 12, 13, 14], 42⟩,
    ⟨.P12_b, 3, 7, [9, 10, 9, 8], [5, 4, 5, 6], 34⟩,
    ⟨.P13_a, 1, 5, [3, 4, 3, 2, 1], [5, 6, 5, 4, 3], 11⟩,
    ⟨.P13_a, 1, 5, [3, 4, 3, 2, 1], [7, 6, 5, 4, 3], 5⟩,
    ⟨.P13_b, 4, 5, [2, 1, 2, 3, 4], [8, 9, 8, 7, 6], 8⟩,
    ⟨.P22_a, 1, 2, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 16⟩,
    ⟨.P22_a, 2, 7, [10, 9, 8, 9, 10], [4, 5, 6, 5, 4], 12⟩,
    ⟨.P22_b, 0, 7, [8, 9, 10, 11, 12], [6, 5, 4, 5, 6], 8⟩,
    ⟨.P22_b, 2, 9, [12, 11, 10, 11, 12], [6, 7, 8, 7, 6], 17⟩,
    ⟨.S21, 3, 7, [9, 10, 10, 8], [7, 8, 8, 6], 5⟩,
    ⟨.S22, 3, 7, [9, 10, 10, 8, 8], [7, 8, 8, 6, 6], 1⟩
  ]
private def dirs_b2s_2_2 : List Bool := [true, true, true, true, true, true, false, false, false, false, true, true, true, true]
private lemma ok_b2s_2_2 :
    checkOpenPathCert cert_b2s_2_2 dirs_b2s_2_2 7 84 (some .even) (some .even) = true := by decide
private lemma b2s_2_2_family (a b tL tR : ℕ) (ha : 10 + 4 * tL = a) (hb : 10 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_2_2 dirs_b2s_2_2 14 7 84 .even .even ok_b2s_2_2 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

private def cert_b2s_2_3 : RawCert where
  n := 15
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 6), (8, 7), (9, 8), (10, 9), (10, 11), (11, 12), (12, 13), (13, 14)]
  denom := 1848
  unatt := [
    ⟨.P11_src, [13, 14, 14], 126⟩
  ]
  pairs := [
    ⟨.P0, 0, 12, [11], [13], 462⟩,
    ⟨.P0, 0, 13, [12], [14], 462⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 63⟩,
    ⟨.P2, 0, 9, [10, 9, 8], [8, 7, 6], 88⟩,
    ⟨.P4, 4, 5, [0, 1, 2, 3, 4], [2, 3, 4, 5, 6], 110⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 2, 2], 25⟩,
    ⟨.P12_a, 0, 2, [1, 2, 1, 0], [3, 4, 3, 2], 135⟩,
    ⟨.P12_a, 1, 3, [1, 2, 1, 0], [3, 4, 3, 2], 88⟩,
    ⟨.P12_a, 1, 7, [9, 8, 9, 10], [5, 6, 7, 8], 253⟩,
    ⟨.P12_b, 1, 11, [11, 10, 11, 12], [13, 12, 13, 14], 462⟩,
    ⟨.P12_b, 3, 7, [9, 10, 9, 8], [5, 4, 5, 6], 374⟩,
    ⟨.P13_a, 1, 5, [3, 4, 3, 2, 1], [5, 6, 5, 4, 3], 121⟩,
    ⟨.P13_a, 1, 5, [3, 4, 3, 2, 1], [7, 6, 5, 4, 3], 55⟩,
    ⟨.P13_b, 4, 5, [2, 1, 2, 3, 4], [8, 9, 8, 7, 6], 88⟩,
    ⟨.P22_a, 1, 2, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 239⟩,
    ⟨.P22_a, 2, 7, [10, 9, 8, 9, 10], [4, 5, 6, 5, 4], 132⟩,
    ⟨.P22_b, 0, 7, [8, 9, 10, 11, 12], [6, 5, 4, 5, 6], 88⟩,
    ⟨.P22_b, 2, 9, [12, 11, 10, 11, 12], [6, 7, 8, 7, 6], 187⟩,
    ⟨.S21, 3, 7, [9, 10, 10, 8], [7, 8, 8, 6], 55⟩,
    ⟨.S22, 3, 7, [9, 10, 10, 8, 8], [7, 8, 8, 6, 6], 11⟩
  ]
private def dirs_b2s_2_3 : List Bool := [true, true, true, true, true, true, false, false, false, false, true, true, true, true]
private lemma ok_b2s_2_3 :
    checkOpenPathCert cert_b2s_2_3 dirs_b2s_2_3 7 924 (some .even) (some .b2_11) = true := by decide
private lemma b2s_2_3_family (a b tL tR : ℕ) (ha : 10 + 4 * tL = a) (hb : 11 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_2_3 dirs_b2s_2_3 14 7 924 .even .b2_11 ok_b2s_2_3 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

private def cert_b2s_3_3 : RawCert where
  n := 15
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (4, 5), (5, 6), (6, 7), (7, 8), (9, 8), (10, 9), (11, 10), (12, 11), (13, 12), (14, 13)]
  denom := 6732
  unatt := [
    ⟨.P22_a, [14, 13, 12, 13, 14], 102⟩,
    ⟨.S22, [1, 2, 2, 0, 0], 476⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [2], [0], 748⟩,
    ⟨.P0, 0, 2, [3], [1], 1326⟩,
    ⟨.P0, 0, 13, [14], [12], 1018⟩,
    ⟨.P1, 1, 1, [3, 2], [1, 0], 102⟩,
    ⟨.P1, 1, 7, [5, 6], [9, 8], 336⟩,
    ⟨.P1, 1, 12, [14, 13], [12, 11], 1326⟩,
    ⟨.P2, 2, 7, [4, 5, 6], [10, 9, 8], 1158⟩,
    ⟨.P4, 4, 9, [14, 13, 12, 11, 10], [4, 5, 6, 7, 8], 308⟩,
    ⟨.P4, 4, 9, [14, 13, 12, 11, 10], [12, 11, 10, 9, 8], 196⟩,
    ⟨.P11_snk, 0, 7, [6, 5, 5], [8, 7, 7], 140⟩,
    ⟨.P11_snk, 0, 11, [12, 13, 13], [10, 11, 11], 710⟩,
    ⟨.P11_src, 0, 3, [4, 3, 3], [2, 1, 1], 168⟩,
    ⟨.P11_src, 0, 5, [4, 3, 5], [6, 7, 7], 140⟩,
    ⟨.P12_a, 3, 5, [3, 2, 3, 4], [9, 8, 7, 6], 374⟩,
    ⟨.P12_b, 1, 3, [5, 4, 3, 2], [1, 2, 1, 0], 888⟩,
    ⟨.P12_b, 3, 7, [3, 4, 5, 6], [9, 10, 9, 8], 1326⟩,
    ⟨.P13_a, 1, 9, [11, 10, 11, 12, 13], [9, 8, 9, 10, 11], 616⟩,
    ⟨.P13_b, 4, 9, [12, 13, 12, 11, 10], [6, 5, 6, 7, 8], 206⟩,
    ⟨.P22_a, 2, 7, [4, 5, 6, 5, 4], [10, 9, 8, 9, 10], 392⟩,
    ⟨.P22_a, 2, 11, [14, 13, 12, 13, 14], [12, 11, 10, 11, 12], 616⟩,
    ⟨.P22_b, 0, 7, [6, 5, 4, 5, 6], [8, 7, 6, 7, 8], 532⟩,
    ⟨.P22_b, 2, 3, [2, 3, 4, 3, 2], [0, 1, 2, 1, 0], 625⟩,
    ⟨.P22_b, 2, 3, [6, 5, 4, 5, 6], [0, 1, 2, 1, 0], 121⟩,
    ⟨.P22_b, 2, 5, [2, 3, 4, 3, 2], [8, 7, 6, 7, 8], 308⟩
  ]
private def dirs_b2s_3_3 : List Bool := [false, false, false, false, true, true, true, true, false, false, false, false, false, false]
private lemma ok_b2s_3_3 :
    checkOpenPathCert cert_b2s_3_3 dirs_b2s_3_3 7 3366 (some .b2_11) (some .b2_11) = true := by decide
private lemma b2s_3_3_family (a b tL tR : ℕ) (ha : 11 + 4 * tL = a) (hb : 11 + 4 * tR = b) :
    HasPathCenterHalf a b :=
  hasPathCenterHalf_of_B2S cert_b2s_3_3 dirs_b2s_3_3 14 7 3366 .b2_11 .b2_11 ok_b2s_3_3 (by decide) a b tL tR (by dsimp [BlockKind.ext]; omega) (by dsimp [BlockKind.ext]; omega)

/-! ### Part 2: 24 One-Sided Right-Open Mod-4 Families (`B1S`) -/

private def cert_b1s_1_0 : RawCert where
  n := 7
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 6)]
  denom := 4
  unatt := [
    ⟨.P22_b, [5, 4, 3, 4, 5], 1⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [2], [0], 2⟩,
    ⟨.P0, 0, 5, [4], [6], 1⟩,
    ⟨.P1, 0, 2, [3, 2], [1, 0], 2⟩,
    ⟨.P1, 0, 4, [3, 4], [5, 6], 1⟩
  ]
private def dirs_b1s_1_0 : List Bool := [false, false, false, true, true, true]
private lemma ok_b1s_1_0 :
    checkOpenPathCert cert_b1s_1_0 dirs_b1s_1_0 1 2 none (some .even) = true := by decide
private lemma b1s_1_0_family (b t : ℕ) (hb : 8 + 4 * t = b) :
    HasPathCenterHalf 1 b :=
  hasPathCenterHalf_of_B1S cert_b1s_1_0 dirs_b1s_1_0 6 1 2 .even ok_b1s_1_0 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_1_1 : RawCert where
  n := 4
  arcs := [(0, 1), (1, 2), (2, 3)]
  denom := 4
  unatt := []
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 2⟩,
    ⟨.P0, 0, 2, [1], [3], 1⟩,
    ⟨.P1, 0, 1, [0, 1], [2, 3], 1⟩
  ]
private def dirs_b1s_1_1 : List Bool := [true, true, true]
private lemma ok_b1s_1_1 :
    checkOpenPathCert cert_b1s_1_1 dirs_b1s_1_1 1 2 none (some .even) = true := by decide
private lemma b1s_1_1_family (b t : ℕ) (hb : 5 + 4 * t = b) :
    HasPathCenterHalf 1 b :=
  hasPathCenterHalf_of_B1S cert_b1s_1_1 dirs_b1s_1_1 3 1 2 .even ok_b1s_1_1 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_1_2 : RawCert where
  n := 4
  arcs := [(0, 1), (1, 2), (2, 3)]
  denom := 22
  unatt := []
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 11⟩,
    ⟨.P0, 0, 2, [1], [3], 4⟩,
    ⟨.P1, 0, 1, [0, 1], [2, 3], 4⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 3⟩
  ]
private def dirs_b1s_1_2 : List Bool := [true, true, true]
private lemma ok_b1s_1_2 :
    checkOpenPathCert cert_b1s_1_2 dirs_b1s_1_2 1 11 none (some .b2_11) = true := by decide
private lemma b1s_1_2_family (b t : ℕ) (hb : 6 + 4 * t = b) :
    HasPathCenterHalf 1 b :=
  hasPathCenterHalf_of_B1S cert_b1s_1_2 dirs_b1s_1_2 3 1 11 .b2_11 ok_b1s_1_2 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_1_3 : RawCert where
  n := 9
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
  denom := 44
  unatt := [
    ⟨.P11_src, [3, 4, 4], 11⟩,
    ⟨.P11_src, [7, 8, 8], 3⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 22⟩,
    ⟨.P0, 0, 2, [1], [3], 4⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 14⟩,
    ⟨.P2, 0, 4, [3, 4, 5], [5, 6, 7], 11⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 2, 2], 4⟩,
    ⟨.P22_b, 1, 6, [6, 5, 4, 5, 6], [8, 7, 6, 7, 8], 11⟩
  ]
private def dirs_b1s_1_3 : List Bool := [true, true, true, true, true, true, true, true]
private lemma ok_b1s_1_3 :
    checkOpenPathCert cert_b1s_1_3 dirs_b1s_1_3 1 22 none (some .b2_11) = true := by decide
private lemma b1s_1_3_family (b t : ℕ) (hb : 11 + 4 * t = b) :
    HasPathCenterHalf 1 b :=
  hasPathCenterHalf_of_B1S cert_b1s_1_3 dirs_b1s_1_3 8 1 22 .b2_11 ok_b1s_1_3 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_2_0 : RawCert where
  n := 8
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 6), (6, 7)]
  denom := 20
  unatt := [
    ⟨.P22_b, [0, 1, 2, 1, 0], 2⟩,
    ⟨.P22_b, [6, 5, 4, 5, 6], 3⟩
  ]
  pairs := [
    ⟨.P0, 0, 2, [3], [1], 2⟩,
    ⟨.P1, 0, 2, [3, 2], [1, 0], 4⟩,
    ⟨.P2, 0, 4, [3, 2, 1], [5, 6, 7], 3⟩,
    ⟨.P2, 1, 5, [3, 4, 5], [5, 6, 7], 3⟩,
    ⟨.P11_src, 0, 2, [3, 4, 4], [1, 0, 0], 6⟩,
    ⟨.P22_b, 1, 5, [5, 4, 3, 2, 1], [7, 6, 5, 6, 7], 1⟩,
    ⟨.S12, 0, 5, [4, 3, 5, 5], [6, 5, 7, 7], 1⟩
  ]
private def dirs_b1s_2_0 : List Bool := [false, false, false, true, true, true, true]
private lemma ok_b1s_2_0 :
    checkOpenPathCert cert_b1s_2_0 dirs_b1s_2_0 2 10 none (some .even) = true := by decide
private lemma b1s_2_0_family (b t : ℕ) (hb : 8 + 4 * t = b) :
    HasPathCenterHalf 2 b :=
  hasPathCenterHalf_of_B1S cert_b1s_2_0 dirs_b1s_2_0 7 2 10 .even ok_b1s_2_0 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_2_1 : RawCert where
  n := 5
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4)]
  denom := 12
  unatt := [
    ⟨.P2, [2, 1, 0], 1⟩,
    ⟨.P2, [3, 2, 1], 1⟩,
    ⟨.P22_b, [0, 1, 2, 1, 0], 1⟩
  ]
  pairs := [
    ⟨.P1, 0, 2, [3, 2], [1, 0], 1⟩,
    ⟨.P1, 0, 2, [3, 4], [1, 0], 6⟩,
    ⟨.P11_src, 0, 2, [3, 2, 2], [1, 0, 0], 1⟩
  ]
private def dirs_b1s_2_1 : List Bool := [false, false, false, true]
private lemma ok_b1s_2_1 :
    checkOpenPathCert cert_b1s_2_1 dirs_b1s_2_1 2 6 none (some .even) = true := by decide
private lemma b1s_2_1_family (b t : ℕ) (hb : 5 + 4 * t = b) :
    HasPathCenterHalf 2 b :=
  hasPathCenterHalf_of_B1S cert_b1s_2_1 dirs_b1s_2_1 4 2 6 .even ok_b1s_2_1 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_2_2 : RawCert where
  n := 5
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4)]
  denom := 22
  unatt := [
    ⟨.P22_b, [0, 1, 2, 1, 0], 2⟩
  ]
  pairs := [
    ⟨.P1, 0, 2, [3, 2], [1, 0], 4⟩,
    ⟨.P1, 0, 2, [3, 4], [1, 0], 14⟩
  ]
private def dirs_b1s_2_2 : List Bool := [false, false, false, true]
private lemma ok_b1s_2_2 :
    checkOpenPathCert cert_b1s_2_2 dirs_b1s_2_2 2 11 none (some .b2_11) = true := by decide
private lemma b1s_2_2_family (b t : ℕ) (hb : 6 + 4 * t = b) :
    HasPathCenterHalf 2 b :=
  hasPathCenterHalf_of_B1S cert_b1s_2_2 dirs_b1s_2_2 4 2 11 .b2_11 ok_b1s_2_2 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_2_3 : RawCert where
  n := 10
  arcs := [(0, 1), (1, 2), (2, 3), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 8)]
  denom := 836
  unatt := [
    ⟨.P11_snk, [2, 1, 1], 44⟩,
    ⟨.P11_snk, [4, 5, 5], 66⟩,
    ⟨.P11_snk, [8, 9, 9], 156⟩
  ]
  pairs := [
    ⟨.P0, 0, 2, [1], [3], 109⟩,
    ⟨.P0, 0, 8, [9], [7], 198⟩,
    ⟨.P1, 1, 2, [0, 1], [4, 3], 156⟩,
    ⟨.P2, 0, 6, [7, 6, 5], [5, 4, 3], 88⟩,
    ⟨.P2, 0, 7, [8, 7, 6], [6, 5, 4], 110⟩,
    ⟨.P2, 2, 5, [8, 7, 6], [6, 5, 4], 110⟩,
    ⟨.P2, 2, 6, [9, 8, 7], [7, 6, 5], 22⟩,
    ⟨.P3, 3, 4, [8, 7, 6, 5], [0, 1, 2, 3], 286⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 2, 2], 44⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 4, 4], 153⟩
  ]
private def dirs_b1s_2_3 : List Bool := [true, true, true, false, false, false, false, false, false]
private lemma ok_b1s_2_3 :
    checkOpenPathCert cert_b1s_2_3 dirs_b1s_2_3 2 418 none (some .b2_11) = true := by decide
private lemma b1s_2_3_family (b t : ℕ) (hb : 11 + 4 * t = b) :
    HasPathCenterHalf 2 b :=
  hasPathCenterHalf_of_B1S cert_b1s_2_3 dirs_b1s_2_3 9 2 418 .b2_11 ok_b1s_2_3 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_3_0 : RawCert where
  n := 8
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (4, 5), (5, 6), (6, 7)]
  denom := 2200
  unatt := [
    ⟨.P11_src, [1, 0, 0], 110⟩,
    ⟨.P11_src, [6, 7, 7], 40⟩,
    ⟨.P22_b, [0, 1, 2, 1, 0], 220⟩
  ]
  pairs := [
    ⟨.P0, 0, 3, [4], [2], 491⟩,
    ⟨.P0, 0, 6, [5], [7], 440⟩,
    ⟨.P1, 0, 2, [3, 2], [1, 0], 220⟩,
    ⟨.P1, 1, 2, [4, 3], [2, 1], 110⟩,
    ⟨.P2, 0, 3, [4, 5, 6], [2, 1, 0], 676⟩,
    ⟨.P11_src, 0, 3, [4, 3, 5], [2, 1, 1], 161⟩,
    ⟨.P11_src, 0, 5, [4, 3, 5], [6, 7, 7], 279⟩,
    ⟨.P11_src, 0, 5, [4, 5, 5], [6, 7, 7], 161⟩,
    ⟨.S12, 1, 3, [5, 4, 6, 6], [1, 2, 0, 0], 322⟩
  ]
private def dirs_b1s_3_0 : List Bool := [false, false, false, false, true, true, true]
private lemma ok_b1s_3_0 :
    checkOpenPathCert cert_b1s_3_0 dirs_b1s_3_0 3 1100 none (some .b2_11) = true := by decide
private lemma b1s_3_0_family (b t : ℕ) (hb : 8 + 4 * t = b) :
    HasPathCenterHalf 3 b :=
  hasPathCenterHalf_of_B1S cert_b1s_3_0 dirs_b1s_3_0 7 3 1100 .b2_11 ok_b1s_3_0 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_3_1 : RawCert where
  n := 9
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (4, 5), (5, 6), (6, 7), (7, 8)]
  denom := 1408
  unatt := [
    ⟨.P11_src, [1, 0, 0], 175⟩,
    ⟨.P11_src, [7, 8, 8], 273⟩
  ]
  pairs := [
    ⟨.P1, 1, 6, [4, 5], [6, 7], 179⟩,
    ⟨.P2, 0, 3, [4, 5, 6], [2, 1, 0], 285⟩,
    ⟨.P11_src, 0, 3, [4, 5, 5], [2, 1, 1], 61⟩,
    ⟨.P12_b, 0, 2, [3, 4, 3, 2], [1, 2, 1, 0], 175⟩,
    ⟨.P12_b, 0, 6, [5, 4, 5, 6], [7, 6, 7, 8], 350⟩,
    ⟨.P12_b, 1, 3, [3, 4, 3, 2], [1, 2, 1, 0], 118⟩,
    ⟨.S12, 1, 3, [3, 4, 2, 2], [1, 2, 0, 0], 118⟩,
    ⟨.S12, 1, 3, [5, 4, 6, 6], [1, 2, 0, 0], 122⟩
  ]
private def dirs_b1s_3_1 : List Bool := [false, false, false, false, true, true, true, true]
private lemma ok_b1s_3_1 :
    checkOpenPathCert cert_b1s_3_1 dirs_b1s_3_1 3 704 none (some .b2_11) = true := by decide
private lemma b1s_3_1_family (b t : ℕ) (hb : 9 + 4 * t = b) :
    HasPathCenterHalf 3 b :=
  hasPathCenterHalf_of_B1S cert_b1s_3_1 dirs_b1s_3_1 8 3 704 .b2_11 ok_b1s_3_1 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_3_2 : RawCert where
  n := 11
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (5, 4), (6, 5), (7, 6), (7, 8), (8, 9), (9, 10)]
  denom := 4
  unatt := [
    ⟨.P22_b, [9, 8, 7, 8, 9], 1⟩
  ]
  pairs := [
    ⟨.P0, 0, 9, [8], [10], 1⟩,
    ⟨.P1, 0, 6, [7, 6], [5, 4], 2⟩,
    ⟨.P1, 0, 8, [7, 8], [9, 10], 1⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 1⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [6, 5, 4, 5, 6], 1⟩
  ]
private def dirs_b1s_3_2 : List Bool := [true, true, true, true, false, false, false, true, true, true]
private lemma ok_b1s_3_2 :
    checkOpenPathCert cert_b1s_3_2 dirs_b1s_3_2 3 2 none (some .even) = true := by decide
private lemma b1s_3_2_family (b t : ℕ) (hb : 10 + 4 * t = b) :
    HasPathCenterHalf 3 b :=
  hasPathCenterHalf_of_B1S cert_b1s_3_2 dirs_b1s_3_2 10 3 2 .even ok_b1s_3_2 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_3_3 : RawCert where
  n := 7
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (4, 5), (5, 6)]
  denom := 22
  unatt := [
    ⟨.P11_snk, [5, 4, 4], 4⟩
  ]
  pairs := [
    ⟨.P2, 0, 3, [4, 5, 6], [2, 1, 0], 2⟩,
    ⟨.P12_b, 1, 3, [5, 4, 5, 6], [1, 2, 1, 0], 4⟩,
    ⟨.P22_b, 2, 3, [2, 3, 4, 3, 2], [0, 1, 2, 1, 0], 4⟩,
    ⟨.S12, 1, 3, [5, 4, 6, 6], [1, 2, 0, 0], 4⟩
  ]
private def dirs_b1s_3_3 : List Bool := [false, false, false, false, true, true]
private lemma ok_b1s_3_3 :
    checkOpenPathCert cert_b1s_3_3 dirs_b1s_3_3 3 11 none (some .b2_11) = true := by decide
private lemma b1s_3_3_family (b t : ℕ) (hb : 7 + 4 * t = b) :
    HasPathCenterHalf 3 b :=
  hasPathCenterHalf_of_B1S cert_b1s_3_3 dirs_b1s_3_3 6 3 11 .b2_11 ok_b1s_3_3 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_4_0 : RawCert where
  n := 9
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
  denom := 22
  unatt := [
    ⟨.P22_b, [0, 1, 2, 1, 0], 2⟩
  ]
  pairs := [
    ⟨.P1, 0, 4, [3, 2], [5, 6], 2⟩,
    ⟨.P2, 0, 4, [3, 2, 1], [5, 6, 7], 2⟩,
    ⟨.P3, 0, 4, [3, 2, 1, 0], [5, 6, 7, 8], 14⟩,
    ⟨.P11_src, 0, 2, [3, 2, 4], [1, 0, 0], 2⟩,
    ⟨.P12_a, 1, 6, [4, 5, 4, 3], [6, 7, 6, 5], 2⟩
  ]
private def dirs_b1s_4_0 : List Bool := [false, false, false, true, true, true, true, true]
private lemma ok_b1s_4_0 :
    checkOpenPathCert cert_b1s_4_0 dirs_b1s_4_0 4 11 none (some .b2_11) = true := by decide
private lemma b1s_4_0_family (b t : ℕ) (hb : 8 + 4 * t = b) :
    HasPathCenterHalf 4 b :=
  hasPathCenterHalf_of_B1S cert_b1s_4_0 dirs_b1s_4_0 8 4 11 .b2_11 ok_b1s_4_0 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_4_1 : RawCert where
  n := 10
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
  denom := 924
  unatt := [
    ⟨.P11_src, [8, 9, 9], 72⟩,
    ⟨.P22_a, [0, 1, 2, 1, 0], 222⟩
  ]
  pairs := [
    ⟨.P0, 0, 4, [3], [5], 161⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 208⟩,
    ⟨.P2, 0, 4, [3, 4, 5], [5, 6, 7], 36⟩,
    ⟨.P2, 1, 3, [1, 2, 3], [3, 4, 5], 7⟩,
    ⟨.P3, 3, 4, [0, 1, 2, 3], [2, 3, 4, 5], 172⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 2, 2], 7⟩,
    ⟨.P12_b, 0, 7, [6, 5, 6, 7], [8, 7, 8, 9], 36⟩,
    ⟨.P13_b, 1, 4, [4, 3, 4, 5, 6], [6, 5, 6, 7, 8], 68⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 43⟩,
    ⟨.P22_b, 1, 7, [7, 6, 5, 6, 7], [9, 8, 7, 8, 9], 204⟩,
    ⟨.P22_b, 2, 5, [6, 5, 4, 5, 6], [8, 7, 6, 7, 8], 68⟩
  ]
private def dirs_b1s_4_1 : List Bool := [true, true, true, true, true, true, true, true, true]
private lemma ok_b1s_4_1 :
    checkOpenPathCert cert_b1s_4_1 dirs_b1s_4_1 4 462 none (some .b2_11) = true := by decide
private lemma b1s_4_1_family (b t : ℕ) (hb : 9 + 4 * t = b) :
    HasPathCenterHalf 4 b :=
  hasPathCenterHalf_of_B1S cert_b1s_4_1 dirs_b1s_4_1 9 4 462 .b2_11 ok_b1s_4_1 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_4_2 : RawCert where
  n := 8
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 6), (6, 7)]
  denom := 16
  unatt := [
    ⟨.P22_b, [0, 1, 2, 1, 0], 4⟩
  ]
  pairs := [
    ⟨.P0, 0, 4, [3], [5], 3⟩,
    ⟨.P2, 0, 4, [3, 2, 1], [5, 6, 7], 4⟩,
    ⟨.P2, 1, 5, [3, 4, 5], [5, 6, 7], 2⟩,
    ⟨.P11_src, 0, 2, [3, 2, 2], [1, 0, 0], 3⟩,
    ⟨.P11_src, 0, 2, [3, 4, 4], [1, 0, 0], 1⟩,
    ⟨.P11_src, 1, 5, [3, 4, 2], [5, 6, 6], 2⟩,
    ⟨.P22_b, 2, 4, [5, 4, 3, 4, 5], [7, 6, 5, 6, 7], 1⟩
  ]
private def dirs_b1s_4_2 : List Bool := [false, false, false, true, true, true, true]
private lemma ok_b1s_4_2 :
    checkOpenPathCert cert_b1s_4_2 dirs_b1s_4_2 4 8 none (some .even) = true := by decide
private lemma b1s_4_2_family (b t : ℕ) (hb : 6 + 4 * t = b) :
    HasPathCenterHalf 4 b :=
  hasPathCenterHalf_of_B1S cert_b1s_4_2 dirs_b1s_4_2 7 4 8 .even ok_b1s_4_2 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_4_3 : RawCert where
  n := 8
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 6), (6, 7)]
  denom := 88
  unatt := [
    ⟨.P22_b, [0, 1, 2, 1, 0], 13⟩,
    ⟨.P22_b, [6, 5, 4, 5, 6], 3⟩
  ]
  pairs := [
    ⟨.P0, 0, 5, [4], [6], 3⟩,
    ⟨.P2, 0, 4, [3, 2, 1], [5, 6, 7], 37⟩,
    ⟨.P2, 1, 5, [3, 4, 5], [5, 6, 7], 5⟩,
    ⟨.P11_snk, 1, 4, [4, 3, 3], [6, 5, 5], 9⟩,
    ⟨.P11_src, 0, 2, [3, 2, 2], [1, 0, 0], 6⟩,
    ⟨.P11_src, 0, 2, [3, 4, 4], [1, 0, 0], 7⟩,
    ⟨.P11_src, 0, 5, [4, 5, 5], [6, 7, 7], 6⟩,
    ⟨.P11_src, 1, 1, [3, 2, 2], [1, 0, 0], 12⟩,
    ⟨.P11_src, 1, 5, [3, 4, 2], [5, 6, 6], 2⟩,
    ⟨.P22_b, 2, 4, [5, 4, 3, 4, 5], [7, 6, 5, 6, 7], 1⟩
  ]
private def dirs_b1s_4_3 : List Bool := [false, false, false, true, true, true, true]
private lemma ok_b1s_4_3 :
    checkOpenPathCert cert_b1s_4_3 dirs_b1s_4_3 4 44 none (some .b2_11) = true := by decide
private lemma b1s_4_3_family (b t : ℕ) (hb : 7 + 4 * t = b) :
    HasPathCenterHalf 4 b :=
  hasPathCenterHalf_of_B1S cert_b1s_4_3 dirs_b1s_4_3 7 4 44 .b2_11 ok_b1s_4_3 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_5_0 : RawCert where
  n := 11
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]
  denom := 16
  unatt := [
    ⟨.P11_snk, [1, 0, 0], 4⟩
  ]
  pairs := [
    ⟨.P0, 0, 5, [4], [6], 2⟩,
    ⟨.P2, 0, 5, [4, 5, 6], [6, 7, 8], 1⟩,
    ⟨.P2, 2, 4, [1, 2, 3], [3, 4, 5], 1⟩,
    ⟨.P3, 0, 5, [4, 5, 6, 7], [6, 7, 8, 9], 2⟩,
    ⟨.P4, 4, 5, [0, 1, 2, 3, 4], [2, 3, 4, 5, 6], 3⟩,
    ⟨.P12_a, 0, 2, [1, 2, 1, 0], [3, 4, 3, 2], 3⟩,
    ⟨.P22_a, 1, 2, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 1⟩,
    ⟨.P22_b, 1, 8, [8, 7, 6, 7, 8], [10, 9, 8, 9, 10], 4⟩,
    ⟨.S12, 1, 6, [6, 5, 7, 7], [8, 7, 9, 9], 1⟩
  ]
private def dirs_b1s_5_0 : List Bool := [true, true, true, true, true, true, true, true, true, true]
private lemma ok_b1s_5_0 :
    checkOpenPathCert cert_b1s_5_0 dirs_b1s_5_0 5 8 none (some .even) = true := by decide
private lemma b1s_5_0_family (b t : ℕ) (hb : 8 + 4 * t = b) :
    HasPathCenterHalf 5 b :=
  hasPathCenterHalf_of_B1S cert_b1s_5_0 dirs_b1s_5_0 10 5 8 .even ok_b1s_5_0 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_5_1 : RawCert where
  n := 11
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]
  denom := 198
  unatt := [
    ⟨.P11_snk, [1, 0, 0], 36⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 26⟩,
    ⟨.P0, 0, 5, [4], [6], 122⟩,
    ⟨.P0, 0, 9, [8], [10], 32⟩,
    ⟨.P1, 0, 8, [7, 8], [9, 10], 32⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 26⟩,
    ⟨.P2, 0, 5, [4, 5, 6], [6, 7, 8], 2⟩,
    ⟨.P2, 0, 7, [6, 7, 8], [8, 9, 10], 10⟩,
    ⟨.P2, 2, 4, [1, 2, 3], [3, 4, 5], 6⟩,
    ⟨.P4, 4, 5, [0, 1, 2, 3, 4], [2, 3, 4, 5, 6], 2⟩,
    ⟨.P22_a, 1, 2, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 10⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 26⟩,
    ⟨.P22_b, 1, 8, [8, 7, 6, 7, 8], [10, 9, 8, 9, 10], 4⟩,
    ⟨.P22_b, 2, 7, [8, 7, 6, 7, 8], [10, 9, 8, 9, 10], 22⟩,
    ⟨.S12, 1, 6, [6, 5, 7, 7], [8, 7, 9, 9], 34⟩,
    ⟨.S21, 3, 4, [2, 1, 1, 3], [4, 3, 3, 5], 28⟩
  ]
private def dirs_b1s_5_1 : List Bool := [true, true, true, true, true, true, true, true, true, true]
private lemma ok_b1s_5_1 :
    checkOpenPathCert cert_b1s_5_1 dirs_b1s_5_1 5 99 none (some .b2_11) = true := by decide
private lemma b1s_5_1_family (b t : ℕ) (hb : 9 + 4 * t = b) :
    HasPathCenterHalf 5 b :=
  hasPathCenterHalf_of_B1S cert_b1s_5_1 dirs_b1s_5_1 10 5 99 .b2_11 ok_b1s_5_1 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_5_2 : RawCert where
  n := 8
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (5, 4), (6, 5), (7, 6)]
  denom := 22
  unatt := [
    ⟨.P22_a, [0, 1, 2, 1, 0], 1⟩,
    ⟨.P22_b, [2, 1, 0, 1, 2], 1⟩
  ]
  pairs := [
    ⟨.P0, 0, 6, [7], [5], 1⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 6⟩,
    ⟨.P1, 1, 5, [7, 6], [3, 4], 12⟩,
    ⟨.P1, 1, 5, [7, 6], [5, 4], 1⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 2⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [6, 5, 4, 5, 6], 1⟩,
    ⟨.P22_b, 0, 3, [2, 1, 0, 1, 2], [4, 5, 6, 5, 4], 3⟩
  ]
private def dirs_b1s_5_2 : List Bool := [true, true, true, true, false, false, false]
private lemma ok_b1s_5_2 :
    checkOpenPathCert cert_b1s_5_2 dirs_b1s_5_2 5 11 none (some .b2_11) = true := by decide
private lemma b1s_5_2_family (b t : ℕ) (hb : 6 + 4 * t = b) :
    HasPathCenterHalf 5 b :=
  hasPathCenterHalf_of_B1S cert_b1s_5_2 dirs_b1s_5_2 7 5 11 .b2_11 ok_b1s_5_2 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_5_3 : RawCert where
  n := 9
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (5, 4), (6, 5), (7, 6), (8, 7)]
  denom := 44
  unatt := [
    ⟨.P11_snk, [1, 0, 0], 14⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 2⟩,
    ⟨.P2, 1, 6, [8, 7, 6], [6, 5, 4], 4⟩,
    ⟨.P2, 2, 5, [8, 7, 6], [2, 3, 4], 12⟩,
    ⟨.P2, 2, 5, [8, 7, 6], [6, 5, 4], 4⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 2, 2], 2⟩,
    ⟨.P11_snk, 0, 3, [2, 1, 1], [4, 3, 3], 2⟩,
    ⟨.P11_snk, 0, 5, [6, 7, 7], [4, 3, 3], 5⟩,
    ⟨.P11_snk, 0, 6, [7, 8, 8], [5, 6, 6], 2⟩,
    ⟨.P11_snk, 1, 2, [2, 1, 1], [4, 3, 3], 2⟩,
    ⟨.P12_a, 2, 2, [1, 2, 1, 0], [5, 4, 3, 2], 10⟩,
    ⟨.P22_a, 2, 5, [8, 7, 6, 7, 8], [2, 3, 4, 3, 2], 1⟩,
    ⟨.S12, 0, 6, [7, 8, 6, 6], [5, 6, 4, 4], 2⟩
  ]
private def dirs_b1s_5_3 : List Bool := [true, true, true, true, false, false, false, false]
private lemma ok_b1s_5_3 :
    checkOpenPathCert cert_b1s_5_3 dirs_b1s_5_3 5 22 none (some .b2_11) = true := by decide
private lemma b1s_5_3_family (b t : ℕ) (hb : 7 + 4 * t = b) :
    HasPathCenterHalf 5 b :=
  hasPathCenterHalf_of_B1S cert_b1s_5_3 dirs_b1s_5_3 8 5 22 .b2_11 ok_b1s_5_3 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_6_2 : RawCert where
  n := 13
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (8, 7), (9, 8), (10, 9), (11, 10), (12, 11)]
  denom := 1430
  unatt := [
    ⟨.P22_a, [0, 1, 2, 1, 0], 130⟩
  ]
  pairs := [
    ⟨.P1, 1, 2, [0, 1], [2, 3], 106⟩,
    ⟨.P2, 2, 6, [3, 4, 5], [9, 8, 7], 8⟩,
    ⟨.P5, 5, 6, [0, 1, 2, 3, 4, 5], [12, 11, 10, 9, 8, 7], 900⟩,
    ⟨.P11_src, 0, 10, [11, 10, 10], [9, 8, 8], 8⟩,
    ⟨.P12_a, 0, 9, [10, 9, 10, 11], [8, 7, 6, 5], 60⟩,
    ⟨.P12_a, 1, 6, [4, 5, 4, 3], [6, 7, 8, 9], 70⟩,
    ⟨.P12_a, 2, 5, [4, 5, 4, 3], [8, 7, 6, 5], 46⟩,
    ⟨.P12_b, 1, 10, [10, 11, 10, 9], [8, 9, 8, 7], 58⟩,
    ⟨.P12_b, 3, 8, [10, 11, 10, 9], [6, 5, 6, 7], 60⟩,
    ⟨.P13_a, 1, 6, [4, 5, 4, 3, 2], [8, 7, 8, 9, 10], 24⟩,
    ⟨.P13_a, 4, 3, [4, 5, 4, 3, 2], [8, 7, 6, 5, 4], 24⟩,
    ⟨.P22_a, 0, 10, [11, 10, 9, 10, 11], [9, 8, 7, 8, 9], 18⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 82⟩,
    ⟨.P22_a, 2, 6, [3, 4, 5, 4, 3], [5, 6, 7, 8, 9], 26⟩,
    ⟨.P22_a, 2, 8, [11, 10, 9, 10, 11], [5, 6, 7, 6, 5], 4⟩,
    ⟨.P22_b, 0, 8, [9, 10, 11, 10, 9], [7, 8, 9, 8, 7], 30⟩,
    ⟨.S12, 0, 10, [11, 12, 10, 10], [9, 10, 8, 8], 10⟩,
    ⟨.S12, 2, 6, [4, 3, 5, 5], [6, 5, 7, 7], 36⟩
  ]
private def dirs_b1s_6_2 : List Bool := [true, true, true, true, true, true, true, false, false, false, false, false]
private lemma ok_b1s_6_2 :
    checkOpenPathCert cert_b1s_6_2 dirs_b1s_6_2 6 715 none (some .b2_11) = true := by decide
private lemma b1s_6_2_family (b t : ℕ) (hb : 10 + 4 * t = b) :
    HasPathCenterHalf 6 b :=
  hasPathCenterHalf_of_B1S cert_b1s_6_2 dirs_b1s_6_2 12 6 715 .b2_11 ok_b1s_6_2 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_6_3 : RawCert where
  n := 14
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 6), (6, 7), (8, 7), (9, 8), (10, 9), (11, 10), (12, 11), (13, 12)]
  denom := 616
  unatt := [
    ⟨.P11_snk, [12, 13, 13], 42⟩,
    ⟨.P22_b, [0, 1, 2, 1, 0], 154⟩
  ]
  pairs := [
    ⟨.P1, 1, 6, [4, 5], [8, 7], 8⟩,
    ⟨.P2, 0, 4, [3, 2, 1], [5, 6, 7], 130⟩,
    ⟨.P2, 2, 6, [3, 4, 5], [9, 8, 7], 45⟩,
    ⟨.P3, 3, 8, [12, 11, 10, 9], [4, 5, 6, 7], 77⟩,
    ⟨.P11_src, 0, 2, [3, 2, 2], [1, 0, 0], 8⟩,
    ⟨.P11_src, 0, 2, [3, 2, 4], [1, 0, 0], 146⟩,
    ⟨.P12_a, 1, 6, [4, 5, 4, 3], [8, 7, 6, 5], 69⟩,
    ⟨.P12_b, 3, 6, [2, 3, 4, 5], [8, 9, 8, 7], 154⟩,
    ⟨.P13_a, 1, 8, [10, 9, 10, 11, 12], [8, 7, 8, 9, 10], 77⟩,
    ⟨.P22_a, 1, 11, [13, 12, 11, 12, 13], [11, 10, 9, 10, 11], 154⟩,
    ⟨.P22_a, 2, 6, [3, 4, 5, 4, 3], [9, 8, 7, 8, 9], 16⟩,
    ⟨.P22_b, 2, 4, [1, 2, 3, 4, 5], [7, 6, 5, 6, 7], 8⟩,
    ⟨.S12, 1, 4, [2, 3, 1, 1], [6, 5, 7, 7], 8⟩,
    ⟨.S21, 3, 6, [4, 3, 3, 5], [6, 5, 5, 7], 8⟩
  ]
private def dirs_b1s_6_3 : List Bool := [false, false, false, true, true, true, true, false, false, false, false, false, false]
private lemma ok_b1s_6_3 :
    checkOpenPathCert cert_b1s_6_3 dirs_b1s_6_3 6 308 none (some .b2_11) = true := by decide
private lemma b1s_6_3_family (b t : ℕ) (hb : 11 + 4 * t = b) :
    HasPathCenterHalf 6 b :=
  hasPathCenterHalf_of_B1S cert_b1s_6_3 dirs_b1s_6_3 13 6 308 .b2_11 ok_b1s_6_3 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_7_2 : RawCert where
  n := 15
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (5, 4), (6, 5), (7, 6), (8, 7), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14)]
  denom := 32
  unatt := [
    ⟨.P11_snk, [1, 0, 0], 8⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 8⟩,
    ⟨.P0, 0, 2, [1], [3], 8⟩,
    ⟨.P2, 0, 7, [8, 9, 10], [6, 5, 4], 4⟩,
    ⟨.P2, 2, 5, [8, 7, 6], [2, 3, 4], 6⟩,
    ⟨.P11_src, 0, 7, [8, 7, 7], [6, 5, 5], 1⟩,
    ⟨.P11_src, 0, 7, [8, 9, 9], [6, 5, 5], 1⟩,
    ⟨.P11_src, 0, 11, [10, 11, 11], [12, 13, 13], 2⟩,
    ⟨.P11_src, 0, 12, [11, 12, 12], [13, 14, 14], 2⟩,
    ⟨.P12_a, 1, 3, [1, 2, 1, 0], [3, 4, 3, 2], 8⟩,
    ⟨.P12_a, 3, 7, [7, 6, 7, 8], [5, 4, 5, 6], 2⟩,
    ⟨.P12_a, 3, 7, [9, 10, 9, 8], [5, 4, 5, 6], 6⟩,
    ⟨.P13_a, 4, 9, [6, 5, 6, 7, 8], [12, 13, 12, 11, 10], 2⟩,
    ⟨.P13_b, 1, 9, [9, 8, 9, 10, 11], [11, 10, 11, 12, 13], 4⟩,
    ⟨.P22_a, 0, 7, [8, 9, 10, 9, 8], [6, 5, 4, 3, 2], 2⟩,
    ⟨.P22_b, 1, 12, [12, 11, 10, 11, 12], [14, 13, 12, 13, 14], 6⟩,
    ⟨.P22_b, 2, 7, [6, 7, 8, 9, 10], [4, 5, 6, 5, 4], 2⟩
  ]
private def dirs_b1s_7_2 : List Bool := [true, true, true, true, false, false, false, false, true, true, true, true, true, true]
private lemma ok_b1s_7_2 :
    checkOpenPathCert cert_b1s_7_2 dirs_b1s_7_2 7 16 none (some .even) = true := by decide
private lemma b1s_7_2_family (b t : ℕ) (hb : 10 + 4 * t = b) :
    HasPathCenterHalf 7 b :=
  hasPathCenterHalf_of_B1S cert_b1s_7_2 dirs_b1s_7_2 14 7 16 .even ok_b1s_7_2 (by decide) b t (by dsimp [BlockKind.ext]; omega)

private def cert_b1s_7_3 : RawCert where
  n := 12
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (8, 9), (9, 10), (10, 11)]
  denom := 264
  unatt := [
    ⟨.P11_snk, [10, 9, 9], 22⟩,
    ⟨.P11_src, [1, 0, 0], 44⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [2], [0], 44⟩,
    ⟨.P0, 0, 6, [7], [5], 25⟩,
    ⟨.P0, 0, 10, [9], [11], 44⟩,
    ⟨.P1, 0, 9, [8, 9], [10, 11], 88⟩,
    ⟨.P2, 0, 7, [8, 9, 10], [6, 5, 4], 68⟩,
    ⟨.P2, 1, 6, [8, 7, 6], [6, 5, 4], 14⟩,
    ⟨.P11_snk, 0, 6, [7, 8, 8], [5, 6, 6], 5⟩,
    ⟨.P11_src, 0, 2, [3, 2, 2], [1, 0, 0], 44⟩,
    ⟨.P12_b, 1, 3, [3, 4, 3, 2], [1, 2, 1, 0], 44⟩,
    ⟨.P12_b, 1, 7, [7, 8, 7, 6], [5, 6, 5, 4], 34⟩,
    ⟨.P22_b, 2, 7, [10, 9, 8, 9, 10], [4, 5, 6, 5, 4], 10⟩,
    ⟨.S12, 1, 4, [4, 5, 3, 3], [2, 3, 1, 1], 44⟩,
    ⟨.S22, 1, 7, [7, 8, 8, 6, 6], [5, 6, 6, 4, 4], 20⟩
  ]
private def dirs_b1s_7_3 : List Bool := [false, false, false, false, false, false, false, false, true, true, true]
private lemma ok_b1s_7_3 :
    checkOpenPathCert cert_b1s_7_3 dirs_b1s_7_3 7 132 none (some .even) = true := by decide
private lemma b1s_7_3_family (b t : ℕ) (hb : 7 + 4 * t = b) :
    HasPathCenterHalf 7 b :=
  hasPathCenterHalf_of_B1S cert_b1s_7_3 dirs_b1s_7_3 11 7 132 .even ok_b1s_7_3 (by decide) b t (by dsimp [BlockKind.ext]; omega)

/-! ### Part 3: 16 Closed Base Certificates (`B0`) -/

private def cert_b0_1_1 : RawCert where
  n := 3
  arcs := [(0, 1), (1, 2)]
  denom := 8
  unatt := [
    ⟨.P2, [0, 1, 2], 1⟩,
    ⟨.P11_src, [1, 2, 2], 1⟩,
    ⟨.S21, [1, 0, 0, 2], 2⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 3⟩
  ]
private def dirs_b0_1_1 : List Bool := [true, true]
private lemma ok_b0_1_1 :
    checkOpenPathCert cert_b0_1_1 dirs_b0_1_1 1 4 none none = true := by decide
private lemma b0_1_1_valid : HasPathCenterHalf 1 1 :=
  hasPathCenterHalf_of_B0 cert_b0_1_1 dirs_b0_1_1 1 1 4 ok_b0_1_1 (by decide)

private def cert_b0_1_2 : RawCert where
  n := 4
  arcs := [(0, 1), (1, 2), (2, 3)]
  denom := 2
  unatt := []
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 1⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 1⟩
  ]
private def dirs_b0_1_2 : List Bool := [true, true, true]
private lemma ok_b0_1_2 :
    checkOpenPathCert cert_b0_1_2 dirs_b0_1_2 1 1 none none = true := by decide
private lemma b0_1_2_valid : HasPathCenterHalf 1 2 :=
  hasPathCenterHalf_of_B0 cert_b0_1_2 dirs_b0_1_2 1 2 1 ok_b0_1_2 (by decide)

private def cert_b0_1_4 : RawCert where
  n := 6
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
  denom := 2
  unatt := [
    ⟨.P22_b, [5, 4, 3, 4, 5], 1⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 1⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 1⟩
  ]
private def dirs_b0_1_4 : List Bool := [true, true, true, true, true]
private lemma ok_b0_1_4 :
    checkOpenPathCert cert_b0_1_4 dirs_b0_1_4 1 1 none none = true := by decide
private lemma b0_1_4_valid : HasPathCenterHalf 1 4 :=
  hasPathCenterHalf_of_B0 cert_b0_1_4 dirs_b0_1_4 1 4 1 ok_b0_1_4 (by decide)

private def cert_b0_1_7 : RawCert where
  n := 9
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
  denom := 4
  unatt := [
    ⟨.P11_src, [3, 4, 4], 1⟩,
    ⟨.P11_src, [7, 8, 8], 1⟩
  ]
  pairs := [
    ⟨.P0, 0, 1, [0], [2], 2⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 2⟩,
    ⟨.P2, 0, 4, [3, 4, 5], [5, 6, 7], 1⟩,
    ⟨.P22_b, 1, 6, [6, 5, 4, 5, 6], [8, 7, 6, 7, 8], 1⟩
  ]
private def dirs_b0_1_7 : List Bool := [true, true, true, true, true, true, true, true]
private lemma ok_b0_1_7 :
    checkOpenPathCert cert_b0_1_7 dirs_b0_1_7 1 2 none none = true := by decide
private lemma b0_1_7_valid : HasPathCenterHalf 1 7 :=
  hasPathCenterHalf_of_B0 cert_b0_1_7 dirs_b0_1_7 1 7 2 ok_b0_1_7 (by decide)

private def cert_b0_2_2 : RawCert where
  n := 5
  arcs := [(1, 0), (1, 2), (2, 3), (3, 4)]
  denom := 8
  unatt := [
    ⟨.P2, [2, 3, 4], 2⟩,
    ⟨.P11_src, [1, 0, 0], 1⟩,
    ⟨.P11_src, [1, 2, 2], 1⟩
  ]
  pairs := [
    ⟨.P1, 0, 2, [1, 0], [3, 4], 6⟩
  ]
private def dirs_b0_2_2 : List Bool := [false, true, true, true]
private lemma ok_b0_2_2 :
    checkOpenPathCert cert_b0_2_2 dirs_b0_2_2 2 4 none none = true := by decide
private lemma b0_2_2_valid : HasPathCenterHalf 2 2 :=
  hasPathCenterHalf_of_B0 cert_b0_2_2 dirs_b0_2_2 2 2 4 ok_b0_2_2 (by decide)

private def cert_b0_2_4 : RawCert where
  n := 7
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 6)]
  denom := 6
  unatt := [
    ⟨.P22_b, [0, 1, 2, 1, 0], 1⟩,
    ⟨.P22_b, [6, 5, 4, 5, 6], 2⟩
  ]
  pairs := [
    ⟨.P1, 0, 2, [3, 4], [1, 0], 4⟩,
    ⟨.P1, 0, 4, [3, 2], [5, 6], 2⟩
  ]
private def dirs_b0_2_4 : List Bool := [false, false, false, true, true, true]
private lemma ok_b0_2_4 :
    checkOpenPathCert cert_b0_2_4 dirs_b0_2_4 2 3 none none = true := by decide
private lemma b0_2_4_valid : HasPathCenterHalf 2 4 :=
  hasPathCenterHalf_of_B0 cert_b0_2_4 dirs_b0_2_4 2 4 3 ok_b0_2_4 (by decide)

private def cert_b0_2_7 : RawCert where
  n := 10
  arcs := [(0, 1), (1, 2), (2, 3), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 8)]
  denom := 16
  unatt := [
    ⟨.P11_snk, [2, 1, 1], 1⟩,
    ⟨.P11_snk, [4, 5, 5], 1⟩,
    ⟨.P11_snk, [8, 9, 9], 6⟩
  ]
  pairs := [
    ⟨.P0, 0, 2, [1], [3], 1⟩,
    ⟨.P0, 0, 8, [9], [7], 3⟩,
    ⟨.P1, 1, 2, [0, 1], [4, 3], 5⟩,
    ⟨.P2, 0, 7, [8, 7, 6], [6, 5, 4], 3⟩,
    ⟨.P2, 1, 5, [7, 6, 5], [5, 4, 3], 2⟩,
    ⟨.P2, 2, 5, [8, 7, 6], [6, 5, 4], 1⟩,
    ⟨.P2, 2, 6, [9, 8, 7], [7, 6, 5], 1⟩,
    ⟨.P3, 3, 4, [8, 7, 6, 5], [0, 1, 2, 3], 5⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 2, 2], 1⟩,
    ⟨.P11_snk, 0, 2, [1, 0, 0], [3, 4, 4], 2⟩
  ]
private def dirs_b0_2_7 : List Bool := [true, true, true, false, false, false, false, false, false]
private lemma ok_b0_2_7 :
    checkOpenPathCert cert_b0_2_7 dirs_b0_2_7 2 8 none none = true := by decide
private lemma b0_2_7_valid : HasPathCenterHalf 2 7 :=
  hasPathCenterHalf_of_B0 cert_b0_2_7 dirs_b0_2_7 2 7 8 ok_b0_2_7 (by decide)

private def cert_b0_3_3 : RawCert where
  n := 7
  arcs := [(1, 0), (2, 1), (2, 3), (3, 4), (4, 5), (5, 6)]
  denom := 2
  unatt := []
  pairs := [
    ⟨.P0, 0, 3, [2], [4], 1⟩,
    ⟨.P22_b, 2, 3, [0, 1, 2, 1, 0], [6, 5, 4, 5, 6], 1⟩
  ]
private def dirs_b0_3_3 : List Bool := [false, false, true, true, true, true]
private lemma ok_b0_3_3 :
    checkOpenPathCert cert_b0_3_3 dirs_b0_3_3 3 1 none none = true := by decide
private lemma b0_3_3_valid : HasPathCenterHalf 3 3 :=
  hasPathCenterHalf_of_B0 cert_b0_3_3 dirs_b0_3_3 3 3 1 ok_b0_3_3 (by decide)

private def cert_b0_3_4 : RawCert where
  n := 8
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (5, 4), (6, 5), (7, 6)]
  denom := 80
  unatt := [
    ⟨.P11_snk, [1, 0, 0], 4⟩,
    ⟨.P11_snk, [6, 7, 7], 16⟩,
    ⟨.P22_a, [0, 1, 2, 1, 0], 8⟩
  ]
  pairs := [
    ⟨.P0, 0, 2, [1], [3], 4⟩,
    ⟨.P0, 0, 3, [2], [4], 25⟩,
    ⟨.P0, 0, 6, [7], [5], 16⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 4⟩,
    ⟨.P2, 1, 2, [0, 1, 2], [2, 3, 4], 4⟩,
    ⟨.P2, 2, 3, [0, 1, 2], [6, 5, 4], 22⟩,
    ⟨.P11_snk, 0, 5, [6, 7, 7], [4, 3, 5], 16⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [6, 5, 4, 5, 6], 13⟩
  ]
private def dirs_b0_3_4 : List Bool := [true, true, true, true, false, false, false]
private lemma ok_b0_3_4 :
    checkOpenPathCert cert_b0_3_4 dirs_b0_3_4 3 40 none none = true := by decide
private lemma b0_3_4_valid : HasPathCenterHalf 3 4 :=
  hasPathCenterHalf_of_B0 cert_b0_3_4 dirs_b0_3_4 3 4 40 ok_b0_3_4 (by decide)

private def cert_b0_3_5 : RawCert where
  n := 9
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (5, 4), (6, 5), (7, 6), (8, 7)]
  denom := 8
  unatt := [
    ⟨.P11_snk, [1, 0, 0], 1⟩,
    ⟨.P11_snk, [7, 8, 8], 3⟩
  ]
  pairs := [
    ⟨.P0, 0, 6, [7], [5], 2⟩,
    ⟨.P0, 0, 7, [8], [6], 1⟩,
    ⟨.P2, 2, 3, [0, 1, 2], [2, 3, 4], 3⟩,
    ⟨.P11_snk, 0, 5, [6, 7, 7], [4, 5, 5], 1⟩,
    ⟨.P12_a, 0, 2, [1, 2, 1, 0], [3, 4, 5, 6], 1⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [6, 5, 4, 5, 6], 1⟩,
    ⟨.S12, 0, 6, [7, 8, 6, 6], [5, 6, 4, 4], 1⟩
  ]
private def dirs_b0_3_5 : List Bool := [true, true, true, true, false, false, false, false]
private lemma ok_b0_3_5 :
    checkOpenPathCert cert_b0_3_5 dirs_b0_3_5 3 4 none none = true := by decide
private lemma b0_3_5_valid : HasPathCenterHalf 3 5 :=
  hasPathCenterHalf_of_B0 cert_b0_3_5 dirs_b0_3_5 3 5 4 ok_b0_3_5 (by decide)

private def cert_b0_3_6 : RawCert where
  n := 10
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
  denom := 8
  unatt := [
    ⟨.P11_snk, [5, 4, 4], 2⟩,
    ⟨.P22_b, [9, 8, 7, 8, 9], 2⟩
  ]
  pairs := [
    ⟨.P0, 0, 7, [6], [8], 1⟩,
    ⟨.P2, 0, 6, [5, 6, 7], [7, 8, 9], 2⟩,
    ⟨.P11_src, 0, 7, [6, 7, 7], [8, 9, 9], 1⟩,
    ⟨.P22_b, 2, 3, [2, 3, 4, 3, 2], [0, 1, 2, 1, 0], 2⟩,
    ⟨.P22_b, 2, 3, [6, 5, 4, 5, 6], [0, 1, 2, 1, 0], 2⟩
  ]
private def dirs_b0_3_6 : List Bool := [false, false, false, false, true, true, true, true, true]
private lemma ok_b0_3_6 :
    checkOpenPathCert cert_b0_3_6 dirs_b0_3_6 3 4 none none = true := by decide
private lemma b0_3_6_valid : HasPathCenterHalf 3 6 :=
  hasPathCenterHalf_of_B0 cert_b0_3_6 dirs_b0_3_6 3 6 4 ok_b0_3_6 (by decide)

private def cert_b0_4_4 : RawCert where
  n := 9
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
  denom := 10
  unatt := [
    ⟨.P22_a, [0, 1, 2, 1, 0], 2⟩,
    ⟨.P22_b, [8, 7, 6, 7, 8], 2⟩
  ]
  pairs := [
    ⟨.P0, 0, 4, [3], [5], 4⟩,
    ⟨.P1, 0, 6, [5, 6], [7, 8], 2⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 2⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 2⟩,
    ⟨.P22_b, 2, 5, [6, 5, 4, 5, 6], [8, 7, 6, 7, 8], 2⟩
  ]
private def dirs_b0_4_4 : List Bool := [true, true, true, true, true, true, true, true]
private lemma ok_b0_4_4 :
    checkOpenPathCert cert_b0_4_4 dirs_b0_4_4 4 5 none none = true := by decide
private lemma b0_4_4_valid : HasPathCenterHalf 4 4 :=
  hasPathCenterHalf_of_B0 cert_b0_4_4 dirs_b0_4_4 4 4 5 ok_b0_4_4 (by decide)

private def cert_b0_4_5 : RawCert where
  n := 10
  arcs := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
  denom := 96
  unatt := [
    ⟨.P11_src, [8, 9, 9], 26⟩,
    ⟨.P22_a, [0, 1, 2, 1, 0], 22⟩
  ]
  pairs := [
    ⟨.P0, 0, 4, [3], [5], 23⟩,
    ⟨.P1, 1, 2, [0, 1], [2, 3], 22⟩,
    ⟨.P2, 0, 5, [4, 5, 6], [6, 7, 8], 5⟩,
    ⟨.P2, 1, 7, [5, 6, 7], [7, 8, 9], 8⟩,
    ⟨.P3, 3, 4, [0, 1, 2, 3], [2, 3, 4, 5], 14⟩,
    ⟨.P13_b, 1, 4, [4, 3, 4, 5, 6], [6, 5, 6, 7, 8], 7⟩,
    ⟨.P22_a, 2, 3, [0, 1, 2, 1, 0], [2, 3, 4, 3, 2], 8⟩,
    ⟨.P22_b, 1, 7, [7, 6, 5, 6, 7], [9, 8, 7, 8, 9], 18⟩,
    ⟨.P22_b, 2, 5, [6, 5, 4, 5, 6], [8, 7, 6, 7, 8], 7⟩
  ]
private def dirs_b0_4_5 : List Bool := [true, true, true, true, true, true, true, true, true]
private lemma ok_b0_4_5 :
    checkOpenPathCert cert_b0_4_5 dirs_b0_4_5 4 48 none none = true := by decide
private lemma b0_4_5_valid : HasPathCenterHalf 4 5 :=
  hasPathCenterHalf_of_B0 cert_b0_4_5 dirs_b0_4_5 4 5 48 ok_b0_4_5 (by decide)

private def cert_b0_5_5 : RawCert where
  n := 11
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]
  denom := 2
  unatt := []
  pairs := [
    ⟨.P4, 0, 5, [4, 3, 2, 1, 0], [6, 7, 8, 9, 10], 2⟩
  ]
private def dirs_b0_5_5 : List Bool := [false, false, false, false, true, true, true, true, true, true]
private lemma ok_b0_5_5 :
    checkOpenPathCert cert_b0_5_5 dirs_b0_5_5 5 1 none none = true := by decide
private lemma b0_5_5_valid : HasPathCenterHalf 5 5 :=
  hasPathCenterHalf_of_B0 cert_b0_5_5 dirs_b0_5_5 5 5 1 ok_b0_5_5 (by decide)

private def cert_b0_6_6 : RawCert where
  n := 13
  arcs := [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12)]
  denom := 2
  unatt := []
  pairs := [
    ⟨.P5, 0, 6, [5, 4, 3, 2, 1, 0], [7, 8, 9, 10, 11, 12], 2⟩
  ]
private def dirs_b0_6_6 : List Bool := [false, false, false, false, false, true, true, true, true, true, true, true]
private lemma ok_b0_6_6 :
    checkOpenPathCert cert_b0_6_6 dirs_b0_6_6 6 1 none none = true := by decide
private lemma b0_6_6_valid : HasPathCenterHalf 6 6 :=
  hasPathCenterHalf_of_B0 cert_b0_6_6 dirs_b0_6_6 6 6 1 ok_b0_6_6 (by decide)

private def cert_b0_6_7 : RawCert where
  n := 14
  arcs := [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 6), (6, 7), (8, 7), (9, 8), (10, 9), (11, 10), (12, 11), (13, 12)]
  denom := 8
  unatt := [
    ⟨.P11_snk, [12, 13, 13], 2⟩,
    ⟨.P22_b, [0, 1, 2, 1, 0], 2⟩
  ]
  pairs := [
    ⟨.P2, 0, 4, [3, 2, 1], [5, 6, 7], 2⟩,
    ⟨.P2, 2, 6, [3, 4, 5], [9, 8, 7], 1⟩,
    ⟨.P3, 3, 8, [12, 11, 10, 9], [4, 5, 6, 7], 1⟩,
    ⟨.P11_src, 0, 2, [3, 2, 4], [1, 0, 0], 2⟩,
    ⟨.P12_a, 1, 6, [4, 5, 4, 3], [8, 7, 6, 5], 1⟩,
    ⟨.P12_b, 3, 6, [2, 3, 4, 5], [8, 9, 8, 7], 2⟩,
    ⟨.P13_a, 1, 8, [10, 9, 10, 11, 12], [8, 7, 8, 9, 10], 1⟩,
    ⟨.P22_a, 1, 11, [13, 12, 11, 12, 13], [11, 10, 9, 10, 11], 2⟩
  ]
private def dirs_b0_6_7 : List Bool := [false, false, false, true, true, true, true, false, false, false, false, false, false]
private lemma ok_b0_6_7 :
    checkOpenPathCert cert_b0_6_7 dirs_b0_6_7 6 4 none none = true := by decide
private lemma b0_6_7_valid : HasPathCenterHalf 6 7 :=
  hasPathCenterHalf_of_B0 cert_b0_6_7 dirs_b0_6_7 6 7 4 ok_b0_6_7 (by decide)

/-! ### Part 4: Master 10/10 Mod-4 Path Center-Half Assembly -/

/-- For all `8 ≤ a ≤ b`, `HasPathCenterHalf a b` holds directly from the 10 `B2S` families
(and path reflection when `a % 4 > b % 4`). -/
private lemma hasPathCenterHalf_ge_eight {a b : ℕ} (ha : 8 ≤ a) (hab : a ≤ b) :
    HasPathCenterHalf a b := by
  have ha4 : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb4 : b % 4 < 4 := Nat.mod_lt b (by decide)
  interval_cases hra : a % 4 <;> interval_cases hrb : b % 4
  · exact b2s_0_0_family a b ((a - 8) / 4) ((b - 8) / 4) (by omega) (by omega)
  · exact b2s_0_1_family a b ((a - 8) / 4) ((b - 9) / 4) (by omega) (by omega)
  · exact b2s_0_2_family a b ((a - 8) / 4) ((b - 6) / 4) (by omega) (by omega)
  · exact b2s_0_3_family a b ((a - 8) / 4) ((b - 7) / 4) (by omega) (by omega)
  · exact (b2s_0_1_family b a ((b - 8) / 4) ((a - 9) / 4) (by omega) (by omega)).symm
  · exact b2s_1_1_family a b ((a - 9) / 4) ((b - 9) / 4) (by omega) (by omega)
  · exact b2s_1_2_family a b ((a - 9) / 4) ((b - 6) / 4) (by omega) (by omega)
  · exact b2s_1_3_family a b ((a - 9) / 4) ((b - 7) / 4) (by omega) (by omega)
  · exact (b2s_0_2_family b a ((b - 8) / 4) ((a - 6) / 4) (by omega) (by omega)).symm
  · exact (b2s_1_2_family b a ((b - 9) / 4) ((a - 6) / 4) (by omega) (by omega)).symm
  · exact b2s_2_2_family a b ((a - 10) / 4) ((b - 10) / 4) (by omega) (by omega)
  · exact b2s_2_3_family a b ((a - 10) / 4) ((b - 11) / 4) (by omega) (by omega)
  · exact (b2s_0_3_family b a ((b - 8) / 4) ((a - 7) / 4) (by omega) (by omega)).symm
  · exact (b2s_1_3_family b a ((b - 9) / 4) ((a - 7) / 4) (by omega) (by omega)).symm
  · exact (b2s_2_3_family b a ((b - 10) / 4) ((a - 11) / 4) (by omega) (by omega)).symm
  · exact b2s_3_3_family a b ((a - 11) / 4) ((b - 11) / 4) (by omega) (by omega)

/-- Ordered (`1 ≤ a ≤ b`) master lemma covering `1 ≤ a ≤ 7` and `8 ≤ a`. -/
private lemma hasPathCenterHalf_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (h13 : ¬ (a = 1 ∧ b = 3)) (h23 : ¬ (a = 2 ∧ b = 3)) :
    HasPathCenterHalf a b := by
  by_cases ha8 : 8 ≤ a
  · exact hasPathCenterHalf_ge_eight ha8 hab
  · have ha7 : a ≤ 7 := by omega
    have hb4 : b % 4 < 4 := Nat.mod_lt b (by decide)
    interval_cases a
    · interval_cases hrb : b % 4
      · by_cases hmb : 8 ≤ b
        · exact b1s_1_0_family b ((b - 8) / 4) (by omega)
        · have hb_4 : b = 4 := by omega
          rw [hb_4]; exact b0_1_4_valid
      · by_cases hmb : 5 ≤ b
        · exact b1s_1_1_family b ((b - 5) / 4) (by omega)
        · have hb_1 : b = 1 := by omega
          rw [hb_1]; exact b0_1_1_valid
      · by_cases hmb : 6 ≤ b
        · exact b1s_1_2_family b ((b - 6) / 4) (by omega)
        · have hb_2 : b = 2 := by omega
          rw [hb_2]; exact b0_1_2_valid
      · by_cases hmb : 11 ≤ b
        · exact b1s_1_3_family b ((b - 11) / 4) (by omega)
        · by_cases hb_3 : b = 3
          · exact False.elim (h13 ⟨rfl, hb_3⟩)
          · have hb_7 : b = 7 := by omega
            rw [hb_7]; exact b0_1_7_valid
    · interval_cases hrb : b % 4
      · by_cases hmb : 8 ≤ b
        · exact b1s_2_0_family b ((b - 8) / 4) (by omega)
        · have hb_4 : b = 4 := by omega
          rw [hb_4]; exact b0_2_4_valid
      · exact b1s_2_1_family b ((b - 5) / 4) (by omega)
      · by_cases hmb : 6 ≤ b
        · exact b1s_2_2_family b ((b - 6) / 4) (by omega)
        · have hb_2 : b = 2 := by omega
          rw [hb_2]; exact b0_2_2_valid
      · by_cases hmb : 11 ≤ b
        · exact b1s_2_3_family b ((b - 11) / 4) (by omega)
        · by_cases hb_3 : b = 3
          · exact False.elim (h23 ⟨rfl, hb_3⟩)
          · have hb_7 : b = 7 := by omega
            rw [hb_7]; exact b0_2_7_valid
    · interval_cases hrb : b % 4
      · by_cases hmb : 8 ≤ b
        · exact b1s_3_0_family b ((b - 8) / 4) (by omega)
        · have hb_4 : b = 4 := by omega
          rw [hb_4]; exact b0_3_4_valid
      · by_cases hmb : 9 ≤ b
        · exact b1s_3_1_family b ((b - 9) / 4) (by omega)
        · have hb_5 : b = 5 := by omega
          rw [hb_5]; exact b0_3_5_valid
      · by_cases hmb : 10 ≤ b
        · exact b1s_3_2_family b ((b - 10) / 4) (by omega)
        · have hb_6 : b = 6 := by omega
          rw [hb_6]; exact b0_3_6_valid
      · by_cases hmb : 7 ≤ b
        · exact b1s_3_3_family b ((b - 7) / 4) (by omega)
        · have hb_3 : b = 3 := by omega
          rw [hb_3]; exact b0_3_3_valid
    · interval_cases hrb : b % 4
      · by_cases hmb : 8 ≤ b
        · exact b1s_4_0_family b ((b - 8) / 4) (by omega)
        · have hb_4 : b = 4 := by omega
          rw [hb_4]; exact b0_4_4_valid
      · by_cases hmb : 9 ≤ b
        · exact b1s_4_1_family b ((b - 9) / 4) (by omega)
        · have hb_5 : b = 5 := by omega
          rw [hb_5]; exact b0_4_5_valid
      · exact b1s_4_2_family b ((b - 6) / 4) (by omega)
      · exact b1s_4_3_family b ((b - 7) / 4) (by omega)
    · interval_cases hrb : b % 4
      · exact b1s_5_0_family b ((b - 8) / 4) (by omega)
      · by_cases hmb : 9 ≤ b
        · exact b1s_5_1_family b ((b - 9) / 4) (by omega)
        · have hb_5 : b = 5 := by omega
          rw [hb_5]; exact b0_5_5_valid
      · exact b1s_5_2_family b ((b - 6) / 4) (by omega)
      · exact b1s_5_3_family b ((b - 7) / 4) (by omega)
    · interval_cases hrb : b % 4
      · exact (b2s_0_2_family b 6 ((b - 8) / 4) 0 (by omega) (by omega)).symm
      · exact (b2s_1_2_family b 6 ((b - 9) / 4) 0 (by omega) (by omega)).symm
      · by_cases hmb : 10 ≤ b
        · exact b1s_6_2_family b ((b - 10) / 4) (by omega)
        · have hb_6 : b = 6 := by omega
          rw [hb_6]; exact b0_6_6_valid
      · by_cases hmb : 11 ≤ b
        · exact b1s_6_3_family b ((b - 11) / 4) (by omega)
        · have hb_7 : b = 7 := by omega
          rw [hb_7]; exact b0_6_7_valid
    · interval_cases hrb : b % 4
      · exact (b2s_0_3_family b 7 ((b - 8) / 4) 0 (by omega) (by omega)).symm
      · exact (b2s_1_3_family b 7 ((b - 9) / 4) 0 (by omega) (by omega)).symm
      · exact b1s_7_2_family b ((b - 10) / 4) (by omega)
      · exact b1s_7_3_family b ((b - 7) / 4) (by omega)

/-- **Complete 10/10 Mod-4 Path Center-Half Theorem**:
For all `a, b ≥ 1` except `{a, b} = {1, 3}` and `{a, b} = {2, 3}`, there exists an orientation
`pathDigraph (a + b) dirs` of the `(a, b)` path admitting a valid sandwich with center vertex `a`
coverage `≤ 1 / 2`. -/
theorem hasPathCenterHalf_of_not_exception {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hne : ¬ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))) :
    HasPathCenterHalf a b := by
  by_cases hab : a ≤ b
  · exact hasPathCenterHalf_le ha hab
      (fun h => hne (Or.inl h))
      (fun h => hne (Or.inr (Or.inr (Or.inl h))))
  · exact (hasPathCenterHalf_le hb (by omega)
      (fun h => hne (Or.inr (Or.inl ⟨h.2, h.1⟩)))
      (fun h => hne (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))))).symm

/-- **Complete 10/10 Mod-4 Path Center-Half Theorem (Graph-Orientation Form)**:
For every `a, b ≥ 1` with `{a, b} ≠ {1, 3}` and `{a, b} ≠ {2, 3}`, `pathGraph (a + b)` admits an
orientation `D` and a valid sandwich `S` on `D` with center vertex `a` coverage `≤ 1 / 2`. -/
theorem all_mod4_path_center_half {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hne : ¬ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))) :
    ∃ (D : Digraph (Fin (a + b + 1))) (_ : DecidableRel D.Adj) (S : Sandwich D),
      D.IsOrientation (pathGraph (a + b)) ∧
      IsValidSandwich D S ∧
      S.vertCov ⟨a, by omega⟩ ≤ 1 / 2 :=
  (hasPathCenterHalf_of_not_exception ha hb hne).exists_orientation

end Digraph
end TasTrees
