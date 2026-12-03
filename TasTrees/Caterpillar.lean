import TasTrees.TreeEntropy
import TasTrees.SingleEvenTree

/-!
# Directed Paths (Sah–Sawhney–Zhao / Dong–Ślusarczyk) and Caterpillars (HMNTW Theorem 1.4)

Using our entropy framework (`TasTrees.TreeEntropy`) and isomorphic pair pruning
(`TasTrees.SingleEvenTree`), we formalize:
1. `eEnt_arc_le` and `eEnt_pair_le`: the two fundamental entropy upper bounds for an arc
   (`P₁`) and an attached `P₀`-pair (`u → h → w`).
2. `reducedCaterpillar` & `reducedCaterpillar_isTAS`: HMNTW's explicit TAS orientation of
   any caterpillar whose spine vertices each have at most one pendant leaf.
3. `dirPath` & `dirPath_isTAS`: every directed path `P_k` (`0 → 1 → ... → k`) is TAS
   (Sah–Sawhney–Zhao / Dong–Ślusarczyk).
4. `caterpillarGraph` & `caterpillar_has_tas_orientation` (**HMNTW Theorem 1.4**):
   every caterpillar admits a TAS orientation.
-/

open Finset

namespace TasTrees
open Entropy
namespace Digraph

section EntropyHelpers

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- For a distribution `μ` supported on `D.homFinset G` into a tournament `G`, every arc
`u → v` of `D` satisfies `eEnt μ u v ≤ 2 log |W| - log 2`. -/
lemma eEnt_arc_le {D : Digraph V} [DecidableRel D.Adj]
    {G : Digraph W} [DecidableRel G.Adj] (hG : G.IsTournament) [Nonempty W]
    {μ : ProbDist (V → W)} (hμ : ∀ f ∉ D.homFinset G, μ.p f = 0)
    {u v : V} (huv : D.Adj u v) :
    eEnt μ u v ≤ 2 * Real.log (Fintype.card W : ℝ) - Real.log 2 := by
  classical
  have hsingle_forest : singleArc.IsForest := by
    refine ⟨?_, SimpleGraph.IsAcyclic.of_card_le_two (by simp [ENat.card_eq_coe_fintype_card])⟩
    intro a b hab hba; fin_cases a <;> fin_cases b <;> simp [singleArc] at hab hba
  let ψ : Fin 2 → V := ![u, v]
  have hψ : singleArc.IsHom D ψ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [singleArc] at hab
    exact huv
  obtain ⟨hne_hom, hle⟩ := forestEntVal_le_log_homCount (G := G) μ hμ singleArc hsingle_forest ψ hψ
  have hfev : forestEntVal μ singleArc ψ = eEnt μ u v := by
    unfold forestEntVal
    have harcs : singleArc.arcFinset = {(0, 1)} := by decide
    have hd0 : singleArc.udeg (0 : Fin 2) = 1 := by decide
    have hd1 : singleArc.udeg (1 : Fin 2) = 1 := by decide
    rw [harcs, Finset.sum_singleton, Fin.sum_univ_two, hd0, hd1]
    simp [ψ]
  rw [hfev] at hle
  have hpos_W : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos_hom : (0 : ℝ) < (singleArc.homCount G : ℝ) := Nat.cast_pos.mpr hne_hom.card_pos
  have htas : (singleArc.homCount G : ℝ) ≤ (1 / 2 : ℝ) ^ 1 * (Fintype.card W : ℝ) ^ 2 := by
    have := singleArc_isTAS.homCount_le G hG
    simpa [arcCount_singleArc] using this
  have hlog : Real.log (singleArc.homCount G : ℝ) ≤
      2 * Real.log (Fintype.card W : ℝ) - Real.log 2 := by
    calc Real.log (singleArc.homCount G : ℝ)
        ≤ Real.log ((1 / 2 : ℝ) ^ 1 * (Fintype.card W : ℝ) ^ 2) :=
          Real.log_le_log hpos_hom htas
      _ = Real.log (1 / 2 : ℝ) + Real.log ((Fintype.card W : ℝ) ^ 2) := by
          rw [pow_one, Real.log_mul (by norm_num) (by positivity)]
      _ = 2 * Real.log (Fintype.card W : ℝ) - Real.log 2 := by
          rw [one_div, Real.log_inv, Real.log_pow]; ring
  exact hle.trans hlog

/-- For a distribution `μ` supported on `D.homFinset G` into an oriented graph `G`,
any in-arc `u → h` and out-arc `h → w` at `h` satisfy
`eEnt μ u h + eEnt μ h w - 2 * vEnt μ h ≤ 2 log |W| - 2 log 2`. -/
lemma eEnt_pair_le {D : Digraph V} [DecidableRel D.Adj]
    {G : Digraph W} [DecidableRel G.Adj] (hG : G.IsOriented) [Nonempty W]
    {μ : ProbDist (V → W)} (hμ : ∀ f ∉ D.homFinset G, μ.p f = 0)
    {u h w : V} (huh : D.Adj u h) (hhw : D.Adj h w) :
    eEnt μ u h + eEnt μ h w - 2 * vEnt μ h ≤
      2 * Real.log (Fintype.card W : ℝ) - 2 * Real.log 2 := by
  classical
  let P0 := emptyDigraph Unit
  have hP0_forest : P0.IsForest :=
    ⟨fun _ _ hab => False.elim hab, SimpleGraph.IsAcyclic.of_subsingleton⟩
  have hbound := attEntVal_pair_le_log_homCount (G := G) hG μ hμ P0 hP0_forest () h
    (fun _ => u) (fun _ => w)
    (fun _ _ hab => False.elim hab) (fun _ _ hab => False.elim hab) huh hhw
  have hatt : ∀ x : V, attEntVal μ P0 () h (fun _ => x) = eEnt μ x h - vEnt μ h := by
    intro x
    unfold attEntVal forestEntVal
    have harcs : P0.arcFinset = ∅ := by
      ext ⟨a, b⟩; simp [mem_arcFinset, P0, emptyDigraph]
    have hd : P0.udeg () = 0 := by
      unfold udeg; simp [P0, emptyDigraph]
    rw [harcs, Finset.sum_empty, Fintype.sum_unique, hd]
    push_cast; ring
  have hhom : P0.homCount G = Fintype.card W := by
    unfold homCount
    have hEq : P0.homFinset G = Finset.univ := by
      ext f; simp [mem_homFinset, Digraph.IsHom, P0, emptyDigraph]
    rw [hEq, Finset.card_univ, Fintype.card_fun]
    simp
  rw [hatt u, hatt w, eEnt_comm μ w h, hhom] at hbound
  linarith

end EntropyHelpers

/-! ### Reduced caterpillars (at most 1 pendant leaf per interior spine vertex) -/

section ReducedCaterpillar

/-- Spine arc direction along `0 - 1 - ... - (k + 1)` given interior leaf flags `b : List Bool`.
`true` means `j → j + 1`, `false` means `j + 1 → j`. -/
def spineDir (b : List Bool) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    if h : j < b.length then
      xor (spineDir b j) (b[j]'h)
    else
      spineDir b j

/-- Vertex type of a reduced caterpillar with `k = b.length` interior spine vertices. -/
abbrev RedCatV (b : List Bool) : Type :=
  Fin (b.length + 2) ⊕ {i : Fin b.length // b[i] = true}

/-- HMNTW's explicit TAS orientation of a reduced caterpillar with leaf flags `b : List Bool`. -/
def reducedCaterpillar (b : List Bool) : Digraph (RedCatV b) where
  Adj a b' :=
    match a, b' with
    | Sum.inl x, Sum.inl y =>
        (y.1 = x.1 + 1 ∧ spineDir b x.1 = true) ∨
        (x.1 = y.1 + 1 ∧ spineDir b y.1 = false)
    | Sum.inl x, Sum.inr ⟨i, _⟩ => x.1 = i.1 + 1 ∧ spineDir b i.1 = true
    | Sum.inr ⟨i, _⟩, Sum.inl y => y.1 = i.1 + 1 ∧ spineDir b i.1 = false
    | Sum.inr _, Sum.inr _ => False
  loopless := by
    intro a; cases a with
    | inl x => simp only [not_or, not_and]; constructor <;> (intro h; omega)
    | inr _ => exact id

instance (b : List Bool) : DecidableRel (reducedCaterpillar b).Adj := by
  intro a b'
  cases a with
  | inl x => cases b' with
    | inl y => dsimp [reducedCaterpillar]; infer_instance
    | inr i => dsimp [reducedCaterpillar]; infer_instance
  | inr i => cases b' with
    | inl y => dsimp [reducedCaterpillar]; infer_instance
    | inr j => exact isFalse id

lemma reducedCaterpillar_isOriented (b : List Bool) : (reducedCaterpillar b).IsOriented := by
  intro x y hxy hyx
  cases x with
  | inl a => cases y with
    | inl c =>
      dsimp [reducedCaterpillar] at hxy hyx
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hyx with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · omega
      · rw [h2] at h4; exact Bool.noConfusion h4
      · rw [h2] at h4; exact Bool.noConfusion h4
      · omega
    | inr i =>
      dsimp [reducedCaterpillar] at hxy hyx
      rw [hxy.2] at hyx; exact Bool.noConfusion hyx.2
  | inr i => cases y with
    | inl c =>
      dsimp [reducedCaterpillar] at hxy hyx
      rw [hxy.2] at hyx; exact Bool.noConfusion hyx.2
    | inr j => exact False.elim hxy

lemma reducedCaterpillar_isForest (b : List Bool) : (reducedCaterpillar b).IsForest := by
  refine ⟨reducedCaterpillar_isOriented b, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  let depth : RedCatV b → ℕ := fun x =>
    match x with
    | Sum.inl j => j.1
    | Sum.inr ⟨i, _⟩ => i.1 + 2
  have hdepth_ne : ∀ x y : RedCatV b, (reducedCaterpillar b).underlying.Adj x y →
      depth x ≠ depth y := by
    intro x y hadj
    rcases hadj with h | h <;>
    · cases x <;> cases y <;> dsimp [reducedCaterpillar, depth] at h ⊢
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · rcases h with ⟨h1, _⟩; omega
      · rcases h with ⟨h1, _⟩; omega
  have hparent_uniq : ∀ x y₁ y₂ : RedCatV b,
      (reducedCaterpillar b).underlying.Adj x y₁ → (reducedCaterpillar b).underlying.Adj x y₂ →
      depth y₁ < depth x → depth y₂ < depth x → y₁ = y₂ := by
    intro x y₁ y₂ h1 h2 hd1 hd2
    cases x with
    | inl a =>
      have hy : ∀ y, (reducedCaterpillar b).underlying.Adj (Sum.inl a) y → depth y < a.1 →
          ∃ hlt : a.1 - 1 < b.length + 2, y = Sum.inl ⟨a.1 - 1, hlt⟩ := by
        intro y hy hdy
        cases y with
        | inl c =>
          dsimp [depth] at hdy
          rcases hy with h | h
          · dsimp [reducedCaterpillar] at h
            rcases h with ⟨h', _⟩ | ⟨h', _⟩
            · omega
            · refine ⟨by have := a.2; omega, ?_⟩; congr 1; apply Fin.ext; dsimp only; omega
          · dsimp [reducedCaterpillar] at h
            rcases h with ⟨h', _⟩ | ⟨h', _⟩
            · refine ⟨by have := a.2; omega, ?_⟩; congr 1; apply Fin.ext; dsimp only; omega
            · omega
        | inr i =>
          dsimp [depth] at hdy
          rcases hy with h | h <;> dsimp [reducedCaterpillar] at h <;> omega
      obtain ⟨_, rfl⟩ := hy y₁ h1 hd1
      obtain ⟨_, rfl⟩ := hy y₂ h2 hd2
      rfl
    | inr i =>
      have hy : ∀ y, (reducedCaterpillar b).underlying.Adj (Sum.inr i) y → depth y < i.1.1 + 2 →
          ∃ hlt : i.1.1 + 1 < b.length + 2, y = Sum.inl ⟨i.1.1 + 1, hlt⟩ := by
        intro y hy hdy
        cases y with
        | inl c =>
          have hi2 : i.1.1 < b.length := i.1.2
          rcases hy with h | h <;> dsimp [reducedCaterpillar] at h
          · exact ⟨by omega, by congr 1; exact Fin.ext h.1⟩
          · exact ⟨by omega, by congr 1; exact Fin.ext h.1⟩
        | inr j => rcases hy with h | h <;> exact False.elim h
      obtain ⟨_, rfl⟩ := hy y₁ h1 hd1
      obtain ⟨_, rfl⟩ := hy y₂ h2 hd2
      rfl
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
      lt_of_le_of_ne (hm_max w1 (List.mem_toFinset.mpr hw1_in)) (hdepth_ne m w1 hadj1).symm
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
        lt_of_le_of_ne (hm_max w2 (List.mem_toFinset.mpr hw2_in)) (hdepth_ne m w2 hadj2).symm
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
          rw [List.nodup_cons] at hnd
          apply hnd.1
          rw [hfirst, hw12, Sym2.eq_swap]
          exact hmem_tail

private def spArc (b : List Bool) (j : Fin (b.length + 1)) : RedCatV b × RedCatV b :=
  if spineDir b j.1 = true then
    (Sum.inl ⟨j.1, by omega⟩, Sum.inl ⟨j.1 + 1, by omega⟩)
  else
    (Sum.inl ⟨j.1 + 1, by omega⟩, Sum.inl ⟨j.1, by omega⟩)

private def lfArc (b : List Bool) (x : {i : Fin b.length // b[i] = true}) : RedCatV b × RedCatV b :=
  if spineDir b x.1.1 = true then
    (Sum.inl ⟨x.1.1 + 1, by have := x.1.2; omega⟩, Sum.inr x)
  else
    (Sum.inr x, Sum.inl ⟨x.1.1 + 1, by have := x.1.2; omega⟩)

private lemma spArc_injective (b : List Bool) : Function.Injective (spArc b) := by
  intro a c h
  unfold spArc at h
  split_ifs at h with h1 h2 h2
  · simp only [Prod.mk.injEq, Sum.inl.injEq, Fin.mk.injEq] at h; exact Fin.ext h.1
  · simp only [Prod.mk.injEq, Sum.inl.injEq, Fin.mk.injEq] at h; omega
  · simp only [Prod.mk.injEq, Sum.inl.injEq, Fin.mk.injEq] at h; omega
  · simp only [Prod.mk.injEq, Sum.inl.injEq, Fin.mk.injEq] at h; exact Fin.ext h.2

private lemma lfArc_injective (b : List Bool) : Function.Injective (lfArc b) := by
  intro a c h
  unfold lfArc at h
  split_ifs at h <;> simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
  · exact h.2
  · cases h.1
  · cases h.1
  · exact h.1

private lemma arcFinset_reducedCaterpillar_eq (b : List Bool) :
    (reducedCaterpillar b).arcFinset =
      Finset.univ.map ⟨spArc b, spArc_injective b⟩ ∪
      Finset.univ.map ⟨lfArc b, lfArc_injective b⟩ := by
  ext ⟨u, v⟩
  rw [mem_arcFinset, mem_union, mem_map, mem_map]
  simp only [mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · intro hadj
    cases u with
    | inl x => cases v with
      | inl y =>
        left; dsimp [reducedCaterpillar] at hadj
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨x.1, by have := y.2; omega⟩, by unfold spArc; simp [h2, Fin.ext_iff, h1]⟩
        · exact ⟨⟨y.1, by have := x.2; omega⟩, by unfold spArc; simp [h2, Fin.ext_iff, h1]⟩
      | inr i =>
        right; dsimp [reducedCaterpillar] at hadj
        exact ⟨i, by unfold lfArc; simp [hadj.2, Fin.ext_iff, hadj.1]⟩
    | inr i => cases v with
      | inl y =>
        right; dsimp [reducedCaterpillar] at hadj
        exact ⟨i, by unfold lfArc; simp [hadj.2, Fin.ext_iff, hadj.1]⟩
      | inr j => exact False.elim hadj
  · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
    · have h1 : (reducedCaterpillar b).Adj (spArc b j).1 (spArc b j).2 := by
        unfold spArc; split_ifs with h <;> simp [reducedCaterpillar, h]
      rwa [hj] at h1
    · have h1 : (reducedCaterpillar b).Adj (lfArc b i).1 (lfArc b i).2 := by
        unfold lfArc; split_ifs with h <;> simp [reducedCaterpillar, h]
      rwa [hi] at h1

private lemma disjoint_spArc_lfArc (b : List Bool) :
    Disjoint (Finset.univ.map ⟨spArc b, spArc_injective b⟩)
      (Finset.univ.map ⟨lfArc b, lfArc_injective b⟩) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  rw [mem_map] at h1 h2
  rcases h1 with ⟨j, _, rfl⟩; rcases h2 with ⟨i, _, h⟩
  simp only [Function.Embedding.coeFn_mk] at h
  unfold spArc lfArc at h
  split_ifs at h <;> simp at h

lemma arcCount_reducedCaterpillar (b : List Bool) :
    (reducedCaterpillar b).arcCount =
      (b.length + 1) + Fintype.card {i : Fin b.length // b[i] = true} := by
  unfold arcCount
  rw [arcFinset_reducedCaterpillar_eq, Finset.card_union_of_disjoint (disjoint_spArc_lfArc b),
    Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin]

private lemma udeg_reducedCaterpillar_zero (b : List Bool) :
    (reducedCaterpillar b).udeg (Sum.inl ⟨0, by omega⟩) = 1 := by
  unfold udeg
  have hset : Finset.univ.filter (fun y : RedCatV b =>
      (reducedCaterpillar b).Adj y (Sum.inl ⟨0, by omega⟩) ∨
      (reducedCaterpillar b).Adj (Sum.inl ⟨0, by omega⟩) y) =
      {Sum.inl ⟨1, by omega⟩} := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    cases y with
    | inl c =>
      simp only [reducedCaterpillar, Sum.inl.injEq, Fin.ext_iff]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> omega
      · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)
    | inr i =>
      simp only [reducedCaterpillar, Sum.inr_ne_inl, iff_false, not_or, not_and]
      constructor <;> (intro h; omega)
  rw [hset, Finset.card_singleton]

private lemma udeg_reducedCaterpillar_last (b : List Bool) :
    (reducedCaterpillar b).udeg (Sum.inl ⟨b.length + 1, by omega⟩) = 1 := by
  unfold udeg
  have hset : Finset.univ.filter (fun y : RedCatV b =>
      (reducedCaterpillar b).Adj y (Sum.inl ⟨b.length + 1, by omega⟩) ∨
      (reducedCaterpillar b).Adj (Sum.inl ⟨b.length + 1, by omega⟩) y) =
      {Sum.inl ⟨b.length, by omega⟩} := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    cases y with
    | inl c =>
      simp only [reducedCaterpillar, Sum.inl.injEq, Fin.ext_iff]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> omega
      · intro h
        cases hsd : spineDir b b.length
        · exact Or.inr (Or.inr ⟨by omega, by simpa [h] using hsd⟩)
        · exact Or.inl (Or.inl ⟨by omega, by simpa [h] using hsd⟩)
    | inr i =>
      simp only [reducedCaterpillar, Sum.inr_ne_inl, iff_false, not_or, not_and]
      have hi : i.1.1 < b.length := i.1.2
      constructor <;> (intro h; omega)
  rw [hset, Finset.card_singleton]

private lemma udeg_reducedCaterpillar_leaf (b : List Bool) (x : {i : Fin b.length // b[i] = true}) :
    (reducedCaterpillar b).udeg (Sum.inr x) = 1 := by
  unfold udeg
  have hset : Finset.univ.filter (fun y : RedCatV b =>
      (reducedCaterpillar b).Adj y (Sum.inr x) ∨ (reducedCaterpillar b).Adj (Sum.inr x) y) =
      {Sum.inl ⟨x.1.1 + 1, by have := x.1.2; omega⟩} := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    cases y with
    | inl c =>
      simp only [reducedCaterpillar, Sum.inl.injEq, Fin.ext_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        cases hsd : spineDir b x.1.1
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
    | inr j => simp [reducedCaterpillar]
  rw [hset, Finset.card_singleton]

private lemma udeg_reducedCaterpillar_int (b : List Bool) (i : Fin b.length) :
    (reducedCaterpillar b).udeg (Sum.inl ⟨i.1 + 1, by have := i.2; omega⟩) =
      if b[i] = true then 3 else 2 := by
  unfold udeg
  have hi_lt : i.1 < b.length := i.2
  let prevV : RedCatV b := Sum.inl ⟨i.1, by omega⟩
  let nextV : RedCatV b := Sum.inl ⟨i.1 + 2, by omega⟩
  have hpn : prevV ≠ nextV := by
    intro h; simp only [prevV, nextV, Sum.inl.injEq, Fin.mk.injEq] at h; omega
  by_cases hbi : b[i] = true
  · simp only [hbi, ↓reduceIte]
    let lfV : RedCatV b := Sum.inr ⟨i, hbi⟩
    have hset : Finset.univ.filter (fun y : RedCatV b =>
        (reducedCaterpillar b).Adj y (Sum.inl ⟨i.1 + 1, by omega⟩) ∨
        (reducedCaterpillar b).Adj (Sum.inl ⟨i.1 + 1, by omega⟩) y) =
        {lfV, prevV, nextV} := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      cases y with
      | inl c =>
        simp only [reducedCaterpillar, lfV, prevV, nextV, Sum.inl_ne_inr, false_or,
          Sum.inl.injEq, Fin.ext_iff]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> omega
        · rintro (h | h)
          · cases hsd : spineDir b i.1
            · exact Or.inr (Or.inr ⟨by omega, by simpa [h] using hsd⟩)
            · exact Or.inl (Or.inl ⟨by omega, by simpa [h] using hsd⟩)
          · cases hsd : spineDir b (i.1 + 1)
            · exact Or.inl (Or.inr ⟨by omega, rfl⟩)
            · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      | inr j =>
        simp only [reducedCaterpillar, lfV, prevV, nextV, Sum.inr_ne_inl, or_false,
          Sum.inr.injEq, Subtype.ext_iff, Fin.ext_iff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
        · intro h
          cases hsd : spineDir b j.1.1
          · exact Or.inl ⟨by omega, rfl⟩
          · exact Or.inr ⟨by omega, rfl⟩
    have hnot : lfV ∉ ({prevV, nextV} : Finset (RedCatV b)) := by
      intro hm; simp only [mem_insert, mem_singleton, lfV, prevV, nextV] at hm
      rcases hm with h0 | h0 <;> exact Sum.inr_ne_inl h0
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_pair hpn]
  · simp only [Bool.eq_false_iff.mpr hbi, Bool.false_eq_true, ↓reduceIte]
    have hset : Finset.univ.filter (fun y : RedCatV b =>
        (reducedCaterpillar b).Adj y (Sum.inl ⟨i.1 + 1, by omega⟩) ∨
        (reducedCaterpillar b).Adj (Sum.inl ⟨i.1 + 1, by omega⟩) y) =
        {prevV, nextV} := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      cases y with
      | inl c =>
        simp only [reducedCaterpillar, prevV, nextV, Sum.inl.injEq, Fin.ext_iff]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> omega
        · rintro (h | h)
          · cases hsd : spineDir b i.1
            · exact Or.inr (Or.inr ⟨by omega, by simpa [h] using hsd⟩)
            · exact Or.inl (Or.inl ⟨by omega, by simpa [h] using hsd⟩)
          · cases hsd : spineDir b (i.1 + 1)
            · exact Or.inl (Or.inr ⟨by omega, rfl⟩)
            · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      | inr j =>
        simp only [reducedCaterpillar, prevV, nextV, Sum.inr_ne_inl, or_self,
          iff_false, not_or, not_and]
        constructor <;> (intro h _; have hj : j.1 = i := Fin.ext (by omega); exact hbi (hj ▸ j.2))
    rw [hset, Finset.card_pair hpn]

/-- **HMNTW (2025/2026) Core Entropy Theorem**: Every reduced caterpillar `reducedCaterpillar b`
is TAS. -/
theorem reducedCaterpillar_isTAS (b : List Bool) : (reducedCaterpillar b).IsTAS := by
  rw [isTAS_iff_homCount_le]
  intro W _ _ _ G _ hG
  let D := reducedCaterpillar b
  let k := b.length
  by_cases hne : (D.homFinset G).Nonempty
  · let μ := ProbDist.uniform hne
    have hμ_supp : ∀ f ∉ D.homFinset G, μ.p f = 0 := fun f hf => by
      dsimp [μ, ProbDist.uniform]; simp [hf]
    have hent : μ.ent = forestEntVal μ D id :=
      ent_uniform_hom_forest D (reducedCaterpillar_isForest b) G hne
    have hent_log : μ.ent = Real.log (D.homCount G : ℝ) := by
      rw [ProbDist.ent_uniform]; rfl
    let sE : Fin (k + 1) → ℝ := fun j =>
      eEnt μ (Sum.inl ⟨j.1, by omega⟩) (Sum.inl ⟨j.1 + 1, by omega⟩)
    let lE : {i : Fin k // b[i] = true} → ℝ := fun x =>
      eEnt μ (Sum.inl ⟨x.1.1 + 1, by have := x.1.2; omega⟩) (Sum.inr x)
    have harc_sum : ∑ e ∈ D.arcFinset, eEnt μ e.1 e.2 =
        (∑ j : Fin (k + 1), sE j) + ∑ x : {i : Fin k // b[i] = true}, lE x := by
      rw [arcFinset_reducedCaterpillar_eq b, Finset.sum_union (disjoint_spArc_lfArc b),
        Finset.sum_map, Finset.sum_map]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Function.Embedding.coeFn_mk, spArc, sE]
        split_ifs
        · rfl
        · exact eEnt_comm μ _ _
      · refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [Function.Embedding.coeFn_mk, lfArc, lE]
        split_ifs
        · rfl
        · exact eEnt_comm μ _ _
    have hv_sum : ∑ v : RedCatV b, ((D.udeg v : ℝ) - 1) * vEnt μ v =
        ∑ i : Fin k, (if b[i] = true then (2 : ℝ) else 1) *
          vEnt μ (Sum.inl ⟨i.1 + 1, by have := i.2; omega⟩) := by
      rw [Fintype.sum_sum_type]
      have hleaves : ∑ x : {i : Fin k // b[i] = true},
          ((D.udeg (Sum.inr x) : ℝ) - 1) * vEnt μ (Sum.inr x) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [udeg_reducedCaterpillar_leaf b x]; simp
      rw [hleaves, add_zero, Fin.sum_univ_succ]
      have h0 : ((D.udeg (Sum.inl (0 : Fin (k + 2))) : ℝ) - 1) * vEnt μ (Sum.inl 0) = 0 := by
        have h := udeg_reducedCaterpillar_zero b; rw [show (0 : Fin (k + 2)) = ⟨0, by omega⟩ from rfl]
        change ((D.udeg (Sum.inl ⟨0, by omega⟩) : ℝ) - 1) * _ = 0
        rw [h]; simp
      rw [h0, zero_add, Fin.sum_univ_castSucc]
      have htail0 : ((D.udeg (Sum.inl (Fin.last (k + 1))) : ℝ) - 1) *
          vEnt μ (Sum.inl (Fin.last (k + 1))) = 0 := by
        have h := udeg_reducedCaterpillar_last b
        have heq : (Fin.last (k + 1) : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext rfl
        rw [heq]; change ((D.udeg (Sum.inl ⟨k + 1, by omega⟩) : ℝ) - 1) * _ = 0
        rw [h]; simp
      simp only [Fin.succ_last]
      rw [htail0, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_eq : (i.castSucc.succ : Fin (k + 2)) = ⟨i.1 + 1, by have := i.2; omega⟩ := Fin.ext rfl
      rw [hi_eq, udeg_reducedCaterpillar_int b i]
      split_ifs <;> norm_num
    have hlocal : ∀ i : Fin k,
        (1 / 2 : ℝ) * sE ⟨i.1, by have := i.2; omega⟩ +
        (1 / 2 : ℝ) * sE ⟨i.1 + 1, by have := i.2; omega⟩ +
        (if hi : b[i] = true then lE ⟨i, hi⟩ else 0) -
        (if b[i] = true then (2 : ℝ) else 1) * vEnt μ (Sum.inl ⟨i.1 + 1, by have := i.2; omega⟩) ≤
        (if b[i] = true then (2 : ℝ) else 1) * (Real.log (Fintype.card W : ℝ) - Real.log 2) := by
      intro i
      have hi_lt : i.1 < b.length := i.2
      let h : RedCatV b := Sum.inl ⟨i.1 + 1, by omega⟩
      let u : RedCatV b := Sum.inl ⟨i.1, by omega⟩
      let w : RedCatV b := Sum.inl ⟨i.1 + 2, by omega⟩
      have hdir_next : spineDir b (i.1 + 1) = xor (spineDir b i.1) b[i] := by
        dsimp [spineDir]; simp only [hi_lt, ↓reduceDIte]
      by_cases hi : b[i] = true
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        let lf : RedCatV b := Sum.inr ⟨i, hi⟩
        cases hsd : spineDir b i.1
        · have hsd1 : spineDir b (i.1 + 1) = true := by rw [hdir_next, hsd, hi]; rfl
          have h_lf : D.Adj lf h := ⟨rfl, hsd⟩
          have h_u : D.Adj h u := Or.inr ⟨rfl, hsd⟩
          have h_w : D.Adj h w := Or.inl ⟨rfl, hsd1⟩
          have b1 := eEnt_pair_le hG.isOriented hμ_supp h_lf h_u
          have b2 := eEnt_pair_le hG.isOriented hμ_supp h_lf h_w
          rw [eEnt_comm μ lf h, eEnt_comm μ h u] at b1
          rw [eEnt_comm μ lf h] at b2
          change (1 / 2 : ℝ) * eEnt μ u h + (1 / 2 : ℝ) * eEnt μ h w + eEnt μ h lf - 2 * vEnt μ h ≤ _
          linarith
        · have hsd1 : spineDir b (i.1 + 1) = false := by rw [hdir_next, hsd, hi]; rfl
          have h_lf : D.Adj h lf := ⟨rfl, hsd⟩
          have h_u : D.Adj u h := Or.inl ⟨rfl, hsd⟩
          have h_w : D.Adj w h := Or.inr ⟨rfl, hsd1⟩
          have b1 := eEnt_pair_le hG.isOriented hμ_supp h_u h_lf
          have b2 := eEnt_pair_le hG.isOriented hμ_supp h_w h_lf
          rw [eEnt_comm μ w h] at b2
          change (1 / 2 : ℝ) * eEnt μ u h + (1 / 2 : ℝ) * eEnt μ h w + eEnt μ h lf - 2 * vEnt μ h ≤ _
          linarith
      · have hbf : b[i] = false := Bool.eq_false_iff.mpr hi
        simp only [hbf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, add_zero, one_mul]
        cases hsd : spineDir b i.1
        · have hsd1 : spineDir b (i.1 + 1) = false := by rw [hdir_next, hsd, hbf]; rfl
          have h_w : D.Adj w h := Or.inr ⟨rfl, hsd1⟩
          have h_u : D.Adj h u := Or.inr ⟨rfl, hsd⟩
          have b1 := eEnt_pair_le hG.isOriented hμ_supp h_w h_u
          rw [eEnt_comm μ w h, eEnt_comm μ h u] at b1
          change (1 / 2 : ℝ) * eEnt μ u h + (1 / 2 : ℝ) * eEnt μ h w - vEnt μ h ≤ _
          linarith
        · have hsd1 : spineDir b (i.1 + 1) = true := by rw [hdir_next, hsd, hbf]; rfl
          have h_u : D.Adj u h := Or.inl ⟨rfl, hsd⟩
          have h_w : D.Adj h w := Or.inl ⟨rfl, hsd1⟩
          have b1 := eEnt_pair_le hG.isOriented hμ_supp h_u h_w
          change (1 / 2 : ℝ) * eEnt μ u h + (1 / 2 : ℝ) * eEnt μ h w - vEnt μ h ≤ _
          linarith
    have hend0 : sE ⟨0, by omega⟩ ≤ 2 * Real.log (Fintype.card W : ℝ) - Real.log 2 := by
      have hadj : D.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) := Or.inl ⟨rfl, rfl⟩
      exact eEnt_arc_le hG hμ_supp hadj
    have hendk : sE ⟨k, by omega⟩ ≤ 2 * Real.log (Fintype.card W : ℝ) - Real.log 2 := by
      cases hsd : spineDir b k
      · have hadj : D.Adj (Sum.inl ⟨k + 1, by omega⟩) (Sum.inl ⟨k, by omega⟩) := Or.inr ⟨rfl, hsd⟩
        have := eEnt_arc_le hG hμ_supp hadj
        rwa [eEnt_comm] at this
      · have hadj : D.Adj (Sum.inl ⟨k, by omega⟩) (Sum.inl ⟨k + 1, by omega⟩) := Or.inl ⟨rfl, hsd⟩
        exact eEnt_arc_le hG hμ_supp hadj
    have hsp_split : ∑ j : Fin (k + 1), sE j =
        (1 / 2 : ℝ) * sE ⟨0, by omega⟩ + (1 / 2 : ℝ) * sE ⟨k, by omega⟩ +
        ∑ i : Fin k, ((1 / 2 : ℝ) * sE ⟨i.1, by have := i.2; omega⟩ +
          (1 / 2 : ℝ) * sE ⟨i.1 + 1, by have := i.2; omega⟩) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : (∑ i : Fin k, sE ⟨i.1, by have := i.2; omega⟩) + sE ⟨k, by omega⟩ =
          ∑ j : Fin (k + 1), sE j := by
        rw [Fin.sum_univ_castSucc]; rfl
      have h2 : sE ⟨0, by omega⟩ + ∑ i : Fin k, sE ⟨i.1 + 1, by have := i.2; omega⟩ =
          ∑ j : Fin (k + 1), sE j := by
        rw [Fin.sum_univ_succ]; rfl
      linarith
    have hleaf_sum : ∑ x : {i : Fin k // b[i] = true}, lE x =
        ∑ i : Fin k, if hi : b[i] = true then lE ⟨i, hi⟩ else 0 := by
      have hfilt : (∑ i : Fin k, if hi : b[i] = true then lE ⟨i, hi⟩ else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => b[i] = true),
            if hi : b[i] = true then lE ⟨i, hi⟩ else 0 := by
        symm
        refine Finset.sum_filter_of_ne fun i _ hne => ?_
        by_contra hnot; exact hne (by simp [hnot])
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      · intro a _ c _ h; exact Subtype.ext h
      · intro i hi; exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro x _; simp [x.2]
    have hcard_leaves : (∑ i : Fin k, if b[i] = true then (2 : ℝ) else 1) =
        (k : ℝ) + (Fintype.card {i : Fin k // b[i] = true} : ℝ) := by
      have hpt : ∀ i : Fin k, (if b[i] = true then (2 : ℝ) else 1) =
          1 + if b[i] = true then (1 : ℝ) else 0 := fun i => by split_ifs <;> norm_num
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_boole]
      congr 1
      norm_cast
      rw [Fintype.card_subtype]
    have hlog_bound : Real.log (D.homCount G : ℝ) ≤
        (Fintype.card (RedCatV b) : ℝ) * Real.log (Fintype.card W : ℝ) -
        (D.arcCount : ℝ) * Real.log 2 := by
      rw [← hent_log, hent]; unfold forestEntVal; simp only [id_eq]; rw [harc_sum, hv_sum, hsp_split, hleaf_sum]
      have hsum_loc := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hlocal i
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hcard_leaves] at hsum_loc
      have hcardV : (Fintype.card (RedCatV b) : ℝ) =
          (k : ℝ) + 2 + (Fintype.card {i : Fin k // b[i] = true} : ℝ) := by
        simp [RedCatV, Fintype.card_sum, Fintype.card_fin, k]
      have harcC : (D.arcCount : ℝ) =
          (k : ℝ) + 1 + (Fintype.card {i : Fin k // b[i] = true} : ℝ) := by
        exact_mod_cast arcCount_reducedCaterpillar b
      rw [hcardV, harcC]
      linarith
    have hpos_W : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpos_hom : (0 : ℝ) < (D.homCount G : ℝ) := Nat.cast_pos.mpr hne.card_pos
    rw [← Real.exp_log hpos_hom]
    have hrhs : (1 / 2 : ℝ) ^ D.arcCount * (Fintype.card W : ℝ) ^ Fintype.card (RedCatV b) =
        Real.exp ((Fintype.card (RedCatV b) : ℝ) * Real.log (Fintype.card W : ℝ) -
          (D.arcCount : ℝ) * Real.log 2) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hpos_W, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow, div_eq_mul_inv]
      ring
    rw [hrhs]
    exact Real.exp_le_exp.mpr hlog_bound
  · have h0 : D.homCount G = 0 := by
      unfold homCount; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [h0, Nat.cast_zero]
    positivity

end ReducedCaterpillar

/-! ### Directed Paths `P_k` (Sah–Sawhney–Zhao / Dong–Ślusarczyk) -/

section DirectedPath

/-- The directed path `P_k` on `Fin (k + 1)` with arcs `0 → 1 → ... → k`. -/
def dirPath (k : ℕ) : Digraph (Fin (k + 1)) where
  Adj i j := j.1 = i.1 + 1
  loopless := fun i h => by omega

instance (k : ℕ) : DecidableRel (dirPath k).Adj := by
  intro i j; dsimp [dirPath]; infer_instance

lemma arcCount_dirPath (k : ℕ) : (dirPath k).arcCount = k := by
  unfold arcCount
  let e : Fin k ↪ Fin (k + 1) × Fin (k + 1) :=
    ⟨fun i => (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), fun a b h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h; exact Fin.ext h.1⟩
  have hEq : (dirPath k).arcFinset = Finset.univ.map e := by
    ext ⟨a, b⟩
    rw [mem_arcFinset, mem_map]
    simp only [mem_univ, true_and]
    change b.1 = a.1 + 1 ↔ ∃ i : Fin k, e i = (a, b)
    constructor
    · intro h
      have ha : a.1 < k := by have := b.2; omega
      exact ⟨⟨a.1, ha⟩, Prod.ext (Fin.ext rfl) (Fin.ext h.symm)⟩
    · rintro ⟨i, h⟩
      have h1 : i.1 = a.1 := congrArg (fun p => p.1.1) h
      have h2 : i.1 + 1 = b.1 := congrArg (fun p => p.2.1) h
      omega
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma spineDir_replicate_false (m : ℕ) : ∀ j : ℕ, spineDir (List.replicate m false) j = true := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp [spineDir]
    split_ifs with h
    · simp [ih]
    · exact ih

/-- **Sah–Sawhney–Zhao / Dong–Ślusarczyk**: Every directed path `dirPath k` (`k : ℕ`) is TAS. -/
theorem dirPath_isTAS (k : ℕ) : (dirPath k).IsTAS := by
  cases k with
  | zero =>
    have h0 : (emptyDigraph (Fin 1)).IsTAS := emptyDigraph_isTAS
    rw [isTAS_congr (D₁ := dirPath 0) (D₂ := emptyDigraph (Fin 1))]
    · exact h0
    · intro a b; fin_cases a; fin_cases b; simp [dirPath, emptyDigraph]
  | succ m =>
    let b := List.replicate m false
    have hblen : b.length = m := List.length_replicate
    have hred : (reducedCaterpillar b).IsTAS := reducedCaterpillar_isTAS b
    let e : Fin (m + 2) ≃ RedCatV b :=
      { toFun := fun z => Sum.inl ⟨z.1, by rw [hblen]; exact z.2⟩
        invFun := fun s =>
          match s with
          | Sum.inl z => ⟨z.1, by rw [← hblen]; exact z.2⟩
          | Sum.inr x =>
            False.elim (Bool.noConfusion ((by simp [b] : b[x.1] = false).symm.trans x.2))
        left_inv := fun z => rfl
        right_inv := fun s => by
          cases s with
          | inl z => rfl
          | inr x =>
            exact False.elim (Bool.noConfusion ((by simp [b] : b[x.1] = false).symm.trans x.2)) }
    have hcomap : ((reducedCaterpillar b).comap e).IsTAS :=
      (isTAS_comap_iff (reducedCaterpillar b) e).mpr hred
    rw [isTAS_congr (D₁ := dirPath (m + 1)) (D₂ := (reducedCaterpillar b).comap e)]
    · exact hcomap
    · intro x y
      change y.1 = x.1 + 1 ↔ (reducedCaterpillar b).Adj (e x) (e y)
      dsimp only [e, Equiv.coe_fn_mk, reducedCaterpillar]
      simp [b, spineDir_replicate_false]

end DirectedPath

/-! ### General Caterpillars (HMNTW Theorem 1.4) -/

section GeneralCaterpillar

/-- Vertex type of a general caterpillar with spine `0 - 1 - ... - (s.length + 1)` and `s[i]`
pendant leaves attached to interior spine vertex `i + 1`. -/
abbrev CatV (s : List ℕ) : Type :=
  Fin (s.length + 2) ⊕ (Σ i : Fin s.length, Fin (s[i]))

/-- Undirected simple graph of the caterpillar `caterpillarGraph s`. -/
def caterpillarGraph (s : List ℕ) : SimpleGraph (CatV s) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => b.1 = a.1 + 1 ∨ a.1 = b.1 + 1
    | Sum.inl a, Sum.inr ⟨i, _⟩ => a.1 = i.1 + 1
    | Sum.inr ⟨i, _⟩, Sum.inl b => b.1 = i.1 + 1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (a | ⟨i, t⟩) (b | ⟨j, q⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl a => dsimp at h; rcases h with h | h <;> omega
    | inr _ => exact h⟩

private lemma list_sum_set_add (l : List ℕ) (i : ℕ) (hi : i < l.length) (v : ℕ) (hv : v ≤ l[i]) :
    (l.set i v).sum + (l[i] - v) = l.sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero] at hv ⊢; omega
    | succ j =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ] at hv ⊢
      have := ih j (by simpa using hi) hv
      omega

/-- **HMNTW (2025/2026) Theorem 1.4 (All Caterpillars are TAS)**:
Every caterpillar `caterpillarGraph s` (`s : List ℕ`) admits a TAS orientation. -/
theorem caterpillar_has_tas_orientation :
    ∀ n : ℕ, ∀ (s : List ℕ), s.sum = n →
      ∃ (D : Digraph (CatV s)), ∃ (_ : DecidableRel D.Adj),
        D.IsOrientation (caterpillarGraph s) ∧ D.IsTAS := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hsum
    classical
    by_cases hge2 : ∃ i : Fin s.length, 2 ≤ s[i.1]'i.2
    · obtain ⟨i₀, hi₀⟩ := hge2
      let s' : List ℕ := s.set i₀.1 (s[i₀.1]'i₀.2 - 2)
      have hlen' : s'.length = s.length := List.length_set
      have hget : ∀ (j : ℕ) (hj : j < s.length),
          s'[j]'(by rw [hlen']; exact hj) = if j = i₀.1 then s[i₀.1]'i₀.2 - 2 else s[j]'hj := by
        intro j hj
        by_cases hji : j = i₀.1
        · subst hji; simp [s']
        · simp [s', hji, List.getElem_set_ne (Ne.symm hji)]
      have hsum_lt : s'.sum < n := by
        rw [← hsum]
        have h1 := list_sum_set_add s i₀.1 i₀.2 (s[i₀.1]'i₀.2 - 2) (Nat.sub_le _ _)
        have hsub : s[i₀.1]'i₀.2 - (s[i₀.1]'i₀.2 - 2) = 2 := by omega
        change s'.sum + (s[i₀.1]'i₀.2 - (s[i₀.1]'i₀.2 - 2)) = s.sum at h1
        rw [hsub] at h1
        omega
      obtain ⟨D', _, hD'_ori, hD'_tas⟩ := ih s'.sum hsum_lt s' rfl
      let P0 := emptyDigraph Unit
      have hP0_tas : P0.IsTAS := emptyDigraph_isTAS
      let root' : CatV s' := Sum.inl ⟨i₀.1 + 1, by have := i₀.2; omega⟩
      let G_glued := glueAt (isoPairGadget P0 ()) none D' root'
      have hG_tas : G_glued.IsTAS := isTAS_attachIsoPair hD'_tas root' hP0_tas ()
      let c1 : {o : Option (Unit ⊕ Unit) // o ≠ none} := ⟨some (Sum.inl ()), Option.some_ne_none _⟩
      let c2 : {o : Option (Unit ⊕ Unit) // o ≠ none} := ⟨some (Sum.inr ()), Option.some_ne_none _⟩
      let e : CatV s ≃ CatV s' ⊕ {o : Option (Unit ⊕ Unit) // o ≠ none} :=
        { toFun := fun v =>
            match v with
            | Sum.inl a => Sum.inl (Sum.inl ⟨a.1, by have := a.2; omega⟩)
            | Sum.inr ⟨j, t⟩ =>
              if hj : j.1 = i₀.1 then
                if ht : t.1 < s[i₀.1]'i₀.2 - 2 then
                  Sum.inl (Sum.inr ⟨⟨j.1, by rw [hlen']; exact j.2⟩, ⟨t.1, by
                    have hg : s'[j.1]'(by rw [hlen']; exact j.2) = s[i₀.1]'i₀.2 - 2 := by
                      rw [hget j.1 j.2]; simp only [hj, ↓reduceIte]
                    exact lt_of_lt_of_eq ht hg.symm⟩⟩)
                else if t.1 = s[i₀.1]'i₀.2 - 2 then
                  Sum.inr c1
                else
                  Sum.inr c2
              else
                Sum.inl (Sum.inr ⟨⟨j.1, by rw [hlen']; exact j.2⟩, ⟨t.1, by
                  have hg := hget j.1 j.2; simp only [hj, ↓reduceIte] at hg
                  exact lt_of_lt_of_eq t.2 hg.symm⟩⟩)
          invFun := fun w =>
            match w with
            | Sum.inl (Sum.inl a) => Sum.inl ⟨a.1, by have := a.2; omega⟩
            | Sum.inl (Sum.inr ⟨j', t'⟩) =>
              have hj2 : j'.1 < s.length := by rw [← hlen']; exact j'.2
              Sum.inr ⟨⟨j'.1, hj2⟩, ⟨t'.1, by
                have hlt : t'.1 < s'[j'.1]'(by omega) := t'.2
                have hg := hget j'.1 hj2
                have hlt' : t'.1 < (if j'.1 = i₀.1 then s[i₀.1]'i₀.2 - 2 else s[j'.1]'hj2) := by
                  rw [← hg]; exact hlt
                change t'.1 < s[j'.1]'hj2
                by_cases hji : j'.1 = i₀.1
                · simp only [hji, ↓reduceIte] at hlt'; simp only [hji]; omega
                · simp only [hji, ↓reduceIte] at hlt'; exact hlt'⟩⟩
            | Sum.inr ⟨none, h⟩ => absurd rfl h
            | Sum.inr ⟨some (Sum.inl ()), _⟩ => Sum.inr ⟨i₀, ⟨s[i₀.1]'i₀.2 - 2, by change _ < s[i₀.1]'i₀.2; omega⟩⟩
            | Sum.inr ⟨some (Sum.inr ()), _⟩ => Sum.inr ⟨i₀, ⟨s[i₀.1]'i₀.2 - 1, by change _ < s[i₀.1]'i₀.2; omega⟩⟩
          left_inv := fun v => by
            cases v with
            | inl a => rfl
            | inr p =>
              rcases p with ⟨j, t⟩
              dsimp only
              split_ifs with hj ht hteq
              · rfl
              · have hjeq : j = i₀ := Fin.ext hj
                subst hjeq
                exact congrArg (fun x => Sum.inr (Sigma.mk j x)) (Fin.ext hteq.symm)
              · have hjeq : j = i₀ := Fin.ext hj
                subst hjeq
                have ht2 : t.1 < s[j.1]'j.2 := t.2
                exact congrArg (fun x => Sum.inr (Sigma.mk j x)) (Fin.ext (by dsimp only; omega))
              · rfl
          right_inv := fun w => by
            cases w with
            | inl w' =>
              cases w' with
              | inl a => rfl
              | inr p =>
                rcases p with ⟨j', t'⟩
                dsimp only
                have hj2 : j'.1 < s.length := by rw [← hlen']; exact j'.2
                by_cases hj : j'.1 = i₀.1
                · have hlt : t'.1 < s'[j'.1]'j'.2 := t'.2
                  have hg0 : s'[j'.1]'j'.2 = if j'.1 = i₀.1 then s[i₀.1]'i₀.2 - 2 else s[j'.1]'hj2 :=
                    hget j'.1 hj2
                  have hg : s'[j'.1]'j'.2 = s[i₀.1]'i₀.2 - 2 := by
                    rw [hg0]; simp only [hj, ↓reduceIte]
                  have hlt2 : t'.1 < s[i₀.1]'i₀.2 - 2 := lt_of_lt_of_eq hlt hg
                  simp [hj, hlt2]
                · simp [hj]
            | inr o =>
              rcases o with ⟨o, ho⟩
              cases o with
              | none => exact absurd rfl ho
              | some q => cases q with
                | inl u => cases u; simp [c1]
                | inr u =>
                  cases u
                  have hnot1 : ¬ (s[i₀.1]'i₀.2 - 1 < s[i₀.1]'i₀.2 - 2) := by omega
                  have hnot2 : ¬ (s[i₀.1]'i₀.2 - 1 = s[i₀.1]'i₀.2 - 2) := by omega
                  simp [c2, hnot1, hnot2] }
      let D := G_glued.comap e
      refine ⟨D, inferInstance, ?_, (isTAS_comap_iff G_glued e).mpr hG_tas⟩
      have hreg : ∀ v : CatV s,
          (∃ a : Fin (s.length + 2), v = Sum.inl a ∧ e v = Sum.inl (Sum.inl ⟨a.1, by have := a.2; omega⟩)) ∨
          (∃ (j : Fin s.length) (t : Fin (s[j])) (t' : Fin (s'[j.1]'(by rw [hlen']; exact j.2))),
            v = Sum.inr ⟨j, t⟩ ∧ e v = Sum.inl (Sum.inr ⟨⟨j.1, by rw [hlen']; exact j.2⟩, t'⟩)) ∨
          (∃ t : Fin (s[i₀]), v = Sum.inr ⟨i₀, t⟩ ∧ (e v = Sum.inr c1 ∨ e v = Sum.inr c2)) := by
        intro v
        cases v with
        | inl a => exact Or.inl ⟨a, rfl, rfl⟩
        | inr p =>
          rcases p with ⟨j, t⟩
          by_cases hj : j.1 = i₀.1
          · have hjeq : j = i₀ := Fin.ext hj
            subst hjeq
            by_cases ht : t.1 < s[j.1]'j.2 - 2
            · refine Or.inr (Or.inl ⟨j, t, ⟨t.1, by
                have hg := hget j.1 j.2; simp only [ite_true] at hg; exact lt_of_lt_of_eq ht hg.symm⟩, rfl, ?_⟩)
              simp [e, ht]
            · refine Or.inr (Or.inr ⟨t, rfl, ?_⟩)
              by_cases hteq : t.1 = s[j.1]'j.2 - 2
              · left; simp [e, hteq]
              · right; simp [e, ht, hteq]
          · refine Or.inr (Or.inl ⟨j, t, ⟨t.1, by
              have hg := hget j.1 j.2; simp only [hj, ↓reduceIte] at hg; exact lt_of_lt_of_eq t.2 hg.symm⟩, rfl, ?_⟩)
            simp [e, hj]
      constructor
      · intro x y hxy hyx
        change G_glued.Adj (e x) (e y) at hxy
        change G_glued.Adj (e y) (e x) at hyx
        rcases hreg x with ⟨a, rfl, hex⟩ | ⟨j1, t1, t1', rfl, hex⟩ | ⟨t1, rfl, hex | hex⟩ <;>
        rcases hreg y with ⟨b, rfl, hey⟩ | ⟨j2, t2, t2', rfl, hey⟩ | ⟨t2, rfl, hey | hey⟩ <;>
        (rw [hex, hey] at hxy hyx; simp only [G_glued, glueAt, isoPairGadget, c1, c2, P0, emptyDigraph] at hxy hyx)
        all_goals try exact hD'_ori.1 _ _ hxy hyx
        all_goals try exact False.elim hxy.2
        all_goals exact False.elim hyx.2
      · intro x y
        change (caterpillarGraph s).Adj x y ↔ G_glued.Adj (e x) (e y) ∨ G_glued.Adj (e y) (e x)
        rcases hreg x with ⟨a, rfl, hex⟩ | ⟨j1, t1, t1', rfl, hex⟩ | ⟨t1, rfl, hex | hex⟩ <;>
        rcases hreg y with ⟨b, rfl, hey⟩ | ⟨j2, t2, t2', rfl, hey⟩ | ⟨t2, rfl, hey | hey⟩ <;>
        (rw [hex, hey]; simp only [G_glued, glueAt, isoPairGadget, c1, c2, P0, emptyDigraph, root'])
        · exact hD'_ori.2 (Sum.inl ⟨a.1, by have := a.2; omega⟩) (Sum.inl ⟨b.1, by have := b.2; omega⟩)
        · exact hD'_ori.2 (Sum.inl ⟨a.1, by have := a.2; omega⟩) (Sum.inr ⟨⟨j2.1, by rw [hlen']; exact j2.2⟩, t2'⟩)
        · simp [caterpillarGraph, Fin.ext_iff]
        · simp [caterpillarGraph, Fin.ext_iff]
        · exact hD'_ori.2 (Sum.inr ⟨⟨j1.1, by rw [hlen']; exact j1.2⟩, t1'⟩) (Sum.inl ⟨b.1, by have := b.2; omega⟩)
        · exact hD'_ori.2 (Sum.inr ⟨⟨j1.1, by rw [hlen']; exact j1.2⟩, t1'⟩) (Sum.inr ⟨⟨j2.1, by rw [hlen']; exact j2.2⟩, t2'⟩)
        · simp [caterpillarGraph]
        · simp [caterpillarGraph]
        · simp [caterpillarGraph, Fin.ext_iff]
        · simp [caterpillarGraph]
        · simp [caterpillarGraph]
        · simp [caterpillarGraph]
        · simp [caterpillarGraph, Fin.ext_iff]
        · simp [caterpillarGraph]
        · simp [caterpillarGraph]
        · simp [caterpillarGraph]
    · have hle1 : ∀ (i : ℕ) (hi : i < s.length), s[i]'hi ≤ 1 := by
        intro i hi; by_contra h; exact hge2 ⟨⟨i, hi⟩, by dsimp; omega⟩
      let b : List Bool := s.map (fun m => decide (m = 1))
      have hblen : b.length = s.length := List.length_map _
      have hb_get : ∀ (i : ℕ) (hi : i < s.length), b[i]'(by rw [hblen]; exact hi) = decide (s[i]'hi = 1) := by
        intro i hi; simp [b]
      have hred_tas : (reducedCaterpillar b).IsTAS := reducedCaterpillar_isTAS b
      let e : CatV s ≃ RedCatV b :=
        { toFun := fun v =>
            match v with
            | Sum.inl a => Sum.inl ⟨a.1, by have := a.2; omega⟩
            | Sum.inr ⟨i, t⟩ =>
              Sum.inr ⟨⟨i.1, by rw [hblen]; exact i.2⟩, by
                have h1 : s[i.1]'i.2 = 1 := by have := hle1 i.1 i.2; have := t.2; change t.1 < s[i.1]'i.2 at this; omega
                change b[i.1]'(by rw [hblen]; exact i.2) = true
                rw [hb_get i.1 i.2, h1]; rfl⟩
          invFun := fun w =>
            match w with
            | Sum.inl a => Sum.inl ⟨a.1, by have := a.2; omega⟩
            | Sum.inr ⟨i, hi⟩ =>
              have hi2 : i.1 < s.length := by rw [← hblen]; exact i.2
              Sum.inr ⟨⟨i.1, hi2⟩, ⟨0, by
                change 0 < s[i.1]'hi2
                have hg : true = decide (s[i.1]'hi2 = 1) := hi.symm.trans (hb_get i.1 hi2)
                have h1 : s[i.1]'hi2 = 1 := of_decide_eq_true hg.symm
                omega⟩⟩
          left_inv := fun v => by
            cases v with
            | inl a => rfl
            | inr p =>
              rcases p with ⟨i, t⟩
              have ht2 : t.1 < s[i.1]'i.2 := t.2
              have h1 : s[i.1]'i.2 ≤ 1 := hle1 i.1 i.2
              have ht0 : t.1 = 0 := by omega
              simp [Fin.ext_iff, ht0]
          right_inv := fun w => by
            cases w with
            | inl a => rfl
            | inr p => rfl }
      let D := (reducedCaterpillar b).comap e
      refine ⟨D, inferInstance, ?_, (isTAS_comap_iff (reducedCaterpillar b) e).mpr hred_tas⟩
      constructor
      · intro x y hxy hyx
        exact reducedCaterpillar_isOriented b (e x) (e y) hxy hyx
      · intro x y
        change (caterpillarGraph s).Adj x y ↔
          (reducedCaterpillar b).Adj (e x) (e y) ∨ (reducedCaterpillar b).Adj (e y) (e x)
        cases x with
        | inl a => cases y with
          | inl c =>
            dsimp only [caterpillarGraph, e, Equiv.coe_fn_mk, reducedCaterpillar]
            constructor
            · rintro (h | h)
              · cases hsd : spineDir b a.1
                · exact Or.inr (Or.inr ⟨h, rfl⟩)
                · exact Or.inl (Or.inl ⟨h, rfl⟩)
              · cases hsd : spineDir b c.1
                · exact Or.inl (Or.inr ⟨h, rfl⟩)
                · exact Or.inr (Or.inl ⟨h, rfl⟩)
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
              · exact Or.inl h
              · exact Or.inr h
              · exact Or.inr h
              · exact Or.inl h
          | inr p =>
            rcases p with ⟨i, t⟩
            dsimp only [caterpillarGraph, e, Equiv.coe_fn_mk, reducedCaterpillar]
            constructor
            · intro h
              cases hsd : spineDir b i.1
              · exact Or.inr ⟨h, rfl⟩
              · exact Or.inl ⟨h, rfl⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        | inr p =>
          rcases p with ⟨i, t⟩
          cases y with
          | inl c =>
            dsimp only [caterpillarGraph, e, Equiv.coe_fn_mk, reducedCaterpillar]
            constructor
            · intro h
              cases hsd : spineDir b i.1
              · exact Or.inl ⟨h, rfl⟩
              · exact Or.inr ⟨h, rfl⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          | inr q => simp [caterpillarGraph, e, reducedCaterpillar]

end GeneralCaterpillar

end Digraph
end TasTrees
