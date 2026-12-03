import TasTrees.Basic

/-!
# Elementary TAS Digraphs, Isomorphic Pair Attachment, and Balanced Stars

This module proves:
- `emptyDigraph` (`P_0`) and `singleArc` (`P_1`) are TAS,
- `homCount_pair_le` (Chen–Clemen–Noel Lemma 2.9 / He–Mani–Nie–Tung–Wei Prop. 5.2):
  attaching two copies of `(F, r)` to `u ∈ H` with opposite arc directions multiplies
  `homCount` by at most `(1/4) * homCount(F, G)^2`,
- `stronglyTAS_glue`: gluing a strongly-TAS digraph `(D₁, r₁)` onto `(D₂, r₂)` preserves
  `IsStronglyTASAt` (and gluing onto a TAS digraph preserves `IsTAS`),
- `P12_isTAS` (Zhao–Zhou / CCN Prop. 2.5),
- `P13_isTAS` (CCN Prop. 2.10),
- `P2_union_P11Snk_isTAS` and `P2_union_P11Src_isTAS` (CCN Prop. 2.11),
- `starDigraph_balanced_isStronglyTASAt` and `starDigraph_isTAS_of_diff_le_one`
  (Fox–Himwich–Mani–Zhou Theorem 1.11).
-/

open Finset BigOperators

namespace TasTrees
namespace Digraph

variable {V W : Type*}

/-- Elementary AM-GM helper: `4 a b ≤ (a + b)^2`. -/
lemma four_mul_le_sq_add (a b : ℝ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- The edgeless digraph on `V`. -/
def emptyDigraph (V : Type*) : Digraph V where
  Adj _ _ := False
  loopless _ h := h

instance (V : Type*) : DecidableRel (emptyDigraph V).Adj := fun _ _ => isFalse id

lemma arcCount_emptyDigraph [Fintype V] : (emptyDigraph V).arcCount = 0 := by
  unfold arcCount arcFinset
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _; exact id

lemma emptyDigraph_isStronglyTASAt [Fintype V] [DecidableEq V] (v : V) :
    (emptyDigraph V).IsStronglyTASAt v := by
  intro W _ _ _ G _ _ t
  rw [arcCount_emptyDigraph, pow_zero, one_mul]
  unfold homCountPin homFinset
  have hsub : (Finset.univ.filter (fun f : V → W =>
      ∀ u w, (emptyDigraph V).Adj u w → G.Adj (f u) (f w))).filter (fun f => f v = t) ⊆
      Finset.univ.filter (fun f : V → W => f v = t) :=
    fun f hf => by simp only [mem_filter, mem_univ, true_and] at hf ⊢; exact hf.2
  have hcard : (Finset.univ.filter (fun f : V → W => f v = t)).card =
      Fintype.card W ^ (Fintype.card V - 1) := by
    let e : {x : V // x ≠ v} → V := Subtype.val
    have hbij : (Finset.univ.filter (fun f : V → W => f v = t)).card =
        Fintype.card ({x : V // x ≠ v} → W) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f _ => fun x : {x : V // x ≠ v} => f x.1) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro f₁ hf₁ f₂ hf₂ h
        simp only [mem_filter, mem_univ, true_and] at hf₁ hf₂
        funext x
        by_cases hx : x = v
        · rw [hx, hf₁, hf₂]
        · exact congrFun h ⟨x, hx⟩
      · intro g _
        refine ⟨fun x => if hx : x = v then t else g ⟨x, hx⟩, ?_, ?_⟩
        · simp
        · funext ⟨x, hx⟩; simp [hx]
    rw [hbij, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact_mod_cast hle

lemma emptyDigraph_isTAS [Fintype V] [DecidableEq V] [Nonempty V] :
    (emptyDigraph V).IsTAS :=
  IsStronglyTASAt.isTAS (emptyDigraph_isStronglyTASAt (Classical.arbitrary V))

/-- The single directed arc `0 → 1` on `Fin 2`. -/
def singleArc : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1
  loopless v h := by rcases h with ⟨rfl, h1⟩; exact absurd h1 (by decide)

instance : DecidableRel singleArc.Adj := fun u v =>
  inferInstanceAs (Decidable (u = 0 ∧ v = 1))

lemma arcCount_singleArc : singleArc.arcCount = 1 := by decide

lemma homCount_singleArc_eq_arcCount [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] :
    singleArc.homCount G = G.arcCount := by
  unfold homCount arcCount
  refine Finset.card_bij (fun f _ => (f 0, f 1)) ?_ ?_ ?_
  · intro f hf
    rw [mem_homFinset] at hf
    rw [mem_arcFinset]
    exact hf 0 1 ⟨rfl, rfl⟩
  · intro f₁ _ f₂ _ h
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro p hp
    rw [mem_arcFinset] at hp
    refine ⟨fun i => if i = 0 then p.1 else p.2, ?_, by simp⟩
    rw [mem_homFinset]
    intro u v huv
    rcases huv with ⟨rfl, rfl⟩
    simpa using hp

lemma two_mul_arcCount_le_sq [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsOriented) :
    2 * G.arcCount ≤ Fintype.card W * Fintype.card W := by
  have hdisj : Disjoint G.arcFinset G.reverse.arcFinset := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_arcFinset] at hp₁ hp₂
    exact hG p.1 p.2 hp₁ hp₂
  have hle : (G.arcFinset ∪ G.reverse.arcFinset).card ≤ (Finset.univ : Finset (W × W)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_prod] at hle
  change G.arcCount + G.reverse.arcCount ≤ Fintype.card W * Fintype.card W at hle
  rw [arcCount_reverse] at hle
  omega

lemma singleArc_isTAS : singleArc.IsTAS := by
  rw [isTAS_iff_homCount_le]
  intro W _ _ _ G _ hG
  rw [homCount_singleArc_eq_arcCount, arcCount_singleArc, Fintype.card_fin]
  have h := two_mul_arcCount_le_sq G hG.isOriented
  have hR : (2 : ℝ) * (G.arcCount : ℝ) ≤ (Fintype.card W : ℝ) * (Fintype.card W : ℝ) := by
    exact_mod_cast h
  linarith [pow_two (Fintype.card W : ℝ)]

/-- Tournament out-degree + in-degree bound: `d⁺(t) + d⁻(t) ≤ |W|`. -/
lemma outDeg_add_inDeg_le [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsOriented) (t : W) :
    (Finset.univ.filter (fun x => G.Adj t x)).card +
    (Finset.univ.filter (fun x => G.Adj x t)).card ≤ Fintype.card W := by
  have hdisj : Disjoint (Finset.univ.filter (fun x => G.Adj t x))
      (Finset.univ.filter (fun x => G.Adj x t)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
    exact hG t x hx₁ hx₂
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

/-- Gluing `(D₁, r₁)` onto `D₂` at vertex `u ∈ V₂`: vertices are `V₂ ⊕ {x : V₁ // x ≠ r₁}`
with `r₁` identified with `u`. -/
def glueAt {V₁ V₂ : Type*} [DecidableEq V₁]
    (D₁ : Digraph V₁) (r₁ : V₁) (D₂ : Digraph V₂) (u : V₂) :
    Digraph (V₂ ⊕ {x : V₁ // x ≠ r₁}) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y => D₂.Adj x y
    | Sum.inl x, Sum.inr y => x = u ∧ D₁.Adj r₁ y.1
    | Sum.inr x, Sum.inl y => y = u ∧ D₁.Adj x.1 r₁
    | Sum.inr x, Sum.inr y => D₁.Adj x.1 y.1
  loopless a := by
    cases a with
    | inl x => exact D₂.loopless x
    | inr x => exact D₁.loopless x.1

instance instDecidableRelGlueAt {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (r₁ : V₁)
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] (u : V₂) :
    DecidableRel (glueAt D₁ r₁ D₂ u).Adj := fun a b => by
  cases a <;> cases b <;> dsimp [glueAt] <;> infer_instance

lemma arcCount_glueAt {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (r₁ : V₁)
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] (u : V₂) :
    (glueAt D₁ r₁ D₂ u).arcCount = D₂.arcCount + D₁.arcCount := by
  let ι : V₁ → V₂ ⊕ {x : V₁ // x ≠ r₁} :=
    fun x => if hx : x = r₁ then Sum.inl u else Sum.inr ⟨x, hx⟩
  have hι_inj : Function.Injective ι := by
    intro x y h
    by_cases hx : x = r₁ <;> by_cases hy : y = r₁
    · exact hx.trans hy.symm
    · simp [ι, hx, hy] at h
    · simp [ι, hx, hy] at h
    · simp [ι, hx, hy] at h; exact h
  let emb₂ : (V₂ × V₂) ↪ ((V₂ ⊕ {x : V₁ // x ≠ r₁}) × (V₂ ⊕ {x : V₁ // x ≠ r₁})) :=
    ⟨fun p => (Sum.inl p.1, Sum.inl p.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2⟩
  let emb₁ : (V₁ × V₁) ↪ ((V₂ ⊕ {x : V₁ // x ≠ r₁}) × (V₂ ⊕ {x : V₁ // x ≠ r₁})) :=
    ⟨fun p => (ι p.1, ι p.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext (hι_inj h.1) (hι_inj h.2)⟩
  have hdisj : Disjoint (D₂.arcFinset.map emb₂) (D₁.arcFinset.map emb₁) := by
    rw [Finset.disjoint_left]
    intro p hp₂ hp₁
    rw [mem_map] at hp₂ hp₁
    rcases hp₂ with ⟨⟨a₂, b₂⟩, _, rfl⟩
    rcases hp₁ with ⟨⟨a₁, b₁⟩, h1, heq⟩
    rw [mem_arcFinset] at h1
    change (ι a₁, ι b₁) = (Sum.inl a₂, Sum.inl b₂) at heq
    dsimp [ι] at heq
    split_ifs at heq with ha hb hb
    · subst ha; subst hb; exact D₁.loopless _ h1
    · cases heq
    · cases heq
    · cases heq
  have heq : (glueAt D₁ r₁ D₂ u).arcFinset = D₂.arcFinset.map emb₂ ∪ D₁.arcFinset.map emb₁ := by
    ext ⟨a, b⟩
    rw [mem_arcFinset, mem_union, mem_map, mem_map]
    cases a <;> cases b
    · constructor
      · intro h; exact Or.inl ⟨(_, _), by rw [mem_arcFinset]; exact h, rfl⟩
      · rintro (⟨⟨x, y⟩, hxy, h⟩ | ⟨⟨x, y⟩, hxy, h⟩)
        · rw [mem_arcFinset] at hxy
          change (Sum.inl x, Sum.inl y) = _ at h; cases h; exact hxy
        · rw [mem_arcFinset] at hxy
          change (ι x, ι y) = _ at h; dsimp [ι] at h
          split_ifs at h with hx hy hy
          · subst hx; subst hy; exact False.elim (D₁.loopless _ hxy)
          · cases h
          · cases h
          · cases h
    · rename_i x y
      constructor
      · rintro ⟨rfl, h⟩
        refine Or.inr ⟨(r₁, y.1), by rw [mem_arcFinset]; exact h, ?_⟩
        change (ι r₁, ι y.1) = _; simp [ι, y.2]
      · rintro (⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, hpq, h⟩)
        · change (Sum.inl p, Sum.inl q) = _ at h; cases h
        · rw [mem_arcFinset] at hpq
          change (ι p, ι q) = _ at h; dsimp [ι] at h
          split_ifs at h with hp hq hq
          · cases h
          · cases h; exact ⟨rfl, hp ▸ hpq⟩
          · cases h
          · cases h
    · rename_i x y
      constructor
      · rintro ⟨rfl, h⟩
        refine Or.inr ⟨(x.1, r₁), by rw [mem_arcFinset]; exact h, ?_⟩
        change (ι x.1, ι r₁) = _; simp [ι, x.2]
      · rintro (⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, hpq, h⟩)
        · change (Sum.inl p, Sum.inl q) = _ at h; cases h
        · rw [mem_arcFinset] at hpq
          change (ι p, ι q) = _ at h; dsimp [ι] at h
          split_ifs at h with hp hq hq
          · cases h
          · cases h
          · cases h; exact ⟨rfl, hq ▸ hpq⟩
          · cases h
    · rename_i x y
      constructor
      · intro h
        refine Or.inr ⟨(x.1, y.1), by rw [mem_arcFinset]; exact h, ?_⟩
        change (ι x.1, ι y.1) = _; simp [ι, x.2, y.2]
      · rintro (⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, hpq, h⟩)
        · change (Sum.inl p, Sum.inl q) = _ at h; cases h
        · rw [mem_arcFinset] at hpq
          change (ι p, ι q) = _ at h; dsimp [ι] at h
          split_ifs at h with hp hq hq
          · cases h
          · cases h
          · cases h
          · cases h; exact hpq
  unfold arcCount
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Exact fiber formula for homomorphisms from `glueAt D₁ r₁ D₂ u` to `G` with `r₂` pinned. -/
lemma homCountPin_glueAt {V₁ V₂ W : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype W] [DecidableEq W]
    (D₁ : Digraph V₁) [DecidableRel D₁.Adj] (r₁ : V₁)
    (D₂ : Digraph V₂) [DecidableRel D₂.Adj] (u r₂ : V₂)
    (G : Digraph W) [DecidableRel G.Adj] (t : W) :
    (glueAt D₁ r₁ D₂ u).homCountPin G (Sum.inl r₂) t =
    ∑ f ∈ (D₂.homFinset G).filter (fun f => f r₂ = t), D₁.homCountPin G r₁ (f u) := by
  unfold homCountPin
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun φ _ => ⟨fun x => φ (Sum.inl x),
      fun y => if hy : y = r₁ then φ (Sum.inl u) else φ (Sum.inr ⟨y, hy⟩)⟩)
    ?_ ?_ ?_
  · intro φ hφ
    rw [mem_filter, mem_homFinset] at hφ
    rw [mem_sigma, mem_filter, mem_homFinset, mem_filter, mem_homFinset]
    refine ⟨⟨fun a b hab => hφ.1 (Sum.inl a) (Sum.inl b) hab, hφ.2⟩, ?_, by simp⟩
    intro a b hab
    dsimp
    split_ifs with ha hb hb
    · subst ha; subst hb; exact False.elim (D₁.loopless _ hab)
    · exact hφ.1 (Sum.inl u) (Sum.inr ⟨b, hb⟩) ⟨rfl, ha ▸ hab⟩
    · exact hφ.1 (Sum.inr ⟨a, ha⟩) (Sum.inl u) ⟨rfl, hb ▸ hab⟩
    · exact hφ.1 (Sum.inr ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩) hab
  · intro φ₁ _ φ₂ _ h
    have h1 := congrArg Sigma.fst h
    have h2 : ∀ y : V₁, (if hy : y = r₁ then φ₁ (Sum.inl u) else φ₁ (Sum.inr ⟨y, hy⟩)) =
        (if hy : y = r₁ then φ₂ (Sum.inl u) else φ₂ (Sum.inr ⟨y, hy⟩)) := by
      intro y
      have h2' := eq_of_heq (Sigma.ext_iff.mp h).2
      exact congrFun h2' y
    funext x
    cases x with
    | inl v => exact congrFun h1 v
    | inr v => have := h2 v.1; simpa [v.2] using this
  · rintro ⟨f, g⟩ hfg
    rw [mem_sigma, mem_filter, mem_homFinset, mem_filter, mem_homFinset] at hfg
    dsimp at hfg
    refine ⟨Sum.elim f (fun x => g x.1), ?_, ?_⟩
    · rw [mem_filter, mem_homFinset]
      refine ⟨?_, hfg.1.2⟩
      intro a b hab
      cases a <;> cases b
      · exact hfg.1.1 _ _ hab
      · rcases hab with ⟨rfl, h⟩; dsimp; rw [← hfg.2.2]; exact hfg.2.1 _ _ h
      · rcases hab with ⟨rfl, h⟩; dsimp; rw [← hfg.2.2]; exact hfg.2.1 _ _ h
      · exact hfg.2.1 _ _ hab
    · refine Sigma.ext (by funext v; rfl) (heq_of_eq ?_)
      funext y
      dsimp
      split_ifs with hy
      · rw [hy, ← hfg.2.2]
      · rfl

/-- Strongly TAS gluing (FHMZ Lemma 3.10 / HMNTW Lemma 5.3): gluing `(D₁, r₁)` strongly TAS at `r₁`
onto `(D₂, r₂)` strongly TAS at `r₂` yields a digraph strongly TAS at `r₂`. -/
lemma stronglyTAS_glue_stronglyTAS {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {D₁ : Digraph V₁} [DecidableRel D₁.Adj] {r₁ : V₁} (h₁ : D₁.IsStronglyTASAt r₁)
    {D₂ : Digraph V₂} [DecidableRel D₂.Adj] {r₂ : V₂} (h₂ : D₂.IsStronglyTASAt r₂) (u : V₂) :
    (glueAt D₁ r₁ D₂ u).IsStronglyTASAt (Sum.inl r₂) := by
  intro W _ _ _ G _ hG t
  rw [homCountPin_glueAt, Nat.cast_sum, arcCount_glueAt, pow_add]
  have hcard : Fintype.card (V₂ ⊕ {x : V₁ // x ≠ r₁}) - 1 =
      (Fintype.card V₂ - 1) + (Fintype.card V₁ - 1) := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h1 : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨r₁⟩
    have h2 : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨r₂⟩
    omega
  rw [hcard, pow_add]
  calc
    ∑ f ∈ (D₂.homFinset G).filter (fun f => f r₂ = t), (D₁.homCountPin G r₁ (f u) : ℝ)
        ≤ ∑ _f ∈ (D₂.homFinset G).filter (fun f => f r₂ = t),
            ((1 / 2 : ℝ) ^ D₁.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) :=
      Finset.sum_le_sum fun f _ => h₁.homCountPin_le G hG (f u)
    _ = (D₂.homCountPin G r₂ t : ℝ) *
        ((1 / 2 : ℝ) ^ D₁.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) := by
      simp [homCountPin]
    _ ≤ ((1 / 2 : ℝ) ^ D₂.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₂ - 1)) *
        ((1 / 2 : ℝ) ^ D₁.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) :=
      mul_le_mul_of_nonneg_right (h₂.homCountPin_le G hG t) (by positivity)
    _ = (1 / 2 : ℝ) ^ D₂.arcCount * (1 / 2 : ℝ) ^ D₁.arcCount *
        ((Fintype.card W : ℝ) ^ (Fintype.card V₂ - 1) * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) := by
      ring

/-- Gluing a strongly-TAS `(D₁, r₁)` onto any TAS `D₂` yields a TAS digraph. -/
lemma stronglyTAS_glue_isTAS {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {D₁ : Digraph V₁} [DecidableRel D₁.Adj] {r₁ : V₁} (h₁ : D₁.IsStronglyTASAt r₁)
    {D₂ : Digraph V₂} [DecidableRel D₂.Adj] (h₂ : D₂.IsTAS) (u : V₂) :
    (glueAt D₁ r₁ D₂ u).IsTAS := by
  rw [isTAS_iff_homCount_le]
  intro W _ _ _ G _ hG
  rw [← sum_homCountPin _ G (Sum.inl u), Nat.cast_sum]
  have hsum : ∑ t : W, ((glueAt D₁ r₁ D₂ u).homCountPin G (Sum.inl u) t : ℝ) ≤
      (D₂.homCount G : ℝ) * ((1 / 2 : ℝ) ^ D₁.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) := by
    calc
      ∑ t : W, ((glueAt D₁ r₁ D₂ u).homCountPin G (Sum.inl u) t : ℝ)
          = ∑ t : W, ∑ f ∈ (D₂.homFinset G).filter (fun f => f u = t),
              (D₁.homCountPin G r₁ (f u) : ℝ) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [homCountPin_glueAt, Nat.cast_sum]
      _ ≤ ∑ t : W, ∑ _f ∈ (D₂.homFinset G).filter (fun f => f u = t),
            ((1 / 2 : ℝ) ^ D₁.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun f _ => h₁.homCountPin_le G hG (f u)
      _ = (∑ t : W, (D₂.homCountPin G u t : ℝ)) *
          ((1 / 2 : ℝ) ^ D₁.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) := by
        simp [homCountPin, Finset.sum_mul]
      _ = (D₂.homCount G : ℝ) *
          ((1 / 2 : ℝ) ^ D₁.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) := by
        rw [← Nat.cast_sum, sum_homCountPin]
  have hcard : Fintype.card (V₂ ⊕ {x : V₁ // x ≠ r₁}) =
      Fintype.card V₂ + (Fintype.card V₁ - 1) := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [arcCount_glueAt, pow_add, hcard, pow_add]
  calc
    ∑ t : W, ((glueAt D₁ r₁ D₂ u).homCountPin G (Sum.inl u) t : ℝ)
        ≤ (D₂.homCount G : ℝ) *
          ((1 / 2 : ℝ) ^ D₁.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) := hsum
    _ ≤ ((1 / 2 : ℝ) ^ D₂.arcCount * (Fintype.card W : ℝ) ^ Fintype.card V₂) *
        ((1 / 2 : ℝ) ^ D₁.arcCount * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) :=
      mul_le_mul_of_nonneg_right (h₂.homCount_le G hG) (by positivity)
    _ = (1 / 2 : ℝ) ^ D₂.arcCount * (1 / 2 : ℝ) ^ D₁.arcCount *
        ((Fintype.card W : ℝ) ^ Fintype.card V₂ * (Fintype.card W : ℝ) ^ (Fintype.card V₁ - 1)) := by
      ring

/-- Isomorphic pair gadget: `H ∪ H' ∪ {v}` with arcs `(w, v)` and `(v, w')`.
Vertices are `Option (V ⊕ V)` where `none` is the root `v`. -/
def isoPairGadget (H : Digraph V) (w : V) : Digraph (Option (V ⊕ V)) where
  Adj a b :=
    match a, b with
    | some (Sum.inl x), some (Sum.inl y) => H.Adj x y
    | some (Sum.inr x), some (Sum.inr y) => H.Adj x y
    | some (Sum.inl x), none => x = w
    | none, some (Sum.inr y) => y = w
    | _, _ => False
  loopless a := by
    cases a with
    | none => exact id
    | some s => cases s with
      | inl x => exact H.loopless x
      | inr x => exact H.loopless x

instance instDecidableRelIsoPairGadget [DecidableEq V] (H : Digraph V) [DecidableRel H.Adj] (w : V) :
    DecidableRel (isoPairGadget H w).Adj := fun a b => by
  cases a with
  | none =>
    cases b with
    | none => exact isFalse id
    | some s => cases s <;> dsimp [isoPairGadget] <;> infer_instance
  | some s =>
    cases s <;> cases b with
    | none => dsimp [isoPairGadget]; infer_instance
    | some s' => cases s' <;> dsimp [isoPairGadget] <;> infer_instance

lemma arcCount_isoPairGadget [Fintype V] [DecidableEq V] (H : Digraph V) [DecidableRel H.Adj] (w : V) :
    (isoPairGadget H w).arcCount = 2 * H.arcCount + 2 := by
  let eL : (V × V) ↪ (Option (V ⊕ V) × Option (V ⊕ V)) := ⟨fun p => (some (Sum.inl p.1), some (Sum.inl p.2)), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2⟩
  let eR : (V × V) ↪ (Option (V ⊕ V) × Option (V ⊕ V)) := ⟨fun p => (some (Sum.inr p.1), some (Sum.inr p.2)), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq, Option.some.injEq, Sum.inr.injEq] at h
    exact Prod.ext h.1 h.2⟩
  let S₁ := H.arcFinset.map eL
  let S₂ := H.arcFinset.map eR
  let S₃ : Finset (Option (V ⊕ V) × Option (V ⊕ V)) :=
    {(some (Sum.inl w), none), (none, some (Sum.inr w))}
  have heq : (isoPairGadget H w).arcFinset = S₁ ∪ S₂ ∪ S₃ := by
    ext ⟨a, b⟩
    rw [mem_arcFinset, mem_union, mem_union, mem_map, mem_map, mem_insert, mem_singleton]
    cases a with
    | none =>
      cases b with
      | none =>
        constructor
        · intro h; exact False.elim h
        · rintro ((⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, _, h⟩) | h | h)
          · change (some _, some _) = _ at h; cases h
          · change (some _, some _) = _ at h; cases h
          · cases h
          · cases h
      | some s =>
        cases s with
        | inl y =>
          constructor
          · intro h; exact False.elim h
          · rintro ((⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, _, h⟩) | h | h)
            · change (some _, some _) = _ at h; cases h
            · change (some _, some _) = _ at h; cases h
            · cases h
            · cases h
        | inr y =>
          constructor
          · intro h; change y = w at h; subst h; exact Or.inr (Or.inr rfl)
          · rintro ((⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, _, h⟩) | h | h)
            · change (some _, some _) = _ at h; cases h
            · change (some _, some _) = _ at h; cases h
            · cases h
            · cases h; rfl
    | some s =>
      cases s with
      | inl x =>
        cases b with
        | none =>
          constructor
          · intro h; change x = w at h; subst h; exact Or.inr (Or.inl rfl)
          · rintro ((⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, _, h⟩) | h | h)
            · change (some _, some _) = _ at h; cases h
            · change (some _, some _) = _ at h; cases h
            · cases h; rfl
            · cases h
        | some s' =>
          cases s' with
          | inl y =>
            constructor
            · intro h; exact Or.inl (Or.inl ⟨(x, y), by rw [mem_arcFinset]; exact h, rfl⟩)
            · rintro ((⟨⟨p, q⟩, hpq, h⟩ | ⟨⟨p, q⟩, _, h⟩) | h | h)
              · rw [mem_arcFinset] at hpq
                change (some (Sum.inl p), some (Sum.inl q)) = _ at h; cases h; exact hpq
              · change (some (Sum.inr p), some (Sum.inr q)) = _ at h; cases h
              · cases h
              · cases h
          | inr y =>
            constructor
            · intro h; exact False.elim h
            · rintro ((⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, _, h⟩) | h | h)
              · change (some (Sum.inl p), some (Sum.inl q)) = _ at h; cases h
              · change (some (Sum.inr p), some (Sum.inr q)) = _ at h; cases h
              · cases h
              · cases h
      | inr x =>
        cases b with
        | none =>
          constructor
          · intro h; exact False.elim h
          · rintro ((⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, _, h⟩) | h | h)
            · change (some _, some _) = _ at h; cases h
            · change (some _, some _) = _ at h; cases h
            · cases h
            · cases h
        | some s' =>
          cases s' with
          | inl y =>
            constructor
            · intro h; exact False.elim h
            · rintro ((⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, _, h⟩) | h | h)
              · change (some (Sum.inl p), some (Sum.inl q)) = _ at h; cases h
              · change (some (Sum.inr p), some (Sum.inr q)) = _ at h; cases h
              · cases h
              · cases h
          | inr y =>
            constructor
            · intro h; exact Or.inl (Or.inr ⟨(x, y), by rw [mem_arcFinset]; exact h, rfl⟩)
            · rintro ((⟨⟨p, q⟩, _, h⟩ | ⟨⟨p, q⟩, hpq, h⟩) | h | h)
              · change (some (Sum.inl p), some (Sum.inl q)) = _ at h; cases h
              · rw [mem_arcFinset] at hpq
                change (some (Sum.inr p), some (Sum.inr q)) = _ at h; cases h; exact hpq
              · cases h
              · cases h
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p h1 h2; rw [mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    rw [mem_union, mem_map, mem_map] at h12
    simp only [S₃, mem_insert, mem_singleton] at h3
    rcases h12 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> rcases h3 with h | h <;> cases h
  have hS3 : S₃.card = 2 := by
    rw [Finset.card_pair]; intro h; cases h
  unfold arcCount
  rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    Finset.card_map, Finset.card_map, hS3]
  omega

/-- Key AM-GM bound for the isomorphic pair gadget (HMNTW Prop. 5.2 / CCN Lemma 2.9):
`hom_{v ↦ t}(isoPairGadget H w, G) ≤ hom(H, G)^2 / 4`. -/
lemma homCountPin_isoPairGadget_le [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (H : Digraph V) [DecidableRel H.Adj] (w : V)
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsOriented) (t : W) :
    ((isoPairGadget H w).homCountPin G none t : ℝ) ≤ (1 / 4 : ℝ) * (H.homCount G : ℝ) ^ 2 := by
  let A_in := (H.homFinset G).filter (fun f => G.Adj (f w) t)
  let A_out := (H.homFinset G).filter (fun f => G.Adj t (f w))
  have hcard : (isoPairGadget H w).homCountPin G none t = A_in.card * A_out.card := by
    unfold homCountPin
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun φ _ => (fun x => φ (some (Sum.inl x)), fun x => φ (some (Sum.inr x)))) ?_ ?_ ?_
    · intro φ hφ
      rw [mem_filter, mem_homFinset] at hφ
      rw [mem_product, mem_filter, mem_homFinset, mem_filter, mem_homFinset]
      refine ⟨⟨fun a b hab => hφ.1 _ _ hab, ?_⟩, ⟨fun a b hab => hφ.1 _ _ hab, ?_⟩⟩
      · rw [← hφ.2]; exact hφ.1 (some (Sum.inl w)) none rfl
      · rw [← hφ.2]; exact hφ.1 none (some (Sum.inr w)) rfl
    · intro φ₁ hφ₁ φ₂ hφ₂ h
      rw [mem_filter] at hφ₁ hφ₂
      funext a
      cases a with
      | none => exact hφ₁.2.trans hφ₂.2.symm
      | some s => cases s with
        | inl x => exact congrFun (congrArg Prod.fst h) x
        | inr x => exact congrFun (congrArg Prod.snd h) x
    · rintro ⟨f₁, f₂⟩ h
      rw [mem_product, mem_filter, mem_homFinset, mem_filter, mem_homFinset] at h
      refine ⟨fun a => match a with
        | none => t
        | some (Sum.inl x) => f₁ x
        | some (Sum.inr x) => f₂ x, ?_, rfl⟩
      rw [mem_filter, mem_homFinset]
      refine ⟨?_, rfl⟩
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => exact False.elim hab
        | some s => cases s with
          | inl y => exact False.elim hab
          | inr y => change y = w at hab; subst hab; exact h.2.2
      | some s => cases s with
        | inl x =>
          cases b with
          | none => change x = w at hab; subst hab; exact h.1.2
          | some s' => cases s' with
            | inl y => exact h.1.1 _ _ hab
            | inr y => exact False.elim hab
        | inr x =>
          cases b with
          | none => exact False.elim hab
          | some s' => cases s' with
            | inl y => exact False.elim hab
            | inr y => exact h.2.1 _ _ hab
  have hdisj : Disjoint A_in A_out := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    simp only [A_in, A_out, mem_filter] at h1 h2
    exact hG (f w) t h1.2 h2.2
  have hsum : A_in.card + A_out.card ≤ H.homCount G := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [hcard, Nat.cast_mul]
  have hsumR : (A_in.card : ℝ) + (A_out.card : ℝ) ≤ (H.homCount G : ℝ) := by exact_mod_cast hsum
  have h1 : 4 * ((A_in.card : ℝ) * (A_out.card : ℝ)) ≤ ((A_in.card : ℝ) + (A_out.card : ℝ)) ^ 2 :=
    four_mul_le_sq_add _ _
  have h2 : ((A_in.card : ℝ) + (A_out.card : ℝ)) ^ 2 ≤ (H.homCount G : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsumR 2
  linarith

/-- If `H` is TAS, then `isoPairGadget H w` is strongly TAS at `none` (HMNTW Prop. 5.2). -/
lemma isoPairGadget_isStronglyTASAt [Fintype V] [DecidableEq V]
    {H : Digraph V} [DecidableRel H.Adj] (hH : H.IsTAS) (w : V) :
    (isoPairGadget H w).IsStronglyTASAt none := by
  intro W _ _ _ G _ hG t
  have h1 := homCountPin_isoPairGadget_le H w G hG.isOriented t
  have h2 := hH.homCount_le G hG
  rw [arcCount_isoPairGadget]
  have hcard : Fintype.card (Option (V ⊕ V)) - 1 = 2 * Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_sum]; omega
  rw [hcard]
  have hsq : (H.homCount G : ℝ) ^ 2 ≤
      ((1 / 2 : ℝ) ^ H.arcCount * (Fintype.card W : ℝ) ^ Fintype.card V) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  calc
    ((isoPairGadget H w).homCountPin G none t : ℝ)
        ≤ (1 / 4 : ℝ) * (H.homCount G : ℝ) ^ 2 := h1
    _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ H.arcCount * (Fintype.card W : ℝ) ^ Fintype.card V) ^ 2 := by
      linarith
    _ = (1 / 2 : ℝ) ^ (2 * H.arcCount + 2) * (Fintype.card W : ℝ) ^ (2 * Fintype.card V) := by
      rw [mul_pow, pow_add, mul_comm 2 H.arcCount, pow_mul, mul_comm 2 (Fintype.card V), pow_mul]
      ring

/-- `P_{1,2}`: oriented path `0 → 1 ← 2 ← 3` on `Fin 4`. -/
def pathP12 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2)
  loopless v h := by fin_cases v <;> simp at h

instance : DecidableRel pathP12.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2)))

lemma arcCount_pathP12 : pathP12.arcCount = 3 := by decide

/-- Proposition 2.5 (Zhao–Zhou / Chen–Clemen–Noel): `P_{1,2}` is TAS. -/
lemma pathP12_isTAS : pathP12.IsTAS := by
  rw [isTAS_iff_homCount_le]
  intro W _ _ _ G _ hG
  rw [arcCount_pathP12, Fintype.card_fin]
  let S₁ := (Finset.univ : Finset (Fin 4 → W)).filter
    (fun f => G.Adj (f 0) (f 1) ∧ G.Adj (f 3) (f 2) ∧ G.Adj (f 2) (f 1))
  let S₂ := (Finset.univ : Finset (Fin 4 → W)).filter
    (fun f => G.Adj (f 0) (f 1) ∧ G.Adj (f 3) (f 2) ∧ G.Adj (f 1) (f 2))
  let S := (Finset.univ : Finset (Fin 4 → W)).filter
    (fun f => G.Adj (f 0) (f 1) ∧ G.Adj (f 3) (f 2))
  have hS1 : pathP12.homCount G = S₁.card := by
    unfold homCount
    congr 1; ext f
    rw [mem_homFinset]
    simp only [S₁, mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨h 0 1 (by decide), h 3 2 (by decide), h 2 1 (by decide)⟩
    · rintro ⟨h1, h2, h3⟩ u v huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h3
      · exact h2
  have hS2 : S₁.card = S₂.card := by
    let swap : Fin 4 → Fin 4 := ![3, 2, 1, 0]
    refine Finset.card_bij (fun f _ => fun i => f (swap i)) ?_ ?_ ?_
    · intro f hf
      simp only [S₁, S₂, mem_filter, mem_univ, true_and, swap] at hf ⊢
      exact ⟨hf.2.1, hf.1, hf.2.2⟩
    · intro f₁ _ f₂ _ h
      funext i; fin_cases i
      · exact congrFun h 3
      · exact congrFun h 2
      · exact congrFun h 1
      · exact congrFun h 0
    · intro g hg
      refine ⟨fun i => g (swap i), ?_, by funext i; fin_cases i <;> rfl⟩
      simp only [S₁, S₂, mem_filter, mem_univ, true_and, swap] at hg ⊢
      exact ⟨hg.2.1, hg.1, hg.2.2⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    simp only [S₁, S₂, mem_filter, mem_univ, true_and] at h1 h2
    exact hG.isOriented _ _ h1.2.2 h2.2.2
  have hsub : S₁ ∪ S₂ ⊆ S := by
    intro f hf
    simp only [mem_union, S₁, S₂, S, mem_filter, mem_univ, true_and] at hf ⊢
    rcases hf with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
  have hScard : S.card = G.arcCount * G.arcCount := by
    unfold arcCount
    rw [← Finset.card_product]
    refine Finset.card_bij (fun f _ => ((f 0, f 1), (f 3, f 2))) ?_ ?_ ?_
    · intro f hf
      simp only [S, mem_filter, mem_univ, true_and] at hf
      rw [mem_product, mem_arcFinset, mem_arcFinset]
      exact hf
    · intro f₁ _ f₂ _ h
      funext i; fin_cases i
      · exact congrArg (fun p => p.1.1) h
      · exact congrArg (fun p => p.1.2) h
      · exact congrArg (fun p => p.2.2) h
      · exact congrArg (fun p => p.2.1) h
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
      rw [mem_product, mem_arcFinset, mem_arcFinset] at hp
      refine ⟨![a, b, d, c], ?_, rfl⟩
      simp only [S, mem_filter, mem_univ, true_and]
      exact hp
  have hle : 2 * pathP12.homCount G ≤ G.arcCount * G.arcCount := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, ← hS2, ← hS1, hScard] at h1
    omega
  have ha := two_mul_arcCount_le_sq G hG.isOriented
  have hleR : (2 : ℝ) * (pathP12.homCount G : ℝ) ≤ (G.arcCount : ℝ) * (G.arcCount : ℝ) := by
    exact_mod_cast hle
  have haR : (2 : ℝ) * (G.arcCount : ℝ) ≤ (Fintype.card W : ℝ) * (Fintype.card W : ℝ) := by
    exact_mod_cast ha
  have hsq : ((2 : ℝ) * (G.arcCount : ℝ)) ^ 2 ≤ ((Fintype.card W : ℝ) * (Fintype.card W : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) haR 2
  nlinarith

/-- `P_{1,3}`: oriented path `0 → 1 ← 2 ← 3 ← 4` on `Fin 5`. -/
def pathP13 : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 3)
  loopless v h := by fin_cases v <;> simp at h

instance : DecidableRel pathP13.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 3)))

/-- If two digraphs on the same vertex type have equivalent adjacency relations,
they have the same `arcCount`, `homCount`, and `IsTAS` status. -/
lemma isTAS_congr [Fintype V] [DecidableEq V]
    {D₁ D₂ : Digraph V} [DecidableRel D₁.Adj] [DecidableRel D₂.Adj]
    (h : ∀ u v, D₁.Adj u v ↔ D₂.Adj u v) : D₁.IsTAS ↔ D₂.IsTAS := by
  have harc : D₁.arcCount = D₂.arcCount := by
    unfold arcCount; congr 1; ext p; rw [mem_arcFinset, mem_arcFinset]; exact h p.1 p.2
  have hhom : ∀ {W : Type} [Fintype W] [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj],
      D₁.homCount G = D₂.homCount G := by
    intro W _ _ G _; unfold homCount; congr 1; ext f
    rw [mem_homFinset, mem_homFinset]
    exact ⟨fun hf u v huv => hf u v ((h u v).mpr huv), fun hf u v huv => hf u v ((h u v).mp huv)⟩
  simp only [IsTAS, homDensity, harc]
  constructor <;> intro hD W _ _ _ G _ hG
  · rw [← hhom G]; exact hD G hG
  · rw [hhom G]; exact hD G hG

/-- Proposition 2.10 (Chen–Clemen–Noel): `P_{1,3}` is TAS, being isomorphic to the reverse of
`isoPairGadget singleArc 0`. -/
lemma pathP13_isTAS : pathP13.IsTAS := by
  have hiso : (isoPairGadget singleArc 0).IsTAS :=
    IsStronglyTASAt.isTAS (isoPairGadget_isStronglyTASAt singleArc_isTAS 0)
  let e : Fin 5 ≃ Option (Fin 2 ⊕ Fin 2) :=
    { toFun := ![some (Sum.inl 1), some (Sum.inl 0), none, some (Sum.inr 0), some (Sum.inr 1)]
      invFun := fun x => match x with
        | some (Sum.inl 1) => 0
        | some (Sum.inl 0) => 1
        | none => 2
        | some (Sum.inr 0) => 3
        | some (Sum.inr 1) => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by
        rcases x with _ | (a | b)
        · rfl
        · fin_cases a <;> rfl
        · fin_cases b <;> rfl }
  have hcomap : ((isoPairGadget singleArc 0).comap e).IsTAS :=
    (isTAS_comap_iff _ e).mpr hiso
  rw [← isTAS_reverse_iff]
  refine (isTAS_congr ?_).mpr hcomap
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- Directed 2-path `P_2`: `0 → 1 → 2` on `Fin 3`. -/
def pathP2 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
  loopless v h := by fin_cases v <;> simp at h

instance : DecidableRel pathP2.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))

lemma arcCount_pathP2 : pathP2.arcCount = 2 := by decide

/-- `P_{1,1}^{snk}`: sink 2-star `0 → 1 ← 2` on `Fin 3`. -/
def pathP11Snk : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)
  loopless v h := by fin_cases v <;> simp at h

instance : DecidableRel pathP11Snk.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)))

lemma arcCount_pathP11Snk : pathP11Snk.arcCount = 2 := by decide

/-- `P_{1,1}^{src}`: source 2-star `0 ← 1 → 2` on `Fin 3`. -/
def pathP11Src : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)
  loopless v h := by fin_cases v <;> simp at h

instance : DecidableRel pathP11Src.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)))

lemma arcCount_pathP11Src : pathP11Src.arcCount = 2 := by decide

/-- Proposition 2.11 (Chen–Clemen–Noel): `P_2 ⊔ P_{1,1}^{snk}` is TAS. -/
lemma pathP2_disjointUnion_pathP11Snk_isTAS :
    (disjointUnion pathP2 pathP11Snk).IsTAS := by
  rw [isTAS_iff_homCount_le]
  intro W _ _ _ G _ hG
  rw [homCount_disjointUnion, arcCount_disjointUnion, arcCount_pathP2, arcCount_pathP11Snk,
    Fintype.card_sum, Fintype.card_fin]
  let S := (Finset.univ : Finset (Fin 3 → W)).filter (fun f => G.Adj (f 0) (f 1))
  have hdisj : Disjoint (pathP2.homFinset G) (pathP11Snk.homFinset G) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [mem_homFinset] at h1 h2
    exact hG.isOriented _ _ (h1 1 2 (by decide)) (h2 2 1 (by decide))
  have hsub : pathP2.homFinset G ∪ pathP11Snk.homFinset G ⊆ S := by
    intro f hf
    rw [mem_union, mem_homFinset, mem_homFinset] at hf
    simp only [S, mem_filter, mem_univ, true_and]
    rcases hf with h | h
    · exact h 0 1 (by decide)
    · exact h 0 1 (by decide)
  have hScard : S.card = G.arcCount * Fintype.card W := by
    unfold arcCount
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun f _ => ((f 0, f 1), f 2)) ?_ ?_ ?_
    · intro f hf
      simp only [S, mem_filter, mem_univ, true_and] at hf
      rw [mem_product, mem_arcFinset]; exact ⟨hf, mem_univ _⟩
    · intro f₁ _ f₂ _ h
      funext i; fin_cases i
      · exact congrArg (fun p => p.1.1) h
      · exact congrArg (fun p => p.1.2) h
      · exact congrArg Prod.snd h
    · rintro ⟨⟨a, b⟩, c⟩ hp
      rw [mem_product, mem_arcFinset] at hp
      refine ⟨![a, b, c], ?_, rfl⟩
      simp only [S, mem_filter, mem_univ, true_and]
      exact hp.1
  have hsum : pathP2.homCount G + pathP11Snk.homCount G ≤ G.arcCount * Fintype.card W := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hScard] at hle
    exact hle
  have ha := two_mul_arcCount_le_sq G hG.isOriented
  have hsumR : (pathP2.homCount G : ℝ) + (pathP11Snk.homCount G : ℝ) ≤
      (G.arcCount : ℝ) * (Fintype.card W : ℝ) := by exact_mod_cast hsum
  have haR : (2 : ℝ) * (G.arcCount : ℝ) ≤ (Fintype.card W : ℝ) * (Fintype.card W : ℝ) := by
    exact_mod_cast ha
  have hsum2 : (2 : ℝ) * ((pathP2.homCount G : ℝ) + (pathP11Snk.homCount G : ℝ)) ≤
      (Fintype.card W : ℝ) ^ 3 := by
    have hmul : (2 : ℝ) * ((G.arcCount : ℝ) * (Fintype.card W : ℝ)) ≤
        ((Fintype.card W : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card W : ℝ) := by
      have : (2 : ℝ) * ((G.arcCount : ℝ) * (Fintype.card W : ℝ)) =
          ((2 : ℝ) * (G.arcCount : ℝ)) * (Fintype.card W : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right haR (by positivity)
    linarith [show ((Fintype.card W : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card W : ℝ) =
      (Fintype.card W : ℝ) ^ 3 by ring]
  have ham : 4 * ((pathP2.homCount G : ℝ) * (pathP11Snk.homCount G : ℝ)) ≤
      ((pathP2.homCount G : ℝ) + (pathP11Snk.homCount G : ℝ)) ^ 2 :=
    four_mul_le_sq_add _ _
  have hsq : ((2 : ℝ) * ((pathP2.homCount G : ℝ) + (pathP11Snk.homCount G : ℝ))) ^ 2 ≤
      ((Fintype.card W : ℝ) ^ 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum2 2
  rw [Nat.cast_mul]
  nlinarith [show ((Fintype.card W : ℝ) ^ 3) ^ 2 = (Fintype.card W : ℝ) ^ (3 + 3) by ring]

/-- Reversal dual of Proposition 2.11: `P_2 ⊔ P_{1,1}^{src}` is TAS. -/
lemma pathP2_disjointUnion_pathP11Src_isTAS :
    (disjointUnion pathP2 pathP11Src).IsTAS := by
  have hrev : (disjointUnion pathP2 pathP11Snk).reverse.IsTAS :=
    (isTAS_reverse_iff (disjointUnion pathP2 pathP11Snk)).mpr pathP2_disjointUnion_pathP11Snk_isTAS
  let e : (Fin 3 ⊕ Fin 3) ≃ (Fin 3 ⊕ Fin 3) :=
    Equiv.sumCongr
      { toFun := ![2, 1, 0], invFun := ![2, 1, 0],
        left_inv := fun i => by fin_cases i <;> rfl,
        right_inv := fun i => by fin_cases i <;> rfl }
      (Equiv.refl _)
  have hc : ((disjointUnion pathP2 pathP11Snk).reverse.comap e).IsTAS :=
    (isTAS_comap_iff (disjointUnion pathP2 pathP11Snk).reverse e).mpr hrev
  have hadj : ∀ x y, (disjointUnion pathP2 pathP11Src).Adj x y ↔
      ((disjointUnion pathP2 pathP11Snk).reverse.comap e).Adj x y := by
    intro x y
    rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;> decide
  rw [isTAS_congr hadj]
  exact hc

/-- Directed star `S_{a, b}`: center `none`, `a` in-leaves `some (Sum.inl i)` with `i → none`,
and `b` out-leaves `some (Sum.inr j)` with `none → j`. -/
def starDigraph (a b : ℕ) : Digraph (Option (Fin a ⊕ Fin b)) where
  Adj x y :=
    match x, y with
    | some (Sum.inl _), none => True
    | none, some (Sum.inr _) => True
    | _, _ => False
  loopless x := by
    cases x with
    | none => exact id
    | some s => cases s <;> exact id

instance (a b : ℕ) : DecidableRel (starDigraph a b).Adj := fun x y => by
  cases x with
  | none =>
    cases y with
    | none => exact isFalse id
    | some s => cases s <;> dsimp [starDigraph] <;> infer_instance
  | some s =>
    cases s <;> cases y with
    | none => dsimp [starDigraph]; infer_instance
    | some s' => cases s' <;> dsimp [starDigraph] <;> infer_instance

lemma arcCount_starDigraph (a b : ℕ) : (starDigraph a b).arcCount = a + b := by
  let e₁ : Fin a ↪ (Option (Fin a ⊕ Fin b) × Option (Fin a ⊕ Fin b)) :=
    ⟨fun i => (some (Sum.inl i), none), fun i j h => by
      simp only [Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq] at h; exact h.1⟩
  let e₂ : Fin b ↪ (Option (Fin a ⊕ Fin b) × Option (Fin a ⊕ Fin b)) :=
    ⟨fun j => (none, some (Sum.inr j)), fun i j h => by
      simp only [Prod.mk.injEq, Option.some.injEq, Sum.inr.injEq] at h; exact h.2⟩
  have hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂) := by
    rw [Finset.disjoint_left]
    intro p h1 h2; rw [mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  have heq : (starDigraph a b).arcFinset = Finset.univ.map e₁ ∪ Finset.univ.map e₂ := by
    ext ⟨x, y⟩
    rw [mem_arcFinset, mem_union, mem_map, mem_map]
    cases x with
    | none =>
      cases y with
      | none =>
        constructor
        · intro h; exact False.elim h
        · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
      | some s =>
        cases s with
        | inl i =>
          constructor
          · intro h; exact False.elim h
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
        | inr j =>
          constructor
          · intro _; exact Or.inr ⟨j, mem_univ _, rfl⟩
          · intro _; trivial
    | some s =>
      cases s with
      | inl i =>
        cases y with
        | none =>
          constructor
          · intro _; exact Or.inl ⟨i, mem_univ _, rfl⟩
          · intro _; trivial
        | some s' =>
          constructor
          · intro h; exact False.elim h
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
      | inr j =>
        cases y with
        | none =>
          constructor
          · intro h; exact False.elim h
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
        | some s' =>
          constructor
          · intro h; exact False.elim h
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
  unfold arcCount
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- Exact formula for pinned star homomorphisms: `hom_{none ↦ t}(S_{a,b}, G) = d⁻(t)^a * d⁺(t)^b`. -/
lemma homCountPin_starDigraph [Fintype W] [DecidableEq W]
    (a b : ℕ) (G : Digraph W) [DecidableRel G.Adj] (t : W) :
    (starDigraph a b).homCountPin G none t =
    (Finset.univ.filter (fun x => G.Adj x t)).card ^ a *
    (Finset.univ.filter (fun x => G.Adj t x)).card ^ b := by
  let InN := Finset.univ.filter (fun x => G.Adj x t)
  let OutN := Finset.univ.filter (fun x => G.Adj t x)
  have h1 : Fintype.card (Fin a → {x // x ∈ InN}) = InN.card ^ a := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have h2 : Fintype.card (Fin b → {x // x ∈ OutN}) = OutN.card ^ b := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [← h1, ← h2, ← Fintype.card_prod, ← Finset.card_univ]
  unfold homCountPin
  refine Finset.card_bij
    (fun f hf =>
      (fun i => ⟨f (some (Sum.inl i)), by
          rw [mem_filter, mem_homFinset] at hf
          simp only [InN, mem_filter, mem_univ, true_and]
          rw [← hf.2]; exact hf.1 (some (Sum.inl i)) none trivial⟩,
       fun j => ⟨f (some (Sum.inr j)), by
          rw [mem_filter, mem_homFinset] at hf
          simp only [OutN, mem_filter, mem_univ, true_and]
          rw [← hf.2]; exact hf.1 none (some (Sum.inr j)) trivial⟩))
    ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro f₁ h₁ f₂ h₂ heq
    rw [mem_filter] at h₁ h₂
    funext x
    cases x with
    | none => exact h₁.2.trans h₂.2.symm
    | some s => cases s with
      | inl i => exact congrArg Subtype.val (congrFun (congrArg Prod.fst heq) i)
      | inr j => exact congrArg Subtype.val (congrFun (congrArg Prod.snd heq) j)
  · rintro ⟨g₁, g₂⟩ _
    refine ⟨fun x => match x with
      | none => t
      | some (Sum.inl i) => (g₁ i).1
      | some (Sum.inr j) => (g₂ j).1, ?_, ?_⟩
    · rw [mem_filter, mem_homFinset]
      refine ⟨?_, rfl⟩
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact False.elim hxy
        | some s => cases s with
          | inl _ => exact False.elim hxy
          | inr j =>
            have hj := (g₂ j).2
            simp only [OutN, mem_filter, mem_univ, true_and] at hj
            exact hj
      | some s => cases s with
        | inl i =>
          cases y with
          | none =>
            have hi := (g₁ i).2
            simp only [InN, mem_filter, mem_univ, true_and] at hi
            exact hi
          | some _ => exact False.elim hxy
        | inr _ =>
          cases y with
          | none => exact False.elim hxy
          | some _ => exact False.elim hxy
    · ext i <;> rfl

/-- FHMZ Proposition 5.1: every balanced even star `S_{k, k}` is strongly TAS at its center. -/
theorem starDigraph_balanced_isStronglyTASAt (k : ℕ) :
    (starDigraph k k).IsStronglyTASAt none := by
  intro W _ _ _ G _ hG t
  rw [homCountPin_starDigraph, arcCount_starDigraph]
  have hcard : Fintype.card (Option (Fin k ⊕ Fin k)) - 1 = k + k := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; omega
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← mul_pow]
  have hdeg := outDeg_add_inDeg_le G hG.isOriented t
  have hdegR : ((Finset.univ.filter (fun x => G.Adj t x)).card : ℝ) +
      ((Finset.univ.filter (fun x => G.Adj x t)).card : ℝ) ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast hdeg
  have ham : ((Finset.univ.filter (fun x => G.Adj x t)).card : ℝ) *
      ((Finset.univ.filter (fun x => G.Adj t x)).card : ℝ) ≤
      (1 / 4 : ℝ) * (Fintype.card W : ℝ) ^ 2 := by
    have h1 := four_mul_le_sq_add ((Finset.univ.filter (fun x => G.Adj x t)).card : ℝ)
      ((Finset.univ.filter (fun x => G.Adj t x)).card : ℝ)
    have h2 : (((Finset.univ.filter (fun x => G.Adj x t)).card : ℝ) +
        ((Finset.univ.filter (fun x => G.Adj t x)).card : ℝ)) ^ 2 ≤ (Fintype.card W : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) ham k
  calc
    (((Finset.univ.filter (fun x => G.Adj x t)).card : ℝ) *
        ((Finset.univ.filter (fun x => G.Adj t x)).card : ℝ)) ^ k
        ≤ ((1 / 4 : ℝ) * (Fintype.card W : ℝ) ^ 2) ^ k := hpow
    _ = (1 / 2 : ℝ) ^ (k + k) * (Fintype.card W : ℝ) ^ (k + k) := by
      have h2k : k + k = 2 * k := by omega
      rw [h2k, mul_pow, pow_mul, pow_mul]
      norm_num

/-- FHMZ Theorem 1.11 (TAS direction): every star `S_{a, b}` with `|a - b| ≤ 1` is TAS. -/
theorem starDigraph_isTAS_of_diff_le_one {a b : ℕ} (h : a ≤ b + 1 ∧ b ≤ a + 1) :
    (starDigraph a b).IsTAS := by
  by_cases hab : a = b
  · subst hab; exact IsStronglyTASAt.isTAS (starDigraph_balanced_isStronglyTASAt a)
  · rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have hb : b = a + 1 := by omega
      subst hb
      have hglue : (glueAt (starDigraph a a) none singleArc 0).IsTAS :=
        stronglyTAS_glue_isTAS (starDigraph_balanced_isStronglyTASAt a) singleArc_isTAS 0
      let e : Option (Fin a ⊕ Fin (a + 1)) ≃
          (Fin 2 ⊕ {x : Option (Fin a ⊕ Fin a) // x ≠ none}) :=
        { toFun := fun x => match x with
            | none => Sum.inl 0
            | some (Sum.inl i) => Sum.inr ⟨some (Sum.inl i), by simp⟩
            | some (Sum.inr j) =>
              if hj : j.1 < a then Sum.inr ⟨some (Sum.inr ⟨j.1, hj⟩), by simp⟩
              else Sum.inl 1
          invFun := fun y => match y with
            | Sum.inl 0 => none
            | Sum.inl 1 => some (Sum.inr ⟨a, Nat.lt_succ_self a⟩)
            | Sum.inr ⟨none, hne⟩ => False.elim (hne rfl)
            | Sum.inr ⟨some (Sum.inl i), _⟩ => some (Sum.inl i)
            | Sum.inr ⟨some (Sum.inr j), _⟩ => some (Sum.inr ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          left_inv := fun x => by
            cases x with
            | none => rfl
            | some s => cases s with
              | inl i => rfl
              | inr j =>
                dsimp
                split_ifs with hj
                · rfl
                · have : j.1 = a := by omega
                  have hja : (⟨a, Nat.lt_succ_self a⟩ : Fin (a + 1)) = j := Fin.ext this.symm
                  rw [hja]
          right_inv := fun y => by
            cases y with
            | inl i => fin_cases i <;> simp
            | inr x =>
              rcases x with ⟨x, hx⟩
              cases x with
              | none => exact False.elim (hx rfl)
              | some s => cases s with
                | inl i => rfl
                | inr j => simp [j.2] }
      have hc : ((glueAt (starDigraph a a) none singleArc 0).comap e).IsTAS :=
        (isTAS_comap_iff (glueAt (starDigraph a a) none singleArc 0) e).mpr hglue
      refine (isTAS_congr ?_).mpr hc
      intro x y
      cases x with
      | none =>
        cases y with
        | none => simp [starDigraph, comap, e, glueAt, singleArc]
        | some s => cases s with
          | inl i => simp [starDigraph, comap, e, glueAt, singleArc]
          | inr j =>
            dsimp [starDigraph, comap, e]
            split_ifs <;> simp [glueAt, singleArc]
      | some s => cases s with
        | inl i =>
          cases y with
          | none => simp [starDigraph, comap, e, glueAt, singleArc]
          | some s' => cases s' with
            | inl i' => simp [starDigraph, comap, e, glueAt, singleArc]
            | inr j' =>
              dsimp [starDigraph, comap, e]
              split_ifs <;> simp [glueAt, singleArc]
        | inr j =>
          cases y with
          | none =>
            dsimp [starDigraph, comap, e]
            split_ifs <;> simp [glueAt, singleArc]
          | some s' => cases s' with
            | inl i' =>
              dsimp [starDigraph, comap, e]
              split_ifs <;> simp [glueAt, singleArc]
            | inr j' =>
              dsimp [starDigraph, comap, e]
              split_ifs <;> simp [glueAt, singleArc]
    · have ha : a = b + 1 := by omega
      subst ha
      have h1 : (starDigraph b (b + 1)).IsTAS :=
        starDigraph_isTAS_of_diff_le_one ⟨by omega, by omega⟩
      have hrev : (starDigraph b (b + 1)).reverse.IsTAS :=
        (isTAS_reverse_iff (starDigraph b (b + 1))).mpr h1
      let e : Option (Fin (b + 1) ⊕ Fin b) ≃ Option (Fin b ⊕ Fin (b + 1)) :=
        Equiv.optionCongr (Equiv.sumComm _ _)
      have hc : ((starDigraph b (b + 1)).reverse.comap e).IsTAS :=
        (isTAS_comap_iff (starDigraph b (b + 1)).reverse e).mpr hrev
      refine (isTAS_congr ?_).mpr hc
      intro x y
      cases x with
      | none =>
        cases y with
        | none => simp [starDigraph, comap, reverse, e]
        | some s => cases s <;> simp [starDigraph, comap, reverse, e]
      | some s => cases s with
        | inl i =>
          cases y with
          | none => simp [starDigraph, comap, reverse, e]
          | some s' => cases s' <;> simp [starDigraph, comap, reverse, e]
        | inr j =>
          cases y with
          | none => simp [starDigraph, comap, reverse, e]
          | some s' => cases s' <;> simp [starDigraph, comap, reverse, e]

end Digraph
end TasTrees
