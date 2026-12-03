import TasTrees.Forest
import TasTrees.Entropy

/-!
# Tree Entropy Identity and Markov Lifting for Oriented Forests

This module establishes:
1. `ent_uniform_hom_forest` (Chen–Clemen–Noel Lemma 4.25): exact entropy formula
   for a uniformly random homomorphism from an oriented forest `D` to `G`,
2. `exists_markov_lift_forest` & `forestEntVal_le_log_homCount`: Markov tree
   lifting construction and `forestEntVal μ C ψ ≤ log (hom(C, G))`,
3. `attEntVal_pair_le_log_homCount`: attached isomorphic pair entropy bound
   `attEntVal μ C r h ψ_in + attEntVal μ C r h ψ_out ≤ 2 log (hom(C, G)) - 2 log 2`.
-/

open Finset BigOperators TasTrees.Entropy

namespace TasTrees
namespace Digraph

universe uV uU uW
variable {V : Type uV} {U : Type uU} {W : Type uW}

/-- Vertex marginal entropy `H(φ(v))`. -/
noncomputable def vEnt [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (μ : ProbDist (V → W)) (v : V) : ℝ :=
  (μ.push (fun f => f v)).ent

/-- Edge marginal entropy `H(φ(u), φ(v))`. -/
noncomputable def eEnt [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (μ : ProbDist (V → W)) (u v : V) : ℝ :=
  (μ.push (fun f => (f u, f v))).ent

lemma eEnt_comm [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (μ : ProbDist (V → W)) (u v : V) :
    eEnt μ u v = eEnt μ v u := by
  classical
  unfold eEnt
  rw [← ProbDist.ent_push_prod_swap (μ.push (fun f => (f u, f v))), ProbDist.push_comp]
  rfl

lemma vEnt_le_log_card [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
    (μ : ProbDist (V → W)) (v : V) :
    vEnt μ v ≤ Real.log (Fintype.card W : ℝ) := by
  unfold vEnt
  have h := ProbDist.ent_le_log_card (μ.push (fun f => f v)) (S := Finset.univ)
    Finset.univ_nonempty (fun x hx => False.elim (hx (mem_univ x)))
  simpa using h

/-- Forest entropy functional of `(C, ψ)` with respect to `μ`:
`∑_{(a,b) ∈ A(C)} H(φ(ψ a), φ(ψ b)) - ∑_{x ∈ U} (udeg C x - 1) H(φ(ψ x))`. -/
noncomputable def forestEntVal [Fintype V] [DecidableEq V] [Fintype U] [Fintype W] [DecidableEq W]
    (μ : ProbDist (V → W)) (C : Digraph U) [DecidableRel C.Adj] (ψ : U → V) : ℝ :=
  (∑ e ∈ C.arcFinset, eEnt μ (ψ e.1) (ψ e.2)) -
  (∑ x : U, ((C.udeg x : ℝ) - 1) * vEnt μ (ψ x))

/-- Attached entropy functional of `(C, r, h, ψ)`:
`forestEntVal μ C ψ + H(φ(ψ r), φ(h)) - H(φ(ψ r)) - H(φ(h))`. -/
noncomputable def attEntVal [Fintype V] [DecidableEq V] [Fintype U] [Fintype W] [DecidableEq W]
    (μ : ProbDist (V → W)) (C : Digraph U) [DecidableRel C.Adj]
    (r : U) (h : V) (ψ : U → V) : ℝ :=
  forestEntVal μ C ψ + eEnt μ (ψ r) h - vEnt μ (ψ r) - vEnt μ h

/-- Equivalence splitting `U → W` at a vertex `ℓ : U` into `({x : U // x ≠ ℓ} → W) × W`. -/
def splitFunAt [DecidableEq U] (ℓ : U) : (U → W) ≃ (({x : U // x ≠ ℓ} → W) × W) where
  toFun f := (fun x => f x.1, f ℓ)
  invFun p x := if hx : x = ℓ then p.2 else p.1 ⟨x, hx⟩
  left_inv f := by funext x; dsimp; by_cases hx : x = ℓ <;> simp [hx]
  right_inv p := by
    ext x
    · dsimp; simp [x.2]
    · simp

/-- Splitting a forest `C` at a leaf `ℓ` with unique neighbor `p` updates `forestEntVal` by
`+ eEnt μ (ψ p) (ψ ℓ) - vEnt μ (ψ p)`. -/
lemma forestEntVal_split_leaf [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (μ : ProbDist (V → W)) (C : Digraph U) [DecidableRel C.Adj] (hC : C.IsOriented)
    (ψ : U → V) (ℓ p : U) (hne : ℓ ≠ p) (hleaf : ∀ x, C.underlying.Adj x ℓ ↔ x = p) :
    forestEntVal μ C ψ =
      forestEntVal μ (C.induce (· ≠ ℓ)) (fun x => ψ x.1) +
        eEnt μ (ψ p) (ψ ℓ) - vEnt μ (ψ p) := by
  let U' := {x : U // x ≠ ℓ}
  let C' := C.induce (· ≠ ℓ)
  -- 1. Arcs of `C`: arcs of `C'` plus the unique arc between `p` and `ℓ`!
  have hpℓ : C.Adj p ℓ ∨ C.Adj ℓ p := (hleaf p).mpr rfl
  let emb : (U' × U') ↪ (U × U) :=
    ⟨fun q => (q.1.1, q.2.1), fun a b h => by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)⟩
  have harc_sum : ∑ e ∈ C.arcFinset, eEnt μ (ψ e.1) (ψ e.2) =
      (∑ e ∈ C'.arcFinset, eEnt μ (ψ e.1.1) (ψ e.2.1)) + eEnt μ (ψ p) (ψ ℓ) := by
    rcases hpℓ with hdir | hdir
    · have hnot : (p, ℓ) ∉ C'.arcFinset.map emb := by
        rw [mem_map]; rintro ⟨⟨a, b⟩, _, h⟩
        have hb : b.1 = ℓ := congrArg Prod.snd h
        exact b.2 hb
      have heq : C.arcFinset = insert (p, ℓ) (C'.arcFinset.map emb) := by
        ext ⟨a, b⟩
        rw [mem_arcFinset, mem_insert, mem_map]
        constructor
        · intro hab
          by_cases ha : a = ℓ
          · have hbp : b = p := (hleaf b).mp (Or.inr (ha ▸ hab))
            exact False.elim (hC p ℓ hdir (ha ▸ hbp ▸ hab))
          · by_cases hb : b = ℓ
            · subst hb
              have hap : a = p := (hleaf a).mp (Or.inl hab)
              subst hap; exact Or.inl rfl
            · exact Or.inr ⟨(⟨a, ha⟩, ⟨b, hb⟩), by rw [mem_arcFinset]; exact hab, rfl⟩
        · rintro (h | ⟨⟨x, y⟩, hxy, h⟩)
          · cases h; exact hdir
          · rw [mem_arcFinset] at hxy
            change (x.1, y.1) = (a, b) at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact hxy
      rw [heq, Finset.sum_insert hnot, Finset.sum_map, add_comm]
      rfl
    · have hnot : (ℓ, p) ∉ C'.arcFinset.map emb := by
        rw [mem_map]; rintro ⟨⟨a, b⟩, _, h⟩
        have ha : a.1 = ℓ := congrArg Prod.fst h
        exact a.2 ha
      have heq : C.arcFinset = insert (ℓ, p) (C'.arcFinset.map emb) := by
        ext ⟨a, b⟩
        rw [mem_arcFinset, mem_insert, mem_map]
        constructor
        · intro hab
          by_cases ha : a = ℓ
          · subst ha
            have hbp : b = p := (hleaf b).mp (Or.inr hab)
            subst hbp; exact Or.inl rfl
          · by_cases hb : b = ℓ
            · have hap : a = p := (hleaf a).mp (Or.inl (hb ▸ hab))
              exact False.elim (hC ℓ p hdir (hb ▸ hap ▸ hab))
            · exact Or.inr ⟨(⟨a, ha⟩, ⟨b, hb⟩), by rw [mem_arcFinset]; exact hab, rfl⟩
        · rintro (h | ⟨⟨x, y⟩, hxy, h⟩)
          · cases h; exact hdir
          · rw [mem_arcFinset] at hxy
            change (x.1, y.1) = (a, b) at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact hxy
      rw [heq, Finset.sum_insert hnot, Finset.sum_map, eEnt_comm μ (ψ ℓ) (ψ p), add_comm]
      rfl
  -- 2. Vertex degree terms: `udeg C ℓ = 1`, `udeg C p = udeg C' p + 1`, others unchanged!
  have hdeg_ℓ : C.udeg ℓ = 1 := by
    unfold udeg
    have hfilt : Finset.univ.filter (fun x => C.Adj x ℓ ∨ C.Adj ℓ x) = {p} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact hleaf x
    rw [hfilt, Finset.card_singleton]
  have hdeg_other : ∀ x : U', C.udeg x.1 = C'.udeg x + if x.1 = p then 1 else 0 := by
    intro x
    let S' := Finset.univ.filter (fun y : U' => C.Adj y.1 x.1 ∨ C.Adj x.1 y.1)
    let eU : U' ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
    have hnot : ℓ ∉ S'.map eU := by
      rw [mem_map]; rintro ⟨y, _, hy⟩; exact y.2 hy
    by_cases hxp : x.1 = p
    · have hi : (if x.1 = p then 1 else 0) = 1 := by simp [hxp]
      rw [hi]
      have heq : Finset.univ.filter (fun y : U => C.Adj y x.1 ∨ C.Adj x.1 y) =
          insert ℓ (S'.map eU) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, S', eU]
        constructor
        · intro hy
          by_cases hyℓ : y = ℓ
          · exact Or.inl hyℓ
          · exact Or.inr ⟨⟨y, hyℓ⟩, hy, rfl⟩
        · rintro (rfl | ⟨z, hz, rfl⟩)
          · rw [hxp]; exact hpℓ.symm
          · exact hz
      unfold udeg
      rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map]
      rfl
    · have hi : (if x.1 = p then 1 else 0) = 0 := by simp [hxp]
      rw [hi, add_zero]
      have heq : Finset.univ.filter (fun y : U => C.Adj y x.1 ∨ C.Adj x.1 y) = S'.map eU := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_map, S', eU]
        constructor
        · intro hy
          have hyℓ : y ≠ ℓ := by
            intro h; subst h
            exact hxp ((hleaf x.1).mp hy.symm)
          exact ⟨⟨y, hyℓ⟩, hy, rfl⟩
        · rintro ⟨z, hz, rfl⟩; exact hz
      unfold udeg
      rw [heq, Finset.card_map]
      rfl
  have hv_sum : ∑ x : U, ((C.udeg x : ℝ) - 1) * vEnt μ (ψ x) =
      (∑ x : U', ((C'.udeg x : ℝ) - 1) * vEnt μ (ψ x.1)) + vEnt μ (ψ p) := by
    have hsplit : ∑ x : U, ((C.udeg x : ℝ) - 1) * vEnt μ (ψ x) =
        ((C.udeg ℓ : ℝ) - 1) * vEnt μ (ψ ℓ) +
        ∑ x : U', ((C.udeg x.1 : ℝ) - 1) * vEnt μ (ψ x.1) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ ℓ)]
      congr 1
      refine (Finset.sum_bij (fun (x : U') _ => x.1) ?_ ?_ ?_ ?_).symm
      · intro x _; exact mem_erase.mpr ⟨x.2, mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro y hy; exact ⟨⟨y, (mem_erase.mp hy).1⟩, mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsplit, hdeg_ℓ, Nat.cast_one, sub_self, zero_mul, zero_add]
    have hterm : ∀ x : U', ((C.udeg x.1 : ℝ) - 1) * vEnt μ (ψ x.1) =
        ((C'.udeg x : ℝ) - 1) * vEnt μ (ψ x.1) + if x.1 = p then vEnt μ (ψ p) else 0 := by
      intro x
      rw [hdeg_other x]
      by_cases hxp : x.1 = p
      · simp [hxp]; ring
      · simp [hxp]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    have hp_sub : (⟨p, hne.symm⟩ : U') ∈ (Finset.univ : Finset U') := mem_univ _
    rw [Finset.sum_eq_single ⟨p, hne.symm⟩]
    · simp
    · intro x _ hne'; have hx : x.1 ≠ p := fun h => hne' (Subtype.ext h); simp [hx]
    · intro h; exact False.elim (h hp_sub)
  unfold forestEntVal
  rw [harc_sum, hv_sum]
  ring

/-- Product distribution on `U → W` from marginal distributions `ν_x : ProbDist W`. -/
noncomputable def prodFunDist [Fintype U] [DecidableEq U] [Fintype W]
    (ν : U → ProbDist W) : ProbDist (U → W) where
  p g := ∏ x : U, (ν x).p (g x)
  nonneg g := Finset.prod_nonneg fun x _ => (ν x).nonneg (g x)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun x y => (ν x).p y)]
    exact Finset.prod_eq_one fun x _ => (ν x).sum_eq_one

lemma prodFunDist_push [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (ν : U → ProbDist W) (x₀ : U) :
    (prodFunDist ν).push (fun g => g x₀) = ν x₀ := by
  have hp : ∀ y : W, ((prodFunDist ν).push (fun g => g x₀)).p y = (ν x₀).p y := by
    intro y
    dsimp [ProbDist.push, prodFunDist]
    let U' := {x : U // x ≠ x₀}
    have hbij : ∑ g ∈ Finset.univ.filter (fun g : U → W => g x₀ = y), ∏ x : U, (ν x).p (g x) =
        ∑ g' : U' → W, (ν x₀).p y * ∏ x : U', (ν x.1).p (g' x) := by
      refine Finset.sum_bij (fun g _ => fun x : U' => g x.1) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro g₁ h1 g₂ h2 h
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        funext x
        by_cases hx : x = x₀
        · rw [hx, h1, h2]
        · exact congrFun h ⟨x, hx⟩
      · intro g' _
        refine ⟨fun x => if hx : x = x₀ then y else g' ⟨x, hx⟩, by simp, ?_⟩
        funext x; simp [x.2]
      · intro g hg
        simp only [mem_filter, mem_univ, true_and] at hg
        rw [← Finset.mul_prod_erase _ _ (mem_univ x₀), hg]
        congr 1
        -- Direct bijection with `U'`
        refine (Finset.prod_bij (fun (x : U') _ => x.1) ?_ ?_ ?_ ?_).symm
        · intro x _; exact mem_erase.mpr ⟨x.2, mem_univ _⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro z hz; exact ⟨⟨z, (mem_erase.mp hz).1⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
    rw [hbij, ← Finset.mul_sum, ← Fintype.prod_sum (fun (x : U') w => (ν x.1).p w)]
    have h1 : ∏ x : U', ∑ w : W, (ν x.1).p w = 1 :=
      Finset.prod_eq_one fun x _ => (ν x.1).sum_eq_one
    rw [h1, mul_one]
  cases h1 : (prodFunDist ν).push (fun g => g x₀)
  cases h2 : ν x₀
  congr 1; funext y
  have := hp y; rw [h1, h2] at this; exact this

lemma ent_prodFunDist [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (ν : U → ProbDist W) :
    (prodFunDist ν).ent = ∑ x : U, (ν x).ent := by
  -- Proof by induction on `n = Fintype.card U`!
  suffices h : ∀ n (U : Type uU) [Fintype U] [DecidableEq U] (ν : U → ProbDist W),
      Fintype.card U = n → (prodFunDist ν).ent = ∑ x : U, (ν x).ent from
    h (Fintype.card U) U ν rfl
  intro n
  induction n with
  | zero =>
    intro U _ _ ν hcard
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
    unfold ProbDist.ent prodFunDist
    simp [Finset.univ_eq_empty]
  | succ k ih =>
    intro U _ _ ν hcard
    have hne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨ℓ⟩ := hne
    let U' := {x : U // x ≠ ℓ}
    have hcard' : Fintype.card U' = k := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
    let ν' : U' → ProbDist W := fun x => ν x.1
    let μ' := prodFunDist ν'
    let q : ProbDist (Unit × W) :=
      { p := fun z => (ν ℓ).p z.2
        nonneg := fun z => (ν ℓ).nonneg z.2
        sum_eq_one := by rw [Fintype.sum_prod_type]; simp [(ν ℓ).sum_eq_one] }
    have hmarg : μ'.push (fun _ => ()) = q.push Prod.fst := by
      have hp : ∀ u : Unit, (μ'.push (fun _ => ())).p u = (q.push Prod.fst).p u := by
        intro u; cases u
        dsimp [ProbDist.push, q]
        rw [Finset.filter_true_of_mem (fun _ _ => rfl), μ'.sum_eq_one]
        rw [show (Finset.univ.filter (fun p : Unit × W => p.1 = ())) = Finset.univ by ext ⟨u, _⟩; cases u; simp]
        rw [Fintype.sum_prod_type]; simp [(ν ℓ).sum_eq_one]
      cases h1 : μ'.push (fun _ => ())
      cases h2 : q.push Prod.fst
      congr 1; funext u; have := hp u; rw [h1, h2] at this; exact this
    have heq_dist : (prodFunDist ν).push (splitFunAt ℓ) = ProbDist.markovExtend μ' (fun _ => ()) q hmarg := by
      have hp : ∀ z : (U' → W) × W,
          ((prodFunDist ν).push (splitFunAt ℓ)).p z =
          (ProbDist.markovExtend μ' (fun _ => ()) q hmarg).p z := by
        rintro ⟨g', y⟩
        have hlhs : ((prodFunDist ν).push (splitFunAt ℓ)).p (g', y) =
            (prodFunDist ν).p ((splitFunAt ℓ).symm (g', y)) := by
          dsimp [ProbDist.push]
          have hfilt : Finset.univ.filter (fun f => splitFunAt ℓ f = (g', y)) =
              {(splitFunAt ℓ).symm (g', y)} := by
            ext f; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ((splitFunAt ℓ).eq_symm_apply).symm
          rw [hfilt, Finset.sum_singleton]
        rw [hlhs]
        dsimp only [ProbDist.markovExtend]
        have hq1 : (q.push Prod.fst).p () = 1 := by
          rw [ProbDist.push_fst_p]; dsimp [q]; exact (ν ℓ).sum_eq_one
        simp only [hq1, one_ne_zero, ↓reduceIte, div_one]
        dsimp [prodFunDist, μ', ν', q, splitFunAt]
        rw [← Finset.mul_prod_erase _ _ (mem_univ ℓ)]
        simp only [↓reduceDIte, mul_comm]
        congr 1
        refine (Finset.prod_bij (fun (x : U') _ => x.1) ?_ ?_ ?_ ?_).symm
        · intro x _; exact mem_erase.mpr ⟨x.2, mem_univ _⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro z hz; exact ⟨⟨z, (mem_erase.mp hz).1⟩, mem_univ _, rfl⟩
        · intro x _; simp [x.2]
      cases h1 : (prodFunDist ν).push (splitFunAt ℓ)
      cases h2 : ProbDist.markovExtend μ' (fun _ => ()) q hmarg
      congr 1; funext z; have := hp z; rw [h1, h2] at this; exact this
    have hent_eq : (prodFunDist ν).ent = μ'.ent + q.ent - (q.push Prod.fst).ent := by
      rw [← ProbDist.ent_push_equiv (prodFunDist ν) (splitFunAt ℓ), heq_dist,
        ProbDist.ent_markovExtend]
    have hq_ent : q.ent = (ν ℓ).ent := by
      unfold ProbDist.ent; rw [Fintype.sum_prod_type]; simp [q]
    have hq1_ent : (q.push Prod.fst).ent = 0 := by
      unfold ProbDist.ent
      have hq1 : (q.push Prod.fst).p () = 1 := by
        rw [ProbDist.push_fst_p]; dsimp [q]; exact (ν ℓ).sum_eq_one
      simp [hq1]
    rw [hent_eq, ih U' ν' hcard', hq_ent, hq1_ent, sub_zero]
    rw [← Finset.add_sum_erase _ _ (mem_univ ℓ), add_comm]
    congr 1
    refine Finset.sum_bij (fun (x : U') _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; exact mem_erase.mpr ⟨x.2, mem_univ _⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro z hz; exact ⟨⟨z, (mem_erase.mp hz).1⟩, mem_univ _, rfl⟩
    · intro _ _; rfl

/-- **Theorem 2 (Markov Tree Lifting)**: For any oriented forest `C` on `U`, homomorphism
`ψ : C → D`, and distribution `μ` supported on `D.homFinset G`, there exists a distribution `ν`
supported on `C.homFinset G` preserving all vertex marginals (`ν_x = μ_{ψ x}`) with
`ν.ent = forestEntVal μ C ψ`. -/
theorem exists_markov_lift_forest [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph V} [DecidableRel D.Adj] {G : Digraph W} [DecidableRel G.Adj]
    (μ : ProbDist (V → W)) (hμ : ∀ f, f ∉ D.homFinset G → μ.p f = 0) :
    ∀ {U : Type uU} [Fintype U] [DecidableEq U] (C : Digraph U) [DecidableRel C.Adj],
      C.IsForest → ∀ (ψ : U → V), C.IsHom D ψ →
      ∃ ν : ProbDist (U → W),
        (∀ g, g ∉ C.homFinset G → ν.p g = 0) ∧
        (∀ x : U, ν.push (fun g => g x) = μ.push (fun f => f (ψ x))) ∧
        ν.ent = forestEntVal μ C ψ := by
  -- Strong induction on `n = Fintype.card U`!
  suffices hmain : ∀ n {U : Type uU} [Fintype U] [DecidableEq U] (C : Digraph U) [DecidableRel C.Adj],
      Fintype.card U = n → C.IsForest → ∀ (ψ : U → V), C.IsHom D ψ →
      ∃ ν : ProbDist (U → W),
        (∀ g, g ∉ C.homFinset G → ν.p g = 0) ∧
        (∀ x : U, ν.push (fun g => g x) = μ.push (fun f => f (ψ x))) ∧
        ν.ent = forestEntVal μ C ψ from
    fun {U} _ _ C _ hC ψ hψ => hmain (Fintype.card U) C rfl hC ψ hψ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ C _ hcard hC ψ hψ
    by_cases harc : ∃ u v, C.Adj u v
    · -- Inductive case: peel off a leaf `ℓ` with unique neighbor `p`!
      obtain ⟨ℓ, p, hne, hleaf⟩ := hC.exists_leaf harc
      let U' := {x : U // x ≠ ℓ}
      let C' := C.induce (· ≠ ℓ)
      have hcard' : Fintype.card U' < n := by
        rw [← hcard, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨ℓ⟩
        omega
      obtain ⟨ν', hν'_supp, hν'_marg, hν'_ent⟩ :=
        ih (Fintype.card U') hcard' C' rfl (hC.induce _) (fun x => ψ x.1)
          (fun a b hab => hψ a.1 b.1 hab)
      let p' : U' := ⟨p, hne.symm⟩
      let q : ProbDist (W × W) := μ.push (fun f => (f (ψ p), f (ψ ℓ)))
      have hmarg : ν'.push (fun g' => g' p') = q.push Prod.fst := by
        rw [hν'_marg p', ProbDist.push_comp]; rfl
      let ν_pair := ProbDist.markovExtend ν' (fun g' => g' p') q hmarg
      let ν := ν_pair.push (splitFunAt ℓ).symm
      refine ⟨ν, ?_, ?_, ?_⟩
      · -- 1) Support of `ν` lies inside `C.homFinset G`!
        intro g hg
        rw [mem_homFinset] at hg
        dsimp [ν, ProbDist.push]
        refine Finset.sum_eq_zero fun z hz => ?_
        simp only [mem_filter, mem_univ, true_and] at hz
        have hzg : z = splitFunAt ℓ g := by rw [← hz, Equiv.apply_symm_apply]
        subst hzg
        dsimp only [ν_pair, ProbDist.markovExtend, splitFunAt]
        split_ifs with h0
        · rfl
        · by_cases hg' : (fun x : U' => g x.1) ∈ C'.homFinset G
          · -- Since `g ∉ Hom(C, G)` while `g|_{U'} ∈ Hom(C', G)`, the arc between `p` and `ℓ` fails!
            have hfail : ¬ ((C.Adj p ℓ → G.Adj (g p) (g ℓ)) ∧ (C.Adj ℓ p → G.Adj (g ℓ) (g p))) := by
              intro ⟨h1, h2⟩
              apply hg
              intro a b hab
              by_cases ha : a = ℓ
              · subst ha
                have hbp : b = p := (hleaf b).mp (Or.inr hab)
                subst hbp; exact h2 hab
              · by_cases hb : b = ℓ
                · subst hb
                  have hap : a = p := (hleaf a).mp (Or.inl hab)
                  subst hap; exact h1 hab
                · exact (mem_homFinset C' G _).mp hg' ⟨a, ha⟩ ⟨b, hb⟩ hab
            -- Hence `q.p (g p, g ℓ) = 0`!
            have hq0 : q.p (g p, g ℓ) = 0 := by
              rw [ProbDist.push_p_eq_zero_iff]
              intro f hf
              have hfp : f (ψ p) = g p := congrArg Prod.fst hf
              have hfℓ : f (ψ ℓ) = g ℓ := congrArg Prod.snd hf
              apply hμ f
              rw [mem_homFinset]
              intro hfhom
              apply hfail
              refine ⟨fun h1 => ?_, fun h2 => ?_⟩
              · rw [← hfp, ← hfℓ]; exact hfhom _ _ (hψ p ℓ h1)
              · rw [← hfp, ← hfℓ]; exact hfhom _ _ (hψ ℓ p h2)
            simp [p', hq0]
          · have hz : ν'.p (fun x : U' => g x.1) = 0 := hν'_supp _ hg'
            change ν'.p (fun x : U' => g x.1) * _ = 0
            rw [hz, zero_mul]
      · -- 2) Vertex marginals match `μ.push (fun f => f (ψ x))`!
        intro x
        rw [ProbDist.push_comp]
        by_cases hx : x = ℓ
        · rw [hx]
          have hfn : ((fun g : U → W => g ℓ) ∘ (splitFunAt ℓ).symm) = Prod.snd ∘ (fun z : (U' → W) × W => (z.1 p', z.2)) := by
            funext ⟨g', y⟩; simp [splitFunAt]
          rw [hfn, ← ProbDist.push_comp, ProbDist.markovExtend_push_pair, ProbDist.push_comp]
          rfl
        · have hfn : ((fun g : U → W => g x) ∘ (splitFunAt ℓ).symm) = (fun g' : U' → W => g' ⟨x, hx⟩) ∘ Prod.fst := by
            funext ⟨g', y⟩; simp [splitFunAt, hx]
          rw [hfn, ← ProbDist.push_comp, ProbDist.markovExtend_push_fst, hν'_marg ⟨x, hx⟩]
      · -- 3) Entropy equals `forestEntVal μ C ψ`!
        rw [ProbDist.ent_push_equiv, ProbDist.ent_markovExtend, hν'_ent,
          forestEntVal_split_leaf μ C hC.1 ψ ℓ p hne hleaf]
        have hq1 : (q.push Prod.fst).ent = vEnt μ (ψ p) := by
          unfold vEnt; rw [ProbDist.push_comp]; rfl
        rw [hq1]
        rfl
    · -- Base case: `C` has no arcs! Use independent product distribution `prodFunDist`.
      have hno : ∀ u v, ¬ C.Adj u v := fun u v h => harc ⟨u, v, h⟩
      let ν := prodFunDist (fun x : U => μ.push (fun f => f (ψ x)))
      refine ⟨ν, ?_, ?_, ?_⟩
      · intro g hg
        exfalso; apply hg; rw [mem_homFinset]; intro u v huv; exact False.elim (hno u v huv)
      · intro x; exact prodFunDist_push _ x
      · rw [ent_prodFunDist]
        unfold forestEntVal
        have harc0 : C.arcFinset = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp; rw [mem_arcFinset] at hp; exact hno p.1 p.2 hp
        have hdeg0 : ∀ x : U, C.udeg x = 0 := fun x => by
          unfold udeg
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _; rintro (h | h) <;> exact hno _ _ h
        simp only [harc0, Finset.sum_empty, zero_sub]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hdeg0 x]; simp [vEnt]

/-- Unattached Markov lifting upper bound: `forestEntVal μ C ψ ≤ Real.log (C.homCount G)`. -/
theorem forestEntVal_le_log_homCount [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]
    {D : Digraph V} [DecidableRel D.Adj] {G : Digraph W} [DecidableRel G.Adj]
    (μ : ProbDist (V → W)) (hμ : ∀ f, f ∉ D.homFinset G → μ.p f = 0)
    (C : Digraph U) [DecidableRel C.Adj] (hC : C.IsForest)
    (ψ : U → V) (hψ : C.IsHom D ψ) :
    (C.homFinset G).Nonempty ∧ forestEntVal μ C ψ ≤ Real.log (C.homCount G : ℝ) := by
  obtain ⟨ν, hsupp, _, hent⟩ := exists_markov_lift_forest μ hμ C hC ψ hψ
  have hne : (C.homFinset G).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ g : U → W, ν.p g = 0 :=
      Finset.sum_eq_zero fun g _ => hsupp g (by rw [hemp]; exact notMem_empty g)
    linarith [ν.sum_eq_one]
  refine ⟨hne, ?_⟩
  rw [← hent]
  exact ProbDist.ent_le_log_card ν hne hsupp

/-- **Theorem 3 (Attached Isomorphic Pair Lifting Bound)**:
For any oriented forest `C` with `r ∈ U`, `h ∈ V`, and `ψ_in, ψ_out : C → D` with
`D.Adj (ψ_in r) h` and `D.Adj h (ψ_out r)`:
`attEntVal μ C r h ψ_in + attEntVal μ C r h ψ_out ≤ 2 log (hom(C, G)) - 2 log 2`. -/
theorem attEntVal_pair_le_log_homCount [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]
    {D : Digraph V} [DecidableRel D.Adj] {G : Digraph W} [DecidableRel G.Adj] (hG : G.IsOriented)
    (μ : ProbDist (V → W)) (hμ : ∀ f, f ∉ D.homFinset G → μ.p f = 0)
    (C : Digraph U) [DecidableRel C.Adj] (hC : C.IsForest) (r : U) (h : V)
    (ψ_in ψ_out : U → V) (hψ_in : C.IsHom D ψ_in) (hψ_out : C.IsHom D ψ_out)
    (hatt_in : D.Adj (ψ_in r) h) (hatt_out : D.Adj h (ψ_out r)) :
    (C.homFinset G).Nonempty ∧
    attEntVal μ C r h ψ_in + attEntVal μ C r h ψ_out ≤
      2 * Real.log (C.homCount G : ℝ) - 2 * Real.log 2 := by
  -- Apply `exists_markov_lift_forest` to `isoPairGadget C r`!
  let ψP : Option (U ⊕ U) → V := fun o =>
    match o with
    | none => h
    | some (Sum.inl x) => ψ_in x
    | some (Sum.inr x) => ψ_out x
  have hψP : (isoPairGadget C r).IsHom D ψP := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact False.elim hab
      | some s => cases s with
        | inl _ => exact False.elim hab
        | inr y => change y = r at hab; subst hab; exact hatt_out
    | some s => cases s with
      | inl x =>
        cases b with
        | none => change x = r at hab; subst hab; exact hatt_in
        | some s' => cases s' with
          | inl y => exact hψ_in x y hab
          | inr _ => exact False.elim hab
      | inr x =>
        cases b with
        | none => exact False.elim hab
        | some s' => cases s' with
          | inl _ => exact False.elim hab
          | inr y => exact hψ_out x y hab
  obtain ⟨ν, hν_supp, hν_marg, hν_ent⟩ :=
    exists_markov_lift_forest μ hμ (isoPairGadget C r) (hC.isoPairGadget r) ψP hψP
  have hC_ne : (C.homFinset G).Nonempty := (forestEntVal_le_log_homCount μ hμ C hC ψ_in hψ_in).1
  refine ⟨hC_ne, ?_⟩
  -- Split `ν` into `(g none, g|_{U ⊕ U})` using `splitFunAt none` (swapped)!
  let eSplit : (Option (U ⊕ U) → W) ≃ (W × ({x : Option (U ⊕ U) // x ≠ none} → W)) :=
    (splitFunAt none).trans (Equiv.prodComm _ _)
  let ν' := ν.push eSplit
  have hν'_ent : ν'.ent = ν.ent := ProbDist.ent_push_equiv ν eSplit
  have hν'_fst : ν'.push Prod.fst = μ.push (fun f => f h) := by
    rw [ProbDist.push_comp]
    have hfn : Prod.fst ∘ eSplit = fun g => g none := by funext g; rfl
    rw [hfn, hν_marg none]
  -- Apply `ent_prod_sub_le_sum_log` to `ν'`!
  let S : W → Finset ({x : Option (U ⊕ U) // x ≠ none} → W) := fun t =>
    ((isoPairGadget C r).homFinset G |>.filter (fun g => g none = t)).image
      (fun g => fun x => g x.1)
  have hScard : ∀ t, (S t).card ≤ (isoPairGadget C r).homCountPin G none t := fun t =>
    Finset.card_image_le
  have hS_ne : ∀ t, 0 < (ν'.push Prod.fst).p t → (S t).Nonempty := by
    intro t ht
    rw [ProbDist.push_p_pos_iff] at ht
    obtain ⟨⟨t', rest⟩, rfl, hp⟩ := ht
    rw [ProbDist.push_p_pos_iff] at hp
    obtain ⟨g, hge, hgp⟩ := hp
    have hg_mem : g ∈ (isoPairGadget C r).homFinset G := by
      by_contra hnot; linarith [hν_supp g hnot]
    have hgn : g none = t' := by
      have := congrArg Prod.fst hge; simpa [eSplit, splitFunAt] using this
    exact ⟨fun x => g x.1, mem_image.mpr ⟨g, mem_filter.mpr ⟨hg_mem, hgn⟩, rfl⟩⟩
  have hS_supp : ∀ t rest, 0 < ν'.p (t, rest) → rest ∈ S t := by
    intro t rest hp
    rw [ProbDist.push_p_pos_iff] at hp
    obtain ⟨g, hge, hgp⟩ := hp
    have hg_mem : g ∈ (isoPairGadget C r).homFinset G := by
      by_contra hnot; linarith [hν_supp g hnot]
    have hgn : g none = t := by
      have := congrArg Prod.fst hge; simpa [eSplit, splitFunAt] using this
    have hgr : (fun x : {x : Option (U ⊕ U) // x ≠ none} => g x.1) = rest := by
      have := congrArg Prod.snd hge; simpa [eSplit, splitFunAt] using this
    exact mem_image.mpr ⟨g, mem_filter.mpr ⟨hg_mem, hgn⟩, hgr⟩
  have hcond := ProbDist.ent_prod_sub_le_sum_log ν' S hS_ne hS_supp
  -- Bound each `Real.log ((S t).card)` by `2 * Real.log (C.homCount G) - 2 * Real.log 2`!
  have hC_pos : (0 : ℝ) < (C.homCount G : ℝ) := Nat.cast_pos.mpr hC_ne.card_pos
  have hlog_bound : ∀ t, 0 < (ν'.push Prod.fst).p t →
      Real.log ((S t).card : ℝ) ≤ 2 * Real.log (C.homCount G : ℝ) - 2 * Real.log 2 := by
    intro t ht
    have hpos_S : (0 : ℝ) < ((S t).card : ℝ) := Nat.cast_pos.mpr (hS_ne t ht).card_pos
    have hle1 : ((S t).card : ℝ) ≤ ((isoPairGadget C r).homCountPin G none t : ℝ) := by
      exact_mod_cast hScard t
    have hle2 := homCountPin_isoPairGadget_le C r G hG t
    have hle3 : ((S t).card : ℝ) ≤ (1 / 4 : ℝ) * (C.homCount G : ℝ) ^ 2 := le_trans hle1 hle2
    calc
      Real.log ((S t).card : ℝ)
          ≤ Real.log ((1 / 4 : ℝ) * (C.homCount G : ℝ) ^ 2) :=
        Real.log_le_log hpos_S hle3
      _ = Real.log (1 / 4 : ℝ) + Real.log ((C.homCount G : ℝ) ^ 2) :=
        Real.log_mul (by norm_num) (ne_of_gt (pow_pos hC_pos 2))
      _ = 2 * Real.log (C.homCount G : ℝ) - 2 * Real.log 2 := by
        rw [Real.log_pow, show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
        push_cast; ring
  have hsub_le : ν'.ent - (ν'.push Prod.fst).ent ≤ 2 * Real.log (C.homCount G : ℝ) - 2 * Real.log 2 := by
    calc
      ν'.ent - (ν'.push Prod.fst).ent
          ≤ ∑ t : W, if 0 < (ν'.push Prod.fst).p t
              then (ν'.push Prod.fst).p t * Real.log ((S t).card : ℝ) else 0 := hcond
      _ ≤ ∑ t : W, (ν'.push Prod.fst).p t * (2 * Real.log (C.homCount G : ℝ) - 2 * Real.log 2) := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases ht : 0 < (ν'.push Prod.fst).p t
        · simp only [ht, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hlog_bound t ht) (le_of_lt ht)
        · simp only [ht, ↓reduceIte]
          have h0 : (ν'.push Prod.fst).p t = 0 :=
            le_antisymm (not_lt.mp ht) ((ν'.push Prod.fst).nonneg t)
          rw [h0, zero_mul]
      _ = 2 * Real.log (C.homCount G : ℝ) - 2 * Real.log 2 := by
        rw [← Finset.sum_mul, (ν'.push Prod.fst).sum_eq_one, one_mul]
  -- Finally identify `forestEntVal μ (isoPairGadget C r) ψP - vEnt μ h = attEntVal_in + attEntVal_out`!
  have hval_eq : forestEntVal μ (isoPairGadget C r) ψP - vEnt μ h =
      attEntVal μ C r h ψ_in + attEntVal μ C r h ψ_out := by
    -- Compute arc sum and vertex degree sum of `isoPairGadget C r` directly!
    let eL : (U × U) ↪ (Option (U ⊕ U) × Option (U ⊕ U)) :=
      ⟨fun q => (some (Sum.inl q.1), some (Sum.inl q.2)), fun a b heq => by
        cases a; cases b; simp only [Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq] at heq
        exact Prod.ext heq.1 heq.2⟩
    let eR : (U × U) ↪ (Option (U ⊕ U) × Option (U ⊕ U)) :=
      ⟨fun q => (some (Sum.inr q.1), some (Sum.inr q.2)), fun a b heq => by
        cases a; cases b; simp only [Prod.mk.injEq, Option.some.injEq, Sum.inr.injEq] at heq
        exact Prod.ext heq.1 heq.2⟩
    let S₁ := C.arcFinset.map eL
    let S₂ := C.arcFinset.map eR
    let S₃ : Finset (Option (U ⊕ U) × Option (U ⊕ U)) :=
      {(some (Sum.inl r), none), (none, some (Sum.inr r))}
    have harcs : (isoPairGadget C r).arcFinset = S₁ ∪ S₂ ∪ S₃ := by
      ext ⟨a, b⟩
      rw [mem_arcFinset, mem_union, mem_union, mem_map, mem_map, mem_insert, mem_singleton]
      cases a with
      | none => cases b with
        | none =>
          constructor
          · intro h0; exact False.elim h0
          · rintro ((⟨_, _, h0⟩ | ⟨_, _, h0⟩) | h0 | h0) <;> cases h0
        | some s => cases s with
          | inl _ =>
            constructor
            · intro h0; exact False.elim h0
            · rintro ((⟨_, _, h0⟩ | ⟨_, _, h0⟩) | h0 | h0) <;> cases h0
          | inr y =>
            constructor
            · intro h0; change y = r at h0; subst h0; exact Or.inr (Or.inr rfl)
            · rintro ((⟨_, _, h0⟩ | ⟨_, _, h0⟩) | h0 | h0) <;> cases h0; rfl
      | some s => cases s with
        | inl x => cases b with
          | none =>
            constructor
            · intro h0; change x = r at h0; subst h0; exact Or.inr (Or.inl rfl)
            · rintro ((⟨_, _, h0⟩ | ⟨_, _, h0⟩) | h0 | h0) <;> cases h0; rfl
          | some s' => cases s' with
            | inl y =>
              constructor
              · intro h0; exact Or.inl (Or.inl ⟨(x, y), by rw [mem_arcFinset]; exact h0, rfl⟩)
              · rintro ((⟨⟨p, q⟩, hpq, h0⟩ | ⟨_, _, h0⟩) | h0 | h0)
                · rw [mem_arcFinset] at hpq; cases h0; exact hpq
                · cases h0
                · cases h0
                · cases h0
            | inr _ =>
              constructor
              · intro h0; exact False.elim h0
              · rintro ((⟨_, _, h0⟩ | ⟨_, _, h0⟩) | h0 | h0) <;> cases h0
        | inr x => cases b with
          | none =>
            constructor
            · intro h0; exact False.elim h0
            · rintro ((⟨_, _, h0⟩ | ⟨_, _, h0⟩) | h0 | h0) <;> cases h0
          | some s' => cases s' with
            | inl _ =>
              constructor
              · intro h0; exact False.elim h0
              · rintro ((⟨_, _, h0⟩ | ⟨_, _, h0⟩) | h0 | h0) <;> cases h0
            | inr y =>
              constructor
              · intro h0; exact Or.inl (Or.inr ⟨(x, y), by rw [mem_arcFinset]; exact h0, rfl⟩)
              · rintro ((⟨_, _, h0⟩ | ⟨⟨p, q⟩, hpq, h0⟩) | h0 | h0)
                · cases h0
                · rw [mem_arcFinset] at hpq; cases h0; exact hpq
                · cases h0
                · cases h0
    have hd12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p h1 h2; rw [mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h0⟩; cases h0
    have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]; intro p h12 h3
      rw [mem_union, mem_map, mem_map] at h12
      simp only [S₃, mem_insert, mem_singleton] at h3
      rcases h12 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> rcases h3 with h0 | h0 <;> cases h0
    have harc_sum : ∑ e ∈ (isoPairGadget C r).arcFinset, eEnt μ (ψP e.1) (ψP e.2) =
        (∑ e ∈ C.arcFinset, eEnt μ (ψ_in e.1) (ψ_in e.2)) +
        (∑ e ∈ C.arcFinset, eEnt μ (ψ_out e.1) (ψ_out e.2)) +
        eEnt μ (ψ_in r) h + eEnt μ (ψ_out r) h := by
      rw [harcs, Finset.sum_union hd123, Finset.sum_union hd12, Finset.sum_map, Finset.sum_map]
      have hS3 : ∑ e ∈ S₃, eEnt μ (ψP e.1) (ψP e.2) = eEnt μ (ψ_in r) h + eEnt μ h (ψ_out r) := by
        exact Finset.sum_pair (by intro h0; cases h0)
      rw [hS3, eEnt_comm μ h (ψ_out r)]
      have hL : ∀ q : U × U, eL q = (some (Sum.inl q.1), some (Sum.inl q.2)) := fun _ => rfl
      have hR : ∀ q : U × U, eR q = (some (Sum.inr q.1), some (Sum.inr q.2)) := fun _ => rfl
      simp only [hL, hR, ψP]
      ring
    -- Vertex degrees of `isoPairGadget C r`:
    have hd_none : (isoPairGadget C r).udeg none = 2 := by
      unfold udeg
      have heq : Finset.univ.filter (fun o : Option (U ⊕ U) =>
          (isoPairGadget C r).Adj o none ∨ (isoPairGadget C r).Adj none o) =
          {some (Sum.inl r), some (Sum.inr r)} := by
        ext o
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        cases o with
        | none => simp [isoPairGadget]
        | some s => cases s with
          | inl x => simp [isoPairGadget]
          | inr x => simp [isoPairGadget]
      rw [heq, Finset.card_pair (by intro h0; cases h0)]
    have hd_inl : ∀ x : U, (isoPairGadget C r).udeg (some (Sum.inl x)) =
        C.udeg x + if x = r then 1 else 0 := by
      intro x
      let eInl : U ↪ Option (U ⊕ U) := ⟨fun y => some (Sum.inl y), fun a b h0 => by cases h0; rfl⟩
      have hE : ∀ a : U, eInl a = some (Sum.inl a) := fun _ => rfl
      let Sx := Finset.univ.filter (fun y : U => C.Adj y x ∨ C.Adj x y)
      have hnot : none ∉ Sx.map eInl := by rw [mem_map]; rintro ⟨_, _, h0⟩; cases h0
      unfold udeg
      by_cases hxr : x = r
      · have hi : (if x = r then 1 else 0) = 1 := by simp [hxr]
        rw [hi]
        have heq : Finset.univ.filter (fun o : Option (U ⊕ U) =>
            (isoPairGadget C r).Adj o (some (Sum.inl x)) ∨ (isoPairGadget C r).Adj (some (Sum.inl x)) o) =
            insert none (Sx.map eInl) := by
          ext o
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, Sx, hE]
          cases o with
          | none => simp [isoPairGadget, hxr]
          | some s => cases s with
            | inl y => simp [isoPairGadget]
            | inr y => simp [isoPairGadget]
        rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map]
      · have hi : (if x = r then 1 else 0) = 0 := by simp [hxr]
        rw [hi, add_zero]
        have heq : Finset.univ.filter (fun o : Option (U ⊕ U) =>
            (isoPairGadget C r).Adj o (some (Sum.inl x)) ∨ (isoPairGadget C r).Adj (some (Sum.inl x)) o) =
            Sx.map eInl := by
          ext o
          simp only [mem_filter, mem_univ, true_and, mem_map, Sx, hE]
          cases o with
          | none => simp [isoPairGadget, hxr]
          | some s => cases s with
            | inl y => simp [isoPairGadget]
            | inr y => simp [isoPairGadget]
        rw [heq, Finset.card_map]
    have hd_inr : ∀ x : U, (isoPairGadget C r).udeg (some (Sum.inr x)) =
        C.udeg x + if x = r then 1 else 0 := by
      intro x
      let eInr : U ↪ Option (U ⊕ U) := ⟨fun y => some (Sum.inr y), fun a b h0 => by cases h0; rfl⟩
      have hE : ∀ a : U, eInr a = some (Sum.inr a) := fun _ => rfl
      let Sx := Finset.univ.filter (fun y : U => C.Adj y x ∨ C.Adj x y)
      have hnot : none ∉ Sx.map eInr := by rw [mem_map]; rintro ⟨_, _, h0⟩; cases h0
      unfold udeg
      by_cases hxr : x = r
      · have hi : (if x = r then 1 else 0) = 1 := by simp [hxr]
        rw [hi]
        have heq : Finset.univ.filter (fun o : Option (U ⊕ U) =>
            (isoPairGadget C r).Adj o (some (Sum.inr x)) ∨ (isoPairGadget C r).Adj (some (Sum.inr x)) o) =
            insert none (Sx.map eInr) := by
          ext o
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, Sx, hE]
          cases o with
          | none => simp [isoPairGadget, hxr]
          | some s => cases s with
            | inl y => simp [isoPairGadget]
            | inr y => simp [isoPairGadget]
        rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map]
      · have hi : (if x = r then 1 else 0) = 0 := by simp [hxr]
        rw [hi, add_zero]
        have heq : Finset.univ.filter (fun o : Option (U ⊕ U) =>
            (isoPairGadget C r).Adj o (some (Sum.inr x)) ∨ (isoPairGadget C r).Adj (some (Sum.inr x)) o) =
            Sx.map eInr := by
          ext o
          simp only [mem_filter, mem_univ, true_and, mem_map, Sx, hE]
          cases o with
          | none => simp [isoPairGadget, hxr]
          | some s => cases s with
            | inl y => simp [isoPairGadget]
            | inr y => simp [isoPairGadget]
        rw [heq, Finset.card_map]
    have hv_sum : ∑ o : Option (U ⊕ U), (((isoPairGadget C r).udeg o : ℝ) - 1) * vEnt μ (ψP o) =
        vEnt μ h +
        (∑ x : U, ((C.udeg x : ℝ) - 1) * vEnt μ (ψ_in x)) + vEnt μ (ψ_in r) +
        (∑ x : U, ((C.udeg x : ℝ) - 1) * vEnt μ (ψ_out x)) + vEnt μ (ψ_out r) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type, hd_none]
      have hL : ∑ x : U, (((isoPairGadget C r).udeg (some (Sum.inl x)) : ℝ) - 1) * vEnt μ (ψ_in x) =
          (∑ x : U, ((C.udeg x : ℝ) - 1) * vEnt μ (ψ_in x)) + vEnt μ (ψ_in r) := by
        have hpt : ∀ x : U, (((isoPairGadget C r).udeg (some (Sum.inl x)) : ℝ) - 1) * vEnt μ (ψ_in x) =
            ((C.udeg x : ℝ) - 1) * vEnt μ (ψ_in x) + if x = r then vEnt μ (ψ_in r) else 0 := fun x => by
          rw [hd_inl x]; split_ifs with hx <;> simp [hx]; ring
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      have hR : ∑ x : U, (((isoPairGadget C r).udeg (some (Sum.inr x)) : ℝ) - 1) * vEnt μ (ψ_out x) =
          (∑ x : U, ((C.udeg x : ℝ) - 1) * vEnt μ (ψ_out x)) + vEnt μ (ψ_out r) := by
        have hpt : ∀ x : U, (((isoPairGadget C r).udeg (some (Sum.inr x)) : ℝ) - 1) * vEnt μ (ψ_out x) =
            ((C.udeg x : ℝ) - 1) * vEnt μ (ψ_out x) + if x = r then vEnt μ (ψ_out r) else 0 := fun x => by
          rw [hd_inr x]; split_ifs with hx <;> simp [hx]; ring
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      dsimp [ψP]
      rw [hL, hR]
      ring
    unfold attEntVal
    unfold forestEntVal
    rw [harc_sum, hv_sum]
    ring
  rw [← hval_eq, ← hν_ent, ← hν'_ent, show vEnt μ h = (ν'.push Prod.fst).ent by rw [hν'_fst]; rfl]
  exact hsub_le

/-- **Theorem 1 (Chen–Clemen–Noel Lemma 4.25)**: For any finite oriented forest `D` on `V`
and any product-weighted distribution `μ` on `D.homFinset G` (in particular, the uniform
distribution on `D.homFinset G`), `μ.ent = forestEntVal μ D id`. -/
theorem ent_factorized_forest [Fintype W] [DecidableEq W]
    {G : Digraph W} [DecidableRel G.Adj] :
    ∀ {V : Type uV} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      D.IsForest →
      ∀ (α : V → W → ℝ) (_hα : ∀ v w, 0 ≤ α v w)
        (hZ : 0 < ∑ f ∈ D.homFinset G, ∏ v : V, α v (f v)),
      let Z := ∑ f ∈ D.homFinset G, ∏ v : V, α v (f v)
      let μ : ProbDist (V → W) :=
        { p := fun f => if f ∈ D.homFinset G then (∏ v : V, α v (f v)) / Z else 0
          nonneg := fun f => by
            split_ifs
            · exact div_nonneg (Finset.prod_nonneg fun v _ => _hα v (f v)) (le_of_lt hZ)
            · exact le_rfl
          sum_eq_one := by
            rw [← Finset.sum_subset (Finset.subset_univ (D.homFinset G))]
            · rw [show ∑ x ∈ D.homFinset G, (if x ∈ D.homFinset G then (∏ v, α v (x v)) / Z else 0) =
                  (∑ x ∈ D.homFinset G, ∏ v, α v (x v)) / Z by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x hx => by simp [hx]]
              exact div_self (ne_of_gt hZ)
            · intro f _ hf; simp [hf] }
      μ.ent = forestEntVal μ D id := by
  suffices hmain : ∀ n {V : Type uV} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      Fintype.card V = n → D.IsForest →
      ∀ (α : V → W → ℝ) (hα : ∀ v w, 0 ≤ α v w)
        (hZ : 0 < ∑ f ∈ D.homFinset G, ∏ v : V, α v (f v)),
      let Z := ∑ f ∈ D.homFinset G, ∏ v : V, α v (f v)
      let μ : ProbDist (V → W) :=
        { p := fun f => if f ∈ D.homFinset G then (∏ v : V, α v (f v)) / Z else 0
          nonneg := fun f => by
            split_ifs
            · exact div_nonneg (Finset.prod_nonneg fun v _ => hα v (f v)) (le_of_lt hZ)
            · exact le_rfl
          sum_eq_one := by
            rw [← Finset.sum_subset (Finset.subset_univ (D.homFinset G))]
            · rw [show ∑ x ∈ D.homFinset G, (if x ∈ D.homFinset G then (∏ v, α v (x v)) / Z else 0) =
                  (∑ x ∈ D.homFinset G, ∏ v, α v (x v)) / Z by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x hx => by simp [hx]]
              exact div_self (ne_of_gt hZ)
            · intro f _ hf; simp [hf] }
      μ.ent = forestEntVal μ D id from
    fun {V} _ _ D _ hD α hα hZ => hmain (Fintype.card V) D rfl hD α hα hZ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ D _ hcard hD α hα hZ Z μ
    by_cases harc : ∃ u v, D.Adj u v
    · -- Peel off a leaf `ℓ` with unique neighbor `p`!
      obtain ⟨ℓ, p, hne, hleaf⟩ := hD.exists_leaf harc
      let V' := {v : V // v ≠ ℓ}
      let D' := D.induce (· ≠ ℓ)
      have hcard' : Fintype.card V' < n := by
        rw [← hcard, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨ℓ⟩
        omega
      let p' : V' := ⟨p, hne.symm⟩
      let β : W → W → ℝ := fun z y =>
        if (D.Adj p ℓ → G.Adj z y) ∧ (D.Adj ℓ p → G.Adj y z) then α ℓ y else 0
      let Sβ : W → ℝ := fun z => ∑ y : W, β z y
      have hβ_nn : ∀ z y, 0 ≤ β z y := fun z y => by
        dsimp [β]; split_ifs
        · exact hα ℓ y
        · exact le_rfl
      have hSβ_nn : ∀ z, 0 ≤ Sβ z := fun z => Finset.sum_nonneg fun y _ => hβ_nn z y
      let α' : V' → W → ℝ := fun v z => if v.1 = p then α p z * Sβ z else α v.1 z
      have hα'_nn : ∀ v z, 0 ≤ α' v z := fun v z => by
        dsimp [α']; split_ifs
        · exact mul_nonneg (hα p z) (hSβ_nn z)
        · exact hα v.1 z
      -- Key factorization: for any `f : V → W`, writing `(f', y) = splitFunAt ℓ f`:
      --   `(if f ∈ D.homFinset G then ∏ v, α v (f v) else 0) = (if f' ∈ D'.homFinset G then ∏ v : V', α v.1 (f' v) else 0) * β (f' p') y`!
      have hfac : ∀ f' : V' → W, ∀ y : W,
          (let f := (splitFunAt ℓ).symm (f', y)
           if f ∈ D.homFinset G then ∏ v : V, α v (f v) else 0) =
          (if f' ∈ D'.homFinset G then ∏ v : V', α v.1 (f' v) else 0) * β (f' p') y := by
        intro f' y
        dsimp only
        let f := (splitFunAt ℓ).symm (f', y)
        have hiff : f ∈ D.homFinset G ↔
            f' ∈ D'.homFinset G ∧ (D.Adj p ℓ → G.Adj (f' p') y) ∧ (D.Adj ℓ p → G.Adj y (f' p')) := by
          rw [mem_homFinset, mem_homFinset]
          have hfp : f p = f' p' := by simp [f, splitFunAt, hne.symm, p']
          have hfℓ : f ℓ = y := by simp [f, splitFunAt]
          constructor
          · intro hf
            refine ⟨fun a b hab => ?_, fun h1 => ?_, fun h2 => ?_⟩
            · have := hf a.1 b.1 hab; simpa [f, splitFunAt, a.2, b.2] using this
            · rw [← hfp, ← hfℓ]; exact hf p ℓ h1
            · rw [← hfp, ← hfℓ]; exact hf ℓ p h2
          · rintro ⟨hf', h1, h2⟩ a b hab
            by_cases ha : a = ℓ
            · subst ha
              have hbp : b = p := (hleaf b).mp (Or.inr hab)
              subst hbp; rw [hfℓ, hfp]; exact h2 hab
            · by_cases hb : b = ℓ
              · subst hb
                have hap : a = p := (hleaf a).mp (Or.inl hab)
                subst hap; rw [hfp, hfℓ]; exact h1 hab
              · have := hf' ⟨a, ha⟩ ⟨b, hb⟩ hab; simpa [f, splitFunAt, ha, hb] using this
        have hprod : ∏ v : V, α v (f v) = (∏ v : V', α v.1 (f' v)) * α ℓ y := by
          rw [← Finset.prod_erase_mul _ _ (mem_univ ℓ)]
          have hfℓ : f ℓ = y := by simp [f, splitFunAt]
          rw [hfℓ]
          congr 1
          refine (Finset.prod_bij (fun (v : V') _ => v.1) ?_ ?_ ?_ ?_).symm
          · intro v _; exact mem_erase.mpr ⟨v.2, mem_univ _⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro z hz; exact ⟨⟨z, (mem_erase.mp hz).1⟩, mem_univ _, rfl⟩
          · intro v _; simp [f, splitFunAt, v.2]
        change (if f ∈ D.homFinset G then ∏ v : V, α v (f v) else 0) =
          (if f' ∈ D'.homFinset G then ∏ v : V', α v.1 (f' v) else 0) * β (f' p') y
        by_cases h1 : f' ∈ D'.homFinset G
        · by_cases h2 : (D.Adj p ℓ → G.Adj (f' p') y) ∧ (D.Adj ℓ p → G.Adj y (f' p'))
          · have hf : f ∈ D.homFinset G := hiff.mpr ⟨h1, h2⟩
            simp only [hf, h1, ↓reduceIte, hprod]
            dsimp [β]
            split_ifs; rfl
          · have hf : f ∉ D.homFinset G := fun h => h2 (hiff.mp h).2
            simp only [hf, h1, β, h2, ↓reduceIte, mul_zero]
        · have hf : f ∉ D.homFinset G := fun h => h1 (hiff.mp h).1
          simp only [hf, h1, ↓reduceIte, zero_mul]
      have hprod' : ∀ f' : V' → W,
          ∏ v : V', α' v (f' v) = (∏ v : V', α v.1 (f' v)) * Sβ (f' p') := by
        intro f'
        rw [← Finset.prod_erase_mul Finset.univ (fun v : V' => α' v (f' v)) (mem_univ p'),
            ← Finset.prod_erase_mul Finset.univ (fun v : V' => α v.1 (f' v)) (mem_univ p')]
        have hrest : ∏ v ∈ Finset.univ.erase p', α' v (f' v) = ∏ v ∈ Finset.univ.erase p', α v.1 (f' v) := by
          refine Finset.prod_congr rfl fun v hv => ?_
          have hvp : v.1 ≠ p := fun h => (mem_erase.mp hv).1 (Subtype.ext h)
          simp [α', hvp]
        rw [hrest]; simp [α', p']; ring
      have hZ_eq : ∑ f' ∈ D'.homFinset G, ∏ v : V', α' v (f' v) = Z := by
        have h1 : Z = ∑ f : V → W, if f ∈ D.homFinset G then ∏ v : V, α v (f v) else 0 := by
          dsimp [Z]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1]
        have h2 : (∑ f : V → W, if f ∈ D.homFinset G then ∏ v : V, α v (f v) else 0) =
            ∑ f' : V' → W, ∑ y : W, (if f' ∈ D'.homFinset G then ∏ v : V', α v.1 (f' v) else 0) * β (f' p') y := by
          rw [← Fintype.sum_prod_type (f := fun z : (V' → W) × W =>
            (if z.1 ∈ D'.homFinset G then ∏ v : V', α v.1 (z.1 v) else 0) * β (z.1 p') z.2)]
          refine Fintype.sum_equiv (splitFunAt ℓ) _ _ fun f => ?_
          have h0 := hfac (splitFunAt ℓ f).1 (splitFunAt ℓ f).2
          have hsym : (splitFunAt ℓ).symm ((splitFunAt ℓ f).1, (splitFunAt ℓ f).2) = f :=
            (splitFunAt ℓ).symm_apply_apply f
          rw [hsym] at h0
          exact h0
        rw [h2]
        have h3 : (∑ f' : V' → W, ∑ y : W,
            (if f' ∈ D'.homFinset G then ∏ v : V', α v.1 (f' v) else 0) * β (f' p') y) =
            ∑ f' : V' → W, if f' ∈ D'.homFinset G then ∏ v : V', α' v (f' v) else 0 := by
          refine Finset.sum_congr rfl fun f' _ => ?_
          rw [← Finset.mul_sum]
          by_cases hf' : f' ∈ D'.homFinset G
          · simp [hf', Sβ, hprod' f']
          · simp [hf']
        rw [h3, ← Finset.sum_subset (Finset.subset_univ (D'.homFinset G))]
        · exact Finset.sum_congr rfl fun f' hf' => by simp [hf']
        · intro f' _ hf'; simp [hf']
      have hZ' : 0 < ∑ f' ∈ D'.homFinset G, ∏ v : V', α' v (f' v) := hZ_eq.symm ▸ hZ
      -- Construct `μ'` on `V' → W` and identify `μ.push (splitFunAt ℓ) = markovExtend μ' ...`!
      let μ' : ProbDist (V' → W) :=
        { p := fun f' => if f' ∈ D'.homFinset G then (∏ v : V', α' v (f' v)) / Z else 0
          nonneg := fun f' => by
            split_ifs
            · exact div_nonneg (Finset.prod_nonneg fun v _ => hα'_nn v (f' v)) (le_of_lt hZ)
            · exact le_rfl
          sum_eq_one := by
            rw [← Finset.sum_subset (Finset.subset_univ (D'.homFinset G))]
            · rw [show ∑ x ∈ D'.homFinset G, (if x ∈ D'.homFinset G then (∏ v, α' v (x v)) / Z else 0) =
                  (∑ x ∈ D'.homFinset G, ∏ v, α' v (x v)) / Z by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x hx => by simp [hx]]
              rw [hZ_eq, div_self (ne_of_gt hZ)]
            · intro f' _ hf'; simp [hf'] }
      have hμ'_eq : μ' = μ.push (fun f => fun v : V' => f v.1) := by
        have hp : ∀ f' : V' → W, μ'.p f' = (μ.push (fun f => fun v : V' => f v.1)).p f' := by
          intro f'
          dsimp [ProbDist.push]
          have hbij : ∑ f ∈ Finset.univ.filter (fun f : V → W => (fun v : V' => f v.1) = f'), μ.p f =
              ∑ y : W, μ.p ((splitFunAt ℓ).symm (f', y)) := by
            refine Finset.sum_bij (fun f _ => f ℓ) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro f₁ h1 f₂ h2 hℓeq
              simp only [mem_filter, mem_univ, true_and] at h1 h2
              funext v
              by_cases hv : v = ℓ
              · rw [hv, hℓeq]
              · exact congrFun (h1.trans h2.symm) ⟨v, hv⟩
            · intro y _
              refine ⟨(splitFunAt ℓ).symm (f', y), ?_, by simp [splitFunAt]⟩
              simp only [mem_filter, mem_univ, true_and]
              funext v; simp [splitFunAt, v.2]
            · intro f hf
              simp only [mem_filter, mem_univ, true_and] at hf
              congr 1; funext v; dsimp [splitFunAt]
              by_cases hv : v = ℓ
              · simp [hv]
              · simp only [hv, ↓reduceDIte]; exact congrFun hf ⟨v, hv⟩
          rw [hbij]
          have hterm : ∀ y : W, μ.p ((splitFunAt ℓ).symm (f', y)) =
              ((if f' ∈ D'.homFinset G then ∏ v : V', α v.1 (f' v) else 0) * β (f' p') y) / Z := by
            intro y
            dsimp [μ]
            rw [show (if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then (∏ v, α v ((splitFunAt ℓ).symm (f', y) v)) / Z else 0) =
              ((if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then ∏ v, α v ((splitFunAt ℓ).symm (f', y) v) else 0)) / Z by split_ifs <;> simp]
            rw [hfac f' y]
          simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
          dsimp [μ']
          by_cases hf' : f' ∈ D'.homFinset G
          · simp [hf', Sβ, hprod' f']
          · simp [hf']
        cases h1 : μ'
        cases h2 : μ.push (fun f => fun v : V' => f v.1)
        congr 1; funext f'; have := hp f'; rw [h1, h2] at this; exact this
      let q : ProbDist (W × W) := μ.push (fun f => (f p, f ℓ))
      have hmarg : μ'.push (fun f' => f' p') = q.push Prod.fst := by
        rw [hμ'_eq, ProbDist.push_comp, ProbDist.push_comp]; rfl
      -- Compute `q.p (z, y)` and `(q.push Prod.fst).p z` to verify `μ.push (splitFunAt ℓ) = markovExtend μ' ...`!
      have hq_ratio : ∀ z y : W, (q.push Prod.fst).p z ≠ 0 →
          q.p (z, y) / (q.push Prod.fst).p z = β z y / Sβ z := by
        intro z y hne0
        -- Both `q.p (z, y)` and `(q.push Prod.fst).p z` factor with the SAME prefix sum `C_z`!
        let Cz := ∑ f' ∈ (D'.homFinset G).filter (fun f' => f' p' = z), ∏ v : V', α v.1 (f' v)
        have hq_eq : ∀ y : W, q.p (z, y) = Cz * β z y / Z := by
          intro y
          dsimp [q, ProbDist.push]
          have hbij : ∑ f ∈ Finset.univ.filter (fun f : V → W => (f p, f ℓ) = (z, y)), μ.p f =
              ∑ f' ∈ Finset.univ.filter (fun f' : V' → W => f' p' = z),
                μ.p ((splitFunAt ℓ).symm (f', y)) := by
            refine Finset.sum_bij (fun f _ => fun v : V' => f v.1) ?_ ?_ ?_ ?_
            · intro f hf; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hf ⊢; exact hf.1
            · intro f₁ h1 f₂ h2 h
              simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at h1 h2
              funext v; by_cases hv : v = ℓ
              · rw [hv, h1.2, h2.2]
              · exact congrFun h ⟨v, hv⟩
            · intro f' hf'
              simp only [mem_filter, mem_univ, true_and] at hf'
              refine ⟨(splitFunAt ℓ).symm (f', y), ?_, by funext v; simp [splitFunAt, v.2]⟩
              simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
              refine ⟨?_, by simp [splitFunAt]⟩
              simpa [splitFunAt, hne.symm] using hf'
            · intro f hf
              simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hf
              congr 1; funext v; dsimp [splitFunAt]
              by_cases hv : v = ℓ
              · simp [hv, hf.2]
              · simp [hv]
          rw [hbij]
          have hterm : ∀ f' ∈ Finset.univ.filter (fun f' : V' → W => f' p' = z),
              μ.p ((splitFunAt ℓ).symm (f', y)) =
              ((if f' ∈ D'.homFinset G then ∏ v : V', α v.1 (f' v) else 0) * β z y) / Z := by
            intro f' hf'
            simp only [mem_filter, mem_univ, true_and] at hf'
            dsimp [μ]
            rw [show (if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then (∏ v, α v ((splitFunAt ℓ).symm (f', y) v)) / Z else 0) =
              ((if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then ∏ v, α v ((splitFunAt ℓ).symm (f', y) v) else 0)) / Z by split_ifs <;> simp]
            rw [hfac f' y, hf']
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul]
          congr 2
          rw [← Finset.sum_filter]
          congr 1; ext f'; simp [and_comm]
        have hq1_eq : (q.push Prod.fst).p z = Cz * Sβ z / Z := by
          rw [ProbDist.push_fst_p]
          have h1 : ∑ y : W, q.p (z, y) = ∑ y : W, Cz * β z y / Z :=
            Finset.sum_congr rfl fun y _ => hq_eq y
          rw [h1, ← Finset.sum_div, ← Finset.mul_sum]
        have hCz_ne : Cz ≠ 0 := fun h => hne0 (by rw [hq1_eq, h, zero_mul, zero_div])
        have hSβ_ne : Sβ z ≠ 0 := fun h => hne0 (by rw [hq1_eq, h, mul_zero, zero_div])
        rw [hq_eq y, hq1_eq]
        field_simp [hCz_ne, hSβ_ne, ne_of_gt hZ]
        exact mul_inv_cancel_right₀ (ne_of_gt hZ) _
      have hdist_eq : μ.push (splitFunAt ℓ) = ProbDist.markovExtend μ' (fun f' => f' p') q hmarg := by
        have hp : ∀ s : (V' → W) × W,
            (μ.push (splitFunAt ℓ)).p s = (ProbDist.markovExtend μ' (fun f' => f' p') q hmarg).p s := by
          rintro ⟨f', y⟩
          have hlhs : (μ.push (splitFunAt ℓ)).p (f', y) = μ.p ((splitFunAt ℓ).symm (f', y)) := by
            dsimp [ProbDist.push]
            have hfilt : Finset.univ.filter (fun f => splitFunAt ℓ f = (f', y)) =
                {(splitFunAt ℓ).symm (f', y)} := by
              ext f; simp only [mem_filter, mem_univ, true_and, mem_singleton]
              exact ((splitFunAt ℓ).eq_symm_apply).symm
            rw [hfilt, Finset.sum_singleton]
          rw [hlhs]
          dsimp only [ProbDist.markovExtend]
          by_cases h0 : (q.push Prod.fst).p (f' p') = 0
          · simp only [h0, ↓reduceIte]
            have hf0 : μ'.p f' = 0 := by
              have hmf0 : (μ'.push (fun g' => g' p')).p (f' p') = 0 := by rw [hmarg]; exact h0
              exact (ProbDist.push_p_eq_zero_iff μ' _ _).mp hmf0 f' rfl
            by_cases hm : f' ∈ D'.homFinset G
            · have hS0 : (∏ v : V', α v.1 (f' v)) * Sβ (f' p') = 0 := by
                dsimp [μ'] at hf0; simp only [hm, ↓reduceIte, div_eq_zero_iff] at hf0
                rcases hf0 with hprod0 | hZ0
                · rw [← hprod' f']; exact hprod0
                · exact False.elim (ne_of_gt hZ hZ0)
              have hβ0 : (∏ v : V', α v.1 (f' v)) * β (f' p') y = 0 := by
                rcases mul_eq_zero.mp hS0 with h1 | h2
                · rw [h1, zero_mul]
                · have hby : β (f' p') y = 0 :=
                    (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hβ_nn (f' p') w)).mp h2 y (mem_univ y)
                  rw [hby, mul_zero]
              dsimp [μ]; rw [show (if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then
                (∏ v, α v ((splitFunAt ℓ).symm (f', y) v)) / Z else 0) =
                ((if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then
                  ∏ v, α v ((splitFunAt ℓ).symm (f', y) v) else 0)) / Z by split_ifs <;> simp]
              rw [hfac f' y]; simp only [hm, ↓reduceIte, hβ0, zero_div]
            · dsimp [μ]; rw [show (if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then
                (∏ v, α v ((splitFunAt ℓ).symm (f', y) v)) / Z else 0) =
                ((if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then
                  ∏ v, α v ((splitFunAt ℓ).symm (f', y) v) else 0)) / Z by split_ifs <;> simp]
              rw [hfac f' y]; simp only [hm, ↓reduceIte, zero_mul, zero_div]
          · simp only [h0, ↓reduceIte]
            rw [hq_ratio (f' p') y h0]
            have hSβ_ne : Sβ (f' p') ≠ 0 := by
              intro hS0
              have hq0 : (q.push Prod.fst).p (f' p') = 0 := by
                rw [ProbDist.push_fst_p]
                refine Finset.sum_eq_zero fun w _ => ?_
                have hbw : β (f' p') w = 0 :=
                  (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hβ_nn (f' p') u)).mp hS0 w (mem_univ w)
                rw [ProbDist.push_p_eq_zero_iff]
                intro f hf
                have hfp : f p = f' p' := congrArg Prod.fst hf
                have hfℓ : f ℓ = w := congrArg Prod.snd hf
                have hfeq : f = (splitFunAt ℓ).symm (fun v : V' => f v.1, w) := by
                  funext v; dsimp [splitFunAt]; by_cases hv : v = ℓ
                  · simp [hv, hfℓ]
                  · simp [hv]
                dsimp [μ]
                rw [show (if f ∈ D.homFinset G then (∏ v, α v (f v)) / Z else 0) =
                  ((if f ∈ D.homFinset G then ∏ v, α v (f v) else 0)) / Z by split_ifs <;> simp]
                rw [hfeq, hfac (fun v : V' => f v.1) w]
                have hp'eq : f p'.1 = f' p' := hfp
                rw [hp'eq, hbw, mul_zero, zero_div]
              exact h0 hq0
            dsimp [μ, μ']
            rw [show (if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then
              (∏ v, α v ((splitFunAt ℓ).symm (f', y) v)) / Z else 0) =
              ((if (splitFunAt ℓ).symm (f', y) ∈ D.homFinset G then
                ∏ v, α v ((splitFunAt ℓ).symm (f', y) v) else 0)) / Z by split_ifs <;> simp]
            rw [hfac f' y]
            by_cases hm : f' ∈ D'.homFinset G
            · simp only [hm, ↓reduceIte, hprod' f']
              field_simp [hSβ_ne, ne_of_gt hZ]
            · simp [hm]
        cases h1 : μ.push (splitFunAt ℓ)
        cases h2 : ProbDist.markovExtend μ' (fun f' => f' p') q hmarg
        congr 1; funext s; have := hp s; rw [h1, h2] at this; exact this
      -- Now apply `ent_markovExtend` + IH on `D'`!
      have hent_step : μ.ent = μ'.ent + eEnt μ p ℓ - vEnt μ p := by
        rw [← ProbDist.ent_push_equiv μ (splitFunAt ℓ), hdist_eq, ProbDist.ent_markovExtend]
        have hq1 : (q.push Prod.fst).ent = vEnt μ p := by
          unfold vEnt; rw [ProbDist.push_comp]; rfl
        rw [hq1]; rfl
      have hih : μ'.ent = forestEntVal μ' D' id := by
        have h := ih (Fintype.card V') hcard' D' rfl (hD.induce _) α' hα'_nn hZ'
        let Z' := ∑ f' ∈ D'.homFinset G, ∏ v : V', α' v (f' v)
        let μ'' : ProbDist (V' → W) :=
          { p := fun f' => if f' ∈ D'.homFinset G then (∏ v : V', α' v (f' v)) / Z' else 0
            nonneg := fun f' => by
              split_ifs
              · exact div_nonneg (Finset.prod_nonneg fun v _ => hα'_nn v (f' v)) (le_of_lt hZ')
              · exact le_rfl
            sum_eq_one := by
              have h1 : ∀ f', (if f' ∈ D'.homFinset G then (∏ v : V', α' v (f' v)) / Z' else 0) = μ'.p f' := by
                intro f'; dsimp [μ', Z']; rw [hZ_eq]
              simp_rw [h1]; exact μ'.sum_eq_one }
        have hμ_same : μ' = μ'' := by
          have hp : ∀ f', μ'.p f' = μ''.p f' := fun f' => by dsimp [μ', μ'', Z']; rw [hZ_eq]
          cases h1 : μ'; cases h2 : μ''; congr 1; funext f'; have := hp f'; rw [h1, h2] at this; exact this
        rw [hμ_same]
        exact h
      have hfv_eq : forestEntVal μ' D' id = forestEntVal μ D' (fun x => x.1) := by
        unfold forestEntVal
        have hv : ∀ x : V', vEnt μ' x = vEnt μ x.1 := fun x => by
          unfold vEnt; rw [hμ'_eq, ProbDist.push_comp]; rfl
        have he : ∀ a b : V', eEnt μ' a b = eEnt μ a.1 b.1 := fun a b => by
          unfold eEnt; rw [hμ'_eq, ProbDist.push_comp]; rfl
        simp_rw [hv, he]; rfl
      rw [hent_step, hih, hfv_eq, forestEntVal_split_leaf μ D hD.1 id ℓ p hne hleaf]
      rfl
    · -- Base case: `D` has no arcs! `μ` is an independent product distribution!
      have hno : ∀ u v, ¬ D.Adj u v := fun u v h => harc ⟨u, v, h⟩
      have hhom_univ : D.homFinset G = Finset.univ := by
        ext f; rw [mem_homFinset]; simp [IsHom, hno]
      have hZ_prod : Z = ∏ v : V, ∑ w : W, α v w := by
        dsimp [Z]; rw [hhom_univ, Fintype.prod_sum]
      have hZv_pos : ∀ v : V, 0 < ∑ w : W, α v w := by
        intro v
        have hnn : 0 ≤ ∑ w : W, α v w := Finset.sum_nonneg fun w _ => hα v w
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · exfalso
          have : Z = 0 := by
            rw [hZ_prod]
            exact Finset.prod_eq_zero (mem_univ v) h0.symm
          linarith
        · exact hpos
      let ν : V → ProbDist W := fun v =>
        { p := fun w => α v w / (∑ y : W, α v y)
          nonneg := fun w => div_nonneg (hα v w) (le_of_lt (hZv_pos v))
          sum_eq_one := by rw [← Finset.sum_div, div_self (ne_of_gt (hZv_pos v))] }
      have hμ_prod : μ = prodFunDist ν := by
        have hp : ∀ f : V → W, μ.p f = (prodFunDist ν).p f := by
          intro f
          dsimp [μ, prodFunDist, ν]
          rw [hhom_univ]; simp only [mem_univ, ↓reduceIte, Finset.prod_div_distrib, hZ_prod]
        cases h1 : μ
        cases h2 : prodFunDist ν
        congr 1; funext f; have := hp f; rw [h1, h2] at this; exact this
      rw [hμ_prod, ent_prodFunDist]
      unfold forestEntVal
      have harc0 : D.arcFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; rw [mem_arcFinset] at hp; exact hno p.1 p.2 hp
      have hdeg0 : ∀ x : V, D.udeg x = 0 := fun x => by
        unfold udeg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _; rintro (h | h) <;> exact hno _ _ h
      simp only [harc0, Finset.sum_empty, zero_sub]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hdeg0 x]; simp [vEnt, prodFunDist_push]

/-- Specialization of `ent_factorized_forest` to the uniform distribution on `D.homFinset G`
(Chen–Clemen–Noel Lemma 4.25). -/
theorem ent_uniform_hom_forest [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph V) [DecidableRel D.Adj] (hD : D.IsForest)
    (G : Digraph W) [DecidableRel G.Adj] (hne : (D.homFinset G).Nonempty) :
    (ProbDist.uniform hne).ent = forestEntVal (ProbDist.uniform hne) D id := by
  have hZ : 0 < ∑ _f ∈ D.homFinset G, ∏ _v : V, (1 : ℝ) := by
    simp [Nat.cast_pos.mpr hne.card_pos]
  have h := ent_factorized_forest (G := G) D hD (fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one) hZ
  have hZeq : (∑ _f ∈ D.homFinset G, ∏ _v : V, (1 : ℝ)) = ((D.homFinset G).card : ℝ) := by simp
  let μ1 : ProbDist (V → W) :=
    { p := fun f => if f ∈ D.homFinset G then (∏ _v : V, (1 : ℝ)) / (∑ _f ∈ D.homFinset G, ∏ _v : V, (1 : ℝ)) else 0
      nonneg := fun f => by split_ifs <;> positivity
      sum_eq_one := by
        have hp : ∀ f, (if f ∈ D.homFinset G then (∏ _v : V, (1 : ℝ)) / (∑ _f ∈ D.homFinset G, ∏ _v : V, (1 : ℝ)) else 0) =
            (ProbDist.uniform hne).p f := fun f => by dsimp [ProbDist.uniform]; rw [hZeq, Finset.prod_const_one]
        simp_rw [hp]; exact (ProbDist.uniform hne).sum_eq_one }
  have hμ_eq : ProbDist.uniform hne = μ1 := by
    have hp : ∀ f, (ProbDist.uniform hne).p f = μ1.p f := fun f => by
      dsimp [ProbDist.uniform, μ1]; rw [hZeq, Finset.prod_const_one]
    cases h1 : ProbDist.uniform hne; cases h2 : μ1
    congr 1; funext f; have := hp f; rw [h1, h2] at this; exact this
  rw [hμ_eq]
  exact h

end Digraph
end TasTrees
