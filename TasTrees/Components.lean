import TasTrees.SkewCauchy
import TasTrees.Caterpillar

/-!
# Verified TAS Forest Building Blocks (`CompKind`)

We catalog the 17 finite oriented trees used across all sandwich constructions and
exact rational certificates:
- Directed paths `P0, P1, P2, P3, P4, P5` (all TAS via `dirPath_isTAS`)
- 2-edge source/sink `P11_snk, P11_src` (TAS when paired with `P2` via `SmallGraphs`)
- 1-turn paths `P12_a, P12_b, P13_a, P13_b, P22_a, P22_b` (all TAS via `SmallGraphs` / `SkewCauchy`)
- Balanced stars `S12, S21, S22` (all TAS via `starDigraph_isTAS_of_diff_le_one`)
-/

open Finset

namespace TasTrees
namespace Digraph

/-- Transfer `IsTAS` across an equivalence `e : U ≃ V` that intertwines adjacency relations. -/
lemma isTAS_iff_of_equiv_adj {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {D₁ : Digraph U} [DecidableRel D₁.Adj] {D₂ : Digraph V} [DecidableRel D₂.Adj]
    (e : U ≃ V) (h : ∀ u v, D₁.Adj u v ↔ D₂.Adj (e u) (e v)) : D₁.IsTAS ↔ D₂.IsTAS := by
  rw [isTAS_congr (D₁ := D₁) (D₂ := D₂.comap e) h, isTAS_comap_iff D₂ e]

/-- Enumeration of the 17 verified oriented tree building blocks. -/
inductive CompKind : Type
  | P0 | P1 | P2 | P3 | P4 | P5
  | P11_snk | P11_src
  | P12_a | P12_b
  | P13_a | P13_b
  | P22_a | P22_b
  | S12 | S21 | S22
  deriving DecidableEq, Repr

namespace CompKind

/-- Number of vertices of a component `k`. -/
def verts : CompKind → ℕ
  | P0 => 1 | P1 => 2 | P2 => 3 | P3 => 4 | P4 => 5 | P5 => 6
  | P11_snk => 3 | P11_src => 3
  | P12_a => 4 | P12_b => 4
  | P13_a => 5 | P13_b => 5
  | P22_a => 5 | P22_b => 5
  | S12 => 4 | S21 => 4 | S22 => 5

/-- Explicit directed arc list of a component `k` (exact vertex numbering). -/
def arcs : CompKind → List (ℕ × ℕ)
  | P0 => []
  | P1 => [(0, 1)]
  | P2 => [(0, 1), (1, 2)]
  | P3 => [(0, 1), (1, 2), (2, 3)]
  | P4 => [(0, 1), (1, 2), (2, 3), (3, 4)]
  | P5 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
  | P11_snk => [(1, 0), (2, 0)]
  | P11_src => [(0, 1), (0, 2)]
  | P12_a => [(0, 1), (2, 1), (3, 2)]
  | P12_b => [(1, 0), (1, 2), (2, 3)]
  | P13_a => [(0, 1), (2, 1), (3, 2), (4, 3)]
  | P13_b => [(1, 0), (1, 2), (2, 3), (3, 4)]
  | P22_a => [(0, 1), (1, 2), (3, 2), (4, 3)]
  | P22_b => [(1, 0), (2, 1), (2, 3), (3, 4)]
  | S12 => [(1, 0), (0, 2), (0, 3)]
  | S21 => [(1, 0), (2, 0), (0, 3)]
  | S22 => [(1, 0), (2, 0), (0, 3), (0, 4)]

/-- The digraph `k.digraph` on `Fin k.verts`. -/
def digraph (k : CompKind) : Digraph (Fin k.verts) where
  Adj u v := (u.1, v.1) ∈ k.arcs
  loopless := by
    cases k <;> intro u <;> fin_cases u <;> decide

instance (k : CompKind) : DecidableRel k.digraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u.1, v.1) ∈ k.arcs))

lemma isOriented (k : CompKind) : k.digraph.IsOriented := by
  cases k <;> intro u v <;> fin_cases u <;> fin_cases v <;> decide

lemma arcCount_eq (k : CompKind) : k.digraph.arcCount = k.verts - 1 := by
  cases k <;> decide

lemma arcCount_add_one (k : CompKind) : k.digraph.arcCount + 1 = k.verts := by
  cases k <;> decide

private def depthMap : (k : CompKind) → Fin k.verts → ℕ
  | P0, _ => 0
  | P1, u => u.1
  | P2, u => u.1
  | P3, u => u.1
  | P4, u => u.1
  | P5, u => u.1
  | P11_snk, u => if u.1 = 0 then 0 else 1
  | P11_src, u => if u.1 = 0 then 0 else 1
  | P12_a, u => u.1
  | P12_b, u => u.1
  | P13_a, u => u.1
  | P13_b, u => u.1
  | P22_a, u => u.1
  | P22_b, u => u.1
  | S12, u => if u.1 = 0 then 0 else 1
  | S21, u => if u.1 = 0 then 0 else 1
  | S22, u => if u.1 = 0 then 0 else 1

private lemma depthMap_adj_ne (k : CompKind) :
    ∀ u v : Fin k.verts, k.digraph.underlying.Adj u v → depthMap k u ≠ depthMap k v := by
  cases k <;> intro u v <;> fin_cases u <;> fin_cases v <;> decide

private lemma depthMap_parent_uniq (k : CompKind) :
    ∀ x y₁ y₂ : Fin k.verts,
      k.digraph.underlying.Adj x y₁ → k.digraph.underlying.Adj x y₂ →
      depthMap k y₁ < depthMap k x → depthMap k y₂ < depthMap k x → y₁ = y₂ := by
  cases k <;> intro x y₁ y₂ <;> fin_cases x <;> fin_cases y₁ <;> fin_cases y₂ <;> decide

/-- Every component `k : CompKind` is a finite oriented forest. -/
theorem isForest (k : CompKind) : k.digraph.IsForest := by
  refine ⟨k.isOriented, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  have hsupp_ne : c.support.toFinset.Nonempty :=
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset (depthMap k) hsupp_ne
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
    have hw1_lt : depthMap k w1 < depthMap k m :=
      lt_of_le_of_ne (hm_max w1 (List.mem_toFinset.mpr hw1_in)) (depthMap_adj_ne k m w1 hadj1).symm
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
      have hw2_lt : depthMap k w2 < depthMap k m :=
        lt_of_le_of_ne (hm_max w2 (List.mem_toFinset.mpr hw2_in)) (depthMap_adj_ne k m w2 hadj2).symm
      have hw12 : w1 = w2 := depthMap_parent_uniq k m w1 w2 hadj1 hadj2 hw1_lt hw2_lt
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

lemma isTAS_S12 : S12.digraph.IsTAS := by
  let e : Fin S12.verts ≃ Option (Fin 1 ⊕ Fin 2) :=
    { toFun := fun i => match i.1 with
        | 0 => none
        | 1 => some (Sum.inl 0)
        | 2 => some (Sum.inr 0)
        | _ => some (Sum.inr 1)
      invFun := fun o => match o with
        | none => ⟨0, by decide⟩
        | some (Sum.inl _) => ⟨1, by decide⟩
        | some (Sum.inr ⟨0, _⟩) => ⟨2, by decide⟩
        | some (Sum.inr ⟨1, _⟩) => ⟨3, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun o => by
        rcases o with _ | (a | b)
        · rfl
        · fin_cases a; rfl
        · fin_cases b <;> rfl }
  rw [isTAS_iff_of_equiv_adj (D₁ := S12.digraph) (D₂ := starDigraph 1 2) e
    (fun u v => by fin_cases u <;> fin_cases v <;> decide)]
  exact starDigraph_isTAS_of_diff_le_one ⟨by omega, by omega⟩

lemma isTAS_S21 : S21.digraph.IsTAS := by
  let e : Fin S21.verts ≃ Option (Fin 2 ⊕ Fin 1) :=
    { toFun := fun i => match i.1 with
        | 0 => none
        | 1 => some (Sum.inl 0)
        | 2 => some (Sum.inl 1)
        | _ => some (Sum.inr 0)
      invFun := fun o => match o with
        | none => ⟨0, by decide⟩
        | some (Sum.inl ⟨0, _⟩) => ⟨1, by decide⟩
        | some (Sum.inl ⟨1, _⟩) => ⟨2, by decide⟩
        | some (Sum.inr _) => ⟨3, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun o => by
        rcases o with _ | (a | b)
        · rfl
        · fin_cases a <;> rfl
        · fin_cases b; rfl }
  rw [isTAS_iff_of_equiv_adj (D₁ := S21.digraph) (D₂ := starDigraph 2 1) e
    (fun u v => by fin_cases u <;> fin_cases v <;> decide)]
  exact starDigraph_isTAS_of_diff_le_one ⟨by omega, by omega⟩

lemma isTAS_S22 : S22.digraph.IsTAS := by
  let e : Fin S22.verts ≃ Option (Fin 2 ⊕ Fin 2) :=
    { toFun := fun i => match i.1 with
        | 0 => none
        | 1 => some (Sum.inl 0)
        | 2 => some (Sum.inl 1)
        | 3 => some (Sum.inr 0)
        | _ => some (Sum.inr 1)
      invFun := fun o => match o with
        | none => ⟨0, by decide⟩
        | some (Sum.inl ⟨0, _⟩) => ⟨1, by decide⟩
        | some (Sum.inl ⟨1, _⟩) => ⟨2, by decide⟩
        | some (Sum.inr ⟨0, _⟩) => ⟨3, by decide⟩
        | some (Sum.inr ⟨1, _⟩) => ⟨4, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun o => by
        rcases o with _ | (a | b)
        · rfl
        · fin_cases a <;> rfl
        · fin_cases b <;> rfl }
  rw [isTAS_iff_of_equiv_adj (D₁ := S22.digraph) (D₂ := starDigraph 2 2) e
    (fun u v => by fin_cases u <;> fin_cases v <;> decide)]
  exact starDigraph_isTAS_of_diff_le_one ⟨by omega, by omega⟩

/-- Every component `k` other than `P11_snk` and `P11_src` is individually TAS. -/
theorem isTAS_of_ne_p11 {k : CompKind} (h1 : k ≠ P11_snk) (h2 : k ≠ P11_src) :
    k.digraph.IsTAS := by
  cases k with
  | P11_snk => exact absurd rfl h1
  | P11_src => exact absurd rfl h2
  | P0 =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P0.digraph) (D₂ := dirPath 0) (Equiv.refl (Fin 1)) (fun u v => by
      fin_cases u; fin_cases v; decide)]
    exact (dirPath_isTAS 0)
  | P1 =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P1.digraph) (D₂ := dirPath 1) (Equiv.refl (Fin 2)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact (dirPath_isTAS 1)
  | P2 =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P2.digraph) (D₂ := dirPath 2) (Equiv.refl (Fin 3)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact (dirPath_isTAS 2)
  | P3 =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P3.digraph) (D₂ := dirPath 3) (Equiv.refl (Fin 4)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact (dirPath_isTAS 3)
  | P4 =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P4.digraph) (D₂ := dirPath 4) (Equiv.refl (Fin 5)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact (dirPath_isTAS 4)
  | P5 =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P5.digraph) (D₂ := dirPath 5) (Equiv.refl (Fin 6)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact (dirPath_isTAS 5)
  | P12_a =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P12_a.digraph) (D₂ := pathP12) (Equiv.refl (Fin 4)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact pathP12_isTAS
  | P12_b =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P12_b.digraph) (D₂ := pathP12.reverse) (Equiv.refl (Fin 4)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact ((isTAS_reverse_iff pathP12).mpr pathP12_isTAS)
  | P13_a =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P13_a.digraph) (D₂ := pathP13) (Equiv.refl (Fin 5)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact pathP13_isTAS
  | P13_b =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P13_b.digraph) (D₂ := pathP13.reverse) (Equiv.refl (Fin 5)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact ((isTAS_reverse_iff pathP13).mpr pathP13_isTAS)
  | P22_a =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P22_a.digraph) (D₂ := pathP22) (Equiv.refl (Fin 5)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact pathP22_isTAS
  | P22_b =>
    rw [isTAS_iff_of_equiv_adj (D₁ := P22_b.digraph) (D₂ := pathP22Rev) (Equiv.refl (Fin 5)) (fun u v => by
      fin_cases u <;> fin_cases v <;> decide)]
    exact pathP22Rev_isTAS
  | S12 => exact isTAS_S12
  | S21 => exact isTAS_S21
  | S22 => exact isTAS_S22

/-- `P2 ⊔ P11_snk` is TAS (reindexed to match `CompKind.P11_snk`). -/
theorem isTAS_P2_disjointUnion_P11_snk :
    (disjointUnion P2.digraph P11_snk.digraph).IsTAS := by
  let e : Fin P2.verts ⊕ Fin P11_snk.verts ≃ Fin 3 ⊕ Fin 3 :=
    Equiv.sumCongr (Equiv.refl _)
      ⟨fun i => match i.1 with | 0 => 1 | 1 => 0 | _ => 2,
       fun i => match i.1 with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩,
       fun i => by fin_cases i <;> rfl,
       fun i => by fin_cases i <;> rfl⟩
  rw [isTAS_iff_of_equiv_adj (D₁ := disjointUnion P2.digraph P11_snk.digraph) (D₂ := disjointUnion pathP2 pathP11Snk) e
    (fun u v => by rcases u with a | a <;> rcases v with b | b <;> fin_cases a <;> fin_cases b <;> decide)]
  exact pathP2_disjointUnion_pathP11Snk_isTAS

/-- `P2 ⊔ P11_src` is TAS (reindexed to match `CompKind.P11_src`). -/
theorem isTAS_P2_disjointUnion_P11_src :
    (disjointUnion P2.digraph P11_src.digraph).IsTAS := by
  let e : Fin P2.verts ⊕ Fin P11_src.verts ≃ Fin 3 ⊕ Fin 3 :=
    Equiv.sumCongr (Equiv.refl _)
      ⟨fun i => match i.1 with | 0 => 1 | 1 => 0 | _ => 2,
       fun i => match i.1 with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩,
       fun i => by fin_cases i <;> rfl,
       fun i => by fin_cases i <;> rfl⟩
  rw [isTAS_iff_of_equiv_adj (D₁ := disjointUnion P2.digraph P11_src.digraph) (D₂ := disjointUnion pathP2 pathP11Src) e
    (fun u v => by rcases u with a | a <;> rcases v with b | b <;> fin_cases a <;> fin_cases b <;> decide)]
  exact pathP2_disjointUnion_pathP11Src_isTAS

/-- Reversal of a component `k`, together with the vertex permutation `revPerm k` witnessing
`(k.rev).digraph ≅ k.digraph.reverse`. -/
def rev : CompKind → CompKind
  | P0 => P0 | P1 => P1 | P2 => P2 | P3 => P3 | P4 => P4 | P5 => P5
  | P11_snk => P11_src | P11_src => P11_snk
  | P12_a => P12_b | P12_b => P12_a
  | P13_a => P13_b | P13_b => P13_a
  | P22_a => P22_b | P22_b => P22_a
  | S12 => S21 | S21 => S12 | S22 => S22

lemma verts_rev (k : CompKind) : k.rev.verts = k.verts := by
  cases k <;> rfl

/-- Vertex bijection `Fin k.rev.verts ≃ Fin k.verts` realizing `(k.rev).digraph = k.digraph.reverse`. -/
def revPerm : (k : CompKind) → Fin k.rev.verts ≃ Fin k.verts
  | P0 => Equiv.refl _
  | P1 => ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  | P2 => ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  | P3 => ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  | P4 => ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  | P5 => ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  | P11_snk => Equiv.refl _
  | P11_src => Equiv.refl _
  | P12_a => Equiv.refl _
  | P12_b => Equiv.refl _
  | P13_a => Equiv.refl _
  | P13_b => Equiv.refl _
  | P22_a => Equiv.refl _
  | P22_b => Equiv.refl _
  | S12 => ⟨![(0 : Fin 4), (2 : Fin 4), (3 : Fin 4), (1 : Fin 4)], ![(0 : Fin 4), (3 : Fin 4), (1 : Fin 4), (2 : Fin 4)], fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
  | S21 => ⟨![(0 : Fin 4), (3 : Fin 4), (1 : Fin 4), (2 : Fin 4)], ![(0 : Fin 4), (2 : Fin 4), (3 : Fin 4), (1 : Fin 4)], fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
  | S22 => ⟨![(0 : Fin 5), (3 : Fin 5), (4 : Fin 5), (1 : Fin 5), (2 : Fin 5)], ![(0 : Fin 5), (3 : Fin 5), (4 : Fin 5), (1 : Fin 5), (2 : Fin 5)], fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩

lemma adj_rev_iff (k : CompKind) (u v : Fin k.rev.verts) :
    k.rev.digraph.Adj u v ↔ k.digraph.Adj (k.revPerm v) (k.revPerm u) := by
  cases k <;> fin_cases u <;> fin_cases v <;> decide

end CompKind
end Digraph
end TasTrees
