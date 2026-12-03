import TasTrees.Sandwich

/-!
# Pure-Kernel Executable Certificate Checker (`RawCert`)

Zero `native_decide`, zero `sorry`, standard 3 axioms only!
A `RawCert` stores integer-scaled weights (numerator `num : ℕ` over common denominator `denom : ℕ`)
for unattached components and attached pairs on a digraph `c.digraph : Digraph (Fin c.n)`.

- `RawCert.checkHoms : Bool` verifies in pure `Bool`/`ℕ` arithmetic that every vertex index is in
  bounds, every component map is a digraph homomorphism, and every attachment arc is present.
- `RawCert.toSandwich` builds the real-weighted `Sandwich c.digraph` with exact formulas:
    * `S.edgeCov u v = (c.edgeCovNum u.val v.val : ℝ) / (c.denom : ℝ)`
    * `S.vertCov x   = (c.vertCovNum x.val : ℝ) / (c.denom : ℝ)`
    * `S.kindWeight k = (c.kindWeightNum k : ℝ) / (c.denom : ℝ)`
- `RawCert.checkValid_sound` lifts a single `by decide` certificate check to `IsValidSandwich`
  plus a quantitative root coverage upper bound `S.vertCov root ≤ rootCapNum / denom`.
- `RawCert.checkProfile_sound` lifts a single `by decide` check of an **open-interface block**
  (with prescribed edge/vertex profile lists `edgeProf`, `vertProf`, and `P₂ - P₁₁` surplus)
  directly into exact real-valued `edgeCov`, `vertCov`, and `kindWeight` identities!
-/

open Finset

namespace TasTrees
namespace Digraph

/-- Integer-scaled unattached component entry in a `RawCert`. -/
structure RawUnatt where
  kind : CompKind
  verts : List Nat
  num : Nat
  deriving DecidableEq, Repr

/-- Integer-scaled attached isomorphic pair entry in a `RawCert`. -/
structure RawPair where
  kind : CompKind
  root : Nat
  hub : Nat
  vin : List Nat
  vout : List Nat
  num : Nat
  deriving DecidableEq, Repr

/-- Executable integer-scaled sandwich / open-block certificate on `Fin n`. -/
structure RawCert where
  n : Nat
  arcs : List (Nat × Nat)
  denom : Nat
  unatt : List RawUnatt
  pairs : List RawPair
  deriving DecidableEq, Repr

namespace RawCert

/-- Digraph on `Fin c.n` whose arcs are the pairs in `c.arcs` (excluding self-loops). -/
def digraph (c : RawCert) : Digraph (Fin c.n) where
  Adj u v := u.val ≠ v.val ∧ (u.val, v.val) ∈ c.arcs
  loopless _ h := h.1 rfl

instance (c : RawCert) : DecidableRel c.digraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u.val ≠ v.val ∧ (u.val, v.val) ∈ c.arcs))

/-- Helper: check if `(u, v)` is a valid loopless arc in `c.arcs`. -/
def hasArc (c : RawCert) (u v : Nat) : Bool :=
  decide (u ≠ v) && decide ((u, v) ∈ c.arcs)

/-- Check that a vertex list `vs` of length `k.verts` stays within `< c.n` and maps every arc of `k`
into `c.digraph`. -/
def checkHomMap (c : RawCert) (k : CompKind) (vs : List Nat) : Bool :=
  decide (vs.length = k.verts) &&
  vs.all (fun v => decide (v < c.n)) &&
  k.arcs.all (fun e => c.hasArc (vs.getD e.1 0) (vs.getD e.2 0))

/-- Check that an unattached entry is well-formed. -/
def checkUnatt (c : RawCert) (t : RawUnatt) : Bool :=
  c.checkHomMap t.kind t.verts

/-- Check that an attached pair entry is well-formed. -/
def checkPair (c : RawCert) (t : RawPair) : Bool :=
  decide (t.root < t.kind.verts) &&
  decide (t.hub < c.n) &&
  c.checkHomMap t.kind t.vin &&
  c.checkHomMap t.kind t.vout &&
  c.hasArc (t.vin.getD t.root 0) t.hub &&
  c.hasArc t.hub (t.vout.getD t.root 0)

/-- Check that `denom > 0` and every unattached and pair entry is a valid homomorphism into `c.digraph`. -/
def checkHoms (c : RawCert) : Bool :=
  decide (0 < c.denom) &&
  c.unatt.all c.checkUnatt &&
  c.pairs.all c.checkPair

/-- Pure-`ℕ` edge multiplicity of an unattached entry on `(u, v)`. -/
def unattEdgeCount (t : RawUnatt) (u v : Nat) : Nat :=
  t.kind.arcs.countP (fun e => decide (t.verts.getD e.1 0 = u ∧ t.verts.getD e.2 0 = v))

/-- Pure-`ℕ` vertex multiplicity of an unattached entry on `x`. -/
def unattVertCount (t : RawUnatt) (x : Nat) : Nat :=
  t.verts.countP (fun a => decide (a = x))

/-- Pure-`ℕ` edge multiplicity of a pair entry on `(u, v)`. -/
def pairEdgeCount (t : RawPair) (u v : Nat) : Nat :=
  t.kind.arcs.countP (fun e => decide (t.vin.getD e.1 0 = u ∧ t.vin.getD e.2 0 = v)) +
  t.kind.arcs.countP (fun e => decide (t.vout.getD e.1 0 = u ∧ t.vout.getD e.2 0 = v)) +
  (if t.vin.getD t.root 0 = u ∧ t.hub = v then 1 else 0) +
  (if t.hub = u ∧ t.vout.getD t.root 0 = v then 1 else 0)

/-- Pure-`ℕ` vertex multiplicity of a pair entry on `x`. -/
def pairVertCount (t : RawPair) (x : Nat) : Nat :=
  t.vin.countP (fun a => decide (a = x)) +
  t.vout.countP (fun a => decide (a = x))

/-- Pure-`ℕ` numerator of `edgeCov` on `(u, v)`. -/
def edgeCovNum (c : RawCert) (u v : Nat) : Nat :=
  (c.unatt.map (fun t => t.num * unattEdgeCount t u v)).sum +
  (c.pairs.map (fun t => t.num * pairEdgeCount t u v)).sum

/-- Pure-`ℕ` numerator of `vertCov` on `x`. -/
def vertCovNum (c : RawCert) (x : Nat) : Nat :=
  (c.unatt.map (fun t => t.num * unattVertCount t x)).sum +
  (c.pairs.map (fun t => t.num * pairVertCount t x)).sum

/-- Pure-`ℕ` numerator of `kindWeight k`. -/
def kindWeightNum (c : RawCert) (k : CompKind) : Nat :=
  (c.unatt.map (fun t => if t.kind = k then t.num else 0)).sum +
  (c.pairs.map (fun t => if t.kind = k then 2 * t.num else 0)).sum

/-- Pure-`Bool` verifier for a complete valid sandwich with root coverage `≤ rootCapNum / denom`. -/
def checkValid (c : RawCert) (rootVert rootCapNum : Nat) : Bool :=
  c.checkHoms &&
  decide (rootCapNum ≤ c.denom) &&
  c.arcs.all (fun e => decide (e.1 = e.2 ∨ c.edgeCovNum e.1 e.2 = c.denom)) &&
  (List.range c.n).all (fun x =>
    decide (c.vertCovNum x ≤ if x = rootVert then rootCapNum else c.denom)) &&
  decide (c.kindWeightNum .P11_snk + c.kindWeightNum .P11_src ≤ c.kindWeightNum .P2)

/-- Pure-`Bool` verifier for an open-interface block certificate with exact edge coverage profile
`edgeProf` (aligned with `c.arcs`), vertex coverage upper-bound profile `vertProf` (length `c.n`),
and exact `P₂` surplus `≥ minP2Surplus` (`kindWeightNum .P11_snk + kindWeightNum .P11_src + minP2Surplus ≤ kindWeightNum .P2`). -/
def checkProfile (c : RawCert) (edgeProf : List Nat) (vertProf : List Nat) (minP2Surplus : Nat) : Bool :=
  c.checkHoms &&
  decide (edgeProf.length = c.arcs.length) &&
  decide (vertProf.length = c.n) &&
  (List.range c.arcs.length).all (fun i =>
    let e := c.arcs.getD i (0, 0)
    decide (c.edgeCovNum e.1 e.2 = edgeProf.getD i 0)) &&
  (List.range c.n).all (fun x =>
    decide (c.vertCovNum x ≤ vertProf.getD x 0)) &&
  decide (c.kindWeightNum .P11_snk + c.kindWeightNum .P11_src + minP2Surplus ≤ c.kindWeightNum .P2)

/-! ### Soundness: lifting `checkHoms = true` to real-weighted `Sandwich c.digraph` -/

private lemma getD_lt_of_all {vs : List Nat} {n i : Nat}
    (hall : vs.all (fun v => decide (v < n)) = true) (hi : i < vs.length) :
    vs.getD i 0 < n := by
  have hmem : vs.getD i 0 ∈ vs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)

private lemma hasArc_sound {c : RawCert} {u v : Fin c.n}
    (h : c.hasArc u.val v.val = true) : c.digraph.Adj u v := by
  simp only [hasArc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Build the `Fin k.verts → Fin c.n` map from a checked vertex list `vs`. -/
private def mkMap (c : RawCert) (k : CompKind) (vs : List Nat)
    (h : c.checkHomMap k vs = true) : Fin k.verts → Fin c.n := fun i =>
  have hlen : vs.length = k.verts := by
    simp only [checkHomMap, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  have hall : vs.all (fun v => decide (v < c.n)) = true := by
    simp only [checkHomMap, Bool.and_eq_true] at h; exact h.1.2
  ⟨vs.getD i.val 0, getD_lt_of_all hall (lt_of_lt_of_eq i.isLt hlen.symm)⟩

private lemma mkMap_isHom (c : RawCert) (k : CompKind) (vs : List Nat)
    (h : c.checkHomMap k vs = true) : k.digraph.IsHom c.digraph (mkMap c k vs h) := by
  intro a b hab
  simp only [checkHomMap, Bool.and_eq_true] at h
  have harc : c.hasArc (vs.getD a.val 0) (vs.getD b.val 0) = true :=
    List.all_eq_true.mp h.2 (a.val, b.val) hab
  exact hasArc_sound harc

private lemma mkMap_val (c : RawCert) (k : CompKind) (vs : List Nat)
    (h : c.checkHomMap k vs = true) (i : Fin k.verts) :
    (mkMap c k vs h i).val = vs.getD i.val 0 := rfl

/-- Key counting lemma: for every `k : CompKind`, `k.arcs` is nodup and has entries `< k.verts`. -/
private lemma compKind_arcs_nodup (k : CompKind) : k.arcs.Nodup := by
  cases k <;> decide

private lemma compKind_arcs_lt (k : CompKind) :
    ∀ e ∈ k.arcs, e.1 < k.verts ∧ e.2 < k.verts := by
  cases k <;> decide

/-- Exact agreement between `Finset.filter.card` on `k.digraph.arcFinset` and `List.countP` on `k.arcs`. -/
private lemma card_arcFilter_eq_countP {n : Nat} (k : CompKind) (f : Fin k.verts → Fin n) (u v : Fin n)
    (vs : List Nat) (hf : ∀ i : Fin k.verts, (f i).val = vs.getD i.val 0) :
    (k.digraph.arcFinset.filter (fun e => f e.1 = u ∧ f e.2 = v)).card =
      k.arcs.countP (fun e => decide (vs.getD e.1 0 = u.val ∧ vs.getD e.2 0 = v.val)) := by
  have hnod := compKind_arcs_nodup k
  have hlt := compKind_arcs_lt k
  rw [List.countP_eq_length_filter]
  have hnod_f : (k.arcs.filter (fun e => decide (vs.getD e.1 0 = u.val ∧ vs.getD e.2 0 = v.val))).Nodup :=
    hnod.filter _
  rw [← List.toFinset_card_of_nodup hnod_f]
  refine Finset.card_bij (fun (e : Fin k.verts × Fin k.verts) _ => (e.1.val, e.2.val)) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_arcFinset, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he ⊢
    refine ⟨he.1, ?_, ?_⟩
    · rw [← hf e.1, he.2.1]
    · rw [← hf e.2, he.2.2]
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · rintro ⟨a, b⟩ hab
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hab
    obtain ⟨ha, hb⟩ := hlt (a, b) hab.1
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
    simp only [mem_filter, mem_arcFinset]
    exact ⟨hab.1, Fin.ext ((hf ⟨a, ha⟩).trans hab.2.1), Fin.ext ((hf ⟨b, hb⟩).trans hab.2.2)⟩

/-- Exact agreement between `Finset.filter.card` on `Fin k.verts` and `List.countP` on `vs`. -/
private lemma card_vertFilter_eq_countP {n : Nat} {k : CompKind} (f : Fin k.verts → Fin n) (x : Fin n)
    (vs : List Nat) (hlen : vs.length = k.verts) (hf : ∀ i : Fin k.verts, (f i).val = vs.getD i.val 0) :
    (Finset.univ.filter (fun a : Fin k.verts => f a = x)).card =
      vs.countP (fun a => decide (a = x.val)) := by
  have h1 : (Finset.univ.filter (fun a : Fin k.verts => f a = x)).card =
      ((List.finRange k.verts).filter (fun a : Fin k.verts => decide (f a = x))).length := by
    have hnod : ((List.finRange k.verts).filter (fun a : Fin k.verts => decide (f a = x))).Nodup :=
      (List.nodup_finRange k.verts).filter _
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1; ext a; simp
  rw [h1, List.countP_eq_length_filter]
  have hmap : vs = (List.finRange k.verts).map (fun i : Fin k.verts => (f i).val) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hf _, List.getD_eq_getElem?_getD]
    change vs[i] = (vs[i]?).getD 0
    rw [List.getElem?_eq_getElem hi1, Option.getD_some]
  conv_rhs => rw [hmap]
  rw [List.filter_map, List.length_map]
  rfl

/-- Convert a checked `RawCert` into a genuine real-weighted `Sandwich c.digraph`. -/
noncomputable def toSandwich (c : RawCert) (h : c.checkHoms = true) : Sandwich c.digraph where
  unatt := c.unatt.pmap (P := fun t => c.checkUnatt t = true)
    (fun (t : RawUnatt) ht =>
      ⟨t.kind, mkMap c t.kind t.verts ht, mkMap_isHom c t.kind t.verts ht,
       (t.num : ℝ) / (c.denom : ℝ), by positivity⟩)
    (fun t ht => by
      simp only [checkHoms, Bool.and_eq_true] at h
      exact List.all_eq_true.mp h.1.2 t ht)
  pairs := c.pairs.pmap (P := fun t => c.checkPair t = true)
    (fun (t : RawPair) ht =>
      have ht' : (t.root < t.kind.verts ∧ t.hub < c.n) ∧
          c.checkHomMap t.kind t.vin = true ∧ c.checkHomMap t.kind t.vout = true ∧
          c.hasArc (t.vin.getD t.root 0) t.hub = true ∧
          c.hasArc t.hub (t.vout.getD t.root 0) = true := by
        unfold checkPair at ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact ⟨⟨ht.1.1.1.1.1, ht.1.1.1.1.2⟩, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
      ⟨t.kind, ⟨t.root, ht'.1.1⟩, ⟨t.hub, ht'.1.2⟩,
       mkMap c t.kind t.vin ht'.2.1, mkMap c t.kind t.vout ht'.2.2.1,
       mkMap_isHom c t.kind t.vin ht'.2.1, mkMap_isHom c t.kind t.vout ht'.2.2.1,
       hasArc_sound (u := mkMap c t.kind t.vin ht'.2.1 ⟨t.root, ht'.1.1⟩) (v := ⟨t.hub, ht'.1.2⟩) ht'.2.2.2.1,
       hasArc_sound (u := ⟨t.hub, ht'.1.2⟩) (v := mkMap c t.kind t.vout ht'.2.2.1 ⟨t.root, ht'.1.1⟩) ht'.2.2.2.2,
       (t.num : ℝ) / (c.denom : ℝ), by positivity⟩)
    (fun t ht => by
      simp only [checkHoms, Bool.and_eq_true] at h
      exact List.all_eq_true.mp h.2 t ht)

private lemma list_sum_map_div {α : Type*} (l : List α) (f : α → Nat) (d : ℝ) :
    (l.map (fun a => (f a : ℝ) / d)).sum = ((l.map f).sum : ℝ) / d := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, add_div]

private lemma map_pmap_eq {α β γ : Type*} {p : α → Prop} (l : List α) (hp : ∀ a ∈ l, p a)
    (f : ∀ a, p a → β) (g : β → γ) (h : α → γ) (hfg : ∀ a (ha : p a), g (f a ha) = h a) :
    (l.pmap f hp).map g = l.map h := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.pmap, List.map_cons, hfg a (hp a (List.mem_cons_self ..)),
      ih (fun b hb => hp b (List.mem_cons_of_mem a hb))]

/-- Exact `edgeCov` formula for `c.toSandwich h`. -/
theorem edgeCov_toSandwich (c : RawCert) (h : c.checkHoms = true) (u v : Fin c.n) :
    (c.toSandwich h).edgeCov u v = (c.edgeCovNum u.val v.val : ℝ) / (c.denom : ℝ) := by
  unfold Sandwich.edgeCov toSandwich edgeCovNum
  rw [map_pmap_eq (h := fun t => ((t.num * unattEdgeCount t u.val v.val : Nat) : ℝ) / (c.denom : ℝ))]
  · rw [map_pmap_eq (h := fun t => ((t.num * pairEdgeCount t u.val v.val : Nat) : ℝ) / (c.denom : ℝ))]
    · rw [list_sum_map_div, list_sum_map_div, ← add_div, Nat.cast_add]
    · intro t ht
      dsimp only [PairTerm.edgeCount, pairEdgeCount]
      have ht' : (t.root < t.kind.verts ∧ t.hub < c.n) ∧
          c.checkHomMap t.kind t.vin = true ∧ c.checkHomMap t.kind t.vout = true ∧
          c.hasArc (t.vin.getD t.root 0) t.hub = true ∧
          c.hasArc t.hub (t.vout.getD t.root 0) = true := by
        unfold checkPair at ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact ⟨⟨ht.1.1.1.1.1, ht.1.1.1.1.2⟩, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
      rw [card_arcFilter_eq_countP t.kind _ u v t.vin (mkMap_val c t.kind t.vin ht'.2.1),
          card_arcFilter_eq_countP t.kind _ u v t.vout (mkMap_val c t.kind t.vout ht'.2.2.1)]
      have heq1 : (mkMap c t.kind t.vin ht'.2.1 ⟨t.root, ht'.1.1⟩ = u ∧ (⟨t.hub, ht'.1.2⟩ : Fin c.n) = v) ↔
          (t.vin.getD t.root 0 = u.val ∧ t.hub = v.val) := by
        simp [Fin.ext_iff, mkMap_val]
      have heq2 : ((⟨t.hub, ht'.1.2⟩ : Fin c.n) = u ∧ mkMap c t.kind t.vout ht'.2.2.1 ⟨t.root, ht'.1.1⟩ = v) ↔
          (t.hub = u.val ∧ t.vout.getD t.root 0 = v.val) := by
        simp [Fin.ext_iff, mkMap_val]
      simp only [heq1, heq2, Nat.cast_mul]; ring
  · intro t ht
    dsimp only [UnattTerm.edgeCount, unattEdgeCount]
    rw [card_arcFilter_eq_countP t.kind _ u v t.verts (mkMap_val c t.kind t.verts ht)]
    rw [Nat.cast_mul]; ring

/-- Exact `vertCov` formula for `c.toSandwich h`. -/
theorem vertCov_toSandwich (c : RawCert) (h : c.checkHoms = true) (x : Fin c.n) :
    (c.toSandwich h).vertCov x = (c.vertCovNum x.val : ℝ) / (c.denom : ℝ) := by
  unfold Sandwich.vertCov toSandwich vertCovNum
  rw [map_pmap_eq (h := fun t => ((t.num * unattVertCount t x.val : Nat) : ℝ) / (c.denom : ℝ))]
  · rw [map_pmap_eq (h := fun t => ((t.num * pairVertCount t x.val : Nat) : ℝ) / (c.denom : ℝ))]
    · rw [list_sum_map_div, list_sum_map_div, ← add_div, Nat.cast_add]
    · intro t ht
      dsimp only [PairTerm.vertCount, pairVertCount]
      have ht' : c.checkHomMap t.kind t.vin = true ∧ c.checkHomMap t.kind t.vout = true := by
        simp only [checkPair, Bool.and_eq_true] at ht; exact ⟨ht.1.1.1.2, ht.1.1.2⟩
      have hlen1 : t.vin.length = t.kind.verts := by
        have h1 := ht'.1; simp only [checkHomMap, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1
      have hlen2 : t.vout.length = t.kind.verts := by
        have h2 := ht'.2; simp only [checkHomMap, Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.1
      rw [card_vertFilter_eq_countP _ x t.vin hlen1 (mkMap_val c t.kind t.vin ht'.1),
          card_vertFilter_eq_countP _ x t.vout hlen2 (mkMap_val c t.kind t.vout ht'.2)]
      rw [Nat.cast_mul]; ring
  · intro t ht
    dsimp only [UnattTerm.vertCount, unattVertCount]
    have hlen : t.verts.length = t.kind.verts := by
      simp only [checkUnatt, checkHomMap, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1.1
    rw [card_vertFilter_eq_countP _ x t.verts hlen (mkMap_val c t.kind t.verts ht)]
    rw [Nat.cast_mul]; ring

/-- Exact `kindWeight` formula for `c.toSandwich h`. -/
theorem kindWeight_toSandwich (c : RawCert) (h : c.checkHoms = true) (k : CompKind) :
    (c.toSandwich h).kindWeight k = (c.kindWeightNum k : ℝ) / (c.denom : ℝ) := by
  unfold Sandwich.kindWeight toSandwich kindWeightNum
  rw [map_pmap_eq (h := fun (t : RawUnatt) => ((if t.kind = k then t.num else 0 : Nat) : ℝ) / (c.denom : ℝ))]
  · rw [map_pmap_eq (h := fun (t : RawPair) => ((if t.kind = k then 2 * t.num else 0 : Nat) : ℝ) / (c.denom : ℝ))]
    · rw [list_sum_map_div, list_sum_map_div, ← add_div, Nat.cast_add]
    · intro t _; dsimp; split_ifs <;> [simp [mul_div_assoc]; simp]
  · intro t _; dsimp; split_ifs <;> simp

/-- **Complete Sandwich Certificate Soundness**:
If `c.checkValid rootVert rootCapNum = true` (discharged by pure kernel `decide`), then
`c.toSandwich` is a valid sandwich on `c.digraph` with root coverage `≤ rootCapNum / denom`! -/
theorem checkValid_sound (c : RawCert) (rootVert rootCapNum : Nat)
    (hv : c.checkValid rootVert rootCapNum = true) (hroot : rootVert < c.n) :
    ∃ S : Sandwich c.digraph,
      IsValidSandwich c.digraph S ∧
      S.vertCov ⟨rootVert, hroot⟩ ≤ (rootCapNum : ℝ) / (c.denom : ℝ) := by
  simp only [checkValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hhoms, hcap⟩, hedges⟩, hverts⟩, hbal⟩ := hv
  have hden_pos : (0 : ℝ) < (c.denom : ℝ) := by
    simp only [checkHoms, Bool.and_eq_true, decide_eq_true_eq] at hhoms
    exact Nat.cast_pos.mpr hhoms.1.1
  refine ⟨c.toSandwich hhoms, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ he
    have hadj : u.val ≠ v.val ∧ (u.val, v.val) ∈ c.arcs := (mem_arcFinset _ _).mp he
    rw [edgeCov_toSandwich c hhoms u v]
    have hEq : c.edgeCovNum u.val v.val = c.denom := by
      rcases hedges (u.val, v.val) hadj.2 with h1 | h2
      · exact absurd h1 hadj.1
      · exact h2
    rw [hEq, div_self (ne_of_gt hden_pos)]
  · intro x
    rw [vertCov_toSandwich c hhoms x]
    have hle := hverts x.val (List.mem_range.mpr x.isLt)
    by_cases hx : x.val = rootVert
    · rw [hx] at hle ⊢; simp only [↓reduceIte] at hle
      exact (div_le_one hden_pos).mpr (by exact_mod_cast le_trans hle hcap)
    · simp only [hx, ↓reduceIte] at hle
      exact (div_le_one hden_pos).mpr (by exact_mod_cast hle)
  · unfold Sandwich.p11Balanced
    rw [kindWeight_toSandwich c hhoms .P11_snk, kindWeight_toSandwich c hhoms .P11_src,
        kindWeight_toSandwich c hhoms .P2, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbal) (le_of_lt hden_pos)
  · rw [vertCov_toSandwich c hhoms ⟨rootVert, hroot⟩]
    have hle := hverts rootVert (List.mem_range.mpr hroot)
    simp only [↓reduceIte] at hle
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hden_pos)

/-- **Open-Block Profile Soundness**:
If `c.checkProfile edgeProf vertProf minP2Surplus = true` (discharged by pure kernel `decide`),
then `c.toSandwich` satisfies the exact edge/vertex profiles and `P₂ - P₁₁` surplus! -/
theorem checkProfile_sound (c : RawCert) (edgeProf vertProf : List Nat) (minP2Surplus : Nat)
    (hp : c.checkProfile edgeProf vertProf minP2Surplus = true) :
    ∃ S : Sandwich c.digraph,
      (∀ i (_ : i < c.arcs.length) (hu : (c.arcs.getD i (0, 0)).1 < c.n)
          (hv : (c.arcs.getD i (0, 0)).2 < c.n),
        S.edgeCov ⟨(c.arcs.getD i (0, 0)).1, hu⟩ ⟨(c.arcs.getD i (0, 0)).2, hv⟩ =
          (edgeProf.getD i 0 : ℝ) / (c.denom : ℝ)) ∧
      (∀ x : Fin c.n, S.vertCov x ≤ (vertProf.getD x.val 0 : ℝ) / (c.denom : ℝ)) ∧
      S.kindWeight .P11_snk + S.kindWeight .P11_src + (minP2Surplus : ℝ) / (c.denom : ℝ) ≤
        S.kindWeight .P2 := by
  simp only [checkProfile, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨hhoms, _⟩, _⟩, hedges⟩, hverts⟩, hbal⟩ := hp
  have hden_pos : (0 : ℝ) < (c.denom : ℝ) := by
    simp only [checkHoms, Bool.and_eq_true, decide_eq_true_eq] at hhoms
    exact Nat.cast_pos.mpr hhoms.1.1
  refine ⟨c.toSandwich hhoms, ?_, ?_, ?_⟩
  · intro i hi hu hv
    rw [edgeCov_toSandwich c hhoms]
    have hEq := hedges i (List.mem_range.mpr hi)
    rw [hEq]
  · intro x
    rw [vertCov_toSandwich c hhoms x]
    have hle := hverts x.val (List.mem_range.mpr x.isLt)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hden_pos)
  · rw [kindWeight_toSandwich c hhoms .P11_snk, kindWeight_toSandwich c hhoms .P11_src,
        kindWeight_toSandwich c hhoms .P2, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbal) (le_of_lt hden_pos)

end RawCert
end Digraph
end TasTrees
