module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Quadratic-Form Strongly Regular Seed Graphs `VO^-(6, 2)` and `VO^+(6, 2)`

Strongly regular Cayley-difference graphs over `(𝔽₂)^6` from Sections 3.5 and 3.6 of Ferdinand
Ihringer, *Switching for Small Strongly Regular Graphs* (`arXiv:2012.08390`), proved under standard
Lean axioms. Subgraph-freeness witnesses for `VO^-(6, 2)` (`R(K_5 - e, K_7 - e) ≥ 65`) are
proved in `Papers.«arxiv-2012.08390».QuadraticFormRamsey`, and the characteristic-3 graphs
`VNO^±(4, 3)` are proved in `Papers.«arxiv-2012.08390».VnoQuadraticSeeds`.

## Main declarations

- `Papers.«arxiv-2012.08390».cayleyDiffGraph`,
  `Papers.«arxiv-2012.08390».isSRGWith_cayleyDiffGraph`: Cayley difference graph on an additive
  commutative group `G` with symmetric connection set `S` (`0 ∉ S`, `-S = S`) and sufficient
  condition for strong regularity.
- `Papers.«arxiv-2012.08390».voMinusSixTwoGraph`,
  `Papers.«arxiv-2012.08390».isSRGWith_voMinusSixTwoGraph`: `VO^-(6, 2)`
  (`SRG(64, 27, 10, 12)`).
- `Papers.«arxiv-2012.08390».voPlusSixTwoGraph`,
  `Papers.«arxiv-2012.08390».isSRGWith_voPlusSixTwoGraph`: `VO^+(6, 2)`
  (`SRG(64, 28, 12, 12)`).
-/

public section

namespace Papers.arxiv_2012_08390

open Finset SimpleGraph

section CayleyGraphs

/-- Cayley difference graph on an additive commutative group `G` with symmetric connection set
`S` (`0 ∉ S`, `-S = S`), joining `x` and `y` iff `x - y ∈ S`. -/
def cayleyDiffGraph {G : Type*} [AddCommGroup G] (S : Finset G)
    (h0 : (0 : G) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) : SimpleGraph G where
  Adj x y := x - y ∈ S
  symm := ⟨fun x y h ↦ by simpa [neg_sub] using hneg (x - y) h⟩
  loopless := ⟨fun x h ↦ by simp [h0] at h⟩

/-- Adjacency characterization for `cayleyDiffGraph`. -/
@[simp, grind =]
lemma cayleyDiffGraph_adj {G : Type*} [AddCommGroup G] (S : Finset G)
    (h0 : (0 : G) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (x y : G) :
    (cayleyDiffGraph S h0 hneg).Adj x y ↔ x - y ∈ S :=
  Iff.rfl

private lemma card_cayleyDiffGraph_commonNeighbors {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) (h0 : (0 : G) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    [DecidableRel (cayleyDiffGraph S h0 hneg).Adj] (x y : G) :
    Fintype.card ((cayleyDiffGraph S h0 hneg).commonNeighbors x y) =
      (S ∩ S.image (fun w ↦ w + (x - y))).card := by
  rw [← Set.toFinset_card]
  refine Finset.card_bij (fun z _ ↦ x - z)
    (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ sub_right_inj.mp h) (fun u hu ↦ ?_)
  · rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, cayleyDiffGraph_adj,
      cayleyDiffGraph_adj] at hz
    exact Finset.mem_inter.mpr ⟨hz.1, Finset.mem_image.mpr ⟨y - z, hz.2, by abel⟩⟩
  · rcases Finset.mem_inter.mp hu with ⟨huS, huImg⟩
    rcases Finset.mem_image.mp huImg with ⟨w, hwS, rfl⟩
    refine ⟨x - (w + (x - y)), ?_, sub_sub_cancel _ _⟩
    rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, cayleyDiffGraph_adj,
      cayleyDiffGraph_adj, sub_sub_cancel]
    have heq : y - (x - (w + (x - y))) = w := by abel
    exact ⟨huS, by rwa [heq]⟩

/-- Sufficient condition for a Cayley difference graph `cayleyDiffGraph S h0 hneg` to be strongly
regular with parameters `(n, k, ℓ, μ)`. -/
theorem isSRGWith_cayleyDiffGraph {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    [DecidableRel (cayleyDiffGraph S h0 hneg).Adj] {n k ℓ μ : ℕ}
    (hn : Fintype.card G = n) (hk : S.card = k)
    (hℓ : ∀ d ∈ S, (S ∩ S.image (fun y ↦ y + d)).card = ℓ)
    (hμ : ∀ d ∉ S, d ≠ 0 → (S ∩ S.image (fun y ↦ y + d)).card = μ) :
    (cayleyDiffGraph S h0 hneg).IsSRGWith n k ℓ μ where
  card := hn
  regular x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hk]
    refine Finset.card_bij (fun y _ ↦ x - y)
      (fun y hy ↦ by rwa [SimpleGraph.mem_neighborFinset, cayleyDiffGraph_adj] at hy)
      (fun _ _ _ _ h ↦ sub_right_inj.mp h)
      (fun d hd ↦ ⟨x - d, by
        rw [SimpleGraph.mem_neighborFinset, cayleyDiffGraph_adj, sub_sub_cancel]; exact hd,
        sub_sub_cancel x d⟩)
  of_adj x y hadj :=
    (card_cayleyDiffGraph_commonNeighbors S h0 hneg x y).trans (hℓ (x - y) hadj)
  of_not_adj x y hne hnadj :=
    (card_cayleyDiffGraph_commonNeighbors S h0 hneg x y).trans
      (hμ (x - y) hnadj (sub_ne_zero.mpr hne))

/-- Cayley difference graph on `G` encoded via a bijection `e : Fin m ≃ G` and boolean predicate `p`
on `Fin m` values (used by `QuadraticFormSeeds` and `VnoQuadraticSeeds`). -/
def cayleyPredGraph {G : Type*} [AddCommGroup G] {m : ℕ} (e : Fin m ≃ G)
    (p : ℕ → Bool) (hp0 : p (e.symm 0).1 = false)
    (hpneg : ∀ x : G, p (e.symm x).1 = true → p (e.symm (-x)).1 = true) : SimpleGraph G where
  Adj x y := p (e.symm (x - y)).1 = true
  symm := ⟨fun x y h ↦ by have h1 := hpneg (x - y) h; rwa [neg_sub] at h1⟩
  loopless := ⟨fun x h ↦ by simp [hp0] at h⟩

/-- Adjacency characterization for `cayleyPredGraph`. -/
@[simp]
lemma cayleyPredGraph_adj {G : Type*} [AddCommGroup G] {m : ℕ} (e : Fin m ≃ G)
    (p : ℕ → Bool) (hp0 : p (e.symm 0).1 = false)
    (hpneg : ∀ x : G, p (e.symm x).1 = true → p (e.symm (-x)).1 = true) (x y : G) :
    (cayleyPredGraph e p hp0 hpneg).Adj x y ↔ p (e.symm (x - y)).1 = true :=
  Iff.rfl

/-- Sufficient cardinality condition for a predicate-encoded Cayley graph `cayleyPredGraph` to be
strongly regular. -/
lemma isSRGWith_cayleyPredGraph_of_card {G : Type*} [AddCommGroup G] [Fintype G]
    {m : ℕ} (e : Fin m ≃ G) (op : ℕ → ℕ → ℕ)
    (hop_lt : ∀ a b : Fin m, op a.1 b.1 < m)
    (hop_add : ∀ a b : Fin m, e ⟨op a.1 b.1, hop_lt a b⟩ = e a + e b)
    (p : ℕ → Bool) (hp0 : p (e.symm 0).1 = false)
    (hpneg : ∀ x : G, p (e.symm x).1 = true → p (e.symm (-x)).1 = true)
    [DecidableRel (cayleyPredGraph e p hp0 hpneg).Adj]
    {n k ℓ μ : ℕ} (hn : Fintype.card G = n)
    (hk : #(Finset.univ.filter fun a : Fin m ↦ p a.1 = true) = k)
    (hall : ∀ d : Fin m, d ≠ e.symm 0 →
      #(Finset.univ.filter fun a : Fin m ↦ p a.1 = true ∧ p (op a.1 d.1) = true) =
        if p d.1 = true then ℓ else μ) :
    (cayleyPredGraph e p hp0 hpneg).IsSRGWith n k ℓ μ := by
  classical
  have hop_symm : ∀ (z : G) (d : Fin m), op (e.symm z).1 d.1 = (e.symm (z + e d)).1 := fun z d ↦
    congrArg Fin.val (e.injective
      ((hop_add (e.symm z) d).trans ((congrArg (· + e d) (e.apply_symm_apply z)).trans
        (e.apply_symm_apply (z + e d)).symm)))
  have hcn_eq : ∀ x y : G,
      ((cayleyPredGraph e p hp0 hpneg).commonNeighbors x y).toFinset.card =
        #(Finset.univ.filter fun a : Fin m ↦
          p a.1 = true ∧ p (op a.1 (e.symm (x - y)).1) = true) := by
    intro x y
    refine Finset.card_bij (fun z _ ↦ e.symm (y - z))
      (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ sub_right_inj.mp (e.symm.injective h)) (fun a ha ↦ ?_)
    · rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, cayleyPredGraph_adj,
        cayleyPredGraph_adj] at hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2, ?_⟩
      rw [hop_symm, e.apply_symm_apply]
      have hsum : y - z + (x - y) = x - z := by abel
      rw [hsum]; exact hz.1
    · rcases (Finset.mem_filter.mp ha).2 with ⟨ha1, ha2⟩
      rw [← e.symm_apply_apply a, hop_symm, e.apply_symm_apply] at ha2
      refine ⟨y - e a, ?_, by rw [sub_sub_cancel, e.symm_apply_apply]⟩
      rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, cayleyPredGraph_adj,
        cayleyPredGraph_adj, sub_sub_cancel, e.symm_apply_apply]
      have hdiff : x - (y - e a) = e a + (x - y) := by abel
      exact ⟨by rwa [hdiff], ha1⟩
  refine
    { card := hn
      regular := fun x ↦ ?_
      of_adj := fun x y hadj ↦ ?_
      of_not_adj := fun x y hne hnadj ↦ ?_ }
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hk]
    refine Finset.card_bij (fun y _ ↦ e.symm (x - y))
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (SimpleGraph.mem_neighborFinset _ _ _).mp hy⟩)
      (fun _ _ _ _ h ↦ sub_right_inj.mp (e.symm.injective h))
      (fun a ha ↦ ⟨x - e a, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
        change p (e.symm (x - (x - e a))).1 = true
        rw [sub_sub_cancel, e.symm_apply_apply]
        exact (Finset.mem_filter.mp ha).2), by rw [sub_sub_cancel, e.symm_apply_apply]⟩)
  · have hpd : p (e.symm (x - y)).1 = true := hadj
    have hd0 : e.symm (x - y) ≠ e.symm 0 := fun h0 ↦ by rw [h0, hp0] at hpd; cases hpd
    rw [← Set.toFinset_card, hcn_eq, hall _ hd0, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpd))]
  · have hpd : ¬(p (e.symm (x - y)).1 = true) := hnadj
    have hd0 : e.symm (x - y) ≠ e.symm 0 := fun h0 ↦ hne (sub_eq_zero.mp (e.symm.injective h0))
    rw [← Set.toFinset_card, hcn_eq, hall _ hd0, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpd h))]

private lemma card_filter_fin_eq_countP {n : ℕ} (P : Fin n → Bool) :
    #(Finset.univ.filter fun u : Fin n ↦ P u = true) = (List.finRange n).countP P := by
  change (Multiset.filter (fun u ↦ P u = true) (Multiset.ofList (List.finRange n))).card = _
  rw [Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  congr 1

private lemma nat_mod_add_mul_left (a b k : ℕ) (ha : a < k) : (a + k * b) % k = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private lemma nat_div_add_mul_left (a b k : ℕ) (ha : a < k) : (a + k * b) / k = b := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le a) ha
  rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ha, Nat.zero_add]

/-! #### 3-Block `Fin 4` Factorization for `(𝔽₂)^6` -/

private def add4 (a b : Fin 4) : Fin 4 :=
  ⟨((a.1 % 2 + b.1 % 2) % 2) + 2 * (((a.1 / 2) + (b.1 / 2)) % 2), by omega⟩

private def pack4x3 (u : Fin 4 × Fin 4 × Fin 4) : Fin 64 :=
  ⟨u.1.1 + 4 * (u.2.1.1 + 4 * u.2.2.1), by omega⟩

private def unpack4x3 (n : Fin 64) : Fin 4 × Fin 4 × Fin 4 :=
  (⟨n.1 % 4, by omega⟩, ⟨(n.1 / 4) % 4, by omega⟩, ⟨n.1 / 16, by omega⟩)

private lemma unpack4x3_pack4x3 (u : Fin 4 × Fin 4 × Fin 4) :
    unpack4x3 (pack4x3 u) = u := by
  rcases u with ⟨u₀, u₁, u₂⟩
  have h1 : (pack4x3 (u₀, u₁, u₂)).1 % 4 = u₀.1 := nat_mod_add_mul_left u₀.1 _ 4 u₀.2
  have hdiv4 : (pack4x3 (u₀, u₁, u₂)).1 / 4 = u₁.1 + 4 * u₂.1 :=
    nat_div_add_mul_left u₀.1 _ 4 u₀.2
  have h2 : (pack4x3 (u₀, u₁, u₂)).1 / 4 % 4 = u₁.1 := by
    rw [hdiv4]; exact nat_mod_add_mul_left u₁.1 u₂.1 4 u₁.2
  have h3 : (pack4x3 (u₀, u₁, u₂)).1 / 16 = u₂.1 := by
    rw [show (16 : ℕ) = 4 * 4 by rfl, ← Nat.div_div_eq_div_mul, hdiv4]
    exact nat_div_add_mul_left u₁.1 u₂.1 4 u₁.2
  ext <;> simp [unpack4x3, h1, h2, h3]

private lemma pack4x3_unpack4x3 (n : Fin 64) : pack4x3 (unpack4x3 n) = n := by
  ext
  dsimp only [pack4x3, unpack4x3]
  have h1 := Nat.div_add_mod n.1 4
  have h2 := Nat.div_add_mod (n.1 / 4) 4
  have h3 : n.1 / 16 = (n.1 / 4) / 4 := (Nat.div_div_eq_div_mul n.1 4 4).symm
  omega

private def equiv4x3 : (Fin 4 × Fin 4 × Fin 4) ≃ Fin 64 where
  toFun := pack4x3
  invFun := unpack4x3
  left_inv := unpack4x3_pack4x3
  right_inv := pack4x3_unpack4x3

private def fin64ToVec6 (n : Fin 64) (i : Fin 6) : ZMod 2 :=
  (((n.1 / 2 ^ i.1) % 2 : ℕ) : ZMod 2)

private def vec6ToFin64 (x : Fin 6 → ZMod 2) : Fin 64 :=
  ⟨(x 0).val + 2 * (x 1).val + 4 * ((x 2).val + 2 * (x 3).val + 4 * ((x 4).val + 2 * (x 5).val)),
    by have := ZMod.val_lt (x 0); have := ZMod.val_lt (x 1); have := ZMod.val_lt (x 2)
       have := ZMod.val_lt (x 3); have := ZMod.val_lt (x 4); have := ZMod.val_lt (x 5); omega⟩

private lemma vec6_block_lt {a b : ZMod 2} : a.val + 2 * b.val < 4 := by
  have := ZMod.val_lt a; have := ZMod.val_lt b; omega

private lemma unpack4x3_vec6ToFin64 (x : Fin 6 → ZMod 2) :
    unpack4x3 (vec6ToFin64 x) =
      (⟨(x 0).val + 2 * (x 1).val, vec6_block_lt⟩,
       ⟨(x 2).val + 2 * (x 3).val, vec6_block_lt⟩,
       ⟨(x 4).val + 2 * (x 5).val, vec6_block_lt⟩) := by
  let b0 : Fin 4 := ⟨(x 0).val + 2 * (x 1).val, vec6_block_lt⟩
  let b1 : Fin 4 := ⟨(x 2).val + 2 * (x 3).val, vec6_block_lt⟩
  let b2 : Fin 4 := ⟨(x 4).val + 2 * (x 5).val, vec6_block_lt⟩
  have hpack : vec6ToFin64 x = pack4x3 (b0, b1, b2) := by
    ext; dsimp only [vec6ToFin64, pack4x3, b0, b1, b2]
  rw [hpack, unpack4x3_pack4x3]

private lemma fin64ToVec6_block (n : Fin 64) :
    (fun i : Fin 6 ↦ (fin64ToVec6 n i).val) = fun i : Fin 6 ↦
      let u := unpack4x3 n
      match i with
      | ⟨0, _⟩ => u.1.1 % 2
      | ⟨1, _⟩ => u.1.1 / 2
      | ⟨2, _⟩ => u.2.1.1 % 2
      | ⟨3, _⟩ => u.2.1.1 / 2
      | ⟨4, _⟩ => u.2.2.1 % 2
      | ⟨5, _⟩ => u.2.2.1 / 2 := by
  have hdiv2_mod2 : ∀ k : ℕ, k / 2 % 2 = k % 4 / 2 := fun k ↦ by
    have h4 := Nat.div_add_mod k 4
    have hd : k / 2 = 2 * (k / 4) + k % 4 / 2 := by
      conv_lhs => rw [← h4, show 4 * (k / 4) = 2 * (2 * (k / 4)) by omega]
      rw [Nat.mul_add_div (by decide)]
    rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k % 4 / 2 < 2)]
  have hmod4_mod2 : ∀ k : ℕ, k % 2 = k % 4 % 2 := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 4, show 4 * (k / 4) = 2 * (2 * (k / 4)) by omega]
    rw [Nat.mul_add_mod]
  have h0 : n.1 % 2 = (n.1 % 4) % 2 := hmod4_mod2 n.1
  have h2 : n.1 / 2 % 2 = n.1 % 4 / 2 := hdiv2_mod2 n.1
  have h4 : (n.1 / 4) % 2 = ((n.1 / 4) % 4) % 2 := hmod4_mod2 (n.1 / 4)
  have h8 : n.1 / 8 % 2 = (n.1 / 4) % 4 / 2 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, ← Nat.div_div_eq_div_mul]; exact hdiv2_mod2 (n.1 / 4)
  have h32 : n.1 / 32 % 2 = (n.1 / 16) / 2 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, ← Nat.div_div_eq_div_mul]
    have hlt : n.1 / 16 < 4 := by have := n.2; omega
    exact Nat.mod_eq_of_lt (by omega)
  have hval_lt : ∀ k : ℕ, k % 2 < 2 := fun k ↦ Nat.mod_lt k (by decide)
  ext i
  fin_cases i
  · change (fin64ToVec6 n 0).val = n.1 % 4 % 2
    rw [fin64ToVec6, Fin.val_zero, pow_zero, Nat.div_one, ZMod.val_natCast (n := 2),
      Nat.mod_eq_of_lt (hval_lt _), h0]
  · change (fin64ToVec6 n 1).val = n.1 % 4 / 2
    rw [fin64ToVec6, Fin.val_one, pow_one, ZMod.val_natCast (n := 2),
      Nat.mod_eq_of_lt (hval_lt _), h2]
  · change (fin64ToVec6 n 2).val = n.1 / 4 % 4 % 2
    rw [fin64ToVec6, Fin.val_two, show (2 : ℕ) ^ 2 = 4 by rfl, ZMod.val_natCast (n := 2),
      Nat.mod_eq_of_lt (hval_lt _), h4]
  · change (fin64ToVec6 n 3).val = n.1 / 4 % 4 / 2
    rw [fin64ToVec6, show (3 : Fin 6).1 = 3 by rfl, show (2 : ℕ) ^ 3 = 8 by rfl,
      ZMod.val_natCast (n := 2), Nat.mod_eq_of_lt (hval_lt _), h8]
  · change (fin64ToVec6 n 4).val = n.1 / 16 % 2
    rw [fin64ToVec6, show (4 : Fin 6).1 = 4 by rfl, show (2 : ℕ) ^ 4 = 16 by rfl,
      ZMod.val_natCast (n := 2), Nat.mod_eq_of_lt (hval_lt _)]
  · change (fin64ToVec6 n 5).val = n.1 / 16 / 2
    rw [fin64ToVec6, show (5 : Fin 6).1 = 5 by rfl, show (2 : ℕ) ^ 5 = 32 by rfl,
      ZMod.val_natCast (n := 2), Nat.mod_eq_of_lt (hval_lt _), h32]

private lemma fin64ToVec6_left_inv (n : Fin 64) : vec6ToFin64 (fin64ToVec6 n) = n := by
  conv_rhs => rw [← pack4x3_unpack4x3 n]
  apply equiv4x3.symm.injective
  change unpack4x3 (vec6ToFin64 (fin64ToVec6 n)) = unpack4x3 (pack4x3 (unpack4x3 n))
  rw [unpack4x3_vec6ToFin64, unpack4x3_pack4x3]
  have hf := fin64ToVec6_block n
  have hf0 := congrFun hf 0; have hf1 := congrFun hf 1
  have hf2 := congrFun hf 2; have hf3 := congrFun hf 3
  have hf4 := congrFun hf 4; have hf5 := congrFun hf 5
  dsimp only [unpack4x3] at hf0 hf1 hf2 hf3 hf4 hf5
  ext <;> dsimp only [unpack4x3]
  · rw [hf0, hf1]; omega
  · rw [hf2, hf3]; omega
  · rw [hf4, hf5]; have := n.2; omega

private lemma fin64ToVec6_right_inv (x : Fin 6 → ZMod 2) : fin64ToVec6 (vec6ToFin64 x) = x := by
  have hblk := fin64ToVec6_block (vec6ToFin64 x)
  rw [unpack4x3_vec6ToFin64] at hblk
  ext i
  have h0 := ZMod.val_lt (x 0); have h1 := ZMod.val_lt (x 1); have h2 := ZMod.val_lt (x 2)
  have h3 := ZMod.val_lt (x 3); have h4 := ZMod.val_lt (x 4); have h5 := ZMod.val_lt (x 5)
  have hi := congrFun hblk i
  apply ZMod.val_injective
  rw [hi]
  fin_cases i
  · change ((x 0).val + 2 * (x 1).val) % 2 = (x 0).val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · change ((x 0).val + 2 * (x 1).val) / 2 = (x 1).val
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0, Nat.zero_add]
  · change ((x 2).val + 2 * (x 3).val) % 2 = (x 2).val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · change ((x 2).val + 2 * (x 3).val) / 2 = (x 3).val
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h2, Nat.zero_add]
  · change ((x 4).val + 2 * (x 5).val) % 2 = (x 4).val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4]
  · change ((x 4).val + 2 * (x 5).val) / 2 = (x 5).val
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h4, Nat.zero_add]

private def fin64EquivVec6 : Fin 64 ≃ (Fin 6 → ZMod 2) where
  toFun := fin64ToVec6
  invFun := vec6ToFin64
  left_inv := fin64ToVec6_left_inv
  right_inv := fin64ToVec6_right_inv

private def xorNat64 (a b : ℕ) : ℕ :=
  let u := unpack4x3 ⟨a % 64, Nat.mod_lt _ (by decide)⟩
  let v := unpack4x3 ⟨b % 64, Nat.mod_lt _ (by decide)⟩
  (pack4x3 (add4 u.1 v.1, add4 u.2.1 v.2.1, add4 u.2.2 v.2.2)).1

private lemma xorNat64_lt (a b : Fin 64) : xorNat64 a.1 b.1 < 64 :=
  (pack4x3 _).2

private lemma xorNat64_pack4x3 (u d : Fin 4 × Fin 4 × Fin 4) :
    xorNat64 (pack4x3 u).1 (pack4x3 d).1 =
      (pack4x3 (add4 u.1 d.1, add4 u.2.1 d.2.1, add4 u.2.2 d.2.2)).1 := by
  dsimp only [xorNat64]
  have ha : (⟨(pack4x3 u).1 % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = pack4x3 u :=
    Fin.ext (Nat.mod_eq_of_lt (pack4x3 u).2)
  have hb : (⟨(pack4x3 d).1 % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = pack4x3 d :=
    Fin.ext (Nat.mod_eq_of_lt (pack4x3 d).2)
  rw [ha, hb, unpack4x3_pack4x3, unpack4x3_pack4x3]

private lemma fin64ToVec6_add4_aux (u₀ v₀ : Fin 4) :
    (((add4 u₀ v₀).1 % 2 : ℕ) : ZMod 2) =
      ((u₀.1 % 2 : ℕ) : ZMod 2) + ((v₀.1 % 2 : ℕ) : ZMod 2) ∧
    (((add4 u₀ v₀).1 / 2 : ℕ) : ZMod 2) =
      ((u₀.1 / 2 : ℕ) : ZMod 2) + ((v₀.1 / 2 : ℕ) : ZMod 2) := by
  fin_cases u₀ <;> fin_cases v₀ <;> decide

private lemma fin64ToVec6_add (a b : Fin 64) :
    fin64ToVec6 ⟨xorNat64 a.1 b.1, xorNat64_lt a b⟩ = fin64ToVec6 a + fin64ToVec6 b := by
  have ha_mod : (⟨a.1 % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = a :=
    Fin.ext (Nat.mod_eq_of_lt a.2)
  have hb_mod : (⟨b.1 % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = b :=
    Fin.ext (Nat.mod_eq_of_lt b.2)
  let ua := unpack4x3 a; let ub := unpack4x3 b
  let sumU := (add4 ua.1 ub.1, add4 ua.2.1 ub.2.1, add4 ua.2.2 ub.2.2)
  have hfin : (⟨xorNat64 a.1 b.1, xorNat64_lt a b⟩ : Fin 64) = pack4x3 sumU := by
    ext; dsimp only [xorNat64, sumU, ua, ub]; rw [ha_mod, hb_mod]
  have hblkS := fin64ToVec6_block (pack4x3 sumU)
  rw [unpack4x3_pack4x3] at hblkS
  have hblkA := fin64ToVec6_block a
  have hblkB := fin64ToVec6_block b
  have h01 := fin64ToVec6_add4_aux ua.1 ub.1
  have h23 := fin64ToVec6_add4_aux ua.2.1 ub.2.1
  have h45 := fin64ToVec6_add4_aux ua.2.2 ub.2.2
  rw [hfin]
  ext i
  rw [Pi.add_apply, ← ZMod.natCast_zmod_val (fin64ToVec6 (pack4x3 sumU) i),
    ← ZMod.natCast_zmod_val (fin64ToVec6 a i), ← ZMod.natCast_zmod_val (fin64ToVec6 b i),
    congrFun hblkS i, congrFun hblkA i, congrFun hblkB i]
  fin_cases i
  · exact h01.1
  · exact h01.2
  · exact h23.1
  · exact h23.2
  · exact h45.1
  · exact h45.2

private def cnt4 (f : Fin 4 → Fin 2) (d : Fin 4) (a b : Fin 2) : ℕ :=
  (List.finRange 4).countP fun u ↦ decide (f u = a ∧ f (add4 u d) = b)

private lemma cnt4_eq_card (f : Fin 4 → Fin 2) (d : Fin 4) (a b : Fin 2) :
    cnt4 f d a b = #(Finset.univ.filter fun u : Fin 4 ↦ f u = a ∧ f (add4 u d) = b) := by
  rw [cnt4, ← card_filter_fin_eq_countP]
  simp only [decide_eq_true_eq]

private def block3Sum (f₀ f₁ f₂ : Fin 4 → Fin 2) (d : Fin 4 × Fin 4 × Fin 4) (A B : Fin 2) : ℕ :=
  ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, ∑ b₀ : Fin 2, ∑ b₁ : Fin 2,
    cnt4 f₀ d.1 a₀ b₀ * cnt4 f₁ d.2.1 a₁ b₁ * cnt4 f₂ d.2.2 (A - a₀ - a₁) (B - b₀ - b₁)

private lemma card_block3_eq_sum (f₀ f₁ f₂ : Fin 4 → Fin 2) (d : Fin 4 × Fin 4 × Fin 4)
    (A B : Fin 2) :
    #(Finset.univ.filter fun u : Fin 4 × Fin 4 × Fin 4 ↦
        f₀ u.1 + f₁ u.2.1 + f₂ u.2.2 = A ∧
        f₀ (add4 u.1 d.1) + f₁ (add4 u.2.1 d.2.1) + f₂ (add4 u.2.2 d.2.2) = B) =
      block3Sum f₀ f₁ f₂ d A B := by
  let fiber (a₀ a₁ b₀ b₁ : Fin 2) : Finset (Fin 4 × Fin 4 × Fin 4) :=
    (Finset.univ.filter fun u₀ : Fin 4 ↦ f₀ u₀ = a₀ ∧ f₀ (add4 u₀ d.1) = b₀) ×ˢ
    ((Finset.univ.filter fun u₁ : Fin 4 ↦ f₁ u₁ = a₁ ∧ f₁ (add4 u₁ d.2.1) = b₁) ×ˢ
     (Finset.univ.filter fun u₂ : Fin 4 ↦
       f₂ u₂ = A - a₀ - a₁ ∧ f₂ (add4 u₂ d.2.2) = B - b₀ - b₁))
  have hunion : (Finset.univ.filter fun u : Fin 4 × Fin 4 × Fin 4 ↦
      f₀ u.1 + f₁ u.2.1 + f₂ u.2.2 = A ∧
      f₀ (add4 u.1 d.1) + f₁ (add4 u.2.1 d.2.1) + f₂ (add4 u.2.2 d.2.2) = B) =
      (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2 × Fin 2)).biUnion
        (fun t ↦ fiber t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    ext ⟨u₀, u₁, u₂⟩
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨f₀ u₀, f₁ u₁, f₀ (add4 u₀ d.1), f₁ (add4 u₁ d.2.1), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
      · rw [← hA]; abel
      · rw [← hB]; abel
    · rintro ⟨a₀, a₁, b₀, b₁, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h2A, h2B⟩
      exact ⟨by rw [h2A]; abel, by rw [h2B]; abel⟩
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2 × Fin 2)) :
        Set (Fin 2 × Fin 2 × Fin 2 × Fin 2))
      (fun t ↦ fiber t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨u₀, u₁, u₂⟩ h1 h2
    simp only [fiber, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne
    ext <;> simp only [← h1.1.1, ← h2.1.1, ← h1.2.1.1, ← h2.2.1.1,
      ← h1.1.2, ← h2.1.2, ← h1.2.1.2, ← h2.2.1.2]
  rw [hunion, Finset.card_biUnion hdisj]
  simp only [Fintype.sum_prod_type, fiber, Finset.card_product, ← cnt4_eq_card]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isSRGWith_block3 (f₀ f₁ f₂ : Fin 4 → Fin 2)
    (hf0 : f₀ 0 = 0 ∧ f₁ 0 = 0 ∧ f₂ 0 = 0) (target : Fin 2)
    (p : ℕ → Bool)
    (hp_u : ∀ u : Fin 4 × Fin 4 × Fin 4,
      p (pack4x3 u).1 = true ↔ u ≠ (0, 0, 0) ∧ f₀ u.1 + f₁ u.2.1 + f₂ u.2.2 = target)
    (hp0 : p (fin64EquivVec6.symm 0).1 = false)
    (hpneg : ∀ x : Fin 6 → ZMod 2, p (fin64EquivVec6.symm x).1 = true →
      p (fin64EquivVec6.symm (-x)).1 = true)
    [DecidableRel (cayleyPredGraph fin64EquivVec6 p hp0 hpneg).Adj]
    {k ℓ μ : ℕ} (hk : #(Finset.univ.filter fun a : Fin 64 ↦ p a.1 = true) = k)
    (hall : ∀ d : Fin 4 × Fin 4 × Fin 4, d ≠ (0, 0, 0) →
      block3Sum f₀ f₁ f₂ d target target -
        (if target = 0 ∧ f₀ d.1 + f₁ d.2.1 + f₂ d.2.2 = target then 2 else 0) =
        if f₀ d.1 + f₁ d.2.1 + f₂ d.2.2 = target then ℓ else μ) :
    (cayleyPredGraph fin64EquivVec6 p hp0 hpneg).IsSRGWith 64 k ℓ μ := by
  refine isSRGWith_cayleyPredGraph_of_card fin64EquivVec6 xorNat64 xorNat64_lt fin64ToVec6_add
    p hp0 hpneg (by simp) hk ?_
  intro d hd0
  let u₀ := unpack4x3 d
  have hpack_d : pack4x3 u₀ = d := equiv4x3.right_inv d
  have hu₀ : u₀ ≠ (0, 0, 0) := fun h0 ↦ hd0 (by
    have h1 := congrArg pack4x3 h0; rwa [hpack_d] at h1)
  let A := Finset.univ.filter fun u : Fin 4 × Fin 4 × Fin 4 ↦
    f₀ u.1 + f₁ u.2.1 + f₂ u.2.2 = target ∧
    f₀ (add4 u.1 u₀.1) + f₁ (add4 u.2.1 u₀.2.1) + f₂ (add4 u.2.2 u₀.2.2) = target
  let B := Finset.univ.filter fun u : Fin 4 × Fin 4 × Fin 4 ↦
    p (pack4x3 u).1 = true ∧ p (xorNat64 (pack4x3 u).1 (pack4x3 u₀).1) = true
  have hBA : B = (A.erase (0, 0, 0)).erase u₀ := by
    have hadd_zero : ∀ u : Fin 4 × Fin 4 × Fin 4,
        (add4 u.1 u₀.1, add4 u.2.1 u₀.2.1, add4 u.2.2 u₀.2.2) = (0, 0, 0) ↔ u = u₀ := by
      intro u
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := congrArg (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.1) h
        have h2 := congrArg (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.1) h
        have h3 := congrArg (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.2) h
        dsimp only at h1 h2 h3
        have h4 : ∀ a b : Fin 4, add4 a b = 0 → a = b := by decide
        exact Prod.ext (h4 _ _ h1) (Prod.ext (h4 _ _ h2) (h4 _ _ h3))
      · subst h
        have h4 : ∀ a : Fin 4, add4 a a = 0 := by decide
        simp [h4]
    ext u
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      xorNat64_pack4x3, hp_u, ne_eq, hadd_zero]
    tauto
  have hbij : #(Finset.univ.filter fun a : Fin 64 ↦ p a.1 = true ∧ p (xorNat64 a.1 d.1) = true) =
      B.card := by
    refine Finset.card_bij (fun a _ ↦ unpack4x3 a)
      (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ equiv4x3.symm.injective h)
      (fun u hu ↦ ⟨pack4x3 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hpack_d]; exact (Finset.mem_filter.mp hu).2⟩, equiv4x3.left_inv u⟩)
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [pack4x3_unpack4x3, hpack_d]; exact ha
  have h0A : (0, 0, 0) ∈ A ↔ target = 0 ∧ f₀ u₀.1 + f₁ u₀.2.1 + f₂ u₀.2.2 = target := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    have hadd0 : ∀ x : Fin 4, add4 0 x = x := by decide
    simp only [hf0.1, hf0.2.1, hf0.2.2, add_zero, hadd0, eq_comm]
  have hu₀A : u₀ ∈ A ↔ target = 0 ∧ f₀ u₀.1 + f₁ u₀.2.1 + f₂ u₀.2.2 = target := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    have haddd : ∀ x : Fin 4, add4 x x = 0 := by decide
    simp only [haddd, hf0.1, hf0.2.1, hf0.2.2, add_zero, eq_comm, and_comm]
  have hcardB : B.card = A.card -
      (if target = 0 ∧ f₀ u₀.1 + f₁ u₀.2.1 + f₂ u₀.2.2 = target then 2 else 0) := by
    rw [hBA]
    by_cases hcond : target = 0 ∧ f₀ u₀.1 + f₁ u₀.2.1 + f₂ u₀.2.2 = target
    · rw [ite_eq_left hcond,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₀, hu₀A.mpr hcond⟩),
        Finset.card_erase_of_mem (h0A.mpr hcond), Nat.sub_sub]
    · have h0not : (0, 0, 0) ∉ A := fun h ↦ hcond (h0A.mp h)
      have hu0not : u₀ ∉ A := fun h ↦ hcond (hu₀A.mp h)
      rw [ite_eq_right hcond, Finset.erase_eq_of_notMem h0not,
        Finset.erase_eq_of_notMem hu0not, Nat.sub_zero]
  have hpd_iff : p d.1 = true ↔ f₀ u₀.1 + f₁ u₀.2.1 + f₂ u₀.2.2 = target := by
    rw [← hpack_d, hp_u]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu₀, h⟩⟩
  rw [hbij, hcardB, card_block3_eq_sum, hall u₀ hu₀]; simp only [hpd_iff]

/-! #### `VO^-(6, 2)` (`SRG(64, 27, 10, 12)`) and `VO^+(6, 2)` (`SRG(64, 28, 12, 12)`) -/

private def qMinusBlock0 : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0 | _ => 1

private def qHyperBlock : Fin 4 → Fin 2
  | ⟨3, _⟩ => 1 | _ => 0

private lemma qMinusBlock0_eq (u : Fin 4) :
    qMinusBlock0 u =
      ⟨(u.1 % 2 + (u.1 % 2) * (u.1 / 2) + u.1 / 2) % 2, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases u <;> rfl

private lemma qHyperBlock_eq (u : Fin 4) :
    qHyperBlock u = ⟨((u.1 % 2) * (u.1 / 2)) % 2, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases u <;> rfl

private lemma qHyperBlock_cases (d : Fin 4) : qHyperBlock d = 0 ∨ qHyperBlock d = 1 := by
  fin_cases d <;> decide

private lemma qMinusBlock0_nz {d : Fin 4} (hd : d ≠ 0) : qMinusBlock0 d = 1 := by
  fin_cases d
  · exact False.elim (hd rfl)
  · rfl
  · rfl
  · rfl

private lemma cnt4_qMinusBlock0 (d : Fin 4) (a b : Fin 2) :
    cnt4 qMinusBlock0 d a b =
      if d = 0 then (if a = b then (if a = 0 then 1 else 3) else 0)
      else (if a = 0 then (if b = 0 then 0 else 1) else (if b = 0 then 1 else 2)) := by
  fin_cases d <;> fin_cases a <;> fin_cases b <;> decide

private lemma cnt4_qHyperBlock (d : Fin 4) (a b : Fin 2) :
    cnt4 qHyperBlock d a b =
      if d = 0 then (if a = b then (if a = 0 then 3 else 1) else 0)
      else (if a = 0 then (if b = 0 then 2 else 1) else (if b = 0 then 1 else 0)) := by
  fin_cases d <;> fin_cases a <;> fin_cases b <;> decide

private lemma fin2_neg_one : (-1 : Fin 2) = 1 := rfl

private lemma block3_qMinus_qHyper_eval (d : Fin 4 × Fin 4 × Fin 4) (hd : d ≠ (0, 0, 0)) :
    block3Sum qMinusBlock0 qHyperBlock qHyperBlock d 0 0 -
      (if (0 : Fin 2) = 0 ∧ qMinusBlock0 d.1 + qHyperBlock d.2.1 + qHyperBlock d.2.2 = 0
        then 2 else 0) =
      if qMinusBlock0 d.1 + qHyperBlock d.2.1 + qHyperBlock d.2.2 = 0 then 10 else 12 := by
  rcases d with ⟨d₀, d₁, d₂⟩
  have hm0 : qMinusBlock0 0 = 0 := rfl
  have hq0 : qHyperBlock 0 = 0 := rfl
  rcases eq_or_ne d₀ 0 with rfl | hd₀ <;> rcases eq_or_ne d₁ 0 with rfl | hd₁ <;>
    rcases eq_or_ne d₂ 0 with rfl | hd₂
  · exact False.elim (hd rfl)
  · rcases qHyperBlock_cases d₂ with hq2 | hq2 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qMinusBlock0, cnt4_qHyperBlock, hd₂, hm0, hq0, hq2,
        fin2_neg_one]
  · rcases qHyperBlock_cases d₁ with hq1 | hq1 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qMinusBlock0, cnt4_qHyperBlock, hd₁, hm0, hq0, hq1,
        fin2_neg_one]
  · rcases qHyperBlock_cases d₁ with hq1 | hq1 <;> rcases qHyperBlock_cases d₂ with hq2 | hq2 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qMinusBlock0, cnt4_qHyperBlock, hd₁, hd₂, hm0,
        hq1, hq2, fin2_neg_one]
  · simp [block3Sum, Fin.sum_univ_two, cnt4_qMinusBlock0, cnt4_qHyperBlock, hd₀,
      qMinusBlock0_nz hd₀, hq0, fin2_neg_one]
  · rcases qHyperBlock_cases d₂ with hq2 | hq2 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qMinusBlock0, cnt4_qHyperBlock, hd₀, hd₂,
        qMinusBlock0_nz hd₀, hq0, hq2, fin2_neg_one]
  · rcases qHyperBlock_cases d₁ with hq1 | hq1 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qMinusBlock0, cnt4_qHyperBlock, hd₀, hd₁,
        qMinusBlock0_nz hd₀, hq0, hq1, fin2_neg_one]
  · rcases qHyperBlock_cases d₁ with hq1 | hq1 <;> rcases qHyperBlock_cases d₂ with hq2 | hq2 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qMinusBlock0, cnt4_qHyperBlock, hd₀, hd₁, hd₂,
        qMinusBlock0_nz hd₀, hq1, hq2, fin2_neg_one]

private lemma block3_qHyper_all_eval (d : Fin 4 × Fin 4 × Fin 4) (hd : d ≠ (0, 0, 0)) :
    block3Sum qHyperBlock qHyperBlock qHyperBlock d 1 1 -
      (if (1 : Fin 2) = 0 ∧ qHyperBlock d.1 + qHyperBlock d.2.1 + qHyperBlock d.2.2 = 1
        then 2 else 0) =
      if qHyperBlock d.1 + qHyperBlock d.2.1 + qHyperBlock d.2.2 = 1 then 12 else 12 := by
  rcases d with ⟨d₀, d₁, d₂⟩
  have hq0 : qHyperBlock 0 = 0 := rfl
  rcases eq_or_ne d₀ 0 with rfl | hd₀ <;> rcases eq_or_ne d₁ 0 with rfl | hd₁ <;>
    rcases eq_or_ne d₂ 0 with rfl | hd₂
  · exact False.elim (hd rfl)
  · rcases qHyperBlock_cases d₂ with hq2 | hq2 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qHyperBlock, hd₂, hq0, hq2]
  · rcases qHyperBlock_cases d₁ with hq1 | hq1 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qHyperBlock, hd₁, hq0, hq1, fin2_neg_one]
  · rcases qHyperBlock_cases d₁ with hq1 | hq1 <;> rcases qHyperBlock_cases d₂ with hq2 | hq2 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qHyperBlock, hd₁, hd₂, hq0, hq1, hq2]
  · rcases qHyperBlock_cases d₀ with hq1 | hq1 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qHyperBlock, hd₀, hq0, hq1, fin2_neg_one]
  · rcases qHyperBlock_cases d₀ with hq1 | hq1 <;> rcases qHyperBlock_cases d₂ with hq2 | hq2 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qHyperBlock, hd₀, hd₂, hq0, hq1, hq2]
  · rcases qHyperBlock_cases d₀ with hq1 | hq1 <;> rcases qHyperBlock_cases d₁ with hq2 | hq2 <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qHyperBlock, hd₀, hd₁, hq0, hq1, hq2, fin2_neg_one]
  · rcases qHyperBlock_cases d₀ with hq0' | hq0' <;>
      rcases qHyperBlock_cases d₁ with hq1' | hq1' <;>
      rcases qHyperBlock_cases d₂ with hq2' | hq2' <;>
      simp [block3Sum, Fin.sum_univ_two, cnt4_qHyperBlock, hd₀, hd₁, hd₂, hq0', hq1', hq2']

private lemma pack4x3_bit_eq (u : Fin 4 × Fin 4 × Fin 4) :
    (pack4x3 u).1 % 2 = u.1.1 % 2 ∧ ((pack4x3 u).1 / 2) % 2 = u.1.1 / 2 ∧
    ((pack4x3 u).1 / 4) % 2 = u.2.1.1 % 2 ∧ ((pack4x3 u).1 / 8) % 2 = u.2.1.1 / 2 ∧
    ((pack4x3 u).1 / 16) % 2 = u.2.2.1 % 2 ∧ ((pack4x3 u).1 / 32) % 2 = u.2.2.1 / 2 := by
  have hblk := fin64ToVec6_block (pack4x3 u)
  rw [unpack4x3_pack4x3] at hblk
  have hv : ∀ i : Fin 6, ((pack4x3 u).1 / 2 ^ i.1) % 2 = (fin64ToVec6 (pack4x3 u) i).val :=
    fun i ↦ by
      dsimp only [fin64ToVec6]
      rw [ZMod.val_natCast (n := 2), Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have h0 := (hv 0).trans (congrFun hblk 0)
  have h1 := (hv 1).trans (congrFun hblk 1)
  have h2 := (hv 2).trans (congrFun hblk 2)
  have h3 := (hv 3).trans (congrFun hblk 3)
  have h4 := (hv 4).trans (congrFun hblk 4)
  have h5 := (hv 5).trans (congrFun hblk 5)
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2,
    by simpa [show (3 : Fin 6).1 = 3 by rfl] using h3,
    by simpa [show (4 : Fin 6).1 = 4 by rfl] using h4,
    by simpa [show (5 : Fin 6).1 = 5 by rfl] using h5⟩

private lemma vec6ToFin64_bit_eq (x : Fin 6 → ZMod 2) :
    (vec6ToFin64 x).1 % 2 = (x 0).val ∧ ((vec6ToFin64 x).1 / 2) % 2 = (x 1).val ∧
    ((vec6ToFin64 x).1 / 4) % 2 = (x 2).val ∧ ((vec6ToFin64 x).1 / 8) % 2 = (x 3).val ∧
    ((vec6ToFin64 x).1 / 16) % 2 = (x 4).val ∧ ((vec6ToFin64 x).1 / 32) % 2 = (x 5).val := by
  have hdec : ∀ i : Fin 6, ((vec6ToFin64 x).1 / 2 ^ i.1) % 2 = (x i).val := fun i ↦ by
    have hv := congrArg ZMod.val (congrFun (fin64ToVec6_right_inv x) i)
    dsimp only [fin64ToVec6] at hv
    rwa [ZMod.val_natCast (n := 2), Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at hv
  exact ⟨by simpa using hdec 0, by simpa using hdec 1, by simpa using hdec 2,
    by simpa [show (3 : Fin 6).1 = 3 by rfl] using hdec 3,
    by simpa [show (4 : Fin 6).1 = 4 by rfl] using hdec 4,
    by simpa [show (5 : Fin 6).1 = 5 by rfl] using hdec 5⟩

private def voMinusPred (n : ℕ) : Bool :=
  let b0 := n % 2; let b1 := (n / 2) % 2; let b2 := (n / 4) % 2
  let b3 := (n / 8) % 2; let b4 := (n / 16) % 2; let b5 := (n / 32) % 2
  decide (n ≠ 0 ∧ (b0 + b0 * b1 + b1 + b2 * b3 + b4 * b5) % 2 = 0)

private lemma voMinusPred_pack (u : Fin 4 × Fin 4 × Fin 4) :
    voMinusPred (pack4x3 u).1 = true ↔
      u ≠ (0, 0, 0) ∧ qMinusBlock0 u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 0 := by
  have hsum : qMinusBlock0 u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 0 ↔
      ((u.1.1 % 2 + (u.1.1 % 2) * (u.1.1 / 2) + u.1.1 / 2) +
        (u.2.1.1 % 2) * (u.2.1.1 / 2) + (u.2.2.1 % 2) * (u.2.2.1 / 2)) % 2 = 0 := by
    rw [qMinusBlock0_eq, qHyperBlock_eq, qHyperBlock_eq, Fin.ext_iff]
    change (((_ % 2 + _ % 2) % 2 + _ % 2) % 2) = 0 ↔ _
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  have hne : (pack4x3 u).1 ≠ 0 ↔ u ≠ (0, 0, 0) :=
    not_congr ⟨fun h ↦ equiv4x3.injective (Fin.ext h), fun h ↦ by subst h; rfl⟩
  rcases pack4x3_bit_eq u with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [voMinusPred, decide_eq_true_eq, hne, hsum, h0, h1, h2, h3, h4, h5]

private lemma voMinusPred_eq_zmod (x : Fin 6 → ZMod 2) :
    voMinusPred (fin64EquivVec6.symm x).1 = true ↔
      x ≠ 0 ∧ x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5 = 0 := by
  have hne : (vec6ToFin64 x).1 ≠ 0 ↔ x ≠ 0 :=
    not_congr ⟨fun h ↦ fin64EquivVec6.symm.injective (Fin.ext h), fun h ↦ by subst h; rfl⟩
  rcases vec6ToFin64_bit_eq x with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  change voMinusPred (vec6ToFin64 x).1 = true ↔ _
  simp only [voMinusPred, decide_eq_true_eq, hd0, hd1, hd2, hd3, hd4, hd5, hne]
  have hbit : ((x 0).val + (x 0).val * (x 1).val + (x 1).val +
      (x 2).val * (x 3).val + (x 4).val * (x 5).val : ℕ) % 2 = 0 ↔
      x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5 = (0 : ZMod 2) := by
    have hval1 : (((((x 0).val + (x 0).val * (x 1).val + (x 1).val +
        (x 2).val * (x 3).val + (x 4).val * (x 5).val : ℕ) : ZMod 2)).val) =
        ((x 0).val + (x 0).val * (x 1).val + (x 1).val +
          (x 2).val * (x 3).val + (x 4).val * (x 5).val) % 2 := ZMod.val_natCast (n := 2) _
    have hsq2 : ∀ a : ZMod 2, a ^ 2 = a := fun a ↦ by fin_cases a <;> rfl
    have hz : (((x 0).val + (x 0).val * (x 1).val + (x 1).val +
        (x 2).val * (x 3).val + (x 4).val * (x 5).val : ℕ) : ZMod 2) =
        x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5 := by
      push_cast; simp_rw [ZMod.natCast_zmod_val, hsq2]
    rw [← hval1, hz]
    exact ⟨fun h ↦ by apply ZMod.val_injective; simpa using h, fun h ↦ by simp [h]⟩
  exact and_congr_right fun _ ↦ hbit

private lemma card_voMinusPred :
    #(Finset.univ.filter fun a : Fin 64 ↦ voMinusPred a.1 = true) = 27 := by
  have hbij : #(Finset.univ.filter fun a : Fin 64 ↦ voMinusPred a.1 = true) =
      #(Finset.univ.filter fun u : Fin 4 × Fin 4 × Fin 4 ↦
        u ≠ (0, 0, 0) ∧ qMinusBlock0 u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 0) :=
    Finset.card_bij (fun a _ ↦ unpack4x3 a)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (voMinusPred_pack (unpack4x3 a)).mp (by
          rw [pack4x3_unpack4x3]; exact (Finset.mem_filter.mp ha).2)⟩)
      (fun _ _ _ _ h ↦ equiv4x3.symm.injective h)
      (fun u hu ↦ ⟨pack4x3 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (voMinusPred_pack u).mpr (Finset.mem_filter.mp hu).2⟩, equiv4x3.left_inv u⟩)
  rw [hbij]
  have heq : Finset.univ.filter (fun u : Fin 4 × Fin 4 × Fin 4 ↦
        u ≠ (0, 0, 0) ∧ qMinusBlock0 u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 0) =
      (Finset.univ.filter fun u : Fin 4 × Fin 4 × Fin 4 ↦
        qMinusBlock0 u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 0).erase (0, 0, 0) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  have hmem : ((0 : Fin 4), (0 : Fin 4), (0 : Fin 4)) ∈ Finset.univ.filter
      (fun u : Fin 4 × Fin 4 × Fin 4 ↦
        qMinusBlock0 u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [heq, Finset.card_erase_of_mem hmem]
  have hsum : #(Finset.univ.filter fun u : Fin 4 × Fin 4 × Fin 4 ↦
        qMinusBlock0 u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 0) =
      block3Sum qMinusBlock0 qHyperBlock qHyperBlock (0, 0, 0) 0 0 := by
    have h0 : ∀ x : Fin 4, add4 x 0 = x := fun x ↦ by fin_cases x <;> rfl
    simpa [h0] using card_block3_eq_sum qMinusBlock0 qHyperBlock qHyperBlock (0, 0, 0) 0 0
  rw [hsum]
  simp [block3Sum, Fin.sum_univ_two, cnt4_qMinusBlock0, cnt4_qHyperBlock, fin2_neg_one]

private lemma neg_mem_voMinusPred :
    ∀ x : Fin 6 → ZMod 2, voMinusPred (fin64EquivVec6.symm x).1 = true →
      voMinusPred (fin64EquivVec6.symm (-x)).1 = true := by
  intro x hx; have hneg : -x = x := by ext i; exact CharTwo.neg_eq _
  rwa [hneg]

private lemma voMinusPred_zero : voMinusPred (fin64EquivVec6.symm 0).1 = false := by
  have h0 : (fin64EquivVec6.symm 0).1 = 0 := by rfl
  simp [h0, voMinusPred]

/-- The quadratic-form graph `VO^-(6, 2)` on `Fin 6 → ZMod 2`, joining distinct `x` and `y` when
`Q^-(x - y) = (x - y)_0^2 + (x - y)_0 (x - y)_1 + (x - y)_1^2 + (x - y)_2 (x - y)_3 +
(x - y)_4 (x - y)_5 = 0`. -/
def voMinusSixTwoGraph : SimpleGraph (Fin 6 → ZMod 2) :=
  cayleyPredGraph fin64EquivVec6 voMinusPred voMinusPred_zero neg_mem_voMinusPred

/-- Polynomial adjacency characterization for `VO^-(6, 2)`: `voMinusSixTwoGraph.Adj x y` iff
`x ≠ y` and `(x - y)_0^2 + (x - y)_0 (x - y)_1 + (x - y)_1^2 + (x - y)_2 (x - y)_3 +
(x - y)_4 (x - y)_5 = 0`. -/
@[simp, grind =]
theorem voMinusSixTwoGraph_adj_iff (x y : Fin 6 → ZMod 2) :
    voMinusSixTwoGraph.Adj x y ↔
      x ≠ y ∧
        (x - y) 0 ^ 2 + (x - y) 0 * (x - y) 1 + (x - y) 1 ^ 2 +
          (x - y) 2 * (x - y) 3 + (x - y) 4 * (x - y) 5 = 0 := by
  change voMinusPred (fin64EquivVec6.symm (x - y)).1 = true ↔ _
  rw [voMinusPred_eq_zmod, sub_ne_zero]

/-- Decidable adjacency instance for `voMinusSixTwoGraph`. -/
instance instDecidableRelVoMinusSixTwoGraph : DecidableRel voMinusSixTwoGraph.Adj :=
  fun x y ↦ decidable_of_iff _ (voMinusSixTwoGraph_adj_iff x y).symm

/-- Number of isotropic vectors in `(𝔽₂)^6` for the elliptic quadratic form `Q^-` (`28`, i.e., `0`
plus the `27` neighbors of `0` in `VO^-(6, 2)`). -/
lemma card_voMinus_isotropic :
    #(Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦
      x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5 = 0) = 28 := by
  have hsplit : (Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦
        x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5 = 0) =
      insert 0 ((Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦
        x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5 = 0).erase 0) :=
    (Finset.insert_erase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)).symm
  rw [hsplit, Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  suffices h : #((Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦
      x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5 = 0).erase 0) = 27 by
    rw [h]
  rw [← card_voMinusPred]
  refine Finset.card_bij (fun x _ ↦ fin64EquivVec6.symm x)
    (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ fin64EquivVec6.symm.injective h) (fun a ha ↦ ?_)
  · rcases Finset.mem_erase.mp hx with ⟨hx0, hxq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (voMinusPred_eq_zmod x).mpr ⟨hx0, (Finset.mem_filter.mp hxq).2⟩
  · obtain ⟨hx0, hxq⟩ := (voMinusPred_eq_zmod (fin64EquivVec6 a)).mp (by
      simpa using (Finset.mem_filter.mp ha).2)
    exact ⟨fin64EquivVec6 a, Finset.mem_erase.mpr ⟨hx0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxq⟩⟩, fin64EquivVec6.symm_apply_apply a⟩

/-- `VO^-(6, 2)` is strongly regular with parameters `(64, 27, 10, 12)` (Section 3.5). -/
theorem isSRGWith_voMinusSixTwoGraph [hdec : DecidableRel voMinusSixTwoGraph.Adj] :
    voMinusSixTwoGraph.IsSRGWith 64 27 10 12 := by
  let : DecidableRel (cayleyPredGraph fin64EquivVec6 voMinusPred voMinusPred_zero
    neg_mem_voMinusPred).Adj := hdec
  exact isSRGWith_block3 qMinusBlock0 qHyperBlock qHyperBlock ⟨rfl, rfl, rfl⟩ 0
    voMinusPred voMinusPred_pack voMinusPred_zero neg_mem_voMinusPred
    card_voMinusPred block3_qMinus_qHyper_eval

private def voPlusPred (n : ℕ) : Bool :=
  let b0 := n % 2; let b1 := (n / 2) % 2; let b2 := (n / 4) % 2
  let b3 := (n / 8) % 2; let b4 := (n / 16) % 2; let b5 := (n / 32) % 2
  decide ((b0 * b1 + b2 * b3 + b4 * b5) % 2 = 1)

private lemma voPlusPred_pack (u : Fin 4 × Fin 4 × Fin 4) :
    voPlusPred (pack4x3 u).1 = true ↔
      u ≠ (0, 0, 0) ∧ qHyperBlock u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 1 := by
  have hsum : qHyperBlock u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 1 ↔
      ((u.1.1 % 2) * (u.1.1 / 2) + (u.2.1.1 % 2) * (u.2.1.1 / 2) +
        (u.2.2.1 % 2) * (u.2.2.1 / 2)) % 2 = 1 := by
    rw [qHyperBlock_eq, qHyperBlock_eq, qHyperBlock_eq, Fin.ext_iff]
    change (((_ % 2 + _ % 2) % 2 + _ % 2) % 2) = 1 ↔ _
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  rcases pack4x3_bit_eq u with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [voPlusPred, decide_eq_true_eq, h0, h1, h2, h3, h4, h5, ← hsum]
  constructor
  · intro h; refine ⟨fun h0 ↦ ?_, h⟩; subst h0; cases h
  · exact fun h ↦ h.2

private lemma voPlusPred_eq_zmod (x : Fin 6 → ZMod 2) :
    voPlusPred (fin64EquivVec6.symm x).1 = true ↔
      x 0 * x 1 + x 2 * x 3 + x 4 * x 5 = 1 := by
  rcases vec6ToFin64_bit_eq x with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  change voPlusPred (vec6ToFin64 x).1 = true ↔ _
  simp only [voPlusPred, decide_eq_true_eq, hd0, hd1, hd2, hd3, hd4, hd5]
  have hval1 : (((((x 0).val * (x 1).val + (x 2).val * (x 3).val +
      (x 4).val * (x 5).val : ℕ) : ZMod 2)).val) =
      ((x 0).val * (x 1).val + (x 2).val * (x 3).val + (x 4).val * (x 5).val) % 2 :=
    ZMod.val_natCast (n := 2) _
  have hz : (((x 0).val * (x 1).val + (x 2).val * (x 3).val +
      (x 4).val * (x 5).val : ℕ) : ZMod 2) =
      x 0 * x 1 + x 2 * x 3 + x 4 * x 5 := by
    push_cast; simp_rw [ZMod.natCast_zmod_val]
  rw [← hval1, hz]
  exact ⟨fun h ↦ ZMod.val_injective 2 (h.trans (by decide)),
    fun h ↦ (congrArg ZMod.val h).trans (by decide)⟩

private lemma card_voPlusPred :
    #(Finset.univ.filter fun a : Fin 64 ↦ voPlusPred a.1 = true) = 28 := by
  have hbij : #(Finset.univ.filter fun a : Fin 64 ↦ voPlusPred a.1 = true) =
      #(Finset.univ.filter fun u : Fin 4 × Fin 4 × Fin 4 ↦
        qHyperBlock u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 1) :=
    Finset.card_bij (fun a _ ↦ unpack4x3 a)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((voPlusPred_pack (unpack4x3 a)).mp (by
          rw [pack4x3_unpack4x3]; exact (Finset.mem_filter.mp ha).2)).2⟩)
      (fun _ _ _ _ h ↦ equiv4x3.symm.injective h)
      (fun u hu ↦ ⟨pack4x3 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (voPlusPred_pack u).mpr ⟨(fun h0 ↦ by
          have := (Finset.mem_filter.mp hu).2; rw [h0] at this; cases this),
          (Finset.mem_filter.mp hu).2⟩⟩, equiv4x3.left_inv u⟩)
  rw [hbij]
  have hsum : #(Finset.univ.filter fun u : Fin 4 × Fin 4 × Fin 4 ↦
        qHyperBlock u.1 + qHyperBlock u.2.1 + qHyperBlock u.2.2 = 1) =
      block3Sum qHyperBlock qHyperBlock qHyperBlock (0, 0, 0) 1 1 := by
    have h0 : ∀ x : Fin 4, add4 x 0 = x := fun x ↦ by fin_cases x <;> rfl
    simpa [h0] using card_block3_eq_sum qHyperBlock qHyperBlock qHyperBlock (0, 0, 0) 1 1
  rw [hsum]
  simp [block3Sum, Fin.sum_univ_two, cnt4_qHyperBlock, fin2_neg_one]

private lemma neg_mem_voPlusPred :
    ∀ x : Fin 6 → ZMod 2, voPlusPred (fin64EquivVec6.symm x).1 = true →
      voPlusPred (fin64EquivVec6.symm (-x)).1 = true := by
  intro x hx; have hneg : -x = x := by ext i; exact CharTwo.neg_eq _
  rwa [hneg]

private lemma voPlusPred_zero : voPlusPred (fin64EquivVec6.symm 0).1 = false := by
  have h0 : (fin64EquivVec6.symm 0).1 = 0 := by rfl
  simp [h0, voPlusPred]

/-- The quadratic-form graph `VO^+(6, 2)` on `Fin 6 → ZMod 2`, joining `x` and `y` when
`Q^+(x - y) = (x - y)_0 (x - y)_1 + (x - y)_2 (x - y)_3 + (x - y)_4 (x - y)_5 = 1`. -/
def voPlusSixTwoGraph : SimpleGraph (Fin 6 → ZMod 2) :=
  cayleyPredGraph fin64EquivVec6 voPlusPred voPlusPred_zero neg_mem_voPlusPred

/-- Polynomial adjacency characterization for `VO^+(6, 2)`: `voPlusSixTwoGraph.Adj x y` iff
`(x - y)_0 (x - y)_1 + (x - y)_2 (x - y)_3 + (x - y)_4 (x - y)_5 = 1`. -/
@[simp, grind =]
theorem voPlusSixTwoGraph_adj_iff (x y : Fin 6 → ZMod 2) :
    voPlusSixTwoGraph.Adj x y ↔
      (x - y) 0 * (x - y) 1 + (x - y) 2 * (x - y) 3 + (x - y) 4 * (x - y) 5 = 1 := by
  change voPlusPred (fin64EquivVec6.symm (x - y)).1 = true ↔ _
  exact voPlusPred_eq_zmod (x - y)

/-- Decidable adjacency instance for `voPlusSixTwoGraph`. -/
instance instDecidableRelVoPlusSixTwoGraph : DecidableRel voPlusSixTwoGraph.Adj :=
  fun x y ↦ decidable_of_iff _ (voPlusSixTwoGraph_adj_iff x y).symm

/-- `VO^+(6, 2)` is strongly regular with parameters `(64, 28, 12, 12)` (Section 3.6). -/
theorem isSRGWith_voPlusSixTwoGraph [hdec : DecidableRel voPlusSixTwoGraph.Adj] :
    voPlusSixTwoGraph.IsSRGWith 64 28 12 12 := by
  let : DecidableRel (cayleyPredGraph fin64EquivVec6 voPlusPred voPlusPred_zero
    neg_mem_voPlusPred).Adj := hdec
  exact isSRGWith_block3 qHyperBlock qHyperBlock qHyperBlock ⟨rfl, rfl, rfl⟩ 1
    voPlusPred voPlusPred_pack voPlusPred_zero neg_mem_voPlusPred
    card_voPlusPred block3_qHyper_all_eval

end CayleyGraphs

end Papers.arxiv_2012_08390
