module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Reza Naserasr, and Anupa
   Sunny, "Sensitivity Lower Bounds from Linear Dependencies", lipics-mfcs-2020-62, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2020.62. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Papers.lipics_mfcs_2020_62.SignedHypercube
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Lower Bounds from Linear Dependencies on the Signed Hypercube

This module formalizes Section 5.1 and Section 1 (`Theorem 2`, `Corollary 3`) of Sophie Laplante,
Reza Naserasr, and Anupa Sunny, *Sensitivity Lower Bounds from Linear Dependencies*
(LIPIcs MFCS 2020, `lipics-mfcs-2020-62`, DOI: `10.4230/LIPIcs.MFCS.2020.62`).

## Main definitions

- `Papers.lipics_mfcs_2020_62.LinearRelation`: a linear relation
  `∑ u ∈ U^{odd}, a_u u⁺ = ∑ v ∈ U^{even}, b_v v⁺` in `V⁺`.
- `Papers.lipics_mfcs_2020_62.LinearRelation.support`: the vertices `V(H_F)` with nonzero
  coefficient in `F`.
- `Papers.lipics_mfcs_2020_62.uniqueTwoPathNeighbors`: the second-neighborhood set `N_2^S(x)` of
  vertices `y ∈ S` at Hamming distance `2` from `x` having a unique common neighbor in `S`.
- `Papers.lipics_mfcs_2020_62.extendedSign`: the extended signature `σ̂_S(x, y)` along unique
  length-2 paths in `S`.

## Main results

- `Papers.lipics_mfcs_2020_62.lemma18_odd`, `Papers.lipics_mfcs_2020_62.lemma18_even`:
  Lemma 18 (together with its superset versions `lemma18_odd_of_subset` /
  `lemma18_even_of_subset`).
- `Papers.lipics_mfcs_2020_62.theorem16_second_neighborhood`: Theorem 16.
- `Papers.lipics_mfcs_2020_62.corollary17_edge_degree_prod`: Corollary 17.
- `Papers.lipics_mfcs_2020_62.corollary19_degree_ge_sqrt`: Corollary 19.
- `Papers.lipics_mfcs_2020_62.theorem2_second_neighborhood_of_card_gt`: Theorem 2.
- `Papers.lipics_mfcs_2020_62.corollary3_edge_degree_prod_of_card_gt`: Corollary 3.
-/

public section

namespace Papers.lipics_mfcs_2020_62

open Cslib Cslib.BitString Finset SimpleGraph

/-! ### Unique-2-path second neighborhood `N_2^S(x)` and extended signature `σ̂_S` -/

/-- The set `N_2^S(x)` of vertices `z ∈ S` at distance `2` from `x` in `H_n` such that there is a
unique 2-path from `x` to `z` in the subgraph of `H_n` induced on `S`. -/
def uniqueTwoPathNeighbors {n : ℕ} (S : Finset (BitString n)) (x : BitString n) :
    Finset (BitString n) :=
  S.filter fun z =>
    hammingDist x z = 2 ∧ #{v ∈ inducedNeighbors S x | (hypercubeGraph n).Adj v z} = 1

/-- Membership characterization of `uniqueTwoPathNeighbors`. -/
@[simp]
theorem mem_uniqueTwoPathNeighbors {n : ℕ} {S : Finset (BitString n)} {x z : BitString n} :
    z ∈ uniqueTwoPathNeighbors S x ↔
      z ∈ S ∧ hammingDist x z = 2 ∧
        #{v ∈ inducedNeighbors S x | (hypercubeGraph n).Adj v z} = 1 := by
  simp [uniqueTwoPathNeighbors]

/-- If `z ∈ uniqueTwoPathNeighbors S x`, then `x` and `z` have a unique common neighbor `v ∈ S`. -/
theorem exists_unique_common_neighbor_of_mem_N2 {n : ℕ} {S : Finset (BitString n)}
    {x z : BitString n} (hz : z ∈ uniqueTwoPathNeighbors S x) :
    ∃! v : BitString n, v ∈ inducedNeighbors S x ∧ (hypercubeGraph n).Adj v z := by
  obtain ⟨_, _, hcard⟩ := mem_uniqueTwoPathNeighbors.mp hz
  obtain ⟨v, hv⟩ := card_eq_one.mp hcard
  refine ⟨v, ?_, ?_⟩
  · have hmem : v ∈ (inducedNeighbors S x).filter (fun w => (hypercubeGraph n).Adj w z) := by
      rw [hv]; simp
    exact mem_filter.mp hmem
  · intro w hw
    have hmem : w ∈ (inducedNeighbors S x).filter (fun u => (hypercubeGraph n).Adj u z) :=
      mem_filter.mpr hw
    rw [hv, mem_singleton] at hmem
    exact hmem

/-- `z ∈ uniqueTwoPathNeighbors S x` is symmetric in `x` and `z` provided `x ∈ S`. -/
theorem mem_uniqueTwoPathNeighbors_comm {n : ℕ} {S : Finset (BitString n)} {x z : BitString n}
    (hx : x ∈ S) :
    z ∈ uniqueTwoPathNeighbors S x ↔ (z ∈ S ∧ x ∈ uniqueTwoPathNeighbors S z) := by
  have heq : #{v ∈ inducedNeighbors S x | (hypercubeGraph n).Adj v z} =
      #{v ∈ inducedNeighbors S z | (hypercubeGraph n).Adj v x} := by
    congr 1; ext v
    simp only [mem_filter, mem_inducedNeighbors]
    exact ⟨fun ⟨⟨hvS, hxv⟩, hvz⟩ => ⟨⟨hvS, hvz.symm⟩, hxv.symm⟩,
      fun ⟨⟨hvS, hzv⟩, hvx⟩ => ⟨⟨hvS, hvx.symm⟩, hzv.symm⟩⟩
  simp only [mem_uniqueTwoPathNeighbors, hammingDist_comm z x, heq, hx, true_and]

/-- The extended signature `σ̂_S(x, z)`: when `z ∈ uniqueTwoPathNeighbors S x`, it equals
`σ(x, v) * σ(v, z)` for the unique common neighbor `v ∈ S`; otherwise `0`. -/
noncomputable def extendedSign {n : ℕ} (σ : HypercubeSignature n) (S : Finset (BitString n))
    (x z : BitString n) : ℝ :=
  if hz : z ∈ uniqueTwoPathNeighbors S x then
    let v := Classical.choose (exists_unique_common_neighbor_of_mem_N2 hz)
    σ.sign x v * σ.sign v z
  else
    0

/-- Characterization of `extendedSign` via the unique common neighbor `v ∈ S`. -/
theorem extendedSign_eq_of_common_neighbor {n : ℕ} (σ : HypercubeSignature n)
    {S : Finset (BitString n)} {x z v : BitString n}
    (hz : z ∈ uniqueTwoPathNeighbors S x)
    (hv : v ∈ inducedNeighbors S x ∧ (hypercubeGraph n).Adj v z) :
    extendedSign σ S x z = σ.sign x v * σ.sign v z := by
  have hex := exists_unique_common_neighbor_of_mem_N2 hz
  have huniq : v = Classical.choose hex := (Classical.choose_spec hex).2 v hv
  simp only [extendedSign, hz, ↓reduceDIte, ← huniq]

/-- Symmetry of `extendedSign`: `σ̂_S(x, z) = σ̂_S(z, x)` when `x ∈ S` and `z ∈ S`. -/
theorem extendedSign_symm {n : ℕ} (σ : HypercubeSignature n) {S : Finset (BitString n)}
    {x z : BitString n} (hx : x ∈ S) (hz : z ∈ S) :
    extendedSign σ S x z = extendedSign σ S z x := by
  by_cases hmem : z ∈ uniqueTwoPathNeighbors S x
  · have hmem' : x ∈ uniqueTwoPathNeighbors S z :=
      ((mem_uniqueTwoPathNeighbors_comm hx).mp hmem).2
    obtain ⟨v, ⟨hv1, hv2⟩, _⟩ := exists_unique_common_neighbor_of_mem_N2 hmem
    rw [extendedSign_eq_of_common_neighbor σ hmem ⟨hv1, hv2⟩,
      extendedSign_eq_of_common_neighbor σ hmem'
        ⟨mem_inducedNeighbors.mpr ⟨(mem_inducedNeighbors.mp hv1).1, hv2.symm⟩,
          (mem_inducedNeighbors.mp hv1).2.symm⟩,
      σ.symm x v, σ.symm v z, mul_comm]
  · have hmem' : x ∉ uniqueTwoPathNeighbors S z := fun h =>
      hmem ((mem_uniqueTwoPathNeighbors_comm hx).mpr ⟨hz, h⟩)
    simp only [extendedSign, hmem, hmem', ↓reduceDIte]

/-- Every entry of `extendedSign` on `N_2^S(x)` has absolute value `1`. -/
theorem abs_extendedSign_eq_one {n : ℕ} (σ : HypercubeSignature n) {S : Finset (BitString n)}
    {x z : BitString n} (hz : z ∈ uniqueTwoPathNeighbors S x) :
    |extendedSign σ S x z| = 1 := by
  obtain ⟨v, ⟨hv1, hv2⟩, _⟩ := exists_unique_common_neighbor_of_mem_N2 hz
  rw [extendedSign_eq_of_common_neighbor σ hz ⟨hv1, hv2⟩, abs_mul,
    σ.abs_sign_eq_one (mem_inducedNeighbors.mp hv1).2, σ.abs_sign_eq_one hv2, mul_one]

/-! ### Section 5.1: Linear dependencies `F` and induced subgraph `H_F` -/

/-- A linear relation `F` between `{u⁺ | u ∈ U^{odd}}` and `{v⁺ | v ∈ U^{even}}`:
`∑ u ∈ U^{odd}, a_u u⁺ = ∑ v ∈ U^{even}, b_v v⁺`. -/
structure LinearRelation {n : ℕ} (σ : HypercubeSignature n) where
  /-- Coefficients on odd-parity vertices (vanishing outside `oddVertices n`). -/
  oddCoeff : BitString n → ℝ
  /-- Coefficients on even-parity vertices (vanishing outside `evenVertices n`). -/
  evenCoeff : BitString n → ℝ
  /-- `oddCoeff` vanishes outside `oddVertices n`. -/
  oddCoeff_zero_of_notMem : ∀ x ∉ oddVertices n, oddCoeff x = 0
  /-- `evenCoeff` vanishes outside `evenVertices n`. -/
  evenCoeff_zero_of_notMem : ∀ x ∉ evenVertices n, evenCoeff x = 0
  /-- The defining linear relation `∑_{u ∈ U^{odd}} a_u u⁺ = ∑_{v ∈ U^{even}} b_v v⁺`. -/
  relation :
    ∑ u ∈ oddVertices n, oddCoeff u • vecPlus σ u =
      ∑ v ∈ evenVertices n, evenCoeff v • vecPlus σ v

namespace LinearRelation

variable {n : ℕ} {σ : HypercubeSignature n}

/-- Combined signed coefficient `c_x` (`+a_x` for `x ∈ U^{odd}`, `-b_x` for `x ∈ U^{even}`). -/
def coeff (F : LinearRelation σ) (x : BitString n) : ℝ :=
  if parity n x = true then F.oddCoeff x else -F.evenCoeff x

/-- A linear relation is nontrivial if at least one vertex has nonzero coefficient. -/
def Nontrivial (F : LinearRelation σ) : Prop :=
  ∃ x : BitString n, F.coeff x ≠ 0

/-- The vertex set `V(H_F)` of the subgraph `H_F` induced by vertices with nonzero coefficients. -/
noncomputable def support (F : LinearRelation σ) : Finset (BitString n) :=
  univ.filter fun x => F.coeff x ≠ 0

/-- Membership in `F.support`. -/
@[simp]
theorem mem_support {F : LinearRelation σ} {x : BitString n} :
    x ∈ F.support ↔ F.coeff x ≠ 0 := by
  simp [support]

/-- On `oddVertices n`, `F.coeff x = F.oddCoeff x`. -/
theorem coeff_of_mem_oddVertices (F : LinearRelation σ) {x : BitString n}
    (hx : x ∈ oddVertices n) : F.coeff x = F.oddCoeff x := by
  change (if parity n x = true then F.oddCoeff x else -F.evenCoeff x) = F.oddCoeff x
  simp [mem_oddVertices.mp hx]

/-- On `evenVertices n`, `F.coeff x = -F.evenCoeff x`. -/
theorem coeff_of_mem_evenVertices (F : LinearRelation σ) {x : BitString n}
    (hx : x ∈ evenVertices n) : F.coeff x = -F.evenCoeff x := by
  change (if parity n x = true then F.oddCoeff x else -F.evenCoeff x) = -F.evenCoeff x
  simp [mem_evenVertices.mp hx]

/-- A vertex `x` has `x ∈ F.support ∩ oddVertices n` iff `F.oddCoeff x ≠ 0`. -/
theorem mem_support_and_odd_iff (F : LinearRelation σ) {x : BitString n} :
    (x ∈ F.support ∧ x ∈ oddVertices n) ↔ F.oddCoeff x ≠ 0 := by
  constructor
  · rintro ⟨hxS, hxO⟩
    rwa [← coeff_of_mem_oddVertices F hxO, ← mem_support]
  · intro hne
    have hxO : x ∈ oddVertices n := by
      by_contra hnot
      exact hne (F.oddCoeff_zero_of_notMem x hnot)
    refine ⟨mem_support.mpr ?_, hxO⟩
    rwa [coeff_of_mem_oddVertices F hxO]

/-- A vertex `y` has `y ∈ F.support ∩ evenVertices n` iff `F.evenCoeff y ≠ 0`. -/
theorem mem_support_and_even_iff (F : LinearRelation σ) {y : BitString n} :
    (y ∈ F.support ∧ y ∈ evenVertices n) ↔ F.evenCoeff y ≠ 0 := by
  constructor
  · rintro ⟨hyS, hyE⟩
    have h := mem_support.mp hyS
    rw [coeff_of_mem_evenVertices F hyE, neg_ne_zero] at h
    exact h
  · intro hne
    have hyE : y ∈ evenVertices n := by
      by_contra hnot
      exact hne (F.evenCoeff_zero_of_notMem y hnot)
    refine ⟨mem_support.mpr ?_, hyE⟩
    rw [coeff_of_mem_evenVertices F hyE, neg_ne_zero]
    exact hne

/-- Combined zero-sum form: `∑ x : BitString n, F.coeff x • vecPlus σ x = 0`. -/
theorem sum_coeff_smul_vecPlus_eq_zero (F : LinearRelation σ) :
    ∑ x : BitString n, F.coeff x • vecPlus σ x = 0 := by
  rw [← evenVertices_union_oddVertices n, sum_union (disjoint_evenVertices_oddVertices n)]
  have heven : ∑ v ∈ evenVertices n, F.coeff v • vecPlus σ v =
      -(∑ v ∈ evenVertices n, F.evenCoeff v • vecPlus σ v) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [coeff_of_mem_evenVertices F hv, neg_smul]
  have hodd : ∑ u ∈ oddVertices n, F.coeff u • vecPlus σ u =
      ∑ u ∈ oddVertices n, F.oddCoeff u • vecPlus σ u :=
    sum_congr rfl fun u hu => by rw [coeff_of_mem_oddVertices F hu]
  rw [heven, hodd, F.relation, neg_add_cancel]

/-- Construct a `LinearRelation` from any zero-sum dependency `∑ x ∈ S, c x • vecPlus σ x = 0`
supported on `S`. -/
noncomputable def ofZeroSum (σ : HypercubeSignature n) {S : Finset (BitString n)}
    {c : BitString n → ℝ} (hdep : ∑ x ∈ S, c x • vecPlus σ x = 0) :
    LinearRelation σ where
  oddCoeff x := if x ∈ S ∧ parity n x = true then c x else 0
  evenCoeff x := if x ∈ S ∧ parity n x = false then -c x else 0
  oddCoeff_zero_of_notMem x hx := by rw [mem_oddVertices] at hx; simp [hx]
  evenCoeff_zero_of_notMem x hx := by rw [mem_evenVertices] at hx; simp [hx]
  relation := by
    have hodd : ∑ u ∈ oddVertices n,
        (if u ∈ S ∧ parity n u = true then c u else 0) • vecPlus σ u =
        ∑ u ∈ S ∩ oddVertices n, c u • vecPlus σ u := by
      rw [← sum_filter_of_ne (p := fun u => u ∈ S)]
      · have hdom : (oddVertices n).filter (fun u => u ∈ S) = S ∩ oddVertices n := by
          ext u; simp [and_comm]
        rw [hdom]
        refine sum_congr rfl fun u hu => ?_
        obtain ⟨huS, huO⟩ := mem_inter.mp hu
        simp [huS, mem_oddVertices.mp huO]
      · intro u _ hnz; by_contra hnot; apply hnz; simp [hnot]
    have heven : ∑ v ∈ evenVertices n,
        (if v ∈ S ∧ parity n v = false then -c v else 0) • vecPlus σ v =
        -(∑ v ∈ S ∩ evenVertices n, c v • vecPlus σ v) := by
      rw [← sum_filter_of_ne (p := fun v => v ∈ S)]
      · have hdom : (evenVertices n).filter (fun v => v ∈ S) = S ∩ evenVertices n := by
          ext v; simp [and_comm]
        rw [hdom, ← sum_neg_distrib]
        refine sum_congr rfl fun v hv => ?_
        obtain ⟨hvS, hvE⟩ := mem_inter.mp hv
        simp [hvS, mem_evenVertices.mp hvE, neg_smul]
      · intro v _ hnz; by_contra hnot; apply hnz; simp [hnot]
    rw [hodd, heven, eq_neg_iff_add_eq_zero]
    have hdisj : Disjoint (S ∩ oddVertices n) (S ∩ evenVertices n) :=
      (disjoint_evenVertices_oddVertices n).symm.mono inter_subset_right inter_subset_right
    have hunion : (S ∩ oddVertices n) ∪ (S ∩ evenVertices n) = S := by
      rw [← inter_union_distrib_left, union_comm, evenVertices_union_oddVertices, inter_univ]
    rw [← sum_union hdisj, hunion]
    exact hdep

/-- In `ofZeroSum`, `coeff` agrees with `c` on `S`. -/
theorem ofZeroSum_coeff {S : Finset (BitString n)} {c : BitString n → ℝ}
    (hdep : ∑ x ∈ S, c x • vecPlus σ x = 0) {x : BitString n} (hx : x ∈ S) :
    (ofZeroSum σ hdep).coeff x = c x := by
  simp only [coeff, ofZeroSum]
  cases hp : parity n x <;> simp [hx]

/-- In `ofZeroSum`, `support ⊆ S`. -/
theorem ofZeroSum_support_subset {S : Finset (BitString n)} {c : BitString n → ℝ}
    (hdep : ∑ x ∈ S, c x • vecPlus σ x = 0) :
    (ofZeroSum σ hdep).support ⊆ S := by
  intro x hx
  rw [mem_support, coeff] at hx
  by_contra hnot
  apply hx
  cases hp : parity n x <;> simp [ofZeroSum, hnot, hp]

/-- In `ofZeroSum`, nontriviality follows from any nonzero coefficient on `S`. -/
theorem ofZeroSum_nontrivial {S : Finset (BitString n)} {c : BitString n → ℝ}
    (hdep : ∑ x ∈ S, c x • vecPlus σ x = 0) (hne : ∃ x ∈ S, c x ≠ 0) :
    (ofZeroSum σ hdep).Nontrivial := by
  obtain ⟨x, hxS, hcx⟩ := hne
  exact ⟨x, by rwa [ofZeroSum_coeff hdep hxS]⟩

/-- **Equation (1)** of Section 5.1 (for any `K ⊇ F.support`): for every `x ∈ U^{odd}`,
`√n * a_x = ∑ v ∈ N^K(x), σ(x, v) * b_v`. -/
theorem row_odd_eq_of_subset (F : LinearRelation σ) {K : Finset (BitString n)}
    (hFK : F.support ⊆ K) {x : BitString n} (hx : x ∈ oddVertices n) :
    √(n : ℝ) * F.oddCoeff x = ∑ v ∈ inducedNeighbors K x, σ.sign x v * F.evenCoeff v := by
  have hrow := congrFun F.relation x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hlhs : ∑ u ∈ oddVertices n, F.oddCoeff u * vecPlus σ u x = F.oddCoeff x * √(n : ℝ) := by
    rw [Finset.sum_eq_single x]
    · rw [vecPlus_self]
    · intro u hu hux
      have hnot : ¬ (hypercubeGraph n).Adj u x := (oddVertices_isIndepSet n) hu hx hux
      rw [vecPlus_eq_zero_of_ne_of_not_adj σ hux hnot, mul_zero]
    · intro hnot; exact (hnot hx).elim
  have hrhs : ∑ v ∈ evenVertices n, F.evenCoeff v * vecPlus σ v x =
      ∑ v ∈ inducedNeighbors K x, σ.sign x v * F.evenCoeff v := by
    rw [← sum_filter_of_ne (p := fun v => v ∈ K ∧ (hypercubeGraph n).Adj x v)]
    · refine sum_congr ?_ fun v hv => ?_
      · ext v
        simp only [mem_filter, mem_inducedNeighbors, mem_evenVertices]
        exact ⟨fun ⟨_, hvK, hadj⟩ => ⟨hvK, hadj⟩, fun ⟨hvK, hadj⟩ =>
          ⟨by have hp := parity_ne_of_adj hadj
              rw [mem_oddVertices.mp hx] at hp
              cases hv : parity n v <;> simp_all,
            hvK, hadj⟩⟩
      · have hadj : (hypercubeGraph n).Adj x v := (mem_inducedNeighbors.mp hv).2
        rw [vecPlus_ne σ hadj.ne.symm, σ.symm v x, mul_comm]
    · intro v hv hnz
      by_contra hnot
      apply hnz
      by_cases hvK : v ∈ K
      · have hadj : ¬ (hypercubeGraph n).Adj x v := fun h => hnot ⟨hvK, h⟩
        have hvx : v ≠ x := fun h => by
          subst h
          exact Finset.disjoint_left.mp (disjoint_evenVertices_oddVertices n)
            (show v ∈ evenVertices n from hv) hx
        rw [vecPlus_eq_zero_of_ne_of_not_adj σ hvx (fun h => hadj h.symm), mul_zero]
      · have hvS : v ∉ F.support := fun h => hvK (hFK h)
        have hb : F.evenCoeff v = 0 := by
          by_contra hne
          exact hvS (F.mem_support_and_even_iff.mpr hne).1
        rw [hb, zero_mul]
  linarith

/-- **Equation (2)** of Section 5.1 (for any `K ⊇ F.support`): for every `v ∈ U^{even}`,
`√n * b_v = ∑ u ∈ N^K(v), σ(u, v) * a_u`. -/
theorem row_even_eq_of_subset (F : LinearRelation σ) {K : Finset (BitString n)}
    (hFK : F.support ⊆ K) {v : BitString n} (hv : v ∈ evenVertices n) :
    √(n : ℝ) * F.evenCoeff v = ∑ u ∈ inducedNeighbors K v, σ.sign u v * F.oddCoeff u := by
  have hrow := congrFun F.relation v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hrhs : ∑ w ∈ evenVertices n, F.evenCoeff w * vecPlus σ w v =
      F.evenCoeff v * √(n : ℝ) := by
    rw [Finset.sum_eq_single v]
    · rw [vecPlus_self]
    · intro w hw hwv
      have hnot : ¬ (hypercubeGraph n).Adj w v := (evenVertices_isIndepSet n) hw hv hwv
      rw [vecPlus_eq_zero_of_ne_of_not_adj σ hwv hnot, mul_zero]
    · intro hnot; exact (hnot hv).elim
  have hlhs : ∑ u ∈ oddVertices n, F.oddCoeff u * vecPlus σ u v =
      ∑ u ∈ inducedNeighbors K v, σ.sign u v * F.oddCoeff u := by
    rw [← sum_filter_of_ne (p := fun u => u ∈ K ∧ (hypercubeGraph n).Adj v u)]
    · refine sum_congr ?_ fun u hu => ?_
      · ext u
        simp only [mem_filter, mem_inducedNeighbors, mem_oddVertices]
        exact ⟨fun ⟨_, huK, hadj⟩ => ⟨huK, hadj⟩, fun ⟨huK, hadj⟩ =>
          ⟨by have hp := parity_ne_of_adj hadj
              rw [mem_evenVertices.mp hv] at hp
              cases hu' : parity n u <;> simp_all,
            huK, hadj⟩⟩
      · have hadj : (hypercubeGraph n).Adj v u := (mem_inducedNeighbors.mp hu).2
        rw [vecPlus_ne σ hadj.ne.symm, mul_comm]
    · intro u hu hnz
      by_contra hnot
      apply hnz
      by_cases huK : u ∈ K
      · have hadj : ¬ (hypercubeGraph n).Adj v u := fun h => hnot ⟨huK, h⟩
        have huv : u ≠ v := fun h => by
          subst h
          exact Finset.disjoint_left.mp (disjoint_evenVertices_oddVertices n) hv
            (show u ∈ oddVertices n from hu)
        rw [vecPlus_eq_zero_of_ne_of_not_adj σ huv (fun h => hadj h.symm), mul_zero]
      · have huS : u ∉ F.support := fun h => huK (hFK h)
        have ha : F.oddCoeff u = 0 := by
          by_contra hne
          exact huS (F.mem_support_and_odd_iff.mpr hne).1
        rw [ha, zero_mul]
  linarith

/-- For `1 ≤ n`, a nontrivial linear relation has at least one nonzero odd vertex and at least
one nonzero even vertex in `F.support`. -/
theorem exists_mem_support_odd_and_even (hn : 1 ≤ n) (F : LinearRelation σ) (hnt : F.Nontrivial) :
    (∃ u ∈ oddVertices n, u ∈ F.support) ∧ (∃ v ∈ evenVertices n, v ∈ F.support) := by
  have hsq : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)
  obtain ⟨x, hx⟩ := hnt
  rw [← mem_support] at hx
  rcases (by cases parity n x <;> simp : x ∈ evenVertices n ∨ x ∈ oddVertices n) with hxE | hxO
  · have hb : F.evenCoeff x ≠ 0 := (F.mem_support_and_even_iff.mp ⟨hx, hxE⟩)
    have hrow := F.row_even_eq_of_subset Subset.rfl hxE
    have hne : √(n : ℝ) * F.evenCoeff x ≠ 0 := mul_ne_zero hsq hb
    rw [hrow] at hne
    obtain ⟨u, _, hu_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have ha : F.oddCoeff u ≠ 0 := fun h0 => hu_nz (by simp [h0])
    have ⟨huS, huO⟩ := F.mem_support_and_odd_iff.mpr ha
    exact ⟨⟨u, huO, huS⟩, ⟨x, hxE, hx⟩⟩
  · have ha : F.oddCoeff x ≠ 0 := (F.mem_support_and_odd_iff.mp ⟨hx, hxO⟩)
    have hrow := F.row_odd_eq_of_subset Subset.rfl hxO
    have hne : √(n : ℝ) * F.oddCoeff x ≠ 0 := mul_ne_zero hsq ha
    rw [hrow] at hne
    obtain ⟨v, _, hv_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hb : F.evenCoeff v ≠ 0 := fun h0 => hv_nz (by simp [h0])
    have ⟨hvS, hvE⟩ := F.mem_support_and_even_iff.mpr hb
    exact ⟨⟨x, hxO, hx⟩, ⟨v, hvE, hvS⟩⟩

/-- Helper: collapsing a 2-step sum over `v ∈ N^K(x)` and `u ∈ N^K(v)` for any `K ⊆ V(H_n)`. -/
private theorem two_step_sum_collapse (σ : HypercubeSignature n) (K : Finset (BitString n))
    {x : BitString n} (hxK : x ∈ K) (c : BitString n → ℝ) :
    ∑ v ∈ inducedNeighbors K x, ∑ u ∈ inducedNeighbors K v,
      σ.sign x v * (σ.sign u v * c u) =
      (inducedDegree K x : ℝ) * c x +
        ∑ z ∈ uniqueTwoPathNeighbors K x, extendedSign σ K x z * c z := by
  have hstep : ∑ v ∈ inducedNeighbors K x, ∑ u ∈ inducedNeighbors K v,
      σ.sign x v * (σ.sign u v * c u) =
      ∑ u ∈ K, (∑ v ∈ (inducedNeighbors K x).filter (fun v => (hypercubeGraph n).Adj v u),
        σ.sign x v * σ.sign v u) * c u := by
    calc ∑ v ∈ inducedNeighbors K x, ∑ u ∈ inducedNeighbors K v,
          σ.sign x v * (σ.sign u v * c u)
        = ∑ v ∈ inducedNeighbors K x, ∑ u ∈ K,
            if (hypercubeGraph n).Adj v u then σ.sign x v * σ.sign v u * c u else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter]
          refine sum_congr (by ext u; simp only [mem_filter, mem_inducedNeighbors])
            fun u _ => by rw [σ.symm u v]; ring
      _ = ∑ u ∈ K, ∑ v ∈ inducedNeighbors K x,
            if (hypercubeGraph n).Adj v u then σ.sign x v * σ.sign v u * c u else 0 := sum_comm
      _ = ∑ u ∈ K, (∑ v ∈ (inducedNeighbors K x).filter (fun v => (hypercubeGraph n).Adj v u),
            σ.sign x v * σ.sign v u) * c u := by
          refine sum_congr rfl fun u _ => ?_
          rw [sum_mul, ← sum_filter]
  rw [hstep, ← add_sum_erase _ _ hxK]
  have hx_term : (∑ v ∈ (inducedNeighbors K x).filter (fun v => (hypercubeGraph n).Adj v x),
      σ.sign x v * σ.sign v x) * c x = (inducedDegree K x : ℝ) * c x := by
    have hfilt : (inducedNeighbors K x).filter (fun v => (hypercubeGraph n).Adj v x) =
        inducedNeighbors K x := by
      ext v
      simp only [mem_filter, mem_inducedNeighbors]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h.2.symm⟩⟩
    rw [hfilt]
    have hones : ∑ v ∈ inducedNeighbors K x, σ.sign x v * σ.sign v x =
        (inducedDegree K x : ℝ) := by
      calc ∑ v ∈ inducedNeighbors K x, σ.sign x v * σ.sign v x
          = ∑ _v ∈ inducedNeighbors K x, (1 : ℝ) := by
            refine sum_congr rfl fun v hv => ?_
            rw [σ.symm v x]
            exact σ.sq_eq_one (mem_inducedNeighbors.mp hv).2
        _ = (inducedDegree K x : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one, inducedDegree_eq_card]
    rw [hones]
  rw [hx_term]
  congr 1
  rw [← sum_filter_of_ne (p := fun z => z ∈ uniqueTwoPathNeighbors K x)]
  · refine sum_congr ?_ fun z hz => ?_
    · ext z
      simp only [mem_filter, mem_erase, mem_uniqueTwoPathNeighbors]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨hzK, hdist, hcard⟩
        have hzx : z ≠ x := fun h => by subst h; simp at hdist
        exact ⟨⟨hzx, hzK⟩, hzK, hdist, hcard⟩
    · obtain ⟨v, ⟨hv1, hv2⟩, huniq⟩ := exists_unique_common_neighbor_of_mem_N2 hz
      have hsing : (inducedNeighbors K x).filter (fun w => (hypercubeGraph n).Adj w z) = {v} := by
        ext w
        simp only [mem_filter, mem_singleton]
        exact ⟨fun hw => huniq w hw, fun hw => hw ▸ ⟨hv1, hv2⟩⟩
      rw [hsing, sum_singleton, extendedSign_eq_of_common_neighbor σ hz ⟨hv1, hv2⟩]
  · intro z hz hnz
    have hzx : z ≠ x := (mem_erase.mp hz).1
    have hzK : z ∈ K := (mem_erase.mp hz).2
    rw [mem_uniqueTwoPathNeighbors]
    refine ⟨hzK, ?_, ?_⟩
    · by_contra hdist2
      apply hnz
      rw [sum_eq_zero]
      · simp
      · intro v hv
        rw [mem_filter, mem_inducedNeighbors] at hv
        have h2 : hammingDist x z = 2 := by
          have htri := hammingDist_triangle x v z
          have hxv := hypercubeGraph_adj_iff_hammingDist_eq_one.mp hv.1.2
          have hvz := hypercubeGraph_adj_iff_hammingDist_eq_one.mp hv.2
          have hpar : parity n x = parity n z := by
            have h1 := parity_ne_of_adj hv.1.2
            have h2 := parity_ne_of_adj hv.2
            cases px : parity n x <;> cases pv : parity n v <;> cases pz : parity n z <;>
              simp_all
          have hne0 : hammingDist x z ≠ 0 := fun h => hzx (hammingDist_eq_zero.mp h).symm
          have hne1 : hammingDist x z ≠ 1 := fun h =>
            parity_ne_of_adj (hypercubeGraph_adj_iff_hammingDist_eq_one.mpr h) hpar
          omega
        exact (hdist2 h2).elim
    · by_contra hcard_ne
      apply hnz
      set commonK := (inducedNeighbors K x).filter (fun w => (hypercubeGraph n).Adj w z)
      by_cases hemp : commonK = ∅
      · rw [hemp, sum_empty, zero_mul]
      · have hpos : 0 < #commonK :=
          (Finset.nonempty_iff_ne_empty.mpr hemp).card_pos
        have hdist2 : hammingDist x z = 2 := by
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          rw [mem_filter, mem_inducedNeighbors] at hv
          have hpar : parity n x = parity n z := by
            have h1 := parity_ne_of_adj hv.1.2
            have h2 := parity_ne_of_adj hv.2
            cases px : parity n x <;> cases pv : parity n v <;> cases pz : parity n z <;>
              simp_all
          have hne0 : hammingDist x z ≠ 0 := fun h => hzx (hammingDist_eq_zero.mp h).symm
          have hne1 : hammingDist x z ≠ 1 := fun h =>
            parity_ne_of_adj (hypercubeGraph_adj_iff_hammingDist_eq_one.mpr h) hpar
          have htri := hammingDist_triangle x v z
          have hxv := hypercubeGraph_adj_iff_hammingDist_eq_one.mp hv.1.2
          have hvz := hypercubeGraph_adj_iff_hammingDist_eq_one.mp hv.2
          omega
        obtain ⟨i, j, hij, rfl, hcommon⟩ := common_neighbors_of_hammingDist_two hdist2
        have hsub : commonK ⊆ ({flipBit x i, flipBit x j} : Finset (BitString n)) := by
          intro v hv
          rw [mem_filter, mem_inducedNeighbors] at hv
          have hmem := (hcommon v).mp ⟨hv.1.2, hv.2⟩
          rcases hmem with rfl | rfl <;> simp
        have hle2 : #commonK ≤ 2 := (card_le_card hsub).trans card_le_two
        have hcard2 : #commonK = 2 := by omega
        have hne_pair : flipBit x i ≠ flipBit x j := fun h => hij (flipBit_injective x h)
        have heq_pair : commonK = {flipBit x i, flipBit x j} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, card_pair hne_pair])
        rw [heq_pair, sum_pair hne_pair]
        have hneg := σ.neg_four_cycle_eq x hij
        have hsum0 : σ.sign x (flipBit x i) * σ.sign (flipBit x i) (flipBit (flipBit x i) j) +
            σ.sign x (flipBit x j) * σ.sign (flipBit x j) (flipBit (flipBit x i) j) = 0 := by
          linarith
        rw [hsum0, zero_mul]

/-- **Lemma 18 (superset odd form)**: If `F.support ⊆ K` and `x ∈ K ∩ U^{odd}`, then
`(n - d_K(x)) a_x = ∑ z ∈ N_2^K(x), σ̂_K(x, z) a_z`. -/
theorem lemma18_odd_of_subset (F : LinearRelation σ) {K : Finset (BitString n)}
    (hFK : F.support ⊆ K) {x : BitString n} (hxK : x ∈ K) (hxO : x ∈ oddVertices n) :
    ((n : ℝ) - inducedDegree K x) * F.oddCoeff x =
      ∑ z ∈ uniqueTwoPathNeighbors K x, extendedSign σ K x z * F.oddCoeff z := by
  have h1 := congrArg (fun t => √(n : ℝ) * t) (F.row_odd_eq_of_subset hFK hxO)
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n), Finset.mul_sum] at h1
  have h2 : ∑ v ∈ inducedNeighbors K x, √(n : ℝ) * (σ.sign x v * F.evenCoeff v) =
      ∑ v ∈ inducedNeighbors K x, ∑ u ∈ inducedNeighbors K v,
        σ.sign x v * (σ.sign u v * F.oddCoeff u) := by
    refine sum_congr rfl fun v hv => ?_
    have hv_adj : (hypercubeGraph n).Adj x v := (mem_inducedNeighbors.mp hv).2
    have hvE : v ∈ evenVertices n := by
      rw [mem_evenVertices]
      have hp := parity_ne_of_adj hv_adj
      rw [mem_oddVertices.mp hxO] at hp
      cases pv : parity n v <;> simp_all
    rw [show √(n : ℝ) * (σ.sign x v * F.evenCoeff v) =
        σ.sign x v * (√(n : ℝ) * F.evenCoeff v) by ring,
      F.row_even_eq_of_subset hFK hvE, Finset.mul_sum]
  rw [h2, two_step_sum_collapse σ K hxK F.oddCoeff] at h1
  linarith

/-- **Lemma 18 (superset even form)**: If `F.support ⊆ K` and `y ∈ K ∩ U^{even}`, then
`(n - d_K(y)) b_y = ∑ t ∈ N_2^K(y), σ̂_K(t, y) b_t`. -/
theorem lemma18_even_of_subset (F : LinearRelation σ) {K : Finset (BitString n)}
    (hFK : F.support ⊆ K) {y : BitString n} (hyK : y ∈ K) (hyE : y ∈ evenVertices n) :
    ((n : ℝ) - inducedDegree K y) * F.evenCoeff y =
      ∑ t ∈ uniqueTwoPathNeighbors K y, extendedSign σ K t y * F.evenCoeff t := by
  have h1 := congrArg (fun t => √(n : ℝ) * t) (F.row_even_eq_of_subset hFK hyE)
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n), Finset.mul_sum] at h1
  have h2 : ∑ u ∈ inducedNeighbors K y, √(n : ℝ) * (σ.sign u y * F.oddCoeff u) =
      ∑ u ∈ inducedNeighbors K y, ∑ v ∈ inducedNeighbors K u,
        σ.sign y u * (σ.sign v u * F.evenCoeff v) := by
    refine sum_congr rfl fun u hu => ?_
    have hu_adj : (hypercubeGraph n).Adj y u := (mem_inducedNeighbors.mp hu).2
    have huO : u ∈ oddVertices n := by
      rw [mem_oddVertices]
      have hp := parity_ne_of_adj hu_adj
      rw [mem_evenVertices.mp hyE] at hp
      cases pu : parity n u <;> simp_all
    rw [show √(n : ℝ) * (σ.sign u y * F.oddCoeff u) =
        σ.sign y u * (√(n : ℝ) * F.oddCoeff u) by rw [σ.symm u y]; ring,
      F.row_odd_eq_of_subset hFK huO, Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [σ.symm u v]
  rw [h2, two_step_sum_collapse σ K hyK F.evenCoeff] at h1
  have hsymm : ∑ t ∈ uniqueTwoPathNeighbors K y, extendedSign σ K y t * F.evenCoeff t =
      ∑ t ∈ uniqueTwoPathNeighbors K y, extendedSign σ K t y * F.evenCoeff t := by
    refine sum_congr rfl fun t ht => ?_
    rw [extendedSign_symm σ hyK (mem_uniqueTwoPathNeighbors.mp ht).1]
  rw [hsymm] at h1
  linarith

/-- **Lemma 18 (odd part)**: For every `x ∈ H_F ∩ U^{odd}`,
`(n - d_F(x)) a_x = ∑ z ∈ N_2^F(x), σ̂_F(x, z) a_z`. -/
theorem lemma18_odd (F : LinearRelation σ) {x : BitString n}
    (hxS : x ∈ F.support) (hxO : x ∈ oddVertices n) :
    ((n : ℝ) - inducedDegree F.support x) * F.oddCoeff x =
      ∑ z ∈ uniqueTwoPathNeighbors F.support x, extendedSign σ F.support x z * F.oddCoeff z :=
  F.lemma18_odd_of_subset Subset.rfl hxS hxO

/-- **Lemma 18 (even part)**: For every `y ∈ H_F ∩ U^{even}`,
`(n - d_F(y)) b_y = ∑ t ∈ N_2^F(y), σ̂_F(t, y) b_t`. -/
theorem lemma18_even (F : LinearRelation σ) {y : BitString n}
    (hyS : y ∈ F.support) (hyE : y ∈ evenVertices n) :
    ((n : ℝ) - inducedDegree F.support y) * F.evenCoeff y =
      ∑ t ∈ uniqueTwoPathNeighbors F.support y, extendedSign σ F.support t y * F.evenCoeff t :=
  F.lemma18_even_of_subset Subset.rfl hyS hyE

/-- **Theorem 16 (superset form)**: For `1 ≤ n`, if `F` is a nontrivial linear relation and
`F.support ⊆ K`, then there exist `u ∈ F.support ∩ U^{odd}` and `v ∈ F.support ∩ U^{even}` such
that `|N^K(u)| + |N_2^K(u)| ≥ n` and `|N^K(v)| + |N_2^K(v)| ≥ n`. -/
theorem theorem16_of_subset (hn : 1 ≤ n) (F : LinearRelation σ) (hnt : F.Nontrivial)
    {K : Finset (BitString n)} (hFK : F.support ⊆ K) :
    (∃ u ∈ F.support ∩ oddVertices n,
        n ≤ inducedDegree K u + #(uniqueTwoPathNeighbors K u)) ∧
      (∃ v ∈ F.support ∩ evenVertices n,
        n ≤ inducedDegree K v + #(uniqueTwoPathNeighbors K v)) := by
  obtain ⟨⟨u₀, hu₀O, hu₀S⟩, ⟨v₀, hv₀E, hv₀S⟩⟩ := F.exists_mem_support_odd_and_even hn hnt
  have hO_ne : (F.support ∩ oddVertices n).Nonempty := ⟨u₀, mem_inter.mpr ⟨hu₀S, hu₀O⟩⟩
  have hE_ne : (F.support ∩ evenVertices n).Nonempty := ⟨v₀, mem_inter.mpr ⟨hv₀S, hv₀E⟩⟩
  constructor
  · obtain ⟨x, hx_mem, hxmax⟩ := exists_max_image (F.support ∩ oddVertices n)
      (fun z => |F.oddCoeff z|) hO_ne
    have hxS : x ∈ F.support := (mem_inter.mp hx_mem).1
    have hxO : x ∈ oddVertices n := (mem_inter.mp hx_mem).2
    have hax_pos : 0 < |F.oddCoeff x| :=
      abs_pos.mpr (F.mem_support_and_odd_iff.mp ⟨hxS, hxO⟩)
    have hmax_all : ∀ z : BitString n, |F.oddCoeff z| ≤ |F.oddCoeff x| := by
      intro z
      by_cases hz : z ∈ F.support ∩ oddVertices n
      · exact hxmax z hz
      · have hz0 : F.oddCoeff z = 0 := by
          by_contra hne
          exact hz (mem_inter.mpr (F.mem_support_and_odd_iff.mpr hne))
        rw [hz0, abs_zero]
        exact hax_pos.le
    have hid := F.lemma18_odd_of_subset hFK (hFK hxS) hxO
    have hdle : inducedDegree K x ≤ n := inducedDegree_le_dim K x
    have hineq : ((n : ℝ) - inducedDegree K x) * |F.oddCoeff x| ≤
        (#(uniqueTwoPathNeighbors K x) : ℝ) * |F.oddCoeff x| := by
      calc ((n : ℝ) - inducedDegree K x) * |F.oddCoeff x|
          = |((n : ℝ) - inducedDegree K x) * F.oddCoeff x| := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hdle))]
        _ = |∑ z ∈ uniqueTwoPathNeighbors K x, extendedSign σ K x z * F.oddCoeff z| := by
            rw [hid]
        _ ≤ ∑ z ∈ uniqueTwoPathNeighbors K x, |extendedSign σ K x z * F.oddCoeff z| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ z ∈ uniqueTwoPathNeighbors K x, |F.oddCoeff z| := by
            refine sum_congr rfl fun z hz => ?_
            rw [abs_mul, abs_extendedSign_eq_one σ hz, one_mul]
        _ ≤ ∑ _z ∈ uniqueTwoPathNeighbors K x, |F.oddCoeff x| :=
            sum_le_sum fun z _ => hmax_all z
        _ = (#(uniqueTwoPathNeighbors K x) : ℝ) * |F.oddCoeff x| := by
            rw [sum_const, nsmul_eq_mul]
    have hleR := le_of_mul_le_mul_right hineq hax_pos
    have hsubR : ((n - inducedDegree K x : ℕ) : ℝ) ≤ #(uniqueTwoPathNeighbors K x) := by
      rw [Nat.cast_sub hdle]; exact hleR
    have hleN : n - inducedDegree K x ≤ #(uniqueTwoPathNeighbors K x) := by exact_mod_cast hsubR
    exact ⟨x, hx_mem, by omega⟩
  · obtain ⟨y, hy_mem, hymax⟩ := exists_max_image (F.support ∩ evenVertices n)
      (fun z => |F.evenCoeff z|) hE_ne
    have hyS : y ∈ F.support := (mem_inter.mp hy_mem).1
    have hyE : y ∈ evenVertices n := (mem_inter.mp hy_mem).2
    have hby_pos : 0 < |F.evenCoeff y| :=
      abs_pos.mpr (F.mem_support_and_even_iff.mp ⟨hyS, hyE⟩)
    have hmax_all : ∀ z : BitString n, |F.evenCoeff z| ≤ |F.evenCoeff y| := by
      intro z
      by_cases hz : z ∈ F.support ∩ evenVertices n
      · exact hymax z hz
      · have hz0 : F.evenCoeff z = 0 := by
          by_contra hne
          exact hz (mem_inter.mpr (F.mem_support_and_even_iff.mpr hne))
        rw [hz0, abs_zero]
        exact hby_pos.le
    have hid := F.lemma18_even_of_subset hFK (hFK hyS) hyE
    have hdle : inducedDegree K y ≤ n := inducedDegree_le_dim K y
    have hineq : ((n : ℝ) - inducedDegree K y) * |F.evenCoeff y| ≤
        (#(uniqueTwoPathNeighbors K y) : ℝ) * |F.evenCoeff y| := by
      calc ((n : ℝ) - inducedDegree K y) * |F.evenCoeff y|
          = |((n : ℝ) - inducedDegree K y) * F.evenCoeff y| := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hdle))]
        _ = |∑ t ∈ uniqueTwoPathNeighbors K y, extendedSign σ K t y * F.evenCoeff t| := by
            rw [hid]
        _ ≤ ∑ t ∈ uniqueTwoPathNeighbors K y, |extendedSign σ K t y * F.evenCoeff t| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ t ∈ uniqueTwoPathNeighbors K y, |F.evenCoeff t| := by
            refine sum_congr rfl fun t ht => ?_
            have htE := mem_uniqueTwoPathNeighbors.mp ht
            rw [abs_mul, ← extendedSign_symm σ (hFK hyS) htE.1,
              abs_extendedSign_eq_one σ ht, one_mul]
        _ ≤ ∑ _t ∈ uniqueTwoPathNeighbors K y, |F.evenCoeff y| :=
            sum_le_sum fun t _ => hmax_all t
        _ = (#(uniqueTwoPathNeighbors K y) : ℝ) * |F.evenCoeff y| := by
            rw [sum_const, nsmul_eq_mul]
    have hleR := le_of_mul_le_mul_right hineq hby_pos
    have hsubR : ((n - inducedDegree K y : ℕ) : ℝ) ≤ #(uniqueTwoPathNeighbors K y) := by
      rw [Nat.cast_sub hdle]; exact hleR
    have hleN : n - inducedDegree K y ≤ #(uniqueTwoPathNeighbors K y) := by exact_mod_cast hsubR
    exact ⟨y, hy_mem, by omega⟩

/-- **Theorem 16**: Given a nontrivial linear dependency `F` on `H_n` (`1 ≤ n`), there exist
`u ∈ H_F ∩ U^{odd}` and `v ∈ H_F ∩ U^{even}` such that
`|N^F(u)| + |N_2^F(u)| ≥ n` and `|N^F(v)| + |N_2^F(v)| ≥ n`. -/
theorem theorem16_second_neighborhood (hn : 1 ≤ n) (F : LinearRelation σ) (hnt : F.Nontrivial) :
    (∃ u ∈ F.support ∩ oddVertices n,
        n ≤ inducedDegree F.support u + #(uniqueTwoPathNeighbors F.support u)) ∧
      (∃ v ∈ F.support ∩ evenVertices n,
        n ≤ inducedDegree F.support v + #(uniqueTwoPathNeighbors F.support v)) :=
  F.theorem16_of_subset hn hnt Subset.rfl

/-- **Corollary 17**: For `1 ≤ n`, if `F` is a nontrivial linear dependency, there exists an edge
`(u, v)` in `H_F` such that `d_F(u) * d_F(v) ≥ n`. -/
theorem corollary17_edge_degree_prod (hn : 1 ≤ n) (F : LinearRelation σ) (hnt : F.Nontrivial) :
    ∃ u ∈ F.support, ∃ v ∈ F.support, (hypercubeGraph n).Adj u v ∧
      n ≤ inducedDegree F.support u * inducedDegree F.support v := by
  obtain ⟨⟨u, hu_mem, hN⟩, _⟩ := F.theorem16_second_neighborhood hn hnt
  have huS : u ∈ F.support := (mem_inter.mp hu_mem).1
  have hne : (inducedNeighbors F.support u).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hN2 : uniqueTwoPathNeighbors F.support u = ∅ := by
      ext z; simp only [mem_uniqueTwoPathNeighbors, notMem_empty, iff_false, not_and]
      intro _ _ hcard
      rw [hemp, filter_empty, card_empty] at hcard
      omega
    have hd0 : inducedDegree F.support u = 0 := by rw [inducedDegree_eq_card, hemp, card_empty]
    rw [hd0, hN2, card_empty, add_zero] at hN
    omega
  obtain ⟨v, hvN, hvmax⟩ := exists_max_image (inducedNeighbors F.support u)
    (fun w => inducedDegree F.support w) hne
  have hvS : v ∈ F.support := (mem_inducedNeighbors.mp hvN).1
  have huv : (hypercubeGraph n).Adj u v := (mem_inducedNeighbors.mp hvN).2
  have hN2_le : #(uniqueTwoPathNeighbors F.support u) ≤
      ∑ w ∈ inducedNeighbors F.support u, (inducedDegree F.support w - 1) := by
    have hmap : ∀ z ∈ uniqueTwoPathNeighbors F.support u,
        ∃ w ∈ inducedNeighbors F.support u,
          z ∈ (inducedNeighbors F.support w).erase u := by
      intro z hz
      obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := exists_unique_common_neighbor_of_mem_N2 hz
      have hzx : z ≠ u := fun h => by subst h; simp at hz
      exact ⟨w, hw1, mem_erase.mpr ⟨hzx, mem_inducedNeighbors.mpr
        ⟨(mem_uniqueTwoPathNeighbors.mp hz).1, hw2⟩⟩⟩
    have hsub : uniqueTwoPathNeighbors F.support u ⊆
        (inducedNeighbors F.support u).biUnion
          (fun w => (inducedNeighbors F.support w).erase u) := by
      intro z hz
      obtain ⟨w, hw1, hw2⟩ := hmap z hz
      exact mem_biUnion.mpr ⟨w, hw1, hw2⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine sum_le_sum fun w hw => ?_
    have huw : u ∈ inducedNeighbors F.support w :=
      mem_inducedNeighbors.mpr ⟨huS, (mem_inducedNeighbors.mp hw).2.symm⟩
    rw [inducedDegree_eq_card, card_erase_of_mem huw]
  have hsum_le : ∑ w ∈ inducedNeighbors F.support u, (inducedDegree F.support w - 1) ≤
      inducedDegree F.support u * (inducedDegree F.support v - 1) := by
    calc ∑ w ∈ inducedNeighbors F.support u, (inducedDegree F.support w - 1)
        ≤ ∑ _w ∈ inducedNeighbors F.support u, (inducedDegree F.support v - 1) :=
          sum_le_sum fun w hw => Nat.sub_le_sub_right (hvmax w hw) 1
      _ = inducedDegree F.support u * (inducedDegree F.support v - 1) := by
          rw [sum_const, smul_eq_mul, inducedDegree_eq_card F.support u]
  have hdv_pos : 1 ≤ inducedDegree F.support v := by
    have huw : u ∈ inducedNeighbors F.support v := mem_inducedNeighbors.mpr ⟨huS, huv.symm⟩
    rw [inducedDegree_eq_card]
    exact Finset.card_pos.mpr ⟨u, huw⟩
  have hprod : n ≤ inducedDegree F.support u * inducedDegree F.support v := by
    have h1 : n ≤ inducedDegree F.support u +
        inducedDegree F.support u * (inducedDegree F.support v - 1) :=
      hN.trans (Nat.add_le_add_left (hN2_le.trans hsum_le) _)
    calc n ≤ inducedDegree F.support u +
          inducedDegree F.support u * (inducedDegree F.support v - 1) := h1
      _ = inducedDegree F.support u * (1 + (inducedDegree F.support v - 1)) := by ring
      _ = inducedDegree F.support u * inducedDegree F.support v := by
          rw [show 1 + (inducedDegree F.support v - 1) = inducedDegree F.support v by omega]
  exact ⟨u, huS, v, hvS, huv, hprod⟩

/-- **Corollary 19**: If `F` is a nontrivial linear dependency relation, then there exists a vertex
`u ∈ H_F` such that `d_F(u) ≥ √n`. -/
theorem corollary19_degree_ge_sqrt (F : LinearRelation σ) (hnt : F.Nontrivial) :
    ∃ u ∈ F.support, √(n : ℝ) ≤ (inducedDegree F.support u : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨u, hu⟩ := hnt
    exact ⟨u, mem_support.mpr hu, by simp⟩
  · obtain ⟨u, huS, v, hvS, _, hprod⟩ := F.corollary17_edge_degree_prod hn hnt
    rcases le_or_gt (inducedDegree F.support u) (inducedDegree F.support v) with hle | hgt
    · refine ⟨v, hvS, Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩⟩
      rw [sq]
      exact_mod_cast hprod.trans (Nat.mul_le_mul_right _ hle)
    · refine ⟨u, huS, Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩⟩
      rw [sq]
      exact_mod_cast hprod.trans (Nat.mul_le_mul_left _ hgt.le)

end LinearRelation

/-! ### Section 1: Theorem 2 and Corollary 3 -/

/-- **Theorem 2**: Given a set `S` of vertices of `H_n` with `|S| ≥ 2 ^ (n - 1) + 1`, there exist
vertices `u ∈ S ∩ U^{even}` and `v ∈ S ∩ U^{odd}` such that
`|N^S(u)| + |N_2^S(u)| ≥ n` and `|N^S(v)| + |N_2^S(v)| ≥ n`. -/
theorem theorem2_second_neighborhood_of_card_gt {n : ℕ} {S : Finset (BitString n)}
    (hS : 2 ^ (n - 1) + 1 ≤ #S) :
    (∃ u ∈ S ∩ evenVertices n, n ≤ inducedDegree S u + #(uniqueTwoPathNeighbors S u)) ∧
      (∃ v ∈ S ∩ oddVertices n, n ≤ inducedDegree S v + #(uniqueTwoPathNeighbors S v)) := by
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hle : #S ≤ 1 := by
      simpa [Fintype.card_fun, Fintype.card_bool] using card_le_univ S
    omega
  have hgt : 2 ^ (n - 1) < #S := by omega
  set σ := HypercubeSignature.canonicalSignature n
  obtain ⟨c, _, hne, hdep⟩ := exists_linear_dep_of_card_gt hn σ hgt
  set F := LinearRelation.ofZeroSum σ hdep
  have hFK : F.support ⊆ S := LinearRelation.ofZeroSum_support_subset hdep
  have hnt : F.Nontrivial := LinearRelation.ofZeroSum_nontrivial hdep hne
  obtain ⟨⟨v, hv_mem, hvdeg⟩, ⟨u, hu_mem, hudeg⟩⟩ := F.theorem16_of_subset hn hnt hFK
  rw [mem_inter] at hu_mem hv_mem
  exact ⟨⟨u, mem_inter.mpr ⟨hFK hu_mem.1, hu_mem.2⟩, hudeg⟩,
    ⟨v, mem_inter.mpr ⟨hFK hv_mem.1, hv_mem.2⟩, hvdeg⟩⟩

/-- **Corollary 3**: Given a set `S` of vertices of `H_n` with `|S| ≥ 2 ^ (n - 1) + 1`, there
exists an edge `(u, v)` in the subgraph induced on `S` such that `d_S(u) * d_S(v) ≥ n`. -/
theorem corollary3_edge_degree_prod_of_card_gt {n : ℕ} {S : Finset (BitString n)}
    (hS : 2 ^ (n - 1) + 1 ≤ #S) :
    ∃ u ∈ S, ∃ v ∈ S, (hypercubeGraph n).Adj u v ∧
      n ≤ inducedDegree S u * inducedDegree S v := by
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hle : #S ≤ 1 := by
      simpa [Fintype.card_fun, Fintype.card_bool] using card_le_univ S
    omega
  have hgt : 2 ^ (n - 1) < #S := by omega
  set σ := HypercubeSignature.canonicalSignature n
  obtain ⟨c, _, hne, hdep⟩ := exists_linear_dep_of_card_gt hn σ hgt
  set F := LinearRelation.ofZeroSum σ hdep
  have hFK : F.support ⊆ S := LinearRelation.ofZeroSum_support_subset hdep
  have hnt : F.Nontrivial := LinearRelation.ofZeroSum_nontrivial hdep hne
  obtain ⟨u, huF, v, hvF, huv, hprod⟩ := F.corollary17_edge_degree_prod hn hnt
  refine ⟨u, hFK huF, v, hFK hvF, huv, hprod.trans (Nat.mul_le_mul ?_ ?_)⟩
  · exact inducedDegree_mono hFK u
  · exact inducedDegree_mono hFK v

end Papers.lipics_mfcs_2020_62

end

