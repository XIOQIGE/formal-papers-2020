module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Wigderson, "An improved lower bound
   on multicolor Ramsey numbers", arXiv:2009.12020 (v2), https://arxiv.org/abs/2009.12020.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The Conlon–Ferber Graph Over $\mathbb{F}_2$

Algebraic construction and extremal properties of the binary Conlon–Ferber graph $G_0$ on the even
Hamming weight subspace $V \subset \mathbb{F}_2^t$, establishing its Oddtown clique-freeness and
upper bounds on the number of independent sets of order at most $t$.

## Main declarations

- **Even Hamming weight subspace**:
  - `Papers.arxiv_2009_12020.evenWeightSubmodule`,
    `Papers.arxiv_2009_12020.instDecidablePredMemEvenWeightSubmodule`,
    `Papers.arxiv_2009_12020.evenWeightSubmodule_def`,
    `Papers.arxiv_2009_12020.mem_evenWeightSubmodule_iff`,
    `Papers.arxiv_2009_12020.mem_evenWeightSubmodule_iff_sum_eq_zero`,
    `Papers.arxiv_2009_12020.mem_evenWeightSubmodule_iff_dotProduct_self_eq_zero`: the subspace
    $V = \{v \in \mathbb{F}_2^t \mid 2 \mid \mathrm{wt}(v)\}$ and its characterizations via
    coordinate sum and self-dot-product.
  - `Papers.arxiv_2009_12020.card_evenWeightSubmodule`,
    `Papers.arxiv_2009_12020.rank_evenWeightSubmodule`: for $t > 0$,
    $\lvert V \rvert = 2^{t - 1}$ and $\dim_{\mathbb{F}_2} V = t - 1$.
- **Conlon–Ferber graph and Oddtown clique-freeness**:
  - `Papers.arxiv_2009_12020.conlonFerberGraph`,
    `Papers.arxiv_2009_12020.instDecidableRelConlonFerberGraphAdj`,
    `Papers.arxiv_2009_12020.conlonFerberGraph_def`,
    `Papers.arxiv_2009_12020.conlonFerberGraph_adj`,
    `Papers.arxiv_2009_12020.not_conlonFerberGraph_adj_iff`: the simple graph $G_0$ on $V$ with
    adjacency $u \cdot v = 1$ over $\mathbb{F}_2$.
  - `Papers.arxiv_2009_12020.conlonFerberGraph_cliqueFree`: for positive even $t$, $G_0$ has no
    clique of order $t$.
  - `Papers.arxiv_2009_12020.not_conlonFerberGraph_cliqueFree_zero`,
    `Papers.arxiv_2009_12020.not_conlonFerberGraph_cliqueFree_three`: sharpness of both hypotheses
    $t > 0$ and $\mathrm{Even}(t)$.
- **Independent-set counting bounds and concrete $t = 4$ benchmarks**:
  - `Papers.arxiv_2009_12020.natCard_indepSet_conlonFerberGraph_eq_card_filter`,
    `Papers.arxiv_2009_12020.card_indepSet_conlonFerberGraph_le`,
    `Papers.arxiv_2009_12020.natCard_indepSet_conlonFerberGraph_le`,
    `Papers.arxiv_2009_12020.exists_isLittleO_natCard_indepSet_conlonFerberGraph`: explicit
    non-asymptotic bound $(t + 1)^2 2^{\lfloor (5 t^2 + 6 t) / 8 \rfloor}$ and asymptotic bound
    $2^{5 t^2 / 8 + o(t^2)}$ on the number of independent sets in $G_0$ of size at most $t$.
  - `Papers.arxiv_2009_12020.card_evenWeightSubmodule_four`,
    `Papers.arxiv_2009_12020.conlonFerberGraph_four_cliqueFree`,
    `Papers.arxiv_2009_12020.exists_adj_conlonFerberGraph_four`,
    `Papers.arxiv_2009_12020.exists_isIndepSet_card_four_conlonFerberGraph_four`: concrete
    benchmark witnesses for $t = 4$.

## Source correspondence

Corresponds to Section 2 of Yuval Wigderson, *An improved lower bound on multicolor Ramsey
numbers* (`arXiv:2009.12020v2`, `main.tex`, lines 63–77):
- Line 63 (definition of $V \subset \mathbb{F}_2^t$, $\lvert V \rvert = 2^{t - 1}$,
  $\dim V = t - 1$, and $G_0$): `Papers.arxiv_2009_12020.evenWeightSubmodule`,
  `Papers.arxiv_2009_12020.card_evenWeightSubmodule`,
  `Papers.arxiv_2009_12020.rank_evenWeightSubmodule`,
  `Papers.arxiv_2009_12020.conlonFerberGraph`.
- Lemma 2 (lines 65–70): `Papers.arxiv_2009_12020.conlonFerberGraph_cliqueFree`
  (with sharpness counterexamples `Papers.arxiv_2009_12020.not_conlonFerberGraph_cliqueFree_zero`
  and `Papers.arxiv_2009_12020.not_conlonFerberGraph_cliqueFree_three`).
- Lemma 3 (lines 72–77):
  `Papers.arxiv_2009_12020.card_indepSet_conlonFerberGraph_le`,
  `Papers.arxiv_2009_12020.natCard_indepSet_conlonFerberGraph_le`,
  `Papers.arxiv_2009_12020.exists_isLittleO_natCard_indepSet_conlonFerberGraph`.
-/

public section

open Asymptotics Filter Finset SimpleGraph

namespace Papers.arxiv_2009_12020

/-! ### 1. Even Hamming weight subspace $V \subset \mathbb{F}_2^t$ -/

private lemma zmod_two_eq_ite (x : ZMod 2) : x = if x ≠ 0 then 1 else 0 := by
  fin_cases x <;> rfl

private lemma zmod_two_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod_two_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h
  decide

private lemma zmod_two_ne_one_iff (x : ZMod 2) : x ≠ 1 ↔ x = 0 := by
  revert x
  decide

private lemma zmod_two_natCast_eq_zero_iff_even (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma sum_eq_natCast_hammingNorm {t : ℕ} (v : Fin t → ZMod 2) :
    ∑ i : Fin t, v i = (hammingNorm v : ZMod 2) := by
  have hite : (∑ i : Fin t, v i) = ∑ i : Fin t, if v i ≠ 0 then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ zmod_two_eq_ite (v i)
  rw [hite, Finset.sum_boole, hammingNorm]

private lemma even_hammingNorm_iff_sum_eq_zero {t : ℕ} {v : Fin t → ZMod 2} :
    Even (hammingNorm v) ↔ ∑ i : Fin t, v i = 0 := by
  rw [sum_eq_natCast_hammingNorm, zmod_two_natCast_eq_zero_iff_even]

/-- The $\mathbb{F}_2$-linear subspace of `Fin t → ZMod 2` consisting of vectors of even Hamming
weight. -/
def evenWeightSubmodule (t : ℕ) : Submodule (ZMod 2) (Fin t → ZMod 2) where
  carrier := {v : Fin t → ZMod 2 | Even (hammingNorm v)}
  add_mem' {u w} hu hw := by
    rw [Set.mem_ofPred_eq, even_hammingNorm_iff_sum_eq_zero]
    simp only [Pi.add_apply, Finset.sum_add_distrib,
      even_hammingNorm_iff_sum_eq_zero.mp hu, even_hammingNorm_iff_sum_eq_zero.mp hw, add_zero]
  zero_mem' := by
    simp [hammingNorm_zero]
  smul_mem' c {u} hu := by
    rw [Set.mem_ofPred_eq, even_hammingNorm_iff_sum_eq_zero]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      even_hammingNorm_iff_sum_eq_zero.mp hu, mul_zero]

/-- Membership in `Papers.arxiv_2009_12020.evenWeightSubmodule` is decidable. -/
instance instDecidablePredMemEvenWeightSubmodule (t : ℕ) :
    DecidablePred (· ∈ evenWeightSubmodule t) :=
  fun v ↦ inferInstanceAs (Decidable (Even (hammingNorm v)))

/-- Definitional expansion of the underlying set of
`Papers.arxiv_2009_12020.evenWeightSubmodule`. -/
theorem evenWeightSubmodule_def (t : ℕ) :
    (evenWeightSubmodule t : Set (Fin t → ZMod 2)) =
      {v : Fin t → ZMod 2 | Even (hammingNorm v)} := by
  ext v
  rfl

@[simp, grind =]
theorem mem_evenWeightSubmodule_iff {t : ℕ} {v : Fin t → ZMod 2} :
    v ∈ evenWeightSubmodule t ↔ Even (hammingNorm v) :=
  Iff.rfl

/-- A binary vector of length `t` has even Hamming weight if and only if the sum of its coordinates
over `ZMod 2` is zero. -/
theorem mem_evenWeightSubmodule_iff_sum_eq_zero {t : ℕ} {v : Fin t → ZMod 2} :
    v ∈ evenWeightSubmodule t ↔ ∑ i : Fin t, v i = 0 :=
  even_hammingNorm_iff_sum_eq_zero

/-- A binary vector of length `t` has even Hamming weight if and only if its scalar product with
itself over `ZMod 2` is zero. -/
theorem mem_evenWeightSubmodule_iff_dotProduct_self_eq_zero {t : ℕ} {v : Fin t → ZMod 2} :
    v ∈ evenWeightSubmodule t ↔ dotProduct v v = 0 := by
  rw [mem_evenWeightSubmodule_iff_sum_eq_zero]
  have hsq : dotProduct v v = ∑ i : Fin t, v i :=
    Finset.sum_congr rfl fun i _ ↦ zmod_two_mul_self (v i)
  rw [hsq]

private def evenWeightSuccLinearEquiv (k : ℕ) :
    (Fin k → ZMod 2) ≃ₗ[ZMod 2] evenWeightSubmodule (k + 1) where
  toFun u :=
    ⟨Fin.snoc u (∑ j : Fin k, u j), by
      rw [mem_evenWeightSubmodule_iff_sum_eq_zero, Fin.sum_univ_castSucc]
      simp [zmod_two_add_self]⟩
  map_add' u w := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Finset.sum_add_distrib]
  map_smul' c u := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Finset.mul_sum]
  invFun v := Fin.init v.1
  left_inv u := by simp
  right_inv v := by
    ext i
    have hv : (∑ j : Fin k, Fin.init v.1 j) + v.1 (Fin.last k) = 0 := by
      have h0 := mem_evenWeightSubmodule_iff_sum_eq_zero.mp v.2
      rwa [Fin.sum_univ_castSucc] at h0
    have hlast : (∑ j : Fin k, Fin.init v.1 j) = v.1 (Fin.last k) :=
      zmod_two_eq_of_add_eq_zero hv
    simp [hlast]

/-- For every positive integer `t`, the even Hamming weight subspace of `Fin t → ZMod 2` has
cardinality `2 ^ (t - 1)`. -/
theorem card_evenWeightSubmodule {t : ℕ} (ht : 0 < t) :
    Fintype.card (evenWeightSubmodule t) = 2 ^ (t - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [Nat.succ_sub_one, Fintype.card_congr (evenWeightSuccLinearEquiv k).symm.toEquiv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- For every positive integer `t`, the even Hamming weight subspace of `Fin t → ZMod 2` has
`ZMod 2`-dimension `t - 1`. -/
theorem rank_evenWeightSubmodule {t : ℕ} (ht : 0 < t) :
    Module.rank (ZMod 2) (evenWeightSubmodule t) = ((t - 1 : ℕ) : Cardinal) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.succ_sub_one, ← (evenWeightSuccLinearEquiv k).rank_eq, rank_fun', Fintype.card_fin]

/-! ### 2. The Conlon–Ferber graph $G_0$ -/

/-- The Conlon–Ferber graph $G_0$ on the even Hamming weight subspace `evenWeightSubmodule t`,
where two vectors are adjacent if and only if their scalar product over `ZMod 2` equals `1`. -/
def conlonFerberGraph (t : ℕ) : SimpleGraph (evenWeightSubmodule t) where
  Adj u v := dotProduct u.1 v.1 = 1
  symm := ⟨fun _ _ h ↦ by rwa [dotProduct_comm]⟩
  loopless := ⟨fun u h ↦
    zero_ne_one ((mem_evenWeightSubmodule_iff_dotProduct_self_eq_zero.mp u.2).symm.trans h)⟩

/-- Adjacency in `Papers.arxiv_2009_12020.conlonFerberGraph` is decidable. -/
instance instDecidableRelConlonFerberGraphAdj (t : ℕ) :
    DecidableRel (conlonFerberGraph t).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dotProduct u.1 v.1 = 1))

/-- Definitional expansion of adjacency in `Papers.arxiv_2009_12020.conlonFerberGraph`. -/
theorem conlonFerberGraph_def (t : ℕ) (u v : evenWeightSubmodule t) :
    (conlonFerberGraph t).Adj u v ↔ dotProduct u.1 v.1 = 1 :=
  Iff.rfl

@[simp, grind =]
theorem conlonFerberGraph_adj {t : ℕ} {u v : evenWeightSubmodule t} :
    (conlonFerberGraph t).Adj u v ↔ dotProduct u.1 v.1 = 1 :=
  Iff.rfl

/-- Two even-weight vectors in `evenWeightSubmodule t` are non-adjacent in
`Papers.arxiv_2009_12020.conlonFerberGraph` if and only if their scalar product over `ZMod 2` is
zero. -/
theorem not_conlonFerberGraph_adj_iff {t : ℕ} {u v : evenWeightSubmodule t} :
    ¬ (conlonFerberGraph t).Adj u v ↔ dotProduct u.1 v.1 = 0 :=
  conlonFerberGraph_adj.not.trans (zmod_two_ne_one_iff _)

/-! ### 3. Oddtown clique-freeness and hypothesis sharpness -/

/-- For every positive even integer `t`, the Conlon–Ferber graph `conlonFerberGraph t` contains no
clique of order `t`. -/
theorem conlonFerberGraph_cliqueFree {t : ℕ} (ht_pos : 0 < t) (ht_even : Even t) :
    (conlonFerberGraph t).CliqueFree t := by
  intro S hS
  have hS_clique : (conlonFerberGraph t).IsClique (S : Set (evenWeightSubmodule t)) := hS.isClique
  have hS_card : #S = t := hS.card_eq
  let linComb : (S → ZMod 2) → evenWeightSubmodule t :=
    fun c ↦ ∑ x : S, c x • (x : evenWeightSubmodule t)
  have hzero : ∀ c : S → ZMod 2, linComb c = 0 → c = 0 := by
    intro c hc
    by_contra hc_ne
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hc_ne
    let I : Finset S := Finset.univ.filter fun x : S ↦ c x ≠ 0
    have hx₀_mem : x₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
    have hsum_I : ∑ x ∈ I, x.1.1 = 0 := by
      have hval : ∑ x : S, c x • x.1.1 = 0 := by
        have hsub := congr_arg (evenWeightSubmodule t).subtype hc
        simpa [linComb, map_sum] using hsub
      rw [← hval, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx : c x = if c x ≠ 0 then 1 else 0 := zmod_two_eq_ite (c x)
      split_ifs with hcx
      · have hc1 : c x = 1 := by simpa [hcx] using hx
        simp [hc1]
      · push Not at hcx
        simp [hcx]
    have hdot_x₀ : (∑ x ∈ I, dotProduct x.1.1 x₀.1.1) = 0 := by
      rw [← sum_dotProduct, hsum_I, zero_dotProduct]
    have hcard_pred_even : Even (#I - 1) := by
      rw [← Finset.sum_erase_add _ _ hx₀_mem] at hdot_x₀
      have hself : dotProduct x₀.1.1 x₀.1.1 = 0 :=
        mem_evenWeightSubmodule_iff_dotProduct_self_eq_zero.mp x₀.1.2
      have herase : ∑ x ∈ I.erase x₀, dotProduct x.1.1 x₀.1.1 = ((#(I.erase x₀) : ℕ) : ZMod 2) := by
        trans ∑ _x ∈ I.erase x₀, (1 : ZMod 2)
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : (x : evenWeightSubmodule t) ≠ x₀ :=
            Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hx)
          exact conlonFerberGraph_adj.mp (hS_clique x.2 x₀.2 hne)
        · simp
      rw [hself, add_zero, herase, Finset.card_erase_of_mem hx₀_mem,
        zmod_two_natCast_eq_zero_iff_even] at hdot_x₀
      exact hdot_x₀
    have hI_pos : 1 ≤ #I := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
    have hnot_even_I : ¬ Even #I := by
      rintro ⟨r, hr⟩
      rcases hcard_pred_even with ⟨m, hm⟩
      omega
    have hI_ne_univ : I ≠ Finset.univ := by
      intro hI_univ
      have hcard_eq : #I = t := by
        rw [hI_univ, Finset.card_univ, Fintype.card_coe, hS_card]
      rw [hcard_eq] at hnot_even_I
      exact hnot_even_I ht_even
    have hex_out : ∃ y : S, y ∉ I := by
      by_contra hall
      push Not at hall
      exact hI_ne_univ (Finset.eq_univ_of_forall hall)
    obtain ⟨y, hy⟩ := hex_out
    have hdot_y : (∑ x ∈ I, dotProduct x.1.1 y.1.1) = 0 := by
      rw [← sum_dotProduct, hsum_I, zero_dotProduct]
    have heven_I : Even #I := by
      have hall1 : ∑ x ∈ I, dotProduct x.1.1 y.1.1 = (#I : ZMod 2) := by
        trans ∑ _x ∈ I, (1 : ZMod 2)
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
          exact conlonFerberGraph_adj.mp (hS_clique x.2 y.2 (Subtype.coe_ne_coe.mpr hxy))
        · simp
      rw [hall1, zmod_two_natCast_eq_zero_iff_even] at hdot_y
      exact hdot_y
    exact hnot_even_I heven_I
  have hinj : Function.Injective linComb := by
    intro c₁ c₂ h12
    have hsub : linComb (c₁ - c₂) = 0 := by
      have hdiff : linComb (c₁ - c₂) = linComb c₁ - linComb c₂ := by
        simp only [linComb, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [hdiff, h12, sub_self]
    exact sub_eq_zero.mp (hzero (c₁ - c₂) hsub)
  have hcard_le : Fintype.card (S → ZMod 2) ≤ Fintype.card (evenWeightSubmodule t) :=
    Fintype.card_le_of_injective linComb hinj
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hS_card,
    card_evenWeightSubmodule ht_pos] at hcard_le
  have hlt : 2 ^ (t - 1) < 2 ^ t :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- Sharpness of `0 < t` in `Papers.arxiv_2009_12020.conlonFerberGraph_cliqueFree`: at `t = 0`,
the empty vertex subset forms a `0`-clique in `conlonFerberGraph 0`. -/
theorem not_conlonFerberGraph_cliqueFree_zero : ¬ (conlonFerberGraph 0).CliqueFree 0 := by
  intro hcf
  exact hcf ∅ (by simp)

/-- Sharpness of `Even t` in `Papers.arxiv_2009_12020.conlonFerberGraph_cliqueFree`: at `t = 3`,
the three vectors of Hamming weight `2` form a triangle in `conlonFerberGraph 3`. -/
theorem not_conlonFerberGraph_cliqueFree_three : ¬ (conlonFerberGraph 3).CliqueFree 3 := by
  intro hcf
  let v₁ : evenWeightSubmodule 3 := ⟨![1, 1, 0], by decide⟩
  let v₂ : evenWeightSubmodule 3 := ⟨![1, 0, 1], by decide⟩
  let v₃ : evenWeightSubmodule 3 := ⟨![0, 1, 1], by decide⟩
  exact hcf {v₁, v₂, v₃} (by decide)

/-! ### 4. Upper bounds on independent sets of order at most $t$ -/

/-- Set-to-finset cardinality bridge for independent sets of order at most `t` in
`Papers.arxiv_2009_12020.conlonFerberGraph`. -/
theorem natCard_indepSet_conlonFerberGraph_eq_card_filter (t : ℕ) :
    Nat.card {I : Set (evenWeightSubmodule t) |
      (conlonFerberGraph t).IsIndepSet I ∧ I.ncard ≤ t} =
      #((Finset.univ : Finset (Finset (evenWeightSubmodule t))).filter
        fun I : Finset (evenWeightSubmodule t) ↦
          (conlonFerberGraph t).IsIndepSet (I : Set (evenWeightSubmodule t)) ∧ #I ≤ t) := by
  classical
  let S := (Finset.univ : Finset (Finset (evenWeightSubmodule t))).filter
    fun I : Finset (evenWeightSubmodule t) ↦
      (conlonFerberGraph t).IsIndepSet (I : Set (evenWeightSubmodule t)) ∧ #I ≤ t
  let e : {I : Set (evenWeightSubmodule t) |
      (conlonFerberGraph t).IsIndepSet I ∧ I.ncard ≤ t} ≃ {J // J ∈ S} :=
    { toFun := fun I ↦
        ⟨I.1.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Set.coe_toFinset]
          have hIt : I.1.ncard ≤ t := I.2.2
          have hncard : I.1.ncard = #I.1.toFinset := Set.ncard_eq_toFinset_card' I.1
          exact ⟨I.2.1, by omega⟩⟩⟩
      invFun := fun J ↦
        ⟨(J.1 : Set (evenWeightSubmodule t)), Set.mem_ofPred_eq.mpr (by
          have hJ := (Finset.mem_filter.mp J.2).2
          simpa only [Set.ncard_coe_finset] using hJ)⟩
      left_inv := fun I ↦ Subtype.ext (Set.coe_toFinset I.1)
      right_inv := fun J ↦ Subtype.ext (by ext x; simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

section IsotropicCounting

private lemma natCard_sigma_const {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    (M : ℕ) (hβ : ∀ a, Nat.card (β a) = M) :
    Nat.card (Σ a, β a) = Nat.card α * M := by
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  simp [hβ]

private lemma natCard_sigma_le {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    (M : ℕ) (hβ : ∀ a, Nat.card (β a) ≤ M) :
    Nat.card (Σ a, β a) ≤ Nat.card α * M := by
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  calc
    ∑ a : α, Nat.card (β a) ≤ ∑ _a : α, M := Finset.sum_le_sum fun a _ ↦ hβ a
    _ = Fintype.card α * M := by simp

private def dotToDual (t : ℕ) :
    (Fin t → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin t → ZMod 2) where
  toFun x :=
    { toFun := fun y ↦ dotProduct x y
      map_add' := fun y z ↦ dotProduct_add x y z
      map_smul' := fun c y ↦ by simp [dotProduct_smul] }
  map_add' x y := by
    refine LinearMap.ext fun z ↦ ?_
    simp [add_dotProduct]
  map_smul' c x := by
    refine LinearMap.ext fun z ↦ ?_
    simp [smul_dotProduct]

private lemma dotToDual_surjective (t : ℕ) : Function.Surjective (dotToDual t) := by
  intro φ
  refine ⟨fun i ↦ φ (Pi.single i 1), LinearMap.ext fun v ↦ ?_⟩
  have hv : v = ∑ i : Fin t, v i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Pi.single_apply]
  calc
    dotToDual t (fun i ↦ φ (Pi.single i 1)) v
      = ∑ i : Fin t, φ (Pi.single i 1) * v i := rfl
    _ = ∑ i : Fin t, φ (v i • Pi.single i 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
    _ = φ (∑ i : Fin t, v i • Pi.single i 1) := (map_sum φ _ _).symm
    _ = φ v := by rw [← hv]

private def dotRestrict (t : ℕ) (U : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    (Fin t → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) U :=
  U.dualRestrict.comp (dotToDual t)

private lemma dotRestrict_surjective (t : ℕ) (U : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    Function.Surjective (dotRestrict t U) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Subspace.dualRestrict_surjective (W := U)).comp (dotToDual_surjective t)

private def dotPerp (t : ℕ) (U : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    Submodule (ZMod 2) (Fin t → ZMod 2) :=
  LinearMap.ker (dotRestrict t U)

private lemma mem_dotPerp_iff {t : ℕ} {U : Submodule (ZMod 2) (Fin t → ZMod 2)}
    {x : Fin t → ZMod 2} :
    x ∈ dotPerp t U ↔ ∀ u ∈ U, dotProduct x u = 0 := by
  rw [dotPerp, LinearMap.mem_ker]
  constructor
  · intro hx u hu
    exact DFunLike.congr_fun hx ⟨u, hu⟩
  · intro hx
    ext ⟨u, hu⟩
    exact hx u hu

private lemma finrank_add_finrank_dotPerp (t : ℕ) (U : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) (dotPerp t U) = t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := LinearMap.finrank_range_add_finrank_ker (dotRestrict t U)
  have hrange : LinearMap.range (dotRestrict t U) = ⊤ :=
    LinearMap.range_eq_top.mpr (dotRestrict_surjective t U)
  rw [hrange, finrank_top] at h
  have hdual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) U) = Module.finrank (ZMod 2) U :=
    Subspace.dual_finrank_eq
  rw [hdual, Module.finrank_fin_fun] at h
  exact h

private lemma natCard_dotPerp (t : ℕ) (U : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    Nat.card (dotPerp t U) = 2 ^ (t - Module.finrank (ZMod 2) U) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdim := finrank_add_finrank_dotPerp t U
  have hfin : Module.finrank (ZMod 2) (dotPerp t U) = t - Module.finrank (ZMod 2) U := by omega
  classical
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hfin]

private def IsTotallyIsotropic {t : ℕ} (W : Submodule (ZMod 2) (Fin t → ZMod 2)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, dotProduct x y = 0

private lemma two_mul_finrank_le_of_isTotallyIsotropic {t : ℕ}
    {W : Submodule (ZMod 2) (Fin t → ZMod 2)} (hW : IsTotallyIsotropic W) :
    2 * Module.finrank (ZMod 2) W ≤ t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : W ≤ dotPerp t W := fun x hx ↦ mem_dotPerp_iff.mpr (hW x hx)
  have hmono : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (dotPerp t W) :=
    Submodule.finrank_mono hle
  have hsum := finrank_add_finrank_dotPerp t W
  omega

private def IsIsotropicFrame {t d : ℕ} (w : Fin d → (Fin t → ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) w ∧ ∀ i j : Fin d, dotProduct (w i) (w j) = 0

private lemma natCard_isotropicFrame_le (t d : ℕ) :
    Nat.card {w : Fin d → (Fin t → ZMod 2) // IsIsotropicFrame w} ≤
      2 ^ (∑ j ∈ Finset.range d, (t - j)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction d with
  | zero =>
    have : Unique {w : Fin 0 → (Fin t → ZMod 2) // IsIsotropicFrame w} :=
      { default := ⟨0, linearIndependent_empty_type, fun i ↦ i.elim0⟩
        uniq := fun a ↦ Subtype.ext (Subsingleton.elim a.1 0) }
    exact Nat.card_unique.trans_le (by simp)
  | succ d ih =>
    let stepTarget := Σ w₀ : {w : Fin d → (Fin t → ZMod 2) // IsIsotropicFrame w},
      dotPerp t (Submodule.span (ZMod 2) (Set.range w₀.1))
    let f : {w : Fin (d + 1) → (Fin t → ZMod 2) // IsIsotropicFrame w} → stepTarget :=
      fun w ↦
        ⟨⟨Fin.init w.1,
          ⟨w.2.1.comp Fin.castSucc (Fin.castSucc_injective d),
            fun i j ↦ w.2.2 i.castSucc j.castSucc⟩⟩,
          ⟨w.1 (Fin.last d), mem_dotPerp_iff.mpr fun u hu ↦ by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
            · rintro _ ⟨i, rfl⟩
              exact w.2.2 (Fin.last d) i.castSucc
            · simp
            · intro x y _ _ hx hy
              rw [dotProduct_add, hx, hy, add_zero]
            · intro c x _ hx
              simp [dotProduct_smul, hx]⟩⟩
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ h12
      have hinit : Fin.init w₁.1 = Fin.init w₂.1 := congr_arg (fun z ↦ z.1.1) h12
      have hlast : w₁.1 (Fin.last d) = w₂.1 (Fin.last d) := by
        have h1 : (f w₁).2.1 = (f w₂).2.1 := by rw [h12]
        exact h1
      apply Subtype.ext
      rw [← Fin.snoc_init_self w₁.1, ← Fin.snoc_init_self w₂.1, hinit, hlast]
    have hcard_le :
        Nat.card {w : Fin (d + 1) → (Fin t → ZMod 2) // IsIsotropicFrame w} ≤
          Nat.card stepTarget :=
      Nat.card_le_card_of_injective f hf_inj
    have hsigma :
        Nat.card stepTarget =
          Nat.card {w : Fin d → (Fin t → ZMod 2) // IsIsotropicFrame w} * 2 ^ (t - d) := by
      refine natCard_sigma_const (2 ^ (t - d)) fun w₀ ↦ ?_
      rw [natCard_dotPerp, finrank_span_eq_card w₀.2.1, Fintype.card_fin]
    rw [hsigma] at hcard_le
    rw [Finset.sum_range_succ, pow_add]
    exact hcard_le.trans (Nat.mul_le_mul_right _ ih)

private lemma pow_pred_mul_le_prod_two_pow_sub (d : ℕ) :
    2 ^ (d * (d - 1)) ≤ ∏ i : Fin d, (2 ^ d - 2 ^ i.val) := by
  calc
    2 ^ (d * (d - 1))
      = 2 ^ ((d - 1) * d) := by rw [mul_comm]
    _ = (2 ^ (d - 1)) ^ d := pow_mul 2 (d - 1) d
    _ = ∏ _i : Fin d, 2 ^ (d - 1) := by simp
    _ ≤ ∏ i : Fin d, (2 ^ d - 2 ^ i.val) := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          have hi : i.val ≤ d - 1 := by omega
          have hpow_le : 2 ^ i.val ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) hi
          have hpow_d : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
            calc
              2 ^ d = 2 ^ ((d - 1) + 1) := by congr 1; omega
              _ = 2 ^ (d - 1) * 2 := pow_succ 2 (d - 1)
              _ = 2 ^ (d - 1) + 2 ^ (d - 1) := by omega
          omega

private lemma two_mul_sum_range_sub {t d : ℕ} (hd : d ≤ t) :
    2 * (∑ j ∈ Finset.range d, (t - j)) = 2 * d * t - d * (d - 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ t := by omega
    rw [Finset.sum_range_succ, mul_add, ih hk, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hle1 : (m + 1) * m ≤ 2 * (m + 1) * t := by nlinarith
      have hle2 : (m + 1 + 1) * (m + 1) ≤ 2 * (m + 1 + 1) * t := by nlinarith
      zify [hle1, hle2, hk]
      ring

private lemma pred_mul_le_sum_range_sub {t d : ℕ} (hd : 2 * d ≤ t) :
    d * (d - 1) ≤ ∑ j ∈ Finset.range d, (t - j) := by
  have htwo := two_mul_sum_range_sub (by omega : d ≤ t)
  have h3 : 3 * (d * (d - 1)) ≤ 2 * d * t := by
    cases d with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  omega

private lemma natCard_isotropicSubspace_le {t d : ℕ} (hd : 2 * d ≤ t) :
    Nat.card {W : Submodule (ZMod 2) (Fin t → ZMod 2) //
      IsTotallyIsotropic W ∧ Module.finrank (ZMod 2) W = d} ≤
      2 ^ ((∑ j ∈ Finset.range d, (t - j)) - d * (d - 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let SubType := {W : Submodule (ZMod 2) (Fin t → ZMod 2) //
    IsTotallyIsotropic W ∧ Module.finrank (ZMod 2) W = d}
  have : Finite (Submodule (ZMod 2) (Fin t → ZMod 2)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let PairType := Σ W : SubType, {s : Fin d → W.1 // LinearIndependent (ZMod 2) s}
  let g : PairType → {w : Fin d → (Fin t → ZMod 2) // IsIsotropicFrame w} :=
    fun p ↦
      ⟨fun i ↦ (p.2.1 i).1,
        ⟨p.2.2.map' p.1.1.subtype p.1.1.ker_subtype,
          fun i j ↦ p.1.2.1 (p.2.1 i).1 (p.2.1 i).2 (p.2.1 j).1 (p.2.1 j).2⟩⟩
  have hg_span : ∀ p : PairType, Submodule.span (ZMod 2) (Set.range (g p).1) = p.1.1 := by
    intro p
    have hle : Submodule.span (ZMod 2) (Set.range (g p).1) ≤ p.1.1 := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (p.2.1 i).2
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card (g p).2.1, Fintype.card_fin, p.1.2.2]
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ h12
    have hW : p₁.1 = p₂.1 := by
      apply Subtype.ext
      rw [← hg_span p₁, ← hg_span p₂, h12]
    rcases p₁ with ⟨W₁, s₁⟩
    rcases p₂ with ⟨W₂, s₂⟩
    dsimp at hW
    subst hW
    congr 1
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congr_fun (congr_arg Subtype.val h12) i
  have hpair_le :
      Nat.card PairType ≤ Nat.card {w : Fin d → (Fin t → ZMod 2) // IsIsotropicFrame w} :=
    Nat.card_le_card_of_injective g hg_inj
  have hpair_eq :
      Nat.card PairType = Nat.card SubType * ∏ i : Fin d, (2 ^ d - 2 ^ i.val) := by
    refine natCard_sigma_const (∏ i : Fin d, (2 ^ d - 2 ^ i.val)) fun W ↦ ?_
    have hdim : d ≤ Module.finrank (ZMod 2) W.1 := W.2.2.symm.le
    have hcard := card_linearIndependent (K := ZMod 2) (V := W.1) (k := d) hdim
    simpa [ZMod.card, W.2.2] using hcard
  have hmul_le :
      Nat.card SubType * 2 ^ (d * (d - 1)) ≤ 2 ^ (∑ j ∈ Finset.range d, (t - j)) := by
    calc
      Nat.card SubType * 2 ^ (d * (d - 1))
        ≤ Nat.card SubType * ∏ i : Fin d, (2 ^ d - 2 ^ i.val) :=
          Nat.mul_le_mul_left _ (pow_pred_mul_le_prod_two_pow_sub d)
      _ = Nat.card PairType := hpair_eq.symm
      _ ≤ Nat.card {w : Fin d → (Fin t → ZMod 2) // IsIsotropicFrame w} := hpair_le
      _ ≤ 2 ^ (∑ j ∈ Finset.range d, (t - j)) := natCard_isotropicFrame_le t d
  have hsub_le := pred_mul_le_sum_range_sub hd
  have hpow_split :
      2 ^ (∑ j ∈ Finset.range d, (t - j)) =
        2 ^ ((∑ j ∈ Finset.range d, (t - j)) - d * (d - 1)) * 2 ^ (d * (d - 1)) := by
    rw [← pow_add, Nat.sub_add_cancel hsub_le]
  rw [hpow_split] at hmul_le
  exact Nat.le_of_mul_le_mul_right hmul_le (by positivity)

private lemma exponent_isotropic_le {t d : ℕ} (hd : 2 * d ≤ t) :
    ((∑ j ∈ Finset.range d, (t - j)) - d * (d - 1)) + d * t ≤ (5 * t ^ 2 + 6 * t) / 8 := by
  let S := ∑ j ∈ Finset.range d, (t - j)
  have htwo_sum : 2 * S = 2 * d * t - d * (d - 1) :=
    two_mul_sum_range_sub (by omega)
  have hsub_le : d * (d - 1) ≤ S := pred_mul_le_sum_range_sub hd
  have hle1 : d * (d - 1) ≤ 2 * d * t := by
    cases d with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  have hd1 : (d = 0) ∨ (1 ≤ d) := by omega
  have height : 8 * ((S - d * (d - 1)) + d * t) ≤ 5 * t ^ 2 + 6 * t := by
    rcases hd1 with rfl | hd_pos
    · have hS0 : S = 0 := by simp [S]
      simp [hS0]
    · zify [hsub_le, hle1, hd_pos] at htwo_sum ⊢
      have hfac :
          (5 * (t : ℤ) ^ 2 + 6 * (t : ℤ)) -
            (16 * (d : ℤ) * (t : ℤ) - 12 * ((d : ℤ) * ((d : ℤ) - 1))) =
            ((t : ℤ) - 2 * (d : ℤ)) * (5 * (t : ℤ) - 6 * (d : ℤ) + 6) := by
        ring
      have hdZ : 2 * (d : ℤ) ≤ (t : ℤ) := by exact_mod_cast hd
      nlinarith
  change (S - d * (d - 1)) + d * t ≤ (5 * t ^ 2 + 6 * t) / 8
  omega

private lemma card_finset_card_le_bound {α : Type*} [Fintype α] (t : ℕ)
    (hpos : 1 ≤ Fintype.card α) :
    #((Finset.univ : Finset (Finset α)).filter fun J : Finset α ↦ #J ≤ t) ≤
      (t + 1) * (Fintype.card α) ^ t := by
  classical
  have hbi :
      ((Finset.univ : Finset (Finset α)).filter fun J : Finset α ↦ #J ≤ t) =
        (Finset.range (t + 1)).biUnion fun k ↦
          Finset.powersetCard k (Finset.univ : Finset α) := by
    ext J
    simp
  rw [hbi]
  calc
    #((Finset.range (t + 1)).biUnion fun k ↦
        Finset.powersetCard k (Finset.univ : Finset α))
      ≤ ∑ k ∈ Finset.range (t + 1),
          #(Finset.powersetCard k (Finset.univ : Finset α)) :=
        Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (t + 1), (Fintype.card α).choose k := by
          simp [Finset.card_powersetCard]
    _ ≤ ∑ _k ∈ Finset.range (t + 1), (Fintype.card α) ^ t := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc
            (Fintype.card α).choose k
              = (Fintype.card α).descFactorial k / k.factorial :=
                Nat.choose_eq_descFactorial_div_factorial _ _
            _ ≤ (Fintype.card α).descFactorial k := Nat.div_le_self _ _
            _ ≤ (Fintype.card α) ^ k := Nat.descFactorial_le_pow _ _
            _ ≤ (Fintype.card α) ^ t := Nat.pow_le_pow_right hpos hkt
    _ = (t + 1) * (Fintype.card α) ^ t := by simp

private lemma isTotallyIsotropic_span_indepSet {t : ℕ} {I : Finset (evenWeightSubmodule t)}
    (hI : (conlonFerberGraph t).IsIndepSet (I : Set (evenWeightSubmodule t))) :
    IsTotallyIsotropic
      (Submodule.span (ZMod 2) ((Subtype.val : evenWeightSubmodule t → (Fin t → ZMod 2)) ''
        (I : Set (evenWeightSubmodule t)))) := by
  intro x hx y hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, huI, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, hvI, rfl⟩
      by_cases huv : u = v
      · subst huv
        exact mem_evenWeightSubmodule_iff_dotProduct_self_eq_zero.mp u.2
      · exact not_conlonFerberGraph_adj_iff.mp (hI huI hvI huv)
    · simp
    · intro a b _ _ ha hb
      rw [dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha
      simp [dotProduct_smul, ha]
  · simp
  · intro a b _ _ ha hb
    rw [add_dotProduct, ha, hb, add_zero]
  · intro c a _ ha
    simp [smul_dotProduct, ha]

end IsotropicCounting

/-- Explicit non-asymptotic upper bound on the number of independent sets of order at most `t` in
`Papers.arxiv_2009_12020.conlonFerberGraph`: for every `t : ℕ`, there are at most
`(t + 1) ^ 2 * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)` such independent sets. -/
theorem card_indepSet_conlonFerberGraph_le (t : ℕ) :
    #((Finset.univ : Finset (Finset (evenWeightSubmodule t))).filter
      fun I : Finset (evenWeightSubmodule t) ↦
        (conlonFerberGraph t).IsIndepSet (I : Set (evenWeightSubmodule t)) ∧ #I ≤ t) ≤
      (t + 1) ^ 2 * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Submodule (ZMod 2) (Fin t → ZMod 2)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let Ind := (Finset.univ : Finset (Finset (evenWeightSubmodule t))).filter
    fun I : Finset (evenWeightSubmodule t) ↦
      (conlonFerberGraph t).IsIndepSet (I : Set (evenWeightSubmodule t)) ∧ #I ≤ t
  let spanOf : Finset (evenWeightSubmodule t) → Submodule (ZMod 2) (Fin t → ZMod 2) :=
    fun I ↦ Submodule.span (ZMod 2)
      ((Subtype.val : evenWeightSubmodule t → (Fin t → ZMod 2)) ''
        (I : Set (evenWeightSubmodule t)))
  let SubD (d : ℕ) := {W : Submodule (ZMod 2) (Fin t → ZMod 2) //
    IsTotallyIsotropic W ∧ Module.finrank (ZMod 2) W = d}
  let Container := Σ d : Fin (t / 2 + 1), Σ W : SubD d.val, {J : Finset W.1 // #J ≤ t}
  let encode : {I // I ∈ Ind} → Container := fun I ↦
    let hI := (Finset.mem_filter.mp I.2).2
    let hiso : IsTotallyIsotropic (spanOf I.1) := isTotallyIsotropic_span_indepSet hI.1
    let h2d : 2 * Module.finrank (ZMod 2) (spanOf I.1) ≤ t :=
      two_mul_finrank_le_of_isTotallyIsotropic hiso
    ⟨⟨Module.finrank (ZMod 2) (spanOf I.1), by omega⟩,
      ⟨spanOf I.1, hiso, rfl⟩,
      ⟨I.1.attach.map
        ⟨fun u ↦ (⟨u.1.1, Submodule.subset_span ⟨u.1, u.2, rfl⟩⟩ : spanOf I.1), by
          intro u₁ u₂ h
          have h' : u₁.1.1 = u₂.1.1 :=
            congr_arg (Subtype.val : spanOf I.1 → (Fin t → ZMod 2)) h
          exact Subtype.ext (Subtype.ext h')⟩,
        by simpa using hI.2⟩⟩
  have hencode_inj : Function.Injective encode := by
    have hmem_img : ∀ (I : {I // I ∈ Ind}) (u : evenWeightSubmodule t),
        u ∈ I.1 ↔
          u.1 ∈ ((Subtype.val : (encode I).2.1.1 → (Fin t → ZMod 2)) ''
            ((encode I).2.2.1 : Set (encode I).2.1.1)) := by
      intro I u
      constructor
      · intro hu
        refine ⟨⟨u.1, Submodule.subset_span ⟨u, hu, rfl⟩⟩, ?_, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)
      · rintro ⟨w, hw, hw_eq⟩
        obtain ⟨⟨u', hu'⟩, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
        have hu_eq : u' = u := Subtype.ext hw_eq
        exact hu_eq ▸ hu'
    intro I₁ I₂ h12
    apply Subtype.ext
    ext u
    rw [hmem_img I₁ u, hmem_img I₂ u, h12]
  have hInd_le : #Ind ≤ Nat.card Container := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective encode hencode_inj
  have hfib_le : ∀ (d : ℕ) (W : SubD d),
      Nat.card {J : Finset W.1 // #J ≤ t} ≤ (t + 1) * 2 ^ (d * t) := by
    intro d W
    classical
    let Target := (Finset.univ : Finset (Finset W.1)).filter fun J : Finset W.1 ↦ #J ≤ t
    have hcard_eq : Nat.card {J : Finset W.1 // #J ≤ t} = #Target := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun J ↦ ⟨J.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩⟩
          invFun := fun J ↦ ⟨J.1, (Finset.mem_filter.mp J.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hcardW : Fintype.card W.1 = 2 ^ d := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, W.2.2]
    rw [hcard_eq]
    calc
      #Target ≤ (t + 1) * (Fintype.card W.1) ^ t :=
        card_finset_card_le_bound t (by rw [hcardW]; exact Nat.one_le_two_pow)
      _ = (t + 1) * 2 ^ (d * t) := by rw [hcardW, ← pow_mul]
  have hd_le : ∀ d : Fin (t / 2 + 1),
      Nat.card (Σ W : SubD d.val, {J : Finset W.1 // #J ≤ t}) ≤
        (t + 1) * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) := by
    intro d
    have hd2 : 2 * d.val ≤ t := by omega
    calc
      Nat.card (Σ W : SubD d.val, {J : Finset W.1 // #J ≤ t})
        ≤ Nat.card (SubD d.val) * ((t + 1) * 2 ^ (d.val * t)) :=
          natCard_sigma_le _ (hfib_le d.val)
      _ ≤ 2 ^ ((∑ j ∈ Finset.range d.val, (t - j)) - d.val * (d.val - 1)) *
            ((t + 1) * 2 ^ (d.val * t)) :=
          Nat.mul_le_mul_right _ (natCard_isotropicSubspace_le hd2)
      _ = (t + 1) *
            2 ^ (((∑ j ∈ Finset.range d.val, (t - j)) - d.val * (d.val - 1)) + d.val * t) := by
          rw [pow_add]
          ring
      _ ≤ (t + 1) * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (exponent_isotropic_le hd2))
  calc
    #Ind ≤ Nat.card Container := hInd_le
    _ ≤ Nat.card (Fin (t / 2 + 1)) * ((t + 1) * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) :=
        natCard_sigma_le _ hd_le
    _ = (t / 2 + 1) * ((t + 1) * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) := by simp
    _ ≤ (t + 1) * ((t + 1) * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = (t + 1) ^ 2 * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) := by ring

/-- Explicit non-asymptotic upper bound on `Nat.card` of the family of independent sets of order at
most `t` in `Papers.arxiv_2009_12020.conlonFerberGraph`. -/
theorem natCard_indepSet_conlonFerberGraph_le (t : ℕ) :
    Nat.card {I : Set (evenWeightSubmodule t) |
      (conlonFerberGraph t).IsIndepSet I ∧ I.ncard ≤ t} ≤
      (t + 1) ^ 2 * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) := by
  rw [natCard_indepSet_conlonFerberGraph_eq_card_filter]
  exact card_indepSet_conlonFerberGraph_le t

/-- Asymptotic upper bound on independent sets of order at most `t` in
`Papers.arxiv_2009_12020.conlonFerberGraph`: there exists a function $g(t) = o(t^2)$ as
$t \to \infty$ such that `conlonFerberGraph t` has at most $2^{5 t^2 / 8 + g(t)}$ independent sets
of order at most `t` for every `t : ℕ`. -/
theorem exists_isLittleO_natCard_indepSet_conlonFerberGraph :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun t : ℕ ↦ (t : ℝ) ^ 2) ∧
      ∀ t : ℕ,
        (Nat.card {I : Set (evenWeightSubmodule t) |
          (conlonFerberGraph t).IsIndepSet I ∧ I.ncard ≤ t} : ℝ) ≤
          (2 : ℝ) ^ (5 * (t : ℝ) ^ 2 / 8 + g t) := by
  refine ⟨fun t : ℕ ↦ 11 * (t : ℝ) / 4, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨N, hN⟩ := exists_nat_ge (11 / (4 * c))
    rw [Filter.eventually_atTop]
    refine ⟨max N 1, fun t ht ↦ ?_⟩
    have htN : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_max_left N 1).trans ht
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hmul : (11 : ℝ) / 4 ≤ c * (t : ℝ) := by
      have hcN : 11 / 4 ≤ c * (N : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hN hc.le
        have h2 : c * (11 / (4 * c)) = 11 / 4 := by
          field_simp [hc.ne']
        linarith
      nlinarith
    have hnorm1 : ‖11 * (t : ℝ) / 4‖ = 11 * (t : ℝ) / 4 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm2 : ‖(t : ℝ) ^ 2‖ = (t : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm1, hnorm2]
    nlinarith
  · intro t
    have hcard_nat :
        Nat.card {I : Set (evenWeightSubmodule t) |
          (conlonFerberGraph t).IsIndepSet I ∧ I.ncard ≤ t} ≤
          2 ^ (2 * t + (5 * t ^ 2 + 6 * t) / 8) := by
      have ht_pow : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
      have hsq : (t + 1) ^ 2 ≤ 2 ^ (2 * t) := by
        calc
          (t + 1) ^ 2 ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left ht_pow 2
          _ = 2 ^ (2 * t) := by rw [← pow_mul, mul_comm]
      calc
        Nat.card {I : Set (evenWeightSubmodule t) |
          (conlonFerberGraph t).IsIndepSet I ∧ I.ncard ≤ t}
          ≤ (t + 1) ^ 2 * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) :=
            natCard_indepSet_conlonFerberGraph_le t
        _ ≤ 2 ^ (2 * t) * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) :=
            Nat.mul_le_mul_right _ hsq
        _ = 2 ^ (2 * t + (5 * t ^ 2 + 6 * t) / 8) := (pow_add 2 _ _).symm
    have hcast_le :
        (Nat.card {I : Set (evenWeightSubmodule t) |
          (conlonFerberGraph t).IsIndepSet I ∧ I.ncard ≤ t} : ℝ) ≤
          (2 : ℝ) ^ (2 * t + (5 * t ^ 2 + 6 * t) / 8 : ℕ) := by
      exact_mod_cast hcard_nat
    rw [← Real.rpow_natCast] at hcast_le
    refine hcast_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hdiv_nat : ((5 * t ^ 2 + 6 * t) / 8) * 8 ≤ 5 * t ^ 2 + 6 * t :=
      Nat.div_mul_le_self _ _
    have hdiv_real : (((5 * t ^ 2 + 6 * t) / 8 : ℕ) : ℝ) * 8 ≤ 5 * (t : ℝ) ^ 2 + 6 * (t : ℝ) := by
      exact_mod_cast hdiv_nat
    push_cast
    linarith

/-! ### 5. Concrete $t = 4$ benchmark witnesses -/

/-- At `t = 4`, the even Hamming weight subspace has exact cardinality `8`. -/
theorem card_evenWeightSubmodule_four : Fintype.card (evenWeightSubmodule 4) = 8 := by
  simpa using card_evenWeightSubmodule (by decide : 0 < 4)

/-- At `t = 4`, `conlonFerberGraph 4` is `4`-clique-free. -/
theorem conlonFerberGraph_four_cliqueFree : (conlonFerberGraph 4).CliqueFree 4 :=
  conlonFerberGraph_cliqueFree (by decide) (by decide)

/-- At `t = 4`, `conlonFerberGraph 4` has at least one edge (for instance between
`(1, 1, 0, 0)` and `(0, 1, 1, 0)`). -/
theorem exists_adj_conlonFerberGraph_four :
    ∃ u v : evenWeightSubmodule 4, (conlonFerberGraph 4).Adj u v :=
  ⟨⟨![1, 1, 0, 0], by decide⟩, ⟨![0, 1, 1, 0], by decide⟩, by decide⟩

/-- At `t = 4`, `conlonFerberGraph 4` admits an independent set of size `4` (namely the totally
isotropic subspace spanned by `(1, 1, 0, 0)` and `(0, 0, 1, 1)`). -/
theorem exists_isIndepSet_card_four_conlonFerberGraph_four :
    ∃ I : Finset (evenWeightSubmodule 4),
      (conlonFerberGraph 4).IsIndepSet (I : Set (evenWeightSubmodule 4)) ∧ #I = 4 := by
  let v₀ : evenWeightSubmodule 4 := ⟨![0, 0, 0, 0], by decide⟩
  let v₁ : evenWeightSubmodule 4 := ⟨![1, 1, 0, 0], by decide⟩
  let v₂ : evenWeightSubmodule 4 := ⟨![0, 0, 1, 1], by decide⟩
  let v₃ : evenWeightSubmodule 4 := ⟨![1, 1, 1, 1], by decide⟩
  exact ⟨{v₀, v₁, v₂, v₃}, by decide⟩

end Papers.arxiv_2009_12020
end
