module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean T. Vittadello, Michael P. H. Stumpf,
   "Model comparison via simplicial complexes and persistent homology", arXiv:2012.13039,
   https://arxiv.org/abs/2012.13039, DOI: https://doi.org/10.1098/rsos.211361. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Filter
public import Papers.arxiv_2012_13039.FlatFiltration

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Persistent Homology Theorems for Induced Flat Filtrations

Formalization of Section 2.3 of `arXiv:2012.13039` under standard Lean axioms on canonical
`PreAbstractSimplicialComplex` carriers and `FlatFiltration` induced filtrations.

## Main declarations
- Multiplicity one (`prop:Multiplicity`): `FlatFiltration.mem_persistenceIntervalsDim_dim_unique`,
  `FlatFiltration.distinct_left_endpoints_persistenceIntervalsDim`,
  `FlatFiltration.distinct_left_endpoints_persistenceIntervals`,
  `FlatFiltration.distinct_finite_right_endpoints_persistenceIntervals`,
  `FlatFiltration.disjoint_left_right_endpoints_persistenceIntervals`,
  `FlatFiltration.count_persistenceIntervals_le_one`,
  `FlatFiltration.count_persistenceIntervals_eq_one_of_mem`,
  `FlatFiltration.nodup_persistenceIntervals`, `FlatFiltration.nodup_persistenceIntervalsDim`.
- Uniqueness (`theorem:Bijection`, `corollary:Bijection`):
  `FlatFiltration.persistenceIntervals_eq_iff_forall_dim`,
  `FlatFiltration.eq_iff_persistenceIntervalsDim_eq`,
  `FlatFiltration.eq_iff_persistenceIntervals_eq`.
- Submodel comparison: `FlatFiltration.survivalDiff_le_of_submodel`,
  `FlatFiltration.submodel_persistenceIntervalsDim_death_le`,
  `FlatFiltration.submodel_persistenceIntervalsDim_infinite`,
  `FlatFiltration.submodel_persistenceIntervalsDim_finite_eq_of_sublevel_eq`.
- Filtration invariance (`prop:FlatFiltBarcodes`):
  `FlatFiltration.card_infinite_persistenceIntervalsDim_eq_finrank_homology`,
  `FlatFiltration.card_finite_persistenceIntervalsDim_eq_finrank_boundaries`,
  `FlatFiltration.card_persistenceIntervalsDim_eq_finrank_cycles`,
  `FlatFiltration.card_persistenceIntervalsDim_eq_of_flatFiltration`,
  `FlatFiltration.card_finite_persistenceIntervalsDim_eq_of_flatFiltration`,
  `FlatFiltration.card_infinite_persistenceIntervalsDim_eq_of_flatFiltration`.
- Extensions (`prop:Extension`): `FlatFiltration.IsExtension`, `FlatFiltration.exists_extension`,
  `FlatFiltration.persistenceIntervalsDim_eq_of_isExtension`,
  `FlatFiltration.persistenceIntervals_eq_of_isExtension`, `proposition_extension`,
  `proposition_extension_skeleton`.

## Source correspondence
- , , ,
  Submodel Proposition, , , and
  higher-skeleton extension remark (`arXiv:2012.13039` §2.3).

## Formalization Notes
In the unlabelled Submodel Proposition of `arXiv:2012.13039` §2.3, for a submodel $K \subseteq L$
the claim that all finite intervals of $\mathcal{P}_k(K)$ lie in $\mathcal{P}_k(L)$ does not hold
in general when $L \setminus K$ adds a killing $(k + 1)$-simplex at an earlier index $b' < b$.
`FlatFiltration.submodel_persistenceIntervalsDim_death_le` establishes the sharp repaired bound
$a < b' \le b$, `FlatFiltration.submodel_persistenceIntervalsDim_infinite` proves the infinite
case as stated, and `FlatFiltration.submodel_persistenceIntervalsDim_finite_eq_of_sublevel_eq`
gives the sublevel condition preserving $(a, b)$ unchanged. See `README.md#formalization-notes`
for the explicit 3-vertex counterexample.
-/

public section

universe u

namespace Papers.arxiv_2012_13039

open CategoryTheory PreAbstractSimplicialComplex

namespace FlatFiltration

private lemma persistentBetti_eq_finrank_range {V : Type u} {R : PreAbstractSimplicialComplex V}
    (w : FlatFiltration R) {K : PreAbstractSimplicialComplex V} (hKR : K ≤ R)
    (k i j : ℕ) (hij : i ≤ j) :
    w.persistentBetti hKR k i j hij = Module.finrank (ZMod 2) (LinearMap.range
      (((zmodTwoHomologyFunctor V k).map (homOfLE (w.inducedSublevel_mono hKR hij))).hom)) := by
  have := w.persistentBetti_add_finrank_ambientBoundaries hKR k i j hij
  have := finrank_range_zmodTwoHomologyMap w.finite_faces (w.inducedSublevel_mono hKR hij)
    (w.inducedSublevel_le hKR i) (w.inducedSublevel_le hKR j) k; omega

private lemma persistentBetti_eq_of_sublevel_eq {V : Type u}
    {R₁ R₂ : PreAbstractSimplicialComplex V} {w₁ : FlatFiltration R₁} {w₂ : FlatFiltration R₂}
    {K₁ K₂ : PreAbstractSimplicialComplex V} (h₁ : K₁ ≤ R₁) (h₂ : K₂ ≤ R₂) (k : ℕ)
    {i₁ i₂ j₁ j₂ : ℕ} (hij₁ : i₁ ≤ j₁) (hij₂ : i₂ ≤ j₂)
    (hi : w₁.inducedSublevel h₁ i₁ = w₂.inducedSublevel h₂ i₂)
    (hj : w₁.inducedSublevel h₁ j₁ = w₂.inducedSublevel h₂ j₂) :
    w₁.persistentBetti h₁ k i₁ j₁ hij₁ = w₂.persistentBetti h₂ k i₂ j₂ hij₂ := by
  rw [persistentBetti_eq_finrank_range w₁ h₁ k i₁ j₁ hij₁,
    persistentBetti_eq_finrank_range w₂ h₂ k i₂ j₂ hij₂]
  have hcongr : ∀ {A₁ A₂ B₁ B₂ : PreAbstractSimplicialComplex V} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (hAB₁ : A₁ ≤ B₁) (hAB₂ : A₂ ≤ B₂),
      Module.finrank (ZMod 2)
          (LinearMap.range (((zmodTwoHomologyFunctor V k).map (homOfLE hAB₁)).hom)) =
        Module.finrank (ZMod 2)
          (LinearMap.range (((zmodTwoHomologyFunctor V k).map (homOfLE hAB₂)).hom)) := by
    rintro _ _ _ _ rfl rfl _ _; rfl
  exact hcongr hi hj _ _

/-! ### 1. Multiplicity one and uniqueness of endpoints (`prop:Multiplicity`) -/

section MultiplicityOne
variable {V : Type u} {R : PreAbstractSimplicialComplex V} (w : FlatFiltration R)
variable {L : PreAbstractSimplicialComplex V} (hLR : L ≤ R)

private lemma eq_of_sum_le_one {s : Finset ℕ} {f : ℕ → ℕ} (hsum : ∑ x ∈ s, f x ≤ 1)
    {x₁ x₂ : ℕ} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (h1 : f x₁ = 1) (h2 : f x₂ = 1) : x₁ = x₂ := by
  by_contra hne
  have hsub : ({x₁, x₂} : Finset ℕ) ⊆ s := fun y hy ↦
    (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hx₁) fun h ↦ (Finset.mem_singleton.mp h) ▸ hx₂
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  rw [Finset.sum_pair hne, h1, h2] at hle; omega

/-- A left endpoint `a` uniquely determines the homological degree `k` in `P_k(L)`. -/
theorem mem_persistenceIntervalsDim_dim_unique {a : ℕ} {b b' : WithTop ℕ} {k j : ℕ}
    (h1 : (a, b) ∈ w.persistenceIntervalsDim hLR k)
    (h2 : (a, b') ∈ w.persistenceIntervalsDim hLR j) : k = j := by
  have hb := w.mem_persistenceIntervalsDim_bounds hLR h1; dsimp only at hb
  have hc1 := ((w.exists_mem_persistenceIntervalsDim_left_iff hLR hb.1 hb.2.1).mp ⟨b, h1⟩).2.1
  have hc2 := ((w.exists_mem_persistenceIntervalsDim_left_iff hLR hb.1 hb.2.1).mp ⟨b', h2⟩).2.1
  omega

/-- No two distinct intervals in `P_k(L)` share the same left endpoint. -/
theorem distinct_left_endpoints_persistenceIntervalsDim {k a : ℕ} {b₁ b₂ : WithTop ℕ}
    (h1 : (a, b₁) ∈ w.persistenceIntervalsDim hLR k)
    (h2 : (a, b₂) ∈ w.persistenceIntervalsDim hLR k) : b₁ = b₂ := by
  have hb := w.mem_persistenceIntervalsDim_bounds hLR h1; dsimp only at hb
  let f : ℕ → ℕ := fun b ↦ if h : a < b then w.finiteIntervalMult hLR k a b hb.1 h else 0
  have hsum_le : (∑ b ∈ Finset.Ioc a w.numSimplices, f b) +
      w.infiniteIntervalMult hLR k a hb.1 hb.2.1 ≤ 1 :=
    (w.sum_finiteIntervalMult_add_infiniteIntervalMult hLR k a hb.1 hb.2.1).trans_le
      (w.survivalDiff_le_one hLR k a a hb.1 le_rfl)
  have hnot_both : ∀ m : ℕ, (a, (⊤ : WithTop ℕ)) ∈ w.persistenceIntervalsDim hLR k →
      (a, (m : WithTop ℕ)) ∈ w.persistenceIntervalsDim hLR k → False := fun m ht hm ↦ by
    obtain ⟨_, _, hinf⟩ := (w.mem_persistenceIntervalsDim_top_iff hLR).mp ht
    obtain ⟨_, ham, hmN, hfm⟩ := (w.mem_persistenceIntervalsDim_coe_iff hLR).mp hm
    have := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ioc.mpr ⟨ham, hmN⟩)
    have : f m = 1 := by simp only [f, dite_eq_left ham, hfm]
    omega
  induction b₁ using WithTop.recTopCoe with
  | top => induction b₂ using WithTop.recTopCoe with
    | top => rfl
    | coe b₂ => exact (hnot_both b₂ h1 h2).elim
  | coe b₁ => induction b₂ using WithTop.recTopCoe with
    | top => exact (hnot_both b₁ h2 h1).elim
    | coe b₂ =>
      obtain ⟨_, hab₁, hb₁N, hf₁⟩ := (w.mem_persistenceIntervalsDim_coe_iff hLR).mp h1
      obtain ⟨_, hab₂, hb₂N, hf₂⟩ := (w.mem_persistenceIntervalsDim_coe_iff hLR).mp h2
      exact congrArg WithTop.some <| eq_of_sum_le_one (by omega : ∑ b ∈ Finset.Ioc a _, f b ≤ 1)
        (Finset.mem_Ioc.mpr ⟨hab₁, hb₁N⟩) (Finset.mem_Ioc.mpr ⟨hab₂, hb₂N⟩)
        (by simp only [f, dite_eq_left hab₁, hf₁]) (by simp only [f, dite_eq_left hab₂, hf₂])

/-- No two distinct intervals in `P(L)` share the same left endpoint. -/
theorem distinct_left_endpoints_persistenceIntervals {a : ℕ} {b₁ b₂ : WithTop ℕ}
    (h1 : (a, b₁) ∈ w.persistenceIntervals hLR)
    (h2 : (a, b₂) ∈ w.persistenceIntervals hLR) : b₁ = b₂ := by
  obtain ⟨k₁, hk₁⟩ := (w.mem_persistenceIntervals_iff hLR).mp h1
  obtain ⟨k₂, hk₂⟩ := (w.mem_persistenceIntervals_iff hLR).mp h2
  obtain rfl := w.mem_persistenceIntervalsDim_dim_unique hLR hk₁ hk₂
  exact w.distinct_left_endpoints_persistenceIntervalsDim hLR hk₁ hk₂

/-- No two distinct intervals in `P_k(L)` share the same finite right endpoint. -/
theorem distinct_finite_right_endpoints_persistenceIntervalsDim {k a₁ a₂ b : ℕ}
    (h1 : (a₁, (b : WithTop ℕ)) ∈ w.persistenceIntervalsDim hLR k)
    (h2 : (a₂, (b : WithTop ℕ)) ∈ w.persistenceIntervalsDim hLR k) : a₁ = a₂ := by
  obtain ⟨ha₁, hab₁, hbN, hf₁⟩ := (w.mem_persistenceIntervalsDim_coe_iff hLR).mp h1
  obtain ⟨ha₂, hab₂, _, hf₂⟩ := (w.mem_persistenceIntervalsDim_coe_iff hLR).mp h2
  have hdeath : w.persistentBetti hLR k (b - 1) (b - 1) le_rfl -
      w.persistentBetti hLR k (b - 1) b (Nat.sub_le b 1) ≤ 1 := by
    classical rw [w.deathStep_eq_ite hLR k b (by omega) hbN]; split_ifs <;> omega
  exact eq_of_sum_le_one ((w.sum_finiteIntervalMult_left hLR k b).trans_le hdeath)
    (Finset.mem_Ico.mpr ⟨ha₁, hab₁⟩) (Finset.mem_Ico.mpr ⟨ha₂, hab₂⟩)
    (by rw [dite_eq_left (⟨ha₁, hab₁⟩ : 1 ≤ a₁ ∧ a₁ < b), hf₁])
    (by rw [dite_eq_left (⟨ha₂, hab₂⟩ : 1 ≤ a₂ ∧ a₂ < b), hf₂])

/-- No two distinct intervals in `P(L)` share the same finite right endpoint. -/
theorem distinct_finite_right_endpoints_persistenceIntervals {a₁ a₂ b : ℕ}
    (h1 : (a₁, (b : WithTop ℕ)) ∈ w.persistenceIntervals hLR)
    (h2 : (a₂, (b : WithTop ℕ)) ∈ w.persistenceIntervals hLR) : a₁ = a₂ := by
  obtain ⟨k₁, hk₁⟩ := (w.mem_persistenceIntervals_iff hLR).mp h1
  obtain ⟨k₂, hk₂⟩ := (w.mem_persistenceIntervals_iff hLR).mp h2
  obtain ⟨ha₁, hab₁, hbN, _⟩ := (w.mem_persistenceIntervalsDim_coe_iff hLR).mp hk₁
  have hc1 := ((w.exists_mem_persistenceIntervalsDim_right_iff hLR (by omega) hbN).mp ⟨a₁, hk₁⟩).2.1
  have hc2 := ((w.exists_mem_persistenceIntervalsDim_right_iff hLR (by omega) hbN).mp ⟨a₂, hk₂⟩).2.1
  obtain rfl : k₁ = k₂ := by omega
  exact w.distinct_finite_right_endpoints_persistenceIntervalsDim hLR hk₁ hk₂

/-- No filtration index can be both a left endpoint and a finite right endpoint in `P(L)`. -/
theorem disjoint_left_right_endpoints_persistenceIntervals {i : ℕ} :
    ¬ ((∃ b : WithTop ℕ, (i, b) ∈ w.persistenceIntervals hLR) ∧
        (∃ a : ℕ, (a, (i : WithTop ℕ)) ∈ w.persistenceIntervals hLR)) := by
  rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
  obtain ⟨k₁, hk₁⟩ := (w.mem_persistenceIntervals_iff hLR).mp hb
  obtain ⟨k₂, hk₂⟩ := (w.mem_persistenceIntervals_iff hLR).mp ha
  have hbnd := w.mem_persistenceIntervalsDim_bounds hLR hk₁; dsimp only at hbnd
  exact ((w.exists_mem_persistenceIntervalsDim_right_iff hLR hbnd.1 hbnd.2.1).mp ⟨a, hk₂⟩).2.2
    ((w.exists_mem_persistenceIntervalsDim_left_iff hLR hbnd.1 hbnd.2.1).mp ⟨b, hk₁⟩).2.2

/-- Every interval has multiplicity at most one in `P(L)` (`prop:Multiplicity`). -/
theorem count_persistenceIntervals_le_one (p : ℕ × WithTop ℕ) :
    (w.persistenceIntervals hLR).count p ≤ 1 := by
  rw [w.count_persistenceIntervals hLR p]
  by_cases hp : p ∈ w.persistenceIntervals hLR
  · obtain ⟨k, hk⟩ := (w.mem_persistenceIntervals_iff hLR).mp hp
    have hk_lt : k < w.maxCard := by
      by_contra hge; exact Multiset.notMem_zero p
        (w.persistenceIntervalsDim_eq_zero_of_maxCard_le hLR (by omega : w.maxCard ≤ k) ▸ hk)
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ Multiset.count_eq_zero_of_notMem fun hj ↦
        hjk (w.mem_persistenceIntervalsDim_dim_unique hLR hj hk))
      (fun h ↦ (h (Finset.mem_range.mpr hk_lt)).elim)]
    exact w.count_persistenceIntervalsDim_le_one hLR k p
  · rw [Finset.sum_eq_zero fun j _ ↦ Multiset.count_eq_zero_of_notMem fun hj ↦
      hp ((w.mem_persistenceIntervals_iff hLR).mpr ⟨j, hj⟩)]; exact Nat.zero_le 1

/-- Every interval occurring in `P(L)` has multiplicity exactly one (`prop:Multiplicity`). -/
theorem count_persistenceIntervals_eq_one_of_mem {p : ℕ × WithTop ℕ}
    (hp : p ∈ w.persistenceIntervals hLR) : (w.persistenceIntervals hLR).count p = 1 :=
  le_antisymm (w.count_persistenceIntervals_le_one hLR p) (Multiset.count_pos.mpr hp)

/-- The full persistence interval multiset `P(L)` has no duplicate intervals (`prop:Multiplicity`).
-/
theorem nodup_persistenceIntervals : (w.persistenceIntervals hLR).Nodup :=
  Multiset.nodup_iff_count_le_one.mpr (w.count_persistenceIntervals_le_one hLR)

/-- Each degree-`k` persistence interval multiset `P_k(L)` has no duplicates (`prop:Multiplicity`).
-/
theorem nodup_persistenceIntervalsDim (k : ℕ) : (w.persistenceIntervalsDim hLR k).Nodup :=
  Multiset.nodup_iff_count_le_one.mpr (w.count_persistenceIntervalsDim_le_one hLR k)

end MultiplicityOne

/-! ### 2. Uniqueness of persistence intervals (`theorem:Bijection`, `corollary:Bijection`) -/

section Uniqueness
variable {V : Type u} {R : PreAbstractSimplicialComplex V} (w : FlatFiltration R)
variable {K L : PreAbstractSimplicialComplex V}

/-- Full persistence multisets agree iff degree-wise persistence multisets agree in every degree
(proof of `corollary:Bijection`). -/
theorem persistenceIntervals_eq_iff_forall_dim (hKR : K ≤ R) (hLR : L ≤ R) :
    w.persistenceIntervals hKR = w.persistenceIntervals hLR ↔
      ∀ k, w.persistenceIntervalsDim hKR k = w.persistenceIntervalsDim hLR k := by
  have hmem_dim : ∀ {A B : PreAbstractSimplicialComplex V} (hAR : A ≤ R) (hBR : B ≤ R) {k a y},
      w.persistenceIntervals hAR = w.persistenceIntervals hBR →
      (a, y) ∈ w.persistenceIntervalsDim hAR k → (a, y) ∈ w.persistenceIntervalsDim hBR k := by
    intro A B hAR hBR k a y hAB hA
    obtain ⟨j, hj⟩ := (w.mem_persistenceIntervals_iff hBR).mp
      (hAB ▸ (w.mem_persistenceIntervals_iff hAR).mpr ⟨k, hA⟩)
    have hb := w.mem_persistenceIntervalsDim_bounds hAR hA; dsimp only at hb
    have hc1 := ((w.exists_mem_persistenceIntervalsDim_left_iff hAR hb.1 hb.2.1).mp ⟨y, hA⟩).2.1
    have hc2 := ((w.exists_mem_persistenceIntervalsDim_left_iff hBR hb.1 hb.2.1).mp ⟨y, hj⟩).2.1
    exact (by omega : j = k) ▸ hj
  refine ⟨fun h k ↦ ((w.nodup_persistenceIntervalsDim hKR k).ext
      (w.nodup_persistenceIntervalsDim hLR k)).mpr fun ⟨a, y⟩ ↦
        ⟨hmem_dim hKR hLR h, hmem_dim hLR hKR h.symm⟩,
    fun h ↦ by rw [w.persistenceIntervals_def hKR, w.persistenceIntervals_def hLR]
               exact Finset.sum_congr rfl fun k _ ↦ h k⟩

/-- Two subcomplexes `K, L ≤ R` are equal iff their degree-`k` persistence interval multisets
agree for all `k` (`theorem:Bijection`). -/
theorem eq_iff_persistenceIntervalsDim_eq (hKR : K ≤ R) (hLR : L ≤ R) :
    K = L ↔ ∀ k, w.persistenceIntervalsDim hKR k = w.persistenceIntervalsDim hLR k := by
  refine ⟨fun h ↦ by subst h; intro k; rfl, fun h ↦ ?_⟩
  have hP := (w.persistenceIntervals_eq_iff_forall_dim hKR hLR).mpr h
  have hsub : ∀ {A B : PreAbstractSimplicialComplex V} (hAR : A ≤ R) (hBR : B ≤ R),
      w.persistenceIntervals hAR = w.persistenceIntervals hBR → A ≤ B := fun hAR hBR hAB σ hσA ↦ by
    obtain ⟨τ, hτB, hw⟩ := (w.mem_endpoints_persistenceIntervals_iff hBR).mp
      (hAB ▸ (w.mem_endpoints_persistenceIntervals_iff hAR).mpr ⟨σ, hσA, rfl⟩)
    exact (w.weight_injOn (hBR hτB) (hAR hσA) hw) ▸ hτB
  exact le_antisymm (hsub hKR hLR hP) (hsub hLR hKR hP.symm)

/-- Two subcomplexes `K, L ≤ R` are equal iff their full persistence interval multisets agree
(`corollary:Bijection`). -/
theorem eq_iff_persistenceIntervals_eq (hKR : K ≤ R) (hLR : L ≤ R) :
    K = L ↔ w.persistenceIntervals hKR = w.persistenceIntervals hLR :=
  (w.eq_iff_persistenceIntervalsDim_eq hKR hLR).trans
    (w.persistenceIntervals_eq_iff_forall_dim hKR hLR).symm

end Uniqueness

/-! ### 3. Submodel persistence-interval comparison (sharp repaired Submodel Proposition) -/

section SubmodelComparison
variable {V : Type u} {R : PreAbstractSimplicialComplex V} (w : FlatFiltration R)
variable {K L : PreAbstractSimplicialComplex V}

/-- Subcomplex inclusion `K ≤ L ≤ R` induces sublevel inclusions at every filtration index. -/
theorem inducedSublevel_mono_complex (hKL : K ≤ L) (hLR : L ≤ R) (i : ℕ) :
    w.inducedSublevel (hKL.trans hLR) i ≤ w.inducedSublevel hLR i := fun _ hσ ↦ ⟨hKL hσ.1, hσ.2⟩

/-- For a positive `k`-simplex of `K ≤ L` added at step `a`, survival through `j` in `L` is at
most survival through `j` in `K`. -/
theorem survivalDiff_le_of_submodel (hKL : K ≤ L) (hLR : L ≤ R) (k a j : ℕ)
    (ha : 1 ≤ a) (haN : a ≤ w.numSimplices) (haj : a ≤ j)
    (hmem : w.simplexAt ha haN ∈ K) (hcard : (w.simplexAt ha haN).card = k + 1)
    (hpos : IsPositiveSimplex (w.inducedSublevel (hKL.trans hLR) (a - 1))
      (w.inducedSublevel (hKL.trans hLR) a) (w.simplexAt ha haN)) :
    w.survivalDiff hLR k a j ha haj ≤ w.survivalDiff (hKL.trans hLR) k a j ha haj := by
  classical
  have hKR : K ≤ R := hKL.trans hLR
  obtain ⟨_, _, ⟨_, _, hsupK⟩, ⟨_, _, hsupL⟩⟩ := exists_shared_cycle_generator_of_submodel
    (w.inducedSublevel_step_mem hKR ha haN hmem) (w.inducedSublevel_step_mem hLR ha haN (hKL hmem))
    (w.inducedSublevel_mono_complex hKL hLR (a - 1)) (w.inducedSublevel_le hKR (a - 1))
    (w.inducedSublevel_le hKR a) (w.inducedSublevel_le hLR (a - 1)) (w.inducedSublevel_le hLR a)
    hcard hpos
  rw [w.survivalDiff_eq_ite_of_cycle_generator hLR k a j ha haj hsupL,
    w.survivalDiff_eq_ite_of_cycle_generator hKR k a j ha haj hsupK]
  have hmono := sup_le_sup (ambientCycles_mono (w.inducedSublevel_mono_complex hKL hLR (a - 1))
    (w.inducedSublevel_le hKR (a - 1)) (w.inducedSublevel_le hLR (a - 1)) k)
    (ambientBoundaries_mono (w.inducedSublevel_mono_complex hKL hLR j)
      (w.inducedSublevel_le hKR j) (w.inducedSublevel_le hLR j) k)
  split_ifs with hL hK hK
  · exact le_rfl
  · exact Nat.zero_le 1
  · exact (hL (hmono hK)).elim
  · exact le_rfl

/-- Sharp repaired Submodel Proposition: every `(a, b) ∈ P_k(K)` of a submodel `K ≤ L` maps to a
unique `(a, b') ∈ P_k(L)` with `a < b' ≤ b`. -/
theorem submodel_persistenceIntervalsDim_death_le (hKL : K ≤ L) (hLR : L ≤ R) (k : ℕ)
    {a : ℕ} {b : WithTop ℕ} (hp : (a, b) ∈ w.persistenceIntervalsDim (hKL.trans hLR) k) :
    ∃! b' : WithTop ℕ,
      (a, b') ∈ w.persistenceIntervalsDim hLR k ∧ (a : WithTop ℕ) < b' ∧ b' ≤ b := by
  have hKR : K ≤ R := hKL.trans hLR
  have hbnd := w.mem_persistenceIntervalsDim_bounds hKR hp; dsimp only at hbnd
  obtain ⟨hmemK, hcard, hposK⟩ :=
    (w.exists_mem_persistenceIntervalsDim_left_iff hKR hbnd.1 hbnd.2.1).mp ⟨b, hp⟩
  have hposL := isPositiveSimplex_mono_of_singleSimplexExtension
    (w.inducedSublevel_step_mem hKR hbnd.1 hbnd.2.1 hmemK)
    (w.inducedSublevel_step_mem hLR hbnd.1 hbnd.2.1 (hKL hmemK))
    (w.inducedSublevel_mono_complex hKL hLR (a - 1)) hposK
  obtain ⟨b', hb'⟩ := (w.exists_mem_persistenceIntervalsDim_left_iff hLR hbnd.1 hbnd.2.1).mpr
    ⟨hKL hmemK, hcard, hposL⟩
  have hbnd' := w.mem_persistenceIntervalsDim_bounds hLR hb'; dsimp only at hbnd'
  refine ⟨b', ⟨hb', hbnd'.2.2.1, ?_⟩,
    fun b'' ⟨hb'', _, _⟩ ↦ w.distinct_left_endpoints_persistenceIntervalsDim hLR hb'' hb'⟩
  induction b using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    obtain ⟨_, ham, hmN, hfm⟩ := (w.mem_persistenceIntervalsDim_coe_iff hKR).mp hp
    have := w.survivalDiff_le_one hKR k a (m - 1) hbnd.1 (by omega)
    rw [w.finiteIntervalMult_def] at hfm
    have hsurvL0 : w.survivalDiff hLR k a m hbnd.1 ham.le = 0 :=
      Nat.eq_zero_of_le_zero ((w.survivalDiff_le_of_submodel hKL hLR k a m hbnd.1 hbnd.2.1
        ham.le hmemK hcard hposK).trans (by omega : w.survivalDiff hKR k a m hbnd.1 ham.le ≤ 0))
    induction b' using WithTop.recTopCoe with
    | top =>
      obtain ⟨_, _, hinf⟩ := (w.mem_persistenceIntervalsDim_top_iff hLR).mp hb'
      rw [w.infiniteIntervalMult_def] at hinf
      have := w.survivalDiff_antitone hLR k a hbnd.1 ham.le hmN; omega
    | coe m' =>
      obtain ⟨_, _, _, hfm'⟩ := (w.mem_persistenceIntervalsDim_coe_iff hLR).mp hb'
      rw [w.finiteIntervalMult_def] at hfm'
      refine WithTop.coe_le_coe.mpr ?_; by_contra hlt
      have := w.survivalDiff_antitone hLR k a hbnd.1 ham.le (by omega : m ≤ m' - 1); omega

/-- Infinite-interval clause of the Submodel Proposition: `(a, ⊤) ∈ P_k(K)` either stays infinite
in `P_k(L)` or becomes `(a, b') ∈ P_k(L)` with `a < b'`. -/
theorem submodel_persistenceIntervalsDim_infinite (hKL : K ≤ L) (hLR : L ≤ R) (k : ℕ) {a : ℕ}
    (hp : (a, (⊤ : WithTop ℕ)) ∈ w.persistenceIntervalsDim (hKL.trans hLR) k) :
    (a, (⊤ : WithTop ℕ)) ∈ w.persistenceIntervalsDim hLR k ∨
      ∃ b' : ℕ, a < b' ∧ (a, (b' : WithTop ℕ)) ∈ w.persistenceIntervalsDim hLR k := by
  obtain ⟨b', ⟨hb', hlt, _⟩, _⟩ := w.submodel_persistenceIntervalsDim_death_le hKL hLR k hp
  induction b' using WithTop.recTopCoe with
  | top => exact Or.inl hb'
  | coe m' => exact Or.inr ⟨m', WithTop.coe_lt_coe.mp hlt, hb'⟩

/-- Exact sublevel-agreement criterion preserving a finite interval `(a, b) ∈ P_k(K)` in
`P_k(L)` whenever `L` and `K` agree through filtration index `b`. -/
theorem submodel_persistenceIntervalsDim_finite_eq_of_sublevel_eq (hKL : K ≤ L) (hLR : L ≤ R)
    (k : ℕ) {a b : ℕ} (hp : (a, (b : WithTop ℕ)) ∈ w.persistenceIntervalsDim (hKL.trans hLR) k)
    (hsub : w.inducedSublevel hLR b = w.inducedSublevel (hKL.trans hLR) b) :
    (a, (b : WithTop ℕ)) ∈ w.persistenceIntervalsDim hLR k := by
  have hKR : K ≤ R := hKL.trans hLR
  obtain ⟨ha, hab, hbN, hfm⟩ := (w.mem_persistenceIntervalsDim_coe_iff hKR).mp hp
  have hsub_le : ∀ i ≤ b, w.inducedSublevel hLR i = w.inducedSublevel hKR i := fun i hi ↦
    SetLike.ext fun σ ↦ by
      simp only [mem_inducedSublevel_iff]
      refine ⟨fun ⟨hL, hle⟩ ↦ ?_, fun ⟨hK, hle⟩ ↦ ⟨hKL hK, hle⟩⟩
      have hmem : σ ∈ w.inducedSublevel hLR b := ⟨hL, hle.trans hi⟩
      rw [hsub] at hmem; exact ⟨hmem.1, hle⟩
  have hsurv_eq : ∀ j (haj : a ≤ j), j ≤ b →
      w.survivalDiff hLR k a j ha haj = w.survivalDiff hKR k a j ha haj := fun j haj hjb ↦ by
    rw [w.survivalDiff_def, w.survivalDiff_def,
      persistentBetti_eq_of_sublevel_eq hLR hKR k haj haj (hsub_le a hab.le) (hsub_le j hjb),
      persistentBetti_eq_of_sublevel_eq hLR hKR k (by omega) (by omega)
        (hsub_le (a - 1) (by omega)) (hsub_le j hjb)]
  refine (w.mem_persistenceIntervalsDim_coe_iff hLR).mpr ⟨ha, hab, hbN, ?_⟩
  rw [w.finiteIntervalMult_def, hsurv_eq (b - 1) (by omega) (by omega),
    hsurv_eq b hab.le le_rfl, ← w.finiteIntervalMult_def hKR k a b ha hab, hfm]

end SubmodelComparison

/-! ### 4. Homological interval counts and filtration invariance (`prop:FlatFiltBarcodes`) -/

section FiltrationInvariance
variable {V : Type u} {R : PreAbstractSimplicialComplex V} (w : FlatFiltration R)
variable {L : PreAbstractSimplicialComplex V} (hLR : L ≤ R)

private lemma card_eq_toFinset_card {α : Type*} [DecidableEq α] {m : Multiset α} (h : m.Nodup) :
    m.card = m.toFinset.card := by
  rw [← Finset.card_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h]

/-- Number of degree-`k` infinite intervals equals the `k`-th Betti number `dim H_k(L; ZMod 2)`. -/
theorem card_infinite_persistenceIntervalsDim_eq_finrank_homology (k : ℕ) :
    ((w.persistenceIntervalsDim hLR k).filter fun p ↦ p.2 = ⊤).card =
      Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj L) := by
  classical
  let M := (w.persistenceIntervalsDim hLR k).filter fun p ↦ p.2 = ⊤
  rw [card_eq_toFinset_card ((w.nodup_persistenceIntervalsDim hLR k).filter _)]
  have hbij : M.toFinset.card = ((Finset.Icc 1 w.numSimplices).filter fun a ↦
      (a, (⊤ : WithTop ℕ)) ∈ w.persistenceIntervalsDim hLR k).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun ⟨a, y⟩ hp ↦ ?_)
      (fun ⟨a₁, y₁⟩ hp₁ ⟨a₂, y₂⟩ hp₂ h ↦ ?_) (fun a ha ↦ ?_)
    · obtain ⟨hmem, rfl⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
      have hbnd := w.mem_persistenceIntervalsDim_bounds hLR hmem; dsimp only at hbnd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbnd.1, hbnd.2.1⟩, hmem⟩
    · obtain ⟨_, rfl⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp₁)
      obtain ⟨_, rfl⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp₂)
      exact Prod.ext h rfl
    · obtain ⟨_, hmem⟩ := Finset.mem_filter.mp ha
      exact ⟨(a, ⊤), Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hmem, rfl⟩), rfl⟩
  rw [hbij, Finset.card_filter, Finset.sum_congr rfl fun a ha ↦ show
      (if (a, (⊤ : WithTop ℕ)) ∈ w.persistenceIntervalsDim hLR k then 1 else 0) =
        if h : 1 ≤ a ∧ a ≤ w.numSimplices then w.infiniteIntervalMult hLR k a h.1 h.2 else 0 by
      rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩; rw [dite_eq_left ⟨ha1, ha2⟩]
      have hle := w.infiniteIntervalMult_le_one hLR k a ha1 ha2
      split_ifs with hmem
      · exact ((w.mem_persistenceIntervalsDim_top_iff hLR).mp hmem).2.2.symm
      · by_contra hne
        exact hmem ((w.mem_persistenceIntervalsDim_top_iff hLR).mpr ⟨ha1, ha2, by omega⟩),
    w.sum_infiniteIntervalMult hLR k, w.persistentBetti_self hLR k w.numSimplices,
    w.inducedSublevel_last hLR]

private def isPosIdx (a : ℕ) : Prop :=
  ∃ (ha1 : 1 ≤ a) (ha2 : a ≤ w.numSimplices),
    IsPositiveSimplex (w.inducedSublevel hLR (a - 1)) (w.inducedSublevel hLR a)
      (w.simplexAt ha1 ha2)
private noncomputable def simplexIndices (L : PreAbstractSimplicialComplex V) (k : ℕ) :
    Finset ℕ := by
  classical exact (Finset.Icc 1 w.numSimplices).filter fun i ↦
    ∃ (hi1 : 1 ≤ i) (hi2 : i ≤ w.numSimplices),
      w.simplexAt hi1 hi2 ∈ L ∧ (w.simplexAt hi1 hi2).card = k + 1
private noncomputable def posIndices (k : ℕ) : Finset ℕ := by
  classical exact (w.simplexIndices L k).filter (w.isPosIdx hLR)
private noncomputable def negIndices (k : ℕ) : Finset ℕ := by
  classical exact (w.simplexIndices L k).filter fun b ↦ ¬ w.isPosIdx hLR b
private lemma mem_simplexIndices_iff {k i : ℕ} :
    i ∈ w.simplexIndices L k ↔ ∃ (hi1 : 1 ≤ i) (hi2 : i ≤ w.numSimplices),
      w.simplexAt hi1 hi2 ∈ L ∧ (w.simplexAt hi1 hi2).card = k + 1 := by
  classical simp only [simplexIndices, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hi1, hi2, _, _⟩; exact ⟨hi1, hi2⟩

private lemma card_simplexIndices (hLR : L ≤ R) (k : ℕ) :
    (w.simplexIndices L k).card = Nat.card (L.Simplex k) := by
  let e : L.Simplex k ≃ w.simplexIndices L k :=
    { toFun := fun σ ↦ ⟨w.weight σ.1, w.mem_simplexIndices_iff.mpr ⟨w.weight_pos_of_mem (hLR σ.2.1),
        w.weight_le_of_mem (hLR σ.2.1),
        by rw [w.simplexAt_weight (hLR σ.2.1)]; exact σ.2.1,
        by rw [w.simplexAt_weight (hLR σ.2.1)]; exact σ.2.2⟩⟩
      invFun := fun i ↦ let h := w.mem_simplexIndices_iff.mp i.2
        ⟨w.simplexAt h.choose h.choose_spec.choose, h.choose_spec.choose_spec.1,
          h.choose_spec.choose_spec.2⟩
      left_inv := fun σ ↦ Subtype.ext (w.simplexAt_weight (hLR σ.2.1))
      right_inv := fun i ↦ let h := w.mem_simplexIndices_iff.mp i.2
        Subtype.ext (w.weight_simplexAt h.choose h.choose_spec.choose) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_persistenceIntervalsDim_eq_pos (k : ℕ) :
    (w.persistenceIntervalsDim hLR k).card = (w.posIndices hLR k).card := by
  classical
  rw [card_eq_toFinset_card (w.nodup_persistenceIntervalsDim hLR k)]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun ⟨a, b⟩ hp ↦ ?_)
    (fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ h ↦ ?_) (fun a ha ↦ ?_)
  · have hmem := Multiset.mem_toFinset.mp hp
    have hbnd := w.mem_persistenceIntervalsDim_bounds hLR hmem; dsimp only at hbnd
    obtain ⟨hL, hc, hpos⟩ :=
      (w.exists_mem_persistenceIntervalsDim_left_iff hLR hbnd.1 hbnd.2.1).mp ⟨b, hmem⟩
    exact Finset.mem_filter.mpr ⟨w.mem_simplexIndices_iff.mpr ⟨hbnd.1, hbnd.2.1, hL, hc⟩,
      hbnd.1, hbnd.2.1, hpos⟩
  · dsimp only at h; subst h
    exact Prod.ext rfl (w.distinct_left_endpoints_persistenceIntervalsDim hLR
      (Multiset.mem_toFinset.mp hp₁) (Multiset.mem_toFinset.mp hp₂))
  · obtain ⟨hidx, ⟨_, _, hpos⟩⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha1, ha2, hL, hc⟩ := w.mem_simplexIndices_iff.mp hidx
    obtain ⟨b, hb⟩ := (w.exists_mem_persistenceIntervalsDim_left_iff hLR ha1 ha2).mpr ⟨hL, hc, hpos⟩
    exact ⟨(a, b), Multiset.mem_toFinset.mpr hb, rfl⟩

private lemma card_finite_persistenceIntervalsDim_eq_neg (k : ℕ) :
    ((w.persistenceIntervalsDim hLR k).filter fun p ↦ p.2 ≠ ⊤).card =
      (w.negIndices hLR (k + 1)).card := by
  classical
  rw [card_eq_toFinset_card ((w.nodup_persistenceIntervalsDim hLR k).filter _)]
  refine Finset.card_bij (fun p _ ↦ p.2.untopD 0) (fun ⟨a, y⟩ hp ↦ ?_)
    (fun ⟨_, y₁⟩ hp₁ ⟨_, y₂⟩ hp₂ heq ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨hmem, hne⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
    obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨ha1, hab, hbN, _⟩ := (w.mem_persistenceIntervalsDim_coe_iff hLR).mp hmem
    obtain ⟨hL, hcard, hneg⟩ :=
      (w.exists_mem_persistenceIntervalsDim_right_iff hLR (by omega) hbN).mp ⟨a, hmem⟩
    rw [WithTop.untopD_coe]
    exact Finset.mem_filter.mpr ⟨w.mem_simplexIndices_iff.mpr ⟨by omega, hbN, hL, hcard⟩,
      fun ⟨_, _, hpos⟩ ↦ hneg hpos⟩
  · obtain ⟨hmem₁, hne₁⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp₁)
    obtain ⟨hmem₂, hne₂⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp₂)
    obtain ⟨b₁, rfl⟩ := WithTop.ne_top_iff_exists.mp hne₁
    obtain ⟨b₂, rfl⟩ := WithTop.ne_top_iff_exists.mp hne₂
    simp only [WithTop.untopD_coe] at heq; subst heq
    exact Prod.ext (w.distinct_finite_right_endpoints_persistenceIntervalsDim hLR hmem₁ hmem₂) rfl
  · obtain ⟨hidx, hneg⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb1, hb2, hL, hcard⟩ := w.mem_simplexIndices_iff.mp hidx
    obtain ⟨a, ha⟩ := (w.exists_mem_persistenceIntervalsDim_right_iff hLR hb1 hb2).mpr
      ⟨hL, hcard, fun hpos ↦ hneg ⟨hb1, hb2, hpos⟩⟩
    exact ⟨(a, (b : WithTop ℕ)), Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨ha, WithTop.coe_ne_top⟩), rfl⟩

private lemma card_persistenceIntervalsDim_and_finite_eq (k : ℕ) :
    (w.persistenceIntervalsDim hLR k).card = Module.finrank (ZMod 2) (ambientCycles hLR k) ∧
      ((w.persistenceIntervalsDim hLR k).filter fun p ↦ p.2 ≠ ⊤).card =
        Module.finrank (ZMod 2) (ambientBoundaries hLR k) := by
  classical
  have hLfin : L.faces.Finite := w.finite_faces.subset hLR
  have hsplit : ∀ d, ((w.persistenceIntervalsDim hLR d).filter fun p ↦ p.2 = ⊤).card +
      ((w.persistenceIntervalsDim hLR d).filter fun p ↦ p.2 ≠ ⊤).card =
      (w.persistenceIntervalsDim hLR d).card := fun d ↦ by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  induction k with
  | zero =>
    have hpos0 : (w.persistenceIntervalsDim hLR 0).card = (w.simplexIndices L 0).card := by
      rw [w.card_persistenceIntervalsDim_eq_pos hLR 0, posIndices]
      congr 1; refine Finset.filter_true_of_mem fun a ha ↦ ?_
      obtain ⟨ha1, ha2, hmem, hcard⟩ := w.mem_simplexIndices_iff.mp ha
      exact ⟨ha1, ha2, isPositiveSimplex_of_card_eq_one
        (w.inducedSublevel_mono hLR (Nat.sub_le a 1))
        (w.inducedSublevel_step_mem hLR ha1 ha2 hmem).2.1 hcard⟩
    have hZ0 : (w.persistenceIntervalsDim hLR 0).card =
        Module.finrank (ZMod 2) (ambientCycles hLR 0) := by
      rw [hpos0, w.card_simplexIndices hLR 0, ← finrank_ambientChains_eq hLfin hLR 0,
        ← finrank_ambientCycles_zero hLR]
    have := hsplit 0; have := w.card_infinite_persistenceIntervalsDim_eq_finrank_homology hLR 0
    have := finrank_zmodTwoHomology_add_finrank_boundaries w.finite_faces hLR 0
    exact ⟨hZ0, by omega⟩
  | succ k ih =>
    have hpart_idx : (w.posIndices hLR (k + 1)).card + (w.negIndices hLR (k + 1)).card =
        (w.simplexIndices L (k + 1)).card := by
      simpa only [posIndices, negIndices] using Finset.card_filter_add_card_filter_not
        (s := w.simplexIndices L (k + 1)) (p := w.isPosIdx hLR)
    rw [← w.card_persistenceIntervalsDim_eq_pos hLR (k + 1),
      ← w.card_finite_persistenceIntervalsDim_eq_neg hLR k,
      w.card_simplexIndices hLR (k + 1), ← finrank_ambientChains_eq hLfin hLR (k + 1)] at hpart_idx
    have := finrank_ambientCycles_succ_add_finrank_ambientBoundaries hLfin hLR k
    have := hsplit (k + 1); have := w.card_infinite_persistenceIntervalsDim_eq_finrank_homology hLR
      (k + 1); have := finrank_zmodTwoHomology_add_finrank_boundaries w.finite_faces hLR (k + 1)
    exact ⟨by omega, by omega⟩

/-- Number of finite degree-`k` persistence intervals equals `dim B_k(L)`. -/
theorem card_finite_persistenceIntervalsDim_eq_finrank_boundaries (k : ℕ) :
    ((w.persistenceIntervalsDim hLR k).filter fun p ↦ p.2 ≠ ⊤).card =
      Module.finrank (ZMod 2) (ambientBoundaries hLR k) :=
  (w.card_persistenceIntervalsDim_and_finite_eq hLR k).2

/-- Total number of degree-`k` persistence intervals equals `dim Z_k(L)`. -/
theorem card_persistenceIntervalsDim_eq_finrank_cycles (k : ℕ) :
    (w.persistenceIntervalsDim hLR k).card = Module.finrank (ZMod 2) (ambientCycles hLR k) :=
  (w.card_persistenceIntervalsDim_and_finite_eq hLR k).1

/-- Filtration invariance of total degree-`k` interval counts across any two flat filtrations of
`R` (`prop:FlatFiltBarcodes`). -/
theorem card_persistenceIntervalsDim_eq_of_flatFiltration (w' : FlatFiltration R) (k : ℕ) :
    (w.persistenceIntervalsDim hLR k).card = (w'.persistenceIntervalsDim hLR k).card := by
  rw [w.card_persistenceIntervalsDim_eq_finrank_cycles hLR k,
    w'.card_persistenceIntervalsDim_eq_finrank_cycles hLR k]

/-- Filtration invariance of finite degree-`k` interval counts across any two flat filtrations of
`R` (`prop:FlatFiltBarcodes`). -/
theorem card_finite_persistenceIntervalsDim_eq_of_flatFiltration (w' : FlatFiltration R) (k : ℕ) :
    ((w.persistenceIntervalsDim hLR k).filter fun p ↦ p.2 ≠ ⊤).card =
      ((w'.persistenceIntervalsDim hLR k).filter fun p ↦ p.2 ≠ ⊤).card := by
  rw [w.card_finite_persistenceIntervalsDim_eq_finrank_boundaries hLR k,
    w'.card_finite_persistenceIntervalsDim_eq_finrank_boundaries hLR k]

/-- Filtration invariance of infinite degree-`k` interval counts across any two flat filtrations
of `R` (`prop:FlatFiltBarcodes`). -/
theorem card_infinite_persistenceIntervalsDim_eq_of_flatFiltration (w' : FlatFiltration R)
    (k : ℕ) :
    ((w.persistenceIntervalsDim hLR k).filter fun p ↦ p.2 = ⊤).card =
      ((w'.persistenceIntervalsDim hLR k).filter fun p ↦ p.2 = ⊤).card := by
  rw [w.card_infinite_persistenceIntervalsDim_eq_finrank_homology hLR k,
    w'.card_infinite_persistenceIntervalsDim_eq_finrank_homology hLR k]

end FiltrationInvariance

/-! ### 5. Extension of flat filtrations (`prop:Extension`) -/

section Extension
variable {V : Type u}

/-- A flat filtration `w'` on `R'` extends `w` on `R ≤ R'` if it preserves the filtration weight of
every simplex in `R` (`prop:Extension`). -/
@[expose] def IsExtension {R R' : PreAbstractSimplicialComplex V}
    (w : FlatFiltration R) (w' : FlatFiltration R') (hRR' : R ≤ R') : Prop :=
  ∀ (σ : Finset V) (hσ : σ ∈ R), (w'.equiv ⟨σ, hRR' hσ⟩ : ℕ) = (w.equiv ⟨σ, hσ⟩ : ℕ)
lemma isExtension_def {R R' : PreAbstractSimplicialComplex V}
    (w : FlatFiltration R) (w' : FlatFiltration R') (hRR' : R ≤ R') :
    w.IsExtension w' hRR' =
      (∀ (σ : Finset V) (hσ : σ ∈ R), (w'.equiv ⟨σ, hRR' hσ⟩ : ℕ) = (w.equiv ⟨σ, hσ⟩ : ℕ)) := rfl

/-- Characterization of `IsExtension` via equality of one-based filtration weights on `R`. -/
@[simp, grind =] theorem isExtension_iff {R R' : PreAbstractSimplicialComplex V}
    {w : FlatFiltration R} {w' : FlatFiltration R'} {hRR' : R ≤ R'} :
    w.IsExtension w' hRR' ↔ ∀ σ ∈ R, w'.weight σ = w.weight σ := by
  refine ⟨fun h σ hσ ↦ ?_, fun h σ hσ ↦ ?_⟩
  · rw [w'.weight_of_mem (hRR' hσ), w.weight_of_mem hσ, h σ hσ]
  · have hw := h σ hσ; rw [w'.weight_of_mem (hRR' hσ), w.weight_of_mem hσ] at hw; omega

variable {R R' : PreAbstractSimplicialComplex V} {w : FlatFiltration R} {w' : FlatFiltration R'}
variable {hRR' : R ≤ R'}

/-- An extended flat filtration has at least as many simplices as the original. -/
theorem numSimplices_le_of_isExtension (hExt : w.IsExtension w' hRR') :
    w.numSimplices ≤ w'.numSimplices := by
  by_cases h0 : w.numSimplices = 0
  · omega
  · have h1 : 1 ≤ w.numSimplices := Nat.one_le_iff_ne_zero.mpr h0
    have hmem := w.simplexAt_mem h1 le_rfl
    calc w.numSimplices = w.weight (w.simplexAt h1 le_rfl) := (w.weight_simplexAt h1 le_rfl).symm
      _ = w'.weight (w.simplexAt h1 le_rfl) := (isExtension_iff.mp hExt _ hmem).symm
      _ ≤ w'.numSimplices := w'.weight_le_of_mem (hRR' hmem)

private lemma weight_gt_of_isExtension_notMem (hExt : w.IsExtension w' hRR') {σ : Finset V}
    (hσR' : σ ∈ R') (hσR : σ ∉ R) : w.numSimplices < w'.weight σ := by
  by_contra hle; have hle' : w'.weight σ ≤ w.numSimplices := by omega
  have hpos := w'.weight_pos_of_mem hσR'; have hτR := w.simplexAt_mem hpos hle'
  exact hσR (w'.weight_injOn (hRR' hτR) hσR'
    ((isExtension_iff.mp hExt _ hτR).trans (w.weight_simplexAt hpos hle')) ▸ hτR)

/-- An extension `w'` agrees with `w` on all sublevels up to `w.numSimplices`. -/
theorem sublevel_eq_of_isExtension (hExt : w.IsExtension w' hRR') {i : ℕ}
    (hi : i ≤ w.numSimplices) : w'.sublevel i = w.sublevel i := SetLike.ext fun σ ↦ by
  simp only [mem_sublevel_iff]
  refine ⟨fun ⟨hR', hle⟩ ↦ ?_, fun ⟨hR, hle⟩ ↦ ⟨hRR' hR, (isExtension_iff.mp hExt σ hR).symm ▸ hle⟩⟩
  have hR : σ ∈ R := by
    by_contra hnot; have := weight_gt_of_isExtension_notMem hExt hR' hnot; omega
  exact ⟨hR, (isExtension_iff.mp hExt σ hR) ▸ hle⟩

/-- An extension `w'` induces the same sublevels as `w` for every subcomplex `K ≤ R`. -/
theorem inducedSublevel_eq_of_isExtension (hExt : w.IsExtension w' hRR')
    {K : PreAbstractSimplicialComplex V} (hKR : K ≤ R) (i : ℕ) :
    w'.inducedSublevel (hKR.trans hRR') i = w.inducedSublevel hKR i := SetLike.ext fun σ ↦ by
  simp only [mem_inducedSublevel_iff]
  exact ⟨fun ⟨hK, hle⟩ ↦ ⟨hK, (isExtension_iff.mp hExt σ (hKR hK)) ▸ hle⟩,
    fun ⟨hK, hle⟩ ↦ ⟨hK, (isExtension_iff.mp hExt σ (hKR hK)).symm ▸ hle⟩⟩

/-- For indices `i ≥ w.numSimplices`, the extended induced sublevel of `K ≤ R` stabilizes at `K`. -/
theorem inducedSublevel_eq_self_of_isExtension_ge (hExt : w.IsExtension w' hRR')
    {K : PreAbstractSimplicialComplex V} (hKR : K ≤ R) {i : ℕ} (hi : w.numSimplices ≤ i) :
    w'.inducedSublevel (hKR.trans hRR') i = K :=
  le_antisymm (w'.inducedSublevel_le_self _ _) fun σ hσ ↦
    (w'.mem_inducedSublevel_iff _).mpr ⟨hσ, by
      rw [isExtension_iff.mp hExt σ (hKR hσ)]
      exact (w.weight_le_of_mem (hKR hσ)).trans hi⟩

private lemma exists_card_mono_equiv (D : Finset (Finset V)) :
    ∃ e : D ≃ Fin D.card, ∀ a b : D, a.1.card < b.1.card → e a < e b := by
  classical
  induction hN : D.card generalizing D with
  | zero =>
    obtain rfl : D = ∅ := Finset.card_eq_zero.mp hN
    exact ⟨Equiv.equivOfIsEmpty _ _, fun a ↦ (Finset.notMem_empty a.1 a.2).elim⟩
  | succ n ih =>
    obtain ⟨m, hmD, hmmax⟩ := D.exists_max_image Finset.card (Finset.card_pos.mp (by omega))
    obtain ⟨e', he'⟩ :=
      ih (D.erase m) (by rw [Finset.card_erase_of_mem hmD, hN, Nat.add_sub_cancel])
    let f : D → Fin (n + 1) := fun x ↦ if hx : x.1 = m then Fin.last n
      else (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).castSucc
    have hinj : Function.Injective f := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
      by_cases hxm : x = m <;> by_cases hym : y = m
      · exact Subtype.ext (hxm.trans hym.symm)
      · simp only [f, dite_eq_left hxm, dite_eq_right hym] at hxy
        exact ((Fin.castSucc_ne_last _) hxy.symm).elim
      · simp only [f, dite_eq_right hxm, dite_eq_left hym] at hxy
        exact ((Fin.castSucc_ne_last _) hxy).elim
      · simp only [f, dite_eq_right hxm, dite_eq_right hym] at hxy
        exact Subtype.ext (Subtype.mk.inj (e'.injective (Fin.castSucc_injective n hxy)))
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp [hN]⟩), fun a b hab ↦ ?_⟩
    by_cases ha : a.1 = m
    · have := hmmax b.1 b.2; rw [ha] at hab; omega
    · by_cases hb : b.1 = m
      · simp only [Equiv.ofBijective_apply, f, dite_eq_right ha, dite_eq_left hb]
        exact Fin.castSucc_lt_last _
      · simp only [Equiv.ofBijective_apply, f, dite_eq_right ha, dite_eq_right hb]
        exact Fin.castSucc_lt_castSucc_iff.mpr (he' _ _ hab)

/-- Every flat filtration `w` on `R` extends to any finite supercomplex `R' ≥ R`
(`prop:Extension`, item 2). -/
theorem exists_extension (w : FlatFiltration R) (hRR' : R ≤ R') (hR' : R'.faces.Finite) :
    ∃ w' : FlatFiltration R', w.IsExtension w' hRR' := by
  classical
  let D : Finset (Finset V) := (hR'.subset (Set.sdiff_subset (t := R.faces))).toFinset
  have hmemD : ∀ σ, σ ∈ D ↔ σ ∈ R' ∧ σ ∉ R := fun σ ↦ Set.Finite.mem_toFinset _
  obtain ⟨eD, heD⟩ := exists_card_mono_equiv D
  let splitEquiv : R'.faces ≃ R.faces ⊕ D :=
    { toFun := fun σ ↦ if h : σ.1 ∈ R then Sum.inl ⟨σ.1, h⟩
        else Sum.inr ⟨σ.1, (hmemD σ.1).mpr ⟨σ.2, h⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl τ => ⟨τ.1, hRR' τ.2⟩
        | Sum.inr τ => ⟨τ.1, ((hmemD τ.1).mp τ.2).1⟩
      left_inv := fun ⟨σ, _⟩ ↦ by by_cases h : σ ∈ R <;> simp [h]
      right_inv := fun s ↦ by
        cases s with | inl _ => simp | inr τ => simp [((hmemD τ.1).mp τ.2).2] }
  let eq' : R'.faces ≃ Fin (w.numSimplices + D.card) :=
    (splitEquiv.trans (Equiv.sumCongr w.equiv eD)).trans finSumFinEquiv
  have heq_in : ∀ (σ : R'.faces) (hσ : σ.1 ∈ R), (eq' σ : ℕ) = (w.equiv ⟨σ.1, hσ⟩ : ℕ) :=
    fun σ hσ ↦ by simp [eq', splitEquiv, hσ]
  have heq_out : ∀ (σ : R'.faces) (hσ : σ.1 ∉ R),
      (eq' σ : ℕ) = w.numSimplices + (eD ⟨σ.1, (hmemD σ.1).mpr ⟨σ.2, hσ⟩⟩ : ℕ) :=
    fun σ hσ ↦ by simp [eq', splitEquiv, hσ]
  refine ⟨⟨w.numSimplices + D.card, eq', fun σ τ hτσ ↦ ?_⟩, fun σ hσ ↦ heq_in ⟨σ, hRR' hσ⟩ hσ⟩
  rw [Fin.lt_def]
  by_cases hσR : σ.1 ∈ R
  · have hτR : τ.1 ∈ R := (R.isRelLowerSet_faces hσR).2 hτσ.subset (R'.isRelLowerSet_faces τ.2).1
    rw [heq_in τ hτR, heq_in σ hσR]
    exact w.strict_face_mono' (σ := ⟨σ.1, hσR⟩) (τ := ⟨τ.1, hτR⟩) hτσ
  · by_cases hτR : τ.1 ∈ R
    · rw [heq_in τ hτR, heq_out σ hσR]
      exact Nat.lt_of_lt_of_le (w.equiv ⟨τ.1, hτR⟩).isLt (Nat.le_add_right _ _)
    · rw [heq_out τ hτR, heq_out σ hσR]
      exact Nat.add_lt_add_left (heD _ _ (Finset.card_lt_card hτσ)) _

/-- Extending a flat filtration preserves degree-`k` persistence interval multisets of every
subcomplex `K ≤ R` (`prop:Extension`, item 3). -/
theorem persistenceIntervalsDim_eq_of_isExtension (hExt : w.IsExtension w' hRR')
    {K : PreAbstractSimplicialComplex V} (hKR : K ≤ R) (k : ℕ) :
    w.persistenceIntervalsDim hKR k = w'.persistenceIntervalsDim (hKR.trans hRR') k := by
  have hKR' : K ≤ R' := hKR.trans hRR'; have hNle := numSimplices_le_of_isExtension hExt
  have hsurv_eq : ∀ a j (ha : 1 ≤ a) (haj : a ≤ j),
      w'.survivalDiff hKR' k a j ha haj = w.survivalDiff hKR k a j ha haj := fun a j ha haj ↦ by
    rw [w'.survivalDiff_def, w.survivalDiff_def,
      persistentBetti_eq_of_sublevel_eq hKR' hKR k haj haj
        (inducedSublevel_eq_of_isExtension hExt hKR a)
        (inducedSublevel_eq_of_isExtension hExt hKR j),
      persistentBetti_eq_of_sublevel_eq hKR' hKR k (by omega) (by omega)
        (inducedSublevel_eq_of_isExtension hExt hKR (a - 1))
        (inducedSublevel_eq_of_isExtension hExt hKR j)]
  have hge_K : ∀ n, w.numSimplices ≤ n → w'.inducedSublevel hKR' n = K :=
    fun n hn ↦ inducedSublevel_eq_self_of_isExtension_ge hExt hKR hn
  refine Multiset.ext.mpr fun ⟨a, y⟩ ↦ ?_
  induction y using WithTop.recTopCoe with
  | top =>
    by_cases ha : 1 ≤ a ∧ a ≤ w.numSimplices
    · rw [w.count_persistenceIntervalsDim_top hKR k ha.1 ha.2,
        w'.count_persistenceIntervalsDim_top hKR' k ha.1 (ha.2.trans hNle),
        w.infiniteIntervalMult_def, w'.infiniteIntervalMult_def,
        hsurv_eq a w'.numSimplices ha.1 (ha.2.trans hNle), w.survivalDiff_def, w.survivalDiff_def]
      have hlast : w.inducedSublevel hKR w'.numSimplices = w.inducedSublevel hKR w.numSimplices :=
        by rw [← inducedSublevel_eq_of_isExtension hExt hKR w'.numSimplices,
          hge_K w'.numSimplices hNle, w.inducedSublevel_last hKR]
      rw [persistentBetti_eq_of_sublevel_eq hKR hKR k (ha.2.trans hNle) ha.2 rfl hlast,
        persistentBetti_eq_of_sublevel_eq hKR hKR k (by omega) (by omega) rfl hlast]
    · rw [w.count_persistenceIntervalsDim_eq_zero_of_out hKR k (fun h ↦ ha ⟨h.1, h.2.1⟩)]
      by_cases ha' : 1 ≤ a ∧ a ≤ w'.numSimplices
      · rw [w'.count_persistenceIntervalsDim_top hKR' k ha'.1 ha'.2, w'.infiniteIntervalMult_def,
          w'.survivalDiff_def, persistentBetti_eq_of_sublevel_eq hKR' hKR' k ha'.2 (by omega)
            ((hge_K a (by omega)).trans (hge_K (a - 1) (by omega)).symm) rfl, Nat.sub_self]
      · rw [w'.count_persistenceIntervalsDim_eq_zero_of_out hKR' k (fun h ↦ ha' ⟨h.1, h.2.1⟩)]
  | coe b =>
    change Multiset.count (a, (b : WithTop ℕ)) (w.persistenceIntervalsDim hKR k) =
      Multiset.count (a, (b : WithTop ℕ)) (w'.persistenceIntervalsDim hKR' k)
    by_cases h1 : 1 ≤ a ∧ a < b ∧ b ≤ w.numSimplices
    · rw [w.count_persistenceIntervalsDim_coe hKR k h1.1 h1.2.1 h1.2.2,
        w'.count_persistenceIntervalsDim_coe hKR' k h1.1 h1.2.1 (h1.2.2.trans hNle),
        w.finiteIntervalMult_def, w'.finiteIntervalMult_def,
        hsurv_eq a (b - 1) h1.1 (by omega), hsurv_eq a b h1.1 h1.2.1.le]
    · rw [w.count_persistenceIntervalsDim_eq_zero_of_out hKR k fun h ↦
        h1 ⟨h.1, WithTop.coe_lt_coe.mp h.2.2.1, h.2.2.2 b rfl⟩]
      by_cases h2 : 1 ≤ a ∧ a < b ∧ b ≤ w'.numSimplices
      · rw [w'.count_persistenceIntervalsDim_coe hKR' k h2.1 h2.2.1 h2.2.2,
          w'.finiteIntervalMult_def, w'.survivalDiff_def, w'.survivalDiff_def]
        have heq_b := (hge_K (b - 1) (by omega)).trans (hge_K b (by omega)).symm
        rw [persistentBetti_eq_of_sublevel_eq hKR' hKR' k (by omega) h2.2.1.le rfl heq_b,
          persistentBetti_eq_of_sublevel_eq hKR' hKR' k (by omega) (by omega) rfl heq_b,
          Nat.sub_self]
      · rw [w'.count_persistenceIntervalsDim_eq_zero_of_out hKR' k fun h ↦
          h2 ⟨h.1, WithTop.coe_lt_coe.mp h.2.2.1, h.2.2.2 b rfl⟩]

/-- Extending a flat filtration preserves the full persistence interval multiset `P(K)` of every
subcomplex `K ≤ R` (`prop:Extension`, item 3). -/
theorem persistenceIntervals_eq_of_isExtension (hExt : w.IsExtension w' hRR')
    {K : PreAbstractSimplicialComplex V} (hKR : K ≤ R) :
    w.persistenceIntervals hKR = w'.persistenceIntervals (hKR.trans hRR') := by
  have hKR' : K ≤ R' := hKR.trans hRR'
  rw [w.persistenceIntervals_def hKR, w'.persistenceIntervals_def hKR',
    Finset.sum_subset (Finset.range_mono (le_max_left w.maxCard w'.maxCard)) fun k _ hk ↦
      w.persistenceIntervalsDim_eq_zero_of_maxCard_le hKR (by simp at hk; omega),
    Finset.sum_subset (Finset.range_mono (le_max_right w.maxCard w'.maxCard)) fun k _ hk ↦
      w'.persistenceIntervalsDim_eq_zero_of_maxCard_le hKR' (by simp at hk; omega)]
  exact Finset.sum_congr rfl fun k _ ↦ persistenceIntervalsDim_eq_of_isExtension hExt hKR k

end Extension

end FlatFiltration

section ExtensionPropositions
variable {V : Type u}

/-- Proposition `prop:Extension` (`arXiv:2012.13039` §2.3): extending the component set `C ⊆ C'`
(with `C'` finite) gives `R^(m)(C) ≤ R^(m)(C')`, extension of every flat filtration, and
invariance of `P_k(K)` for every `K ≤ R^(m)(C)`. -/
theorem proposition_extension {C C' : Set V} (hCC' : C ⊆ C') (hC' : C'.Finite) (m : ℕ) :
    referenceComplex C m ≤ referenceComplex C' m ∧
      (∀ w : FlatFiltration (referenceComplex C m),
        ∃ w' : FlatFiltration (referenceComplex C' m),
          w.IsExtension w' (referenceComplex_mono_components hCC' m)) ∧
      (∀ (w : FlatFiltration (referenceComplex C m))
        (w' : FlatFiltration (referenceComplex C' m)),
        w.IsExtension w' (referenceComplex_mono_components hCC' m) →
        ∀ {K : PreAbstractSimplicialComplex V} (hK : K ≤ referenceComplex C m) (k : ℕ),
          w.persistenceIntervalsDim hK k =
            w'.persistenceIntervalsDim
              (hK.trans (referenceComplex_mono_components hCC' m)) k) :=
  ⟨referenceComplex_mono_components hCC' m,
    fun w ↦ w.exists_extension (referenceComplex_mono_components hCC' m)
      (finite_faces_referenceComplex hC' m),
    fun _ _ hExt _ hK k ↦ FlatFiltration.persistenceIntervalsDim_eq_of_isExtension hExt hK k⟩

/-- Higher-skeleton extension (`arXiv:2012.13039` §2.3): increasing `m ≤ m'` on finite `C` gives
`R^(m)(C) ≤ R^(m')(C)`, extension of every flat filtration, and invariance of `P_k(K)`. -/
theorem proposition_extension_skeleton {C : Set V} (hC : C.Finite) {m m' : ℕ} (hmm' : m ≤ m') :
    referenceComplex C m ≤ referenceComplex C m' ∧
      (∀ w : FlatFiltration (referenceComplex C m),
        ∃ w' : FlatFiltration (referenceComplex C m'),
          w.IsExtension w' (referenceComplex_mono_dim C hmm')) ∧
      (∀ (w : FlatFiltration (referenceComplex C m))
        (w' : FlatFiltration (referenceComplex C m')),
        w.IsExtension w' (referenceComplex_mono_dim C hmm') →
        ∀ {K : PreAbstractSimplicialComplex V} (hK : K ≤ referenceComplex C m) (k : ℕ),
          w.persistenceIntervalsDim hK k =
            w'.persistenceIntervalsDim (hK.trans (referenceComplex_mono_dim C hmm')) k) :=
  ⟨referenceComplex_mono_dim C hmm',
    fun w ↦ w.exists_extension (referenceComplex_mono_dim C hmm')
      (finite_faces_referenceComplex hC m'),
    fun _ _ hExt _ hK k ↦ FlatFiltration.persistenceIntervalsDim_eq_of_isExtension hExt hK k⟩

end ExtensionPropositions

end Papers.arxiv_2012_13039
