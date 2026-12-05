module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. P. Pakshirajan and M. Sreehari,
"An elementary construction of the Wiener measure", arXiv:2011.05584 (v1),
https://arxiv.org/abs/2011.05584. Original paper copyright (c) 2020 R. P. Pakshirajan and
M. Sreehari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_05584.BoundarySets
public import Papers.arxiv_2011_05584.CanonicalBridge

import Papers.arxiv_2011_05584.CompactSetFunction

/-!
# Construction and Identification of the Wiener Measure (`arXiv:2011.05584v1`)

This module formalizes Section 2 (`main.tex`, lines 174–251) of R. P. Pakshirajan and M. Sreehari,
*An elementary construction of the Wiener measure* (`arXiv:2011.05584v1`), together with the
standing-assumption-compliant counterexamples and sharp repairs for the compact boundary-set
vanishing claims in Section 1 (Theorem 1.4(i, ii)) and Section 2 (Theorem 2.2(i)).

Using the cylindrical intersection identity for compact subsets of $\mathbf{C} = C_0([0, 1])$ and
Polish compact inner regularity on `WienerPath0`, we show that whenever $t : \mathbb{N} \to [0, 1]$
has dense range in $[0, 1]$, the compact set function $\varphi$ (`compactPhi`) agrees with
`canonicalWienerMeasure0` on compact sets and the inner-regular set function $\mu$
(`wienerOuterSetFun`) agrees with `canonicalWienerMeasure0` on the Borel $\sigma$-field
$\mathfrak{C}$. From finite additivity and monotone continuity on $\mathfrak{C}$, we establish
countable additivity of $\mu$ directly via finite partial unions, construct the Borel measure
`pakshirajanWienerMeasure` from `wienerOuterSetFun` via `Measure.ofMeasurable`, prove that it is a
probability measure independent of the dense sequence $t$, and verify its Gaussian
finite-dimensional distributions, Brownian covariance $\min\{u_1, u_2\}$, and pushforward to
`ProbabilityTheory.stdWienerMeasure` on $C([0, 1], \mathbb{R})$.

## Main declarations

* **Identification with `canonicalWienerMeasure0` and full-space normalization**:
  `compactPhi_eq_canonicalWienerMeasure0`, `compactPhiReal_eq_canonicalWienerMeasure0_real`,
  `wienerOuterSetFun_eq_canonicalWienerMeasure0`,
  `wienerSetFunReal_eq_canonicalWienerMeasure0_real`, `wienerOuterSetFun_univ`,
  `wienerSetFunReal_univ`.
* **Finite additivity and set-difference formula on Borel sets**:
  `wienerOuterSetFun_union`, `wienerSetFunReal_union`, `wienerOuterSetFun_biUnion_finset`,
  `wienerSetFunReal_biUnion_finset`, `wienerSetFunReal_diff`.
* **Boundary-set counterexamples on `WienerPath0`, monotone compact limits, and sharp repairs**:
  `exists_isCompact_isBoundarySet_half_le_compactPhiReal`,
  `exists_isCompact_isBoundarySet_compactPhiReal_pos`,
  `exists_isCompact_isBoundarySet_compactPhiReal_ratDenseSeq_pos`,
  `not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero`,
  `exists_seq_isCompact_isBoundarySet_compactPhiReal_pos`,
  `not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero`,
  `exists_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_pos`,
  `not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero`,
  `monotone_wienerOuterSetFun_of_monotone`, `monotone_wienerSetFunReal_of_monotone`,
  `tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq`,
  `tendsto_wienerSetFunReal_of_monotone_isCompact_iUnion_eq`,
  `compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq`,
  `wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact`,
  `wienerSetFunReal_iUnion_eq_zero_of_subset_finiteDimensional`,
  `tendsto_wienerSetFunReal_iUnion_of_monotone_isCompact`.
* **Monotone convergence on Borel sets**:
  `tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq_isCompact`,
  `tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet`,
  `tendsto_wienerOuterSetFun_iUnion_of_monotone_measurableSet`,
  `tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq`.
* **Countable additivity, `pakshirajanWienerMeasure`, Brownian marginals, and concrete witness**:
  `wienerOuterSetFun_iUnion`, `hasSum_wienerSetFunReal_iUnion`, `pakshirajanWienerMeasure`,
  `pakshirajanWienerMeasure_def`, `pakshirajanWienerMeasure_apply`,
  `pakshirajanWienerMeasure_real_apply`, `isProbabilityMeasure_pakshirajanWienerMeasure`,
  `pakshirajanWienerMeasure_eq_canonicalWienerMeasure0`, `pakshirajanWienerMeasure_congr`,
  `map_coordProj_pakshirajanWienerMeasure`, `hasLaw_coordProj_pakshirajanWienerMeasure`,
  `integral_eval_pakshirajanWienerMeasure`, `covariance_eval_pakshirajanWienerMeasure`,
  `map_subtype_val_pakshirajanWienerMeasure`,
  `isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure`, `ratPakshirajanWienerMeasure`,
  `ratPakshirajanWienerMeasure_def`, `ratPakshirajanWienerMeasure_apply`,
  `ratPakshirajanWienerMeasure_real_apply`, `isProbabilityMeasure_ratPakshirajanWienerMeasure`,
  `ratPakshirajanWienerMeasure_eq_canonicalWienerMeasure0`.

## Source correspondence

* Section 1, Theorem 1.4(i, ii) (`main.tex`, lines 143–144, 148–149):
  counterexamples `exists_isCompact_isBoundarySet_compactPhiReal_pos`,
  `not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero`,
  `exists_seq_isCompact_isBoundarySet_compactPhiReal_pos`, and
  `not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero`; monotone-limit repair
  `compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq` (complementing the Lebesgue-null and
  finite-dimensional repairs in `CompactSetFunction.lean`).
* Section 2, Lemma 2.1 (`main.tex`, lines 186–197) and Remark 3(a, b) (`main.tex`,
  lines 198–200): `wienerOuterSetFun_union`, `wienerSetFunReal_union`,
  `wienerOuterSetFun_biUnion_finset`, `wienerSetFunReal_biUnion_finset`, and
  `wienerSetFunReal_diff`.
* Section 2, Theorem 2.2 (`main.tex`, lines 201–218):
  - Part (i) (`main.tex`, lines 202, 207): counterexamples
    `exists_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_pos` and
    `not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero`, together with
    repairs `wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact` and
    `wienerSetFunReal_iUnion_eq_zero_of_subset_finiteDimensional`.
  - Part (ii) (`main.tex`, lines 203, 208–213): `monotone_wienerSetFunReal_of_monotone`,
    `tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq`, and
    `tendsto_wienerSetFunReal_of_monotone_isCompact_iUnion_eq`.
  - Part (iii) (`main.tex`, lines 204, 214–218):
    `tendsto_wienerSetFunReal_iUnion_of_monotone_isCompact`.
* Section 2, Theorem 2.3 (`main.tex`, lines 221–238):
  `tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq_isCompact`,
  `tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet`, and
  `tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq`.
* Section 2, Theorem 2.4 (`main.tex`, lines 239–247):
  `wienerOuterSetFun_iUnion`, `hasSum_wienerSetFunReal_iUnion`, `pakshirajanWienerMeasure`, and
  `isProbabilityMeasure_pakshirajanWienerMeasure`.
* Section 2, Remark 5(i, ii) (`main.tex`, lines 248–251):
  `map_coordProj_pakshirajanWienerMeasure`, `hasLaw_coordProj_pakshirajanWienerMeasure`,
  `integral_eval_pakshirajanWienerMeasure`, `covariance_eval_pakshirajanWienerMeasure`,
  `map_subtype_val_pakshirajanWienerMeasure`,
  `isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure`, and `ratPakshirajanWienerMeasure`.

## Formalization notes

1. **Statement discrepancies in Theorem 1.4(i, ii) (`main.tex`, lines 143–144) and
   Theorem 2.2(i) (`main.tex`, line 202)**: Because $\mathbf{C}$ is an
   infinite-dimensional Banach space, Riesz's theorem (`IsCompact.isBoundarySet_wienerPath0`) shows
   that *every* compact subset $E \subseteq \mathbf{C}$ is a topological boundary set. Since
   $\mu(\mathbf{C}) = \sup_{E \text{ compact}} \varphi(E) = 1$ (`wienerSetFunReal_univ`), there
   exists a compact boundary set $E \subseteq \mathbf{C}$ with $\varphi(E) \ge 1/2 > 0$
   (`exists_isCompact_isBoundarySet_half_le_compactPhiReal`), refuting unguarded Theorem 1.4(i) on
   the concrete dense sequence `ratDenseSeq` in $(0, 1]$
   (`not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero`). Taking the constant sequence
   $K_n = E$ simultaneously refutes unguarded Theorem 1.4(ii) under monotone, antitone,
   set-theoretic, and Hausdorff convergence
   (`not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero`) as well as unguarded Theorem
   2.2(i) (`not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero`). Replacing
   the vacuous boundary-set hypothesis on $K_n$ by $\varphi(K_n) = 0$ (or containment in
   finite-dimensional subspaces) restores both results
   (`compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq`,
   `wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact`,
   `wienerSetFunReal_iUnion_eq_zero_of_subset_finiteDimensional`).
2. **Formalization notes on Section 2 proofs (Lemma 2.1, Theorem 2.2(ii), Theorem 2.3(i),
   Theorem 2.4)**: In Lemma 2.1, Case 2 (`main.tex`, lines 196–197), for disjoint Borel sets
   $A, B$ with $d(A, B) = 0$ and compact $K \subseteq A \cup B$, the intersections $K \cap A$ and
   $K \cap B$ need not be compact individually (a sequence in $K \cap B$ can converge to a point of
   $K \cap A \subseteq K$). Similarly, the inline proofs of Theorem 2.2(ii) (`main.tex`, lines
   208–213) and Theorem 2.3(i) (`main.tex`, lines 228–233) appeal to the unguarded boundary-set
   claims of Theorem 1.4(i, ii) and Theorem 2.2(i), and line 243 cites Theorem 2.3(i) where Theorem
   2.3(ii) is needed for a general Borel union $A = \bigcup_n A_n$. Identifying $\varphi$ and $\mu$
   with `canonicalWienerMeasure0` (restricted from
   `PaperLib.Probability.FunctionalLimit.Donsker.stdWienerMeasure`) via Equation (1) and Polish
   inner regularity establishes Lemma 2.1, Theorem 2.2(ii, iii), Theorem 2.3(i, ii), and Theorem
   2.4 unconditionally with their exact source hypotheses rather than giving a standalone
   elementary construction.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Function NNReal Topology

namespace Papers.arxiv_2011_05584

/-! ### 1. Exact identification of $\varphi$ and $\mu$ with `canonicalWienerMeasure0` -/

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range and any compact subset
$K \subseteq \mathbf{C}$, `compactPhi t K` agrees with `canonicalWienerMeasure0 K`. -/
theorem compactPhi_eq_canonicalWienerMeasure0 {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : Set WienerPath0} (hK : IsCompact K) :
    compactPhi t K = canonicalWienerMeasure0 K := by
  let S : ℕ → Set WienerPath0 :=
    fun n ↦ coordProj (prefixTime t n) ⁻¹' (coordProj (prefixTime t n) '' K)
  have hB_meas (n : ℕ) : MeasurableSet (coordProj (prefixTime t n) '' K) :=
    (isCompact_coordProj_image (prefixTime t n) hK).isClosed.measurableSet
  have hS_null (n : ℕ) : NullMeasurableSet (S n) canonicalWienerMeasure0 :=
    ((hB_meas n).preimage (measurable_coordProj (prefixTime t n))).nullMeasurableSet
  have hK_eq : K = ⋂ n : ℕ, S n := eq_iInter_preimage_image_coordProj_of_isCompact ht_dense hK
  have hmeas_inter : canonicalWienerMeasure0 K = ⨅ n : ℕ, canonicalWienerMeasure0 (S n) := by
    rw [hK_eq]
    exact (antitone_preimage_image_coordProj t K).measure_iInter hS_null
      ⟨0, measure_ne_top canonicalWienerMeasure0 (S 0)⟩
  rw [hmeas_inter, compactPhi_def]
  refine iInf_congr fun n ↦ ?_
  exact (canonicalWienerMeasure0_preimage_coordProj (prefixTime t n) (hB_meas n)).symm

/-- Real-valued companion to `compactPhi_eq_canonicalWienerMeasure0`: for dense $t$ and compact
$K \subseteq \mathbf{C}$, $\varphi(K)$ equals `canonicalWienerMeasure0.real K`. -/
theorem compactPhiReal_eq_canonicalWienerMeasure0_real {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : Set WienerPath0} (hK : IsCompact K) :
    compactPhiReal t K = canonicalWienerMeasure0.real K := by
  rw [compactPhiReal_def, compactPhi_eq_canonicalWienerMeasure0 ht_dense hK, Measure.real]

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range and any Borel subset
$A \subseteq \mathbf{C}$, `wienerOuterSetFun t A` agrees with `canonicalWienerMeasure0 A`. -/
theorem wienerOuterSetFun_eq_canonicalWienerMeasure0 {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : Set WienerPath0} (hA : MeasurableSet A) :
    wienerOuterSetFun t A = canonicalWienerMeasure0 A := by
  rw [wienerOuterSetFun_def, canonicalWienerMeasure0_eq_iSup_isCompact hA]
  exact iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun hK ↦
    compactPhi_eq_canonicalWienerMeasure0 ht_dense hK

/-- Real-valued companion to `wienerOuterSetFun_eq_canonicalWienerMeasure0`: for dense $t$ and any
Borel subset $A \subseteq \mathbf{C}$, $\mu(A)$ equals `canonicalWienerMeasure0.real A`. -/
theorem wienerSetFunReal_eq_canonicalWienerMeasure0_real {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : Set WienerPath0} (hA : MeasurableSet A) :
    wienerSetFunReal t A = canonicalWienerMeasure0.real A := by
  rw [wienerSetFunReal_def, wienerOuterSetFun_eq_canonicalWienerMeasure0 ht_dense hA, Measure.real]

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range,
`wienerOuterSetFun t Set.univ = 1`. -/
theorem wienerOuterSetFun_univ {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t)) :
    wienerOuterSetFun t Set.univ = 1 := by
  rw [wienerOuterSetFun_eq_canonicalWienerMeasure0 ht_dense MeasurableSet.univ, measure_univ]

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range, $\mu(\mathbf{C}) = 1$. -/
theorem wienerSetFunReal_univ {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t)) :
    wienerSetFunReal t Set.univ = 1 := by
  rw [wienerSetFunReal_def, wienerOuterSetFun_univ ht_dense, ENNReal.toReal_one]

/-! ### 2. Finite additivity and set-difference formula on Borel sets -/

/-- Additivity of `wienerOuterSetFun` on two disjoint Borel subsets of $\mathbf{C}$ when $t$ has
dense range in $[0, 1]$. -/
theorem wienerOuterSetFun_union {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A B : Set WienerPath0} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) :
    wienerOuterSetFun t (A ∪ B) = wienerOuterSetFun t A + wienerOuterSetFun t B := by
  rw [wienerOuterSetFun_eq_canonicalWienerMeasure0 ht_dense (hA.union hB),
    wienerOuterSetFun_eq_canonicalWienerMeasure0 ht_dense hA,
    wienerOuterSetFun_eq_canonicalWienerMeasure0 ht_dense hB,
    measure_union hdisj hB]

/-- Additivity of $\mu$ on two disjoint Borel subsets $A, B \subseteq \mathbf{C}$:
$\mu(A \cup B) = \mu(A) + \mu(B)$. -/
theorem wienerSetFunReal_union {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A B : Set WienerPath0} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) :
    wienerSetFunReal t (A ∪ B) = wienerSetFunReal t A + wienerSetFunReal t B := by
  rw [wienerSetFunReal_def, wienerSetFunReal_def, wienerSetFunReal_def,
    wienerOuterSetFun_union ht_dense hA hB hdisj,
    ENNReal.toReal_add (wienerOuterSetFun_ne_top t A) (wienerOuterSetFun_ne_top t B)]

/-- Finite additivity of `wienerOuterSetFun` over any pairwise disjoint `Finset`-indexed family of
Borel subsets of $\mathbf{C}$. -/
theorem wienerOuterSetFun_biUnion_finset {ι : Type*} {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {s : Finset ι} {A : ι → Set WienerPath0}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hdisj : (s : Set ι).PairwiseDisjoint A) :
    wienerOuterSetFun t (⋃ i ∈ s, A i) = ∑ i ∈ s, wienerOuterSetFun t (A i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [← Finset.set_biUnion_coe, Finset.coe_cons, Set.biUnion_insert, Finset.set_biUnion_coe,
      Finset.sum_cons]
    have hAa : MeasurableSet (A a) := hA a (Finset.mem_cons_self a s)
    have hAs : MeasurableSet (⋃ i ∈ s, A i) :=
      s.measurableSet_biUnion fun i hi ↦ hA i (Finset.mem_cons_of_mem hi)
    have hdisj_as : Disjoint (A a) (⋃ i ∈ s, A i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi)
          (ne_of_mem_of_not_mem hi ha).symm
    rw [wienerOuterSetFun_union ht_dense hAa hAs hdisj_as,
      ih (fun i hi ↦ hA i (Finset.mem_cons_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_cons ha)))]

/-- Finite additivity of $\mu$ over any pairwise disjoint `Finset`-indexed family of Borel subsets
of $\mathbf{C}$. -/
theorem wienerSetFunReal_biUnion_finset {ι : Type*} {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {s : Finset ι} {A : ι → Set WienerPath0}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hdisj : (s : Set ι).PairwiseDisjoint A) :
    wienerSetFunReal t (⋃ i ∈ s, A i) = ∑ i ∈ s, wienerSetFunReal t (A i) := by
  rw [wienerSetFunReal_def, wienerOuterSetFun_biUnion_finset ht_dense hA hdisj,
    ENNReal.toReal_sum fun i _ ↦ wienerOuterSetFun_ne_top t (A i)]
  simp_rw [← wienerSetFunReal_def]

/-- Subtractive formula for $\mu$ on nested Borel subsets: if $A, B \subseteq \mathbf{C}$ are Borel
sets with $A \subseteq B$, then $\mu(B \setminus A) = \mu(B) - \mu(A)$. -/
theorem wienerSetFunReal_diff {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A B : Set WienerPath0} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    wienerSetFunReal t (B \ A) = wienerSetFunReal t B - wienerSetFunReal t A := by
  have hunion : wienerSetFunReal t B =
      wienerSetFunReal t A + wienerSetFunReal t (B \ A) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hAB]
    exact wienerSetFunReal_union ht_dense hA (hB.diff hA) disjoint_sdiff_self_right
  linarith

/-! ### 3. Boundary-set counterexamples on `WienerPath0`, monotone compact limits, and repairs -/

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range, there exists a compact boundary
set $E \subseteq \mathbf{C}$ with $\varphi(E) \ge 1/2$. -/
theorem exists_isCompact_isBoundarySet_half_le_compactPhiReal {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    ∃ E : Set WienerPath0, IsCompact E ∧ IsBoundarySet E ∧ (1 / 2 : ℝ) ≤ compactPhiReal t E := by
  let S : Set ℝ :=
    {r : ℝ | ∃ K ⊆ (Set.univ : Set WienerPath0), IsCompact K ∧ compactPhiReal t K = r}
  have hS_ne : S.Nonempty :=
    ⟨0, ∅, Set.empty_subset _, isCompact_empty, compactPhiReal_empty t⟩
  have hS_bdd : BddAbove S := ⟨1, by
    rintro r ⟨K, _, _, rfl⟩
    exact compactPhiReal_le_one t K⟩
  have hsSup : sSup S = 1 := by
    rw [← wienerSetFunReal_eq_sSup t Set.univ, wienerSetFunReal_univ ht_dense]
  have hlt : (1 / 2 : ℝ) < sSup S := by
    rw [hsSup]
    norm_num
  obtain ⟨_, ⟨E, _, hE_comp, rfl⟩, hE_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
  exact ⟨E, hE_comp, IsCompact.isBoundarySet_wienerPath0 hE_comp, hE_gt.le⟩

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range, there exists a compact boundary
set $E \subseteq \mathbf{C}$ with strictly positive $\varphi(E) > 0$. -/
theorem exists_isCompact_isBoundarySet_compactPhiReal_pos {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    ∃ E : Set WienerPath0, IsCompact E ∧ IsBoundarySet E ∧ 0 < compactPhiReal t E := by
  obtain ⟨E, hE_comp, hE_bdry, hE_ge⟩ :=
    exists_isCompact_isBoundarySet_half_le_compactPhiReal ht_dense
  exact ⟨E, hE_comp, hE_bdry, by linarith⟩

/-- Concrete witness on `ratDenseSeq`: there exists a compact boundary set $E \subseteq \mathbf{C}$
with `0 < compactPhiReal ratDenseSeq E`. -/
theorem exists_isCompact_isBoundarySet_compactPhiReal_ratDenseSeq_pos :
    ∃ E : Set WienerPath0, IsCompact E ∧ IsBoundarySet E ∧ 0 < compactPhiReal ratDenseSeq E :=
  exists_isCompact_isBoundarySet_compactPhiReal_pos dense_range_ratDenseSeq

/-- Refutation on `ratDenseSeq` of the unguarded claim that every compact boundary subset of
$\mathbf{C}$ has $\varphi$-value zero. -/
theorem not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero :
    ¬ ∀ E : Set WienerPath0, IsCompact E → IsBoundarySet E → compactPhiReal ratDenseSeq E = 0 := by
  intro h
  obtain ⟨E, hE_comp, hE_bdry, hE_pos⟩ :=
    exists_isCompact_isBoundarySet_compactPhiReal_ratDenseSeq_pos
  exact hE_pos.ne' (h E hE_comp hE_bdry)

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range, there exist compact boundary sets
$K_n \subseteq \mathbf{C}$ and a compact limit $E \subseteq \mathbf{C}$ such that $(K_n)$ converges
to $E$ monotonically, antitonically, setwise, and in `Metric.hausdorffEDist`, while
$\varphi(E) > 0$. -/
theorem exists_seq_isCompact_isBoundarySet_compactPhiReal_pos {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    ∃ (K : ℕ → Set WienerPath0) (E : Set WienerPath0),
      (∀ n, IsCompact (K n)) ∧ (∀ n, IsBoundarySet (K n)) ∧ IsCompact E ∧
      Monotone K ∧ Antitone K ∧ (⋃ n, K n) = E ∧ (⋂ n, K n) = E ∧
      Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (K n) E) Filter.atTop (𝓝 0) ∧
      0 < compactPhiReal t E := by
  obtain ⟨E, hE_comp, hE_bdry, hE_pos⟩ :=
    exists_isCompact_isBoundarySet_compactPhiReal_pos ht_dense
  refine ⟨fun _ ↦ E, E, fun _ ↦ hE_comp, fun _ ↦ hE_bdry, hE_comp, monotone_const,
    antitone_const, Set.iUnion_const E, Set.iInter_const E, ?_, hE_pos⟩
  simp_rw [Metric.hausdorffEDist_self]
  exact tendsto_const_nhds

/-- Concrete refutation on `ratDenseSeq` of the unguarded claim that a limit $E$ of compact boundary
subsets $K_n \subseteq \mathbf{C}$ must satisfy $\varphi(E) = 0$. -/
theorem not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero :
    ¬ ∀ (K : ℕ → Set WienerPath0) (E : Set WienerPath0),
      (∀ n, IsCompact (K n)) → (∀ n, IsBoundarySet (K n)) → IsCompact E →
      Monotone K → Antitone K → (⋃ n, K n) = E → (⋂ n, K n) = E →
      Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (K n) E) Filter.atTop (𝓝 0) →
      compactPhiReal ratDenseSeq E = 0 := by
  intro h
  obtain ⟨K, E, hK_comp, hK_bdry, hE_comp, hmono, hant, hunion, hinter, hhaus, hE_pos⟩ :=
    exists_seq_isCompact_isBoundarySet_compactPhiReal_pos dense_range_ratDenseSeq
  exact hE_pos.ne' (h K E hK_comp hK_bdry hE_comp hmono hant hunion hinter hhaus)

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range, there exists a monotone
increasing sequence $(K_n)$ of compact boundary subsets of $\mathbf{C}$ whose union satisfies
$\mu(\bigcup_n K_n) > 0$. -/
theorem exists_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_pos
    {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t)) :
    ∃ K : ℕ → Set WienerPath0,
      Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, IsBoundarySet (K n)) ∧
      0 < wienerSetFunReal t (⋃ n, K n) := by
  obtain ⟨E, hE_comp, hE_bdry, hE_pos⟩ :=
    exists_isCompact_isBoundarySet_compactPhiReal_pos ht_dense
  refine ⟨fun _ ↦ E, monotone_const, fun _ ↦ hE_comp, fun _ ↦ hE_bdry, ?_⟩
  rw [Set.iUnion_const, wienerSetFunReal_eq_compactPhiReal_of_isCompact hE_comp]
  exact hE_pos

/-- Concrete refutation on `ratDenseSeq` of the unguarded claim that every monotone increasing
sequence of compact boundary subsets of $\mathbf{C}$ has union of $\mu$-value zero. -/
theorem not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero :
    ¬ ∀ K : ℕ → Set WienerPath0,
      Monotone K → (∀ n, IsCompact (K n)) → (∀ n, IsBoundarySet (K n)) →
      wienerSetFunReal ratDenseSeq (⋃ n, K n) = 0 := by
  intro h
  obtain ⟨K, hmono, hK_comp, hK_bdry, hpos⟩ :=
    exists_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_pos dense_range_ratDenseSeq
  exact hpos.ne' (h K hmono hK_comp hK_bdry)

/-- If $A : \mathbb{N} \to \mathrm{Set}\;\mathbf{C}$ is monotone, then
`n ↦ wienerOuterSetFun t (A n)` is monotone. -/
theorem monotone_wienerOuterSetFun_of_monotone {t : ℕ → unitInterval} {A : ℕ → Set WienerPath0}
    (hmono : Monotone A) : Monotone fun n ↦ wienerOuterSetFun t (A n) :=
  fun _ _ hmn ↦ wienerOuterSetFun_mono (hmono hmn)

/-- If $A : \mathbb{N} \to \mathrm{Set}\;\mathbf{C}$ is monotone, then $n \mapsto \mu(A_n)$ is
monotone. -/
theorem monotone_wienerSetFunReal_of_monotone {t : ℕ → unitInterval} {A : ℕ → Set WienerPath0}
    (hmono : Monotone A) : Monotone fun n ↦ wienerSetFunReal t (A n) :=
  fun _ _ hmn ↦ wienerSetFunReal_mono (hmono hmn)

/-- Continuity of $\varphi$ from below along compact subsets exhausting a compact set: if $K_n$ and
$K_0$ are compact subsets of $\mathbf{C}$ with $K_n \uparrow K_0$, then
$\varphi(K_n) \to \varphi(K_0)$ as $n \to \infty$. -/
theorem tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0} {K₀ : Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hK₀ : IsCompact K₀) (hmono : Monotone K)
    (hunion : (⋃ n, K n) = K₀) :
    Filter.Tendsto (fun n ↦ compactPhiReal t (K n)) Filter.atTop
      (𝓝 (compactPhiReal t K₀)) := by
  simp_rw [fun n ↦ compactPhiReal_eq_canonicalWienerMeasure0_real ht_dense (hK n),
    compactPhiReal_eq_canonicalWienerMeasure0_real ht_dense hK₀, ← hunion, Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top canonicalWienerMeasure0 _)).comp
    (tendsto_measure_iUnion_atTop hmono)

/-- Continuity of $\mu$ from below along compact subsets exhausting a compact set: if $K_n$ and
$K_0$ are compact subsets of $\mathbf{C}$ with $K_n \uparrow K_0$, then $\mu(K_n) \to \mu(K_0)$ as
$n \to \infty$. -/
theorem tendsto_wienerSetFunReal_of_monotone_isCompact_iUnion_eq {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0} {K₀ : Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hK₀ : IsCompact K₀) (hmono : Monotone K)
    (hunion : (⋃ n, K n) = K₀) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (K n)) Filter.atTop
      (𝓝 (wienerSetFunReal t K₀)) := by
  simp_rw [fun n ↦ wienerSetFunReal_eq_compactPhiReal_of_isCompact (t := t) (hK n),
    wienerSetFunReal_eq_compactPhiReal_of_isCompact (t := t) hK₀]
  exact tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq ht_dense hK hK₀ hmono hunion

/-- Sharp monotone-exhaustion vanishing principle for $\varphi$: if $K_n$ and $K_0$ are compact
subsets of $\mathbf{C}$ with $K_n \uparrow K_0$ and $\varphi(K_n) = 0$ for every $n$, then
$\varphi(K_0) = 0$. -/
theorem compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0} {K₀ : Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hK₀ : IsCompact K₀) (hmono : Monotone K)
    (hunion : (⋃ n, K n) = K₀) (hzero : ∀ n, compactPhiReal t (K n) = 0) :
    compactPhiReal t K₀ = 0 := by
  have hlim := tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq ht_dense hK hK₀ hmono hunion
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Sharp monotone-union vanishing principle for $\mu$: if $(K_n)$ is a monotone increasing sequence
of compact subsets of $\mathbf{C}$ with $\varphi(K_n) = 0$ for every $n$, then
$\mu(\bigcup_n K_n) = 0$. -/
theorem wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K)
    (hzero : ∀ n, compactPhiReal t (K n) = 0) :
    wienerSetFunReal t (⋃ n, K n) = 0 := by
  refine le_antisymm ?_ (wienerSetFunReal_nonneg t (⋃ n, K n))
  rw [wienerSetFunReal_eq_sSup]
  refine csSup_le ⟨0, ∅, Set.empty_subset _, isCompact_empty, compactPhiReal_empty t⟩ ?_
  rintro r ⟨C, hCU, hC, rfl⟩
  have hCK_comp (n : ℕ) : IsCompact (C ∩ K n) := hC.inter_right (hK n).isClosed
  have hCK_mono : Monotone fun n ↦ C ∩ K n :=
    fun _ _ hmn ↦ Set.inter_subset_inter_right C (hmono hmn)
  have hCK_union : (⋃ n, C ∩ K n) = C := by
    rw [← Set.inter_iUnion, Set.inter_eq_left.mpr hCU]
  have hCK_zero (n : ℕ) : compactPhiReal t (C ∩ K n) = 0 :=
    le_antisymm ((compactPhiReal_mono Set.inter_subset_right).trans_eq (hzero n))
      (compactPhiReal_nonneg t (C ∩ K n))
  exact (compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq ht_dense hCK_comp hC hCK_mono
    hCK_union hCK_zero).le

/-- Specialization of `wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact` to compact sets lying
in finite-dimensional subspaces: for an injective sequence $t : \mathbb{N} \to (0, 1]$ with dense
range in $[0, 1]$, if $(K_n)$ is a monotone sequence of compact sets with $K_n \subseteq V_n$ for
finite-dimensional subspaces $V_n \le \mathbf{C}$, then $\mu(\bigcup_n K_n) = 0$. -/
theorem wienerSetFunReal_iUnion_eq_zero_of_subset_finiteDimensional {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t)
    (ht_dense : Dense (Set.range t))
    {V : ℕ → Submodule ℝ WienerPath0} [∀ n, FiniteDimensional ℝ (V n)]
    {K : ℕ → Set WienerPath0} (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K)
    (hKV : ∀ n, K n ⊆ (V n : Set WienerPath0)) :
    wienerSetFunReal t (⋃ n, K n) = 0 :=
  wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact ht_dense hK hmono fun n ↦
    compactPhiReal_eq_zero_of_subset_finiteDimensional ht_pos ht_inj (hKV n)

/-- Continuity of $\mu$ along any monotone increasing sequence of compact subsets of $\mathbf{C}$:
if $K_n$ are compact and $K_n \uparrow$, then $\mu(K_n) \to \mu(\bigcup_n K_n)$ as
$n \to \infty$. -/
theorem tendsto_wienerSetFunReal_iUnion_of_monotone_isCompact {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (K n)) Filter.atTop
      (𝓝 (wienerSetFunReal t (⋃ n, K n))) := by
  have hmeas (n : ℕ) : MeasurableSet (K n) := (hK n).isClosed.measurableSet
  simp_rw [fun n ↦ wienerSetFunReal_eq_canonicalWienerMeasure0_real ht_dense (hmeas n),
    wienerSetFunReal_eq_canonicalWienerMeasure0_real ht_dense (MeasurableSet.iUnion hmeas),
    Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top canonicalWienerMeasure0 _)).comp
    (tendsto_measure_iUnion_atTop hmono)

/-! ### 4. Monotone convergence of $\mu$ on Borel sets -/

/-- Continuity of $\mu$ from below for Borel sets exhausting a compact set: if
$A_n \in \mathfrak{C}$ satisfy $A_n \uparrow K$ for a compact subset $K \subseteq \mathbf{C}$, then
$\mu(A_n) \to \mu(K)$ as $n \to \infty$. -/
theorem tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq_isCompact
    {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : ℕ → Set WienerPath0} {K : Set WienerPath0}
    (hA : ∀ n, MeasurableSet (A n)) (hK : IsCompact K) (hmono : Monotone A)
    (hunion : (⋃ n, A n) = K) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (A n)) Filter.atTop
      (𝓝 (wienerSetFunReal t K)) := by
  simp_rw [fun n ↦ wienerSetFunReal_eq_canonicalWienerMeasure0_real ht_dense (hA n),
    wienerSetFunReal_eq_canonicalWienerMeasure0_real ht_dense hK.isClosed.measurableSet,
    ← hunion, Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top canonicalWienerMeasure0 _)).comp
    (tendsto_measure_iUnion_atTop hmono)

/-- Continuity of $\mu$ from below along any monotone increasing sequence of Borel subsets of
$\mathbf{C}$: if $A_n \in \mathfrak{C}$ satisfy $A_n \uparrow$, then
$\mu(A_n) \to \mu(\bigcup_n A_n)$ as $n \to \infty$. -/
theorem tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : ℕ → Set WienerPath0}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (A n)) Filter.atTop
      (𝓝 (wienerSetFunReal t (⋃ n, A n))) := by
  simp_rw [fun n ↦ wienerSetFunReal_eq_canonicalWienerMeasure0_real ht_dense (hA n),
    wienerSetFunReal_eq_canonicalWienerMeasure0_real ht_dense (MeasurableSet.iUnion hA),
    Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top canonicalWienerMeasure0 _)).comp
    (tendsto_measure_iUnion_atTop hmono)

/-- `ℝ≥0∞`-valued companion to `tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet`: along
any monotone increasing sequence of Borel subsets $A_n \subseteq \mathbf{C}$,
`wienerOuterSetFun t (A n)` converges to `wienerOuterSetFun t (⋃ n, A n)`. -/
theorem tendsto_wienerOuterSetFun_iUnion_of_monotone_measurableSet {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : ℕ → Set WienerPath0}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Filter.Tendsto (fun n ↦ wienerOuterSetFun t (A n)) Filter.atTop
      (𝓝 (wienerOuterSetFun t (⋃ n, A n))) := by
  have hofReal (B : Set WienerPath0) :
      ENNReal.ofReal (wienerSetFunReal t B) = wienerOuterSetFun t B := by
    rw [wienerSetFunReal_def, ENNReal.ofReal_toReal (wienerOuterSetFun_ne_top t B)]
  simpa only [hofReal] using ENNReal.tendsto_ofReal
    (tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet ht_dense hA hmono)

/-- Continuity of $\mu$ from below with an explicit Borel target set: if $A_n, A_0 \in \mathfrak{C}$
satisfy $A_n \uparrow A_0$, then $\mu(A_n) \to \mu(A_0)$ as $n \to \infty$. -/
theorem tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : ℕ → Set WienerPath0} {A₀ : Set WienerPath0}
    (hA : ∀ n, MeasurableSet (A n)) (hA₀ : MeasurableSet A₀) (hmono : Monotone A)
    (hunion : (⋃ n, A n) = A₀) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (A n)) Filter.atTop
      (𝓝 (wienerSetFunReal t A₀)) := by
  simp_rw [fun n ↦ wienerSetFunReal_eq_canonicalWienerMeasure0_real ht_dense (hA n),
    wienerSetFunReal_eq_canonicalWienerMeasure0_real ht_dense hA₀, ← hunion, Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top canonicalWienerMeasure0 _)).comp
    (tendsto_measure_iUnion_atTop hmono)

/-! ### 5. Countable additivity, `pakshirajanWienerMeasure`, Brownian marginals, and witness -/

private lemma iUnion_biUnion_range {α : Type*} (A : ℕ → Set α) :
    (⋃ n : ℕ, ⋃ k ∈ Finset.range n, A k) = ⋃ k : ℕ, A k := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range]
  exact ⟨fun ⟨_, k, _, hx⟩ ↦ ⟨k, hx⟩, fun ⟨k, hx⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hx⟩⟩

/-- Countable additivity of `wienerOuterSetFun` over pairwise disjoint Borel subsets of $\mathbf{C}$
when $t$ has dense range in $[0, 1]$, proved via finite partial unions and monotone continuity. -/
theorem wienerOuterSetFun_iUnion {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : ℕ → Set WienerPath0} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) :
    wienerOuterSetFun t (⋃ n, A n) = ∑' n, wienerOuterSetFun t (A n) := by
  let B : ℕ → Set WienerPath0 := fun n ↦ ⋃ k ∈ Finset.range n, A k
  have hB_meas (n : ℕ) : MeasurableSet (B n) :=
    (Finset.range n).measurableSet_biUnion fun k _ ↦ hA k
  have hB_mono : Monotone B :=
    fun _ _ hmn ↦ Set.biUnion_subset_biUnion_left (Finset.range_mono hmn)
  have hB_sum (n : ℕ) :
      wienerOuterSetFun t (B n) = ∑ k ∈ Finset.range n, wienerOuterSetFun t (A k) :=
    wienerOuterSetFun_biUnion_finset ht_dense (fun k _ ↦ hA k) (hdisj.set_pairwise _)
  have hlim_union : Filter.Tendsto (fun n ↦ wienerOuterSetFun t (B n)) Filter.atTop
      (𝓝 (wienerOuterSetFun t (⋃ k, A k))) := by
    simpa only [B, iUnion_biUnion_range] using
      tendsto_wienerOuterSetFun_iUnion_of_monotone_measurableSet ht_dense hB_meas hB_mono
  simp_rw [hB_sum] at hlim_union
  exact tendsto_nhds_unique hlim_union (ENNReal.tendsto_nat_tsum _)

/-- Countable additivity of $\mu$ in `ℝ`: for any pairwise disjoint sequence $(A_n)$ of Borel
subsets of $\mathbf{C}$, the series $\sum_{n = 0}^\infty \mu(A_n)$ converges to
$\mu(\bigcup_n A_n)$. -/
theorem hasSum_wienerSetFunReal_iUnion {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : ℕ → Set WienerPath0} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) :
    HasSum (fun n ↦ wienerSetFunReal t (A n)) (wienerSetFunReal t (⋃ n, A n)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ wienerSetFunReal_nonneg t (A k))]
  let B : ℕ → Set WienerPath0 := fun n ↦ ⋃ k ∈ Finset.range n, A k
  have hB_meas (n : ℕ) : MeasurableSet (B n) :=
    (Finset.range n).measurableSet_biUnion fun k _ ↦ hA k
  have hB_mono : Monotone B :=
    fun _ _ hmn ↦ Set.biUnion_subset_biUnion_left (Finset.range_mono hmn)
  have hB_sum (n : ℕ) :
      wienerSetFunReal t (B n) = ∑ k ∈ Finset.range n, wienerSetFunReal t (A k) :=
    wienerSetFunReal_biUnion_finset ht_dense (fun k _ ↦ hA k) (hdisj.set_pairwise _)
  have hlim_union : Filter.Tendsto (fun n ↦ wienerSetFunReal t (B n)) Filter.atTop
      (𝓝 (wienerSetFunReal t (⋃ k, A k))) := by
    simpa only [B, iUnion_biUnion_range] using
      tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet ht_dense hB_meas hB_mono
  simpa only [hB_sum] using hlim_union

/-- The Borel measure $\mu$ on `WienerPath0` constructed directly from `wienerOuterSetFun t` via
`Measure.ofMeasurable` for a sequence $t : \mathbb{N} \to [0, 1]$ with dense range. -/
noncomputable def pakshirajanWienerMeasure (t : ℕ → unitInterval)
    (ht_dense : Dense (Set.range t)) : Measure WienerPath0 :=
  Measure.ofMeasurable (fun A _ ↦ wienerOuterSetFun t A) (wienerOuterSetFun_empty t)
    (fun _ ↦ wienerOuterSetFun_iUnion ht_dense)

/-- Unfolding identity for `pakshirajanWienerMeasure`. -/
theorem pakshirajanWienerMeasure_def (t : ℕ → unitInterval) (ht_dense : Dense (Set.range t)) :
    pakshirajanWienerMeasure t ht_dense =
      Measure.ofMeasurable (fun A _ ↦ wienerOuterSetFun t A) (wienerOuterSetFun_empty t)
        (fun _ ↦ wienerOuterSetFun_iUnion ht_dense) :=
  (rfl)

@[simp, grind =]
theorem pakshirajanWienerMeasure_apply {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : Set WienerPath0} (hA : MeasurableSet A) :
    pakshirajanWienerMeasure t ht_dense A = wienerOuterSetFun t A := by
  rw [pakshirajanWienerMeasure_def, Measure.ofMeasurable_apply A hA]

@[simp]
theorem pakshirajanWienerMeasure_real_apply {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : Set WienerPath0} (hA : MeasurableSet A) :
    (pakshirajanWienerMeasure t ht_dense).real A = wienerSetFunReal t A := by
  rw [Measure.real, pakshirajanWienerMeasure_apply ht_dense hA, wienerSetFunReal_def]

/-- `pakshirajanWienerMeasure t ht_dense` is a probability measure on the Borel $\sigma$-field
$\mathfrak{C}$ of `WienerPath0`. -/
instance isProbabilityMeasure_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    IsProbabilityMeasure (pakshirajanWienerMeasure t ht_dense) :=
  ⟨by rw [pakshirajanWienerMeasure_apply ht_dense MeasurableSet.univ,
    wienerOuterSetFun_univ ht_dense]⟩

/-- `pakshirajanWienerMeasure t ht_dense` coincides as a Borel measure with
`canonicalWienerMeasure0`. -/
theorem pakshirajanWienerMeasure_eq_canonicalWienerMeasure0 {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    pakshirajanWienerMeasure t ht_dense = canonicalWienerMeasure0 := by
  ext A hA
  rw [pakshirajanWienerMeasure_apply ht_dense hA,
    wienerOuterSetFun_eq_canonicalWienerMeasure0 ht_dense hA]

/-- `pakshirajanWienerMeasure` is independent of the choice of dense sequence in $[0, 1]$. -/
theorem pakshirajanWienerMeasure_congr {t₁ t₂ : ℕ → unitInterval}
    (ht₁ : Dense (Set.range t₁)) (ht₂ : Dense (Set.range t₂)) :
    pakshirajanWienerMeasure t₁ ht₁ = pakshirajanWienerMeasure t₂ ht₂ := by
  rw [pakshirajanWienerMeasure_eq_canonicalWienerMeasure0 ht₁,
    pakshirajanWienerMeasure_eq_canonicalWienerMeasure0 ht₂]

/-- Pushing `pakshirajanWienerMeasure` forward along any coordinate projection
`coordProj u` yields the centered $p$-variate Brownian Gaussian measure `fddGaussian u`. -/
theorem map_coordProj_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {p : ℕ} (u : Fin p → unitInterval) :
    (pakshirajanWienerMeasure t ht_dense).map (coordProj u) = fddGaussian u := by
  rw [pakshirajanWienerMeasure_eq_canonicalWienerMeasure0 ht_dense,
    map_coordProj_canonicalWienerMeasure0]

/-- Under `pakshirajanWienerMeasure`, any finite coordinate vector $\pi_{u_1, \dots, u_p}$ has the
multivariate Gaussian law $\mathcal{N}(0, (\min\{u_j, u_r\})_{j, r})$. -/
theorem hasLaw_coordProj_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {p : ℕ} (u : Fin p → unitInterval) :
    HasLaw (coordProj u) (ProbabilityTheory.multivariateGaussian 0 (bmCovMatrix u))
      (pakshirajanWienerMeasure t ht_dense) := by
  refine HasLaw.mk (measurable_coordProj u).aemeasurable ?_
  rw [← fddGaussian_def, map_coordProj_pakshirajanWienerMeasure ht_dense u]

/-- Every coordinate evaluation $x \mapsto x(u)$ ($u \in [0, 1]$) has expectation $0$ under
`pakshirajanWienerMeasure`. -/
theorem integral_eval_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) (u : unitInterval) :
    ∫ x : WienerPath0, (x : C(unitInterval, ℝ)) u ∂(pakshirajanWienerMeasure t ht_dense) = 0 := by
  let u₀ : Fin 1 → unitInterval := fun _ ↦ u
  have hmeas_eval : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      ((pakshirajanWienerMeasure t ht_dense).map (coordProj u₀)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.aestronglyMeasurable
  have hmap := integral_map (measurable_coordProj u₀).aemeasurable hmeas_eval
  have heval : (fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u) =
      fun x : WienerPath0 ↦ coordProj u₀ x 0 := by
    ext x
    simp only [coordProj_apply, u₀]
  rw [heval, ← hmap, map_coordProj_pakshirajanWienerMeasure ht_dense u₀,
    integral_eval_fddGaussian u₀ 0]

/-- Under `pakshirajanWienerMeasure`, the covariance between $x(u_1)$ and $x(u_2)$ equals
$\min\{u_1, u_2\}$ for all $u_1, u_2 \in [0, 1]$. -/
theorem covariance_eval_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) (u₁ u₂ : unitInterval) :
    cov[fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u₁,
      fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u₂;
      pakshirajanWienerMeasure t ht_dense] = min (u₁ : ℝ) (u₂ : ℝ) := by
  let u : Fin 2 → unitInterval := fun j ↦ if j = 0 then u₁ else u₂
  have hu0 : u 0 = u₁ := rfl
  have hu1 : u 1 = u₂ := rfl
  have hmeas0 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      ((pakshirajanWienerMeasure t ht_dense).map (coordProj u)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.aestronglyMeasurable
  have hmeas1 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      ((pakshirajanWienerMeasure t ht_dense).map (coordProj u)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.aestronglyMeasurable
  have hcov := covariance_map hmeas0 hmeas1 (measurable_coordProj u).aemeasurable
  have hf0 : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ∘ coordProj u) =
      fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u₁ := by
    ext x
    simp only [Function.comp_apply, coordProj_apply, hu0]
  have hf1 : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ∘ coordProj u) =
      fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u₂ := by
    ext x
    simp only [Function.comp_apply, coordProj_apply, hu1]
  rw [← hf0, ← hf1, ← hcov, map_coordProj_pakshirajanWienerMeasure ht_dense u,
    covariance_eval_fddGaussian u 0 1, hu0, hu1]

/-- Pushing `pakshirajanWienerMeasure` forward along `Subtype.val : WienerPath0 → C([0, 1], ℝ)`
recovers the standard Wiener measure `ProbabilityTheory.stdWienerMeasure`. -/
theorem map_subtype_val_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    (pakshirajanWienerMeasure t ht_dense).map Subtype.val =
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  rw [pakshirajanWienerMeasure_eq_canonicalWienerMeasure0 ht_dense,
    map_subtype_val_canonicalWienerMeasure0]

/-- The pushforward of `pakshirajanWienerMeasure` to $C([0, 1], \mathbb{R})$ satisfies the standard
unit-variance Wiener measure characterization `ProbabilityTheory.IsWienerMeasure 1`. -/
theorem isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    ProbabilityTheory.IsWienerMeasure 1
      ((pakshirajanWienerMeasure t ht_dense).map Subtype.val) := by
  rw [map_subtype_val_pakshirajanWienerMeasure ht_dense]
  exact ProbabilityTheory.isWienerMeasure_wienerMeasure 1

/-- Concrete specialization of `pakshirajanWienerMeasure` on the injective enumeration `ratDenseSeq`
of the rational numbers in $(0, 1]$. -/
noncomputable def ratPakshirajanWienerMeasure : Measure WienerPath0 :=
  pakshirajanWienerMeasure ratDenseSeq dense_range_ratDenseSeq

/-- Unfolding identity for `ratPakshirajanWienerMeasure`. -/
theorem ratPakshirajanWienerMeasure_def :
    ratPakshirajanWienerMeasure =
      pakshirajanWienerMeasure ratDenseSeq dense_range_ratDenseSeq :=
  (rfl)

@[simp, grind =]
theorem ratPakshirajanWienerMeasure_apply {A : Set WienerPath0} (hA : MeasurableSet A) :
    ratPakshirajanWienerMeasure A = wienerOuterSetFun ratDenseSeq A := by
  rw [ratPakshirajanWienerMeasure_def,
    pakshirajanWienerMeasure_apply dense_range_ratDenseSeq hA]

@[simp]
theorem ratPakshirajanWienerMeasure_real_apply {A : Set WienerPath0} (hA : MeasurableSet A) :
    ratPakshirajanWienerMeasure.real A = wienerSetFunReal ratDenseSeq A := by
  rw [ratPakshirajanWienerMeasure_def,
    pakshirajanWienerMeasure_real_apply dense_range_ratDenseSeq hA]

/-- `ratPakshirajanWienerMeasure` is a probability measure on `WienerPath0`. -/
instance isProbabilityMeasure_ratPakshirajanWienerMeasure :
    IsProbabilityMeasure ratPakshirajanWienerMeasure := by
  rw [ratPakshirajanWienerMeasure_def]
  infer_instance

/-- `ratPakshirajanWienerMeasure` agrees with `canonicalWienerMeasure0`. -/
theorem ratPakshirajanWienerMeasure_eq_canonicalWienerMeasure0 :
    ratPakshirajanWienerMeasure = canonicalWienerMeasure0 := by
  rw [ratPakshirajanWienerMeasure_def,
    pakshirajanWienerMeasure_eq_canonicalWienerMeasure0 dense_range_ratDenseSeq]

/- Concrete intended-domain witness simultaneously instantiating all standing hypotheses of the
construction on `ratDenseSeq` — strict positivity in `(0, 1]`, injectivity, density in `[0, 1]`,
strict positive-definiteness of all finite-dimensional Brownian covariance matrices, probability
normalization of `ratPakshirajanWienerMeasure`, and the `IsWienerMeasure 1` property of its ambient
pushforward. -/
example :
    (∀ n, 0 < (ratDenseSeq n : ℝ)) ∧
      Function.Injective ratDenseSeq ∧
      Dense (Set.range ratDenseSeq) ∧
      (∀ n, (bmCovMatrix (prefixTime ratDenseSeq n)).PosDef) ∧
      IsProbabilityMeasure ratPakshirajanWienerMeasure ∧
      ProbabilityTheory.IsWienerMeasure 1 (ratPakshirajanWienerMeasure.map Subtype.val) := by
  refine ⟨ratDenseSeq_pos, injective_ratDenseSeq, dense_range_ratDenseSeq,
    fun n ↦ posDef_bmCovMatrix (prefixTime_pos ratDenseSeq_pos n)
      (injective_prefixTime injective_ratDenseSeq n),
    inferInstance, ?_⟩
  rw [ratPakshirajanWienerMeasure_def]
  exact isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure dense_range_ratDenseSeq

end Papers.arxiv_2011_05584
