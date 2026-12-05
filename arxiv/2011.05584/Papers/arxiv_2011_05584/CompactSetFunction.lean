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
public import Papers.arxiv_2011_05584.Defs

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Compact Set Function $\varphi$ and Its Section 1 Properties (`arXiv:2011.05584v1`)

This module formalizes Section 1 (`main.tex`, lines 59–173) of R. P. Pakshirajan and M. Sreehari,
*An elementary construction of the Wiener measure* (`arXiv:2011.05584v1`): the cylindrical
intersection formula for compact subsets of $\mathbf{C} = C_0([0, 1])$, monotonicity and limit
characterization of the finite-dimensional Gaussian approximations defining $\varphi(K)$, finite
additivity of $\varphi$ on disjoint compact sets, the infinite-dimensional boundary-set property on
$\mathbf{C}$ together with repaired Lebesgue-null and finite-dimensional vanishing criteria, and
continuity of $\varphi$ from above along decreasing sequences of compact sets.

## Main declarations

* **Prefix-time properties and structural relation**:
  `prefixTime_pos`, `injective_prefixTime`, `isCompact_coordProj_image`,
  `antitone_preimage_image_coordProj`, `eq_iInter_preimage_image_coordProj_of_isCompact`.
* **Monotonicity, limit characterization, and full-space value**:
  `antitone_fddGaussian_image_of_isCompact`, `antitone_fddGaussian_toReal_image_of_isCompact`,
  `antitone_cylMeasure_preimage_image_of_isCompact`, `tendsto_fddGaussian_image_compactPhi`,
  `tendsto_fddGaussian_toReal_compactPhiReal`, `tendsto_cylMeasure_toReal_compactPhiReal`,
  `coordProj_image_univ`, `compactPhi_univ`, `compactPhiReal_univ`.
* **Asymptotic projection separation and finite additivity on compact sets**:
  `exists_forall_ge_disjoint_coordProj_image`, `compactPhi_union`, `compactPhiReal_union`,
  `compactPhi_biUnion_finset`, `compactPhiReal_biUnion_finset`.
* **Boundary sets in $\mathbf{C}$, repaired vanishing criteria, and continuity from above**:
  `IsCompact.isBoundarySet_wienerPath0`,
  `compactPhi_eq_zero_of_volume_coordProj_image_eq_zero`,
  `compactPhiReal_eq_zero_of_volume_coordProj_image_eq_zero`,
  `compactPhi_eq_zero_of_iUnion_volume_coordProj_image_eq_zero`,
  `compactPhiReal_eq_zero_of_iUnion_volume_coordProj_image_eq_zero`,
  `compactPhi_eq_zero_of_subset_finiteDimensional`,
  `compactPhiReal_eq_zero_of_subset_finiteDimensional`,
  `coordProj_image_iInter_of_antitone`, `antitone_compactPhi_of_antitone`,
  `antitone_compactPhiReal_of_antitone`, `compactPhi_iInter_of_antitone`,
  `tendsto_compactPhi_iInter_of_antitone`, `tendsto_compactPhiReal_iInter_of_antitone`.

## Source correspondence

* Equation (1) (`main.tex`, lines 59–67): compactness of $\pi_{t_1, \dots, t_n}(K)$
  (`isCompact_coordProj_image`) and cylindrical intersection representation
  `eq_iInter_preimage_image_coordProj_of_isCompact`.
* Unlabelled Theorem 1.1 (`main.tex`, lines 69–90) and Equation (2) (`main.tex`,
  lines 91–96): `antitone_fddGaussian_image_of_isCompact`,
  `antitone_fddGaussian_toReal_image_of_isCompact`,
  `antitone_cylMeasure_preimage_image_of_isCompact`, `tendsto_fddGaussian_image_compactPhi`,
  `tendsto_fddGaussian_toReal_compactPhiReal`, `tendsto_cylMeasure_toReal_compactPhiReal`,
  `coordProj_image_univ`, `compactPhi_univ`, and `compactPhiReal_univ`.
* Lemma 1.2 (`main.tex`, lines 99–129) and Remark 1(a–c) (`main.tex`,
  lines 130–133): `exists_forall_ge_disjoint_coordProj_image`, `compactPhi_union`,
  `compactPhiReal_union`, `compactPhi_biUnion_finset`, and `compactPhiReal_biUnion_finset`
  (with Remark 1(b, c) given by `compactPhiReal_nonneg` and `compactPhiReal_mono` in `Defs.lean`).
* Theorem 1.4 (`main.tex`, lines 142–173):
  - Parts (i)–(ii) (`main.tex`, lines 143–144, 148–149): infinite-dimensional Riesz specialization
    `IsCompact.isBoundarySet_wienerPath0` and repaired vanishing theorems
    `compactPhi_eq_zero_of_volume_coordProj_image_eq_zero`,
    `compactPhiReal_eq_zero_of_volume_coordProj_image_eq_zero`,
    `compactPhi_eq_zero_of_iUnion_volume_coordProj_image_eq_zero`,
    `compactPhiReal_eq_zero_of_iUnion_volume_coordProj_image_eq_zero`,
    `compactPhi_eq_zero_of_subset_finiteDimensional`, and
    `compactPhiReal_eq_zero_of_subset_finiteDimensional`.
  - Part (iii) (`main.tex`, lines 145, 150–173): `coordProj_image_iInter_of_antitone`,
    `antitone_compactPhi_of_antitone`, `antitone_compactPhiReal_of_antitone`,
    `compactPhi_iInter_of_antitone`, `tendsto_compactPhi_iInter_of_antitone`, and
    `tendsto_compactPhiReal_iInter_of_antitone`.

## Formalization notes

1. **Proof detail in Lemma 1.2 (`main.tex`, lines 113–121)**: For disjoint compact
   sets $K_1, K_2 \subseteq \mathbf{C}$, the finite-dimensional projections
   $\pi_{t_1, \dots, t_n}(K_1)$ and $\pi_{t_1, \dots, t_n}(K_2)$ need not be disjoint for every
   $n \ge 1$. Compactness of $K_1, K_2$ and density of $T$ in $[0, 1]$ imply that they are disjoint
   for all sufficiently large $n$ (`exists_forall_ge_disjoint_coordProj_image`), which suffices to
   evaluate the limit as $n \to \infty$ (`compactPhi_union`, `compactPhiReal_union`).
2. **Theorem 1.4(i)–(ii) (`main.tex`, lines 143–144, 148–149)**: Because
   $\mathbf{C}$ is infinite-dimensional (`not_finiteDimensional_wienerPath0`), Riesz's theorem
   implies that *every* compact subset $K \subseteq \mathbf{C}$ is a boundary set
   (`IsCompact.isBoundarySet_wienerPath0`). In addition, Lemma 1.3 requires
   saturation (`BoundarySets.lean`), and a closed set with empty interior in $\mathbb{R}^r$ need not
   have Lebesgue measure zero (for instance, a fat Cantor set). However, the Gaussian
   absolute-continuity argument on lines 148–149 holds whenever some coordinate projection
   $\pi_{t_0, \dots, t_r}(E)$ has Lebesgue measure zero
   (`compactPhiReal_eq_zero_of_volume_coordProj_image_eq_zero`,
   `compactPhiReal_eq_zero_of_iUnion_volume_coordProj_image_eq_zero`), and in particular whenever
   $E$ is contained in a finite-dimensional subspace of $\mathbf{C}$
   (`compactPhiReal_eq_zero_of_subset_finiteDimensional`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2011_05584

/-! ### 1. Prefix-time helpers and structural relation -/

/-- If every entry of $t : \mathbb{N} \to [0, 1]$ is strictly positive, then every entry of the
initial prefix `prefixTime t n` is strictly positive. -/
theorem prefixTime_pos {t : ℕ → unitInterval} (ht_pos : ∀ n, 0 < (t n : ℝ))
    (n : ℕ) (j : Fin (n + 1)) : 0 < (prefixTime t n j : ℝ) := by
  rw [prefixTime_apply]
  exact ht_pos j

/-- If $t : \mathbb{N} \to [0, 1]$ is injective, then every initial prefix `prefixTime t n` is
injective. -/
theorem injective_prefixTime {t : ℕ → unitInterval} (ht_inj : Function.Injective t) (n : ℕ) :
    Function.Injective (prefixTime t n) := by
  intro i j hij
  rw [prefixTime_apply, prefixTime_apply] at hij
  exact Fin.ext (ht_inj hij)

/-- The image of a compact subset $K \subseteq \mathbf{C}$ under any coordinate projection
`coordProj u` is compact in `EuclideanSpace ℝ (Fin k)`. -/
theorem isCompact_coordProj_image {k : ℕ} (u : Fin k → unitInterval)
    {K : Set WienerPath0} (hK : IsCompact K) :
    IsCompact (coordProj u '' K) :=
  hK.image (continuous_coordProj u)

private lemma coordProj_prefixTime_eq_of_le {t : ℕ → unitInterval} {m n : ℕ} (hmn : m ≤ n)
    {x y : WienerPath0}
    (hxy : coordProj (prefixTime t n) x = coordProj (prefixTime t n) y) :
    coordProj (prefixTime t m) x = coordProj (prefixTime t m) y := by
  ext j
  let j' : Fin (n + 1) := Fin.castLE (Nat.add_le_add_right hmn 1) j
  have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v j') hxy
  simpa only [coordProj_apply, prefixTime_apply, Fin.val_castLE, j'] using hj

private lemma eq_of_eval_eq_of_dense {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {x y : WienerPath0}
    (h : ∀ r : ℕ, (x : C(unitInterval, ℝ)) (t r) = (y : C(unitInterval, ℝ)) (t r)) :
    x = y := by
  have hfun : (⇑(x : C(unitInterval, ℝ)) : unitInterval → ℝ) = ⇑(y : C(unitInterval, ℝ)) :=
    Continuous.ext_on ht_dense (ContinuousMap.continuous _) (ContinuousMap.continuous _)
      (by rintro _ ⟨r, rfl⟩; exact h r)
  exact WienerPath0.ext (congr_fun hfun)

/-- The cylindrical saturation sets $\pi_{t_0, \dots, t_n}^{-1}(\pi_{t_0, \dots, t_n}(E))$ form an
antitone sequence in $n$. -/
theorem antitone_preimage_image_coordProj (t : ℕ → unitInterval) (E : Set WienerPath0) :
    Antitone fun n : ℕ ↦ coordProj (prefixTime t n) ⁻¹' (coordProj (prefixTime t n) '' E) := by
  intro m n hmn x hx
  rcases hx with ⟨y, hyE, hyx⟩
  exact ⟨y, hyE, coordProj_prefixTime_eq_of_le hmn hyx⟩

/-- Structural relation for compact subsets of $\mathbf{C}$: if $t : \mathbb{N} \to [0, 1]$ has
dense range in $[0, 1]$ and $K \subseteq \mathbf{C}$ is compact, then
$K = \bigcap_{n = 0}^\infty \pi_{t_0, \dots, t_n}^{-1}(\pi_{t_0, \dots, t_n}(K))$. -/
theorem eq_iInter_preimage_image_coordProj_of_isCompact {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : Set WienerPath0} (hK : IsCompact K) :
    K = ⋂ n : ℕ, coordProj (prefixTime t n) ⁻¹' (coordProj (prefixTime t n) '' K) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun n ↦ Set.subset_preimage_image _ _) ?_
  intro x hx
  have hex : ∀ n : ℕ, ∃ y ∈ K, coordProj (prefixTime t n) y = coordProj (prefixTime t n) x := by
    intro n
    exact Set.mem_iInter.mp hx n
  choose y hyK hy_eq using hex
  obtain ⟨y₀, hy₀K, φ, hφ, hy_lim⟩ := hK.tendsto_subseq hyK
  have hxy₀ : x = y₀ := by
    refine eq_of_eval_eq_of_dense ht_dense fun r ↦ ?_
    have hlim_y₀ : Tendsto (fun m : ℕ ↦ (y (φ m) : C(unitInterval, ℝ)) (t r))
        atTop (𝓝 ((y₀ : C(unitInterval, ℝ)) (t r))) :=
      ((WienerPath0.continuous_eval (t r)).tendsto y₀).comp hy_lim
    have hev : (fun m : ℕ ↦ (y (φ m) : C(unitInterval, ℝ)) (t r)) =ᶠ[atTop]
        fun _ : ℕ ↦ (x : C(unitInterval, ℝ)) (t r) := by
      refine eventually_atTop.mpr ⟨r, fun m hm ↦ ?_⟩
      let j : Fin (φ m + 1) := ⟨r, Nat.lt_succ_of_le (hm.trans (hφ.id_le m))⟩
      have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin (φ m + 1)) ↦ v j) (hy_eq (φ m))
      simpa only [coordProj_apply, prefixTime_apply, j] using hj
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim_y₀
  exact hxy₀ ▸ hy₀K

/-! ### 2. Monotonicity, limit characterization of $\varphi$, and full-space value -/

/-- For any compact subset $K \subseteq \mathbf{C}$ and sequence $t : \mathbb{N} \to [0, 1]$, the
finite-dimensional Gaussian measures $\nu_{t_0, \dots, t_n}(\pi_{t_0, \dots, t_n}(K))$ in
`ℝ≥0∞` form a monotonically decreasing sequence in $n$. -/
theorem antitone_fddGaussian_image_of_isCompact (t : ℕ → unitInterval)
    {K : Set WienerPath0} (hK : IsCompact K) :
    Antitone fun n : ℕ ↦ fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hB : MeasurableSet (coordProj (prefixTime t n) '' K) :=
    (isCompact_coordProj_image (prefixTime t n) hK).isClosed.measurableSet
  have hmap : fddGaussian (prefixTime t n) =
      (fddGaussian (prefixTime t (n + 1))).map euclideanInit := by
    rw [← prefixTime_succ_castSucc t n, map_euclideanInit_fddGaussian]
  rw [hmap, Measure.map_apply measurable_euclideanInit hB]
  refine measure_mono ?_
  rintro _ ⟨x, hxK, rfl⟩
  rw [Set.mem_preimage, euclideanInit_coordProj, prefixTime_succ_castSucc]
  exact ⟨x, hxK, rfl⟩

/-- Real-valued companion to `antitone_fddGaussian_image_of_isCompact`: the real numbers
$(\nu_{t_0, \dots, t_n}(\pi_{t_0, \dots, t_n}(K))).\mathrm{toReal}$ decrease monotonically in
$n$. -/
theorem antitone_fddGaussian_toReal_image_of_isCompact (t : ℕ → unitInterval)
    {K : Set WienerPath0} (hK : IsCompact K) :
    Antitone fun n : ℕ ↦
      (fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K)).toReal :=
  fun _ _ hmn ↦ ENNReal.toReal_mono (measure_ne_top _ _)
    (antitone_fddGaussian_image_of_isCompact t hK hmn)

/-- For an injective sequence $t : \mathbb{N} \to (0, 1]$ and any compact subset
$K \subseteq \mathbf{C}$, the cylinder probabilities
$\alpha_{t_0, \dots, t_n}(\pi_{t_0, \dots, t_n}^{-1}(\pi_{t_0, \dots, t_n}(K)))$ form a
monotonically decreasing sequence of real numbers. -/
theorem antitone_cylMeasure_preimage_image_of_isCompact {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t)
    {K : Set WienerPath0} (hK : IsCompact K) :
    Antitone fun n : ℕ ↦
      (cylMeasure (prefixTime t n) (prefixTime_pos ht_pos n) (injective_prefixTime ht_inj n)
        (coordProj (prefixTime t n) ⁻¹' (coordProj (prefixTime t n) '' K))).toReal := by
  simp_rw [cylMeasure_preimage_image_of_isCompact hK]
  exact antitone_fddGaussian_toReal_image_of_isCompact t hK

/-- For any compact subset $K \subseteq \mathbf{C}$, the finite-dimensional Gaussian measures
$\nu_{t_0, \dots, t_n}(\pi_{t_0, \dots, t_n}(K))$ converge in `ℝ≥0∞` to `compactPhi t K` as
$n \to \infty$. -/
theorem tendsto_fddGaussian_image_compactPhi (t : ℕ → unitInterval)
    {K : Set WienerPath0} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦ fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K))
      atTop (𝓝 (compactPhi t K)) := by
  rw [compactPhi_def]
  exact tendsto_atTop_iInf (antitone_fddGaussian_image_of_isCompact t hK)

/-- For any compact subset $K \subseteq \mathbf{C}$, the real-valued Gaussian probabilities
$(\nu_{t_0, \dots, t_n}(\pi_{t_0, \dots, t_n}(K))).\mathrm{toReal}$ converge to
`compactPhiReal t K` as $n \to \infty$. -/
theorem tendsto_fddGaussian_toReal_compactPhiReal (t : ℕ → unitInterval)
    {K : Set WienerPath0} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦ (fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K)).toReal)
      atTop (𝓝 (compactPhiReal t K)) := by
  rw [compactPhiReal_def]
  exact (ENNReal.tendsto_toReal (compactPhi_ne_top t K)).comp
    (tendsto_fddGaussian_image_compactPhi t hK)

/-- Limit characterization of $\varphi(K)$ via cylinder measures: for an injective sequence
$t : \mathbb{N} \to (0, 1]$ and compact $K \subseteq \mathbf{C}$,
$\lim_{n \to \infty} \alpha_{t_0, \dots, t_n}(\pi_{t_0, \dots, t_n}^{-1}(\pi_{t_0, \dots, t_n}(K)))
= \varphi(K)$. -/
theorem tendsto_cylMeasure_toReal_compactPhiReal {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t)
    {K : Set WienerPath0} (hK : IsCompact K) :
    Tendsto
      (fun n : ℕ ↦
        (cylMeasure (prefixTime t n) (prefixTime_pos ht_pos n) (injective_prefixTime ht_inj n)
          (coordProj (prefixTime t n) ⁻¹' (coordProj (prefixTime t n) '' K))).toReal)
      atTop (𝓝 (compactPhiReal t K)) := by
  simp_rw [cylMeasure_preimage_image_of_isCompact hK]
  exact tendsto_fddGaussian_toReal_compactPhiReal t hK

/-- For distinct positive time points $u_1, \dots, u_k \in (0, 1]$, the coordinate projection of
the entire path space $\mathbf{C}$ is all of $\mathbb{R}^k$. -/
theorem coordProj_image_univ {k : ℕ} {u : Fin k → unitInterval}
    (hu_pos : ∀ j, 0 < (u j : ℝ)) (hu_inj : Function.Injective u) :
    coordProj u '' (Set.univ : Set WienerPath0) = Set.univ :=
  Set.image_univ_of_surjective (surjective_coordProj hu_pos hu_inj)

/-- For an injective sequence $t : \mathbb{N} \to (0, 1]$, `compactPhi t Set.univ = 1`. -/
theorem compactPhi_univ {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t) :
    compactPhi t Set.univ = 1 := by
  rw [compactPhi_def]
  simp_rw [coordProj_image_univ (prefixTime_pos ht_pos _) (injective_prefixTime ht_inj _),
    measure_univ, iInf_const]

/-- For an injective sequence $t : \mathbb{N} \to (0, 1]$, $\varphi(\mathbf{C}) = 1$. -/
theorem compactPhiReal_univ {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t) :
    compactPhiReal t Set.univ = 1 := by
  rw [compactPhiReal_def, compactPhi_univ ht_pos ht_inj, ENNReal.toReal_one]

/-! ### 3. Disjoint projection separation and finite additivity on compact sets -/

private lemma disjoint_coordProj_image_of_le {t : ℕ → unitInterval} {m n : ℕ} (hmn : m ≤ n)
    {A B : Set WienerPath0}
    (hdisj : Disjoint (coordProj (prefixTime t m) '' A) (coordProj (prefixTime t m) '' B)) :
    Disjoint (coordProj (prefixTime t n) '' A) (coordProj (prefixTime t n) '' B) := by
  rw [Set.disjoint_iff]
  rintro _ ⟨⟨x, hxA, rfl⟩, ⟨y, hyB, hyx⟩⟩
  exact Set.disjoint_left.mp hdisj ⟨x, hxA, rfl⟩ ⟨y, hyB, coordProj_prefixTime_eq_of_le hmn hyx⟩

/-- If $t : \mathbb{N} \to [0, 1]$ has dense range and $K_1, K_2 \subseteq \mathbf{C}$ are disjoint
compact sets, then their finite-dimensional projections $\pi_{t_0, \dots, t_n}(K_1)$ and
$\pi_{t_0, \dots, t_n}(K_2)$ are disjoint for all sufficiently large $n$. -/
theorem exists_forall_ge_disjoint_coordProj_image {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K₁ K₂ : Set WienerPath0}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ N : ℕ, ∀ n ≥ N,
      Disjoint (coordProj (prefixTime t n) '' K₁) (coordProj (prefixTime t n) '' K₂) := by
  suffices hex : ∃ N : ℕ,
      Disjoint (coordProj (prefixTime t N) '' K₁) (coordProj (prefixTime t N) '' K₂) by
    obtain ⟨N, hN⟩ := hex
    exact ⟨N, fun n hn ↦ disjoint_coordProj_image_of_le hn hN⟩
  by_contra hnot
  push Not at hnot
  have hpair : ∀ n : ℕ, ∃ x ∈ K₁, ∃ y ∈ K₂,
      coordProj (prefixTime t n) x = coordProj (prefixTime t n) y := by
    intro n
    obtain ⟨u, ⟨x, hxK₁, rfl⟩, ⟨y, hyK₂, hyx⟩⟩ := Set.not_disjoint_iff.mp (hnot n)
    exact ⟨x, hxK₁, y, hyK₂, hyx.symm⟩
  choose x hxK₁ y hyK₂ hxy using hpair
  obtain ⟨x₀, hx₀K₁, φ₁, hφ₁, hx_lim⟩ := hK₁.tendsto_subseq hxK₁
  obtain ⟨y₀, hy₀K₂, φ₂, hφ₂, hy_lim⟩ := hK₂.tendsto_subseq (fun k ↦ hyK₂ (φ₁ k))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hx_ψ : Tendsto (x ∘ ψ) atTop (𝓝 x₀) := hx_lim.comp hφ₂.tendsto_atTop
  have hxy₀ : x₀ = y₀ := by
    refine eq_of_eval_eq_of_dense ht_dense fun r ↦ ?_
    have hlim_x : Tendsto (fun m : ℕ ↦ (x (ψ m) : C(unitInterval, ℝ)) (t r))
        atTop (𝓝 ((x₀ : C(unitInterval, ℝ)) (t r))) :=
      ((WienerPath0.continuous_eval (t r)).tendsto x₀).comp hx_ψ
    have hlim_y : Tendsto (fun m : ℕ ↦ (y (ψ m) : C(unitInterval, ℝ)) (t r))
        atTop (𝓝 ((y₀ : C(unitInterval, ℝ)) (t r))) :=
      ((WienerPath0.continuous_eval (t r)).tendsto y₀).comp hy_lim
    have hev : (fun m : ℕ ↦ (x (ψ m) : C(unitInterval, ℝ)) (t r)) =ᶠ[atTop]
        fun m : ℕ ↦ (y (ψ m) : C(unitInterval, ℝ)) (t r) := by
      refine eventually_atTop.mpr ⟨r, fun m hm ↦ ?_⟩
      let j : Fin (ψ m + 1) := ⟨r, Nat.lt_succ_of_le (hm.trans (hψ.id_le m))⟩
      have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin (ψ m + 1)) ↦ v j) (hxy (ψ m))
      simpa only [coordProj_apply, prefixTime_apply, j] using hj
    exact tendsto_nhds_unique hlim_x (hlim_y.congr' hev.symm)
  exact Set.disjoint_left.mp hdisj hx₀K₁ (hxy₀ ▸ hy₀K₂)

/-- Additivity of `compactPhi` on disjoint compact subsets of $\mathbf{C}$ when $t$ has dense range
in $[0, 1]$. -/
theorem compactPhi_union {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {K₁ K₂ : Set WienerPath0} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) :
    compactPhi t (K₁ ∪ K₂) = compactPhi t K₁ + compactPhi t K₂ := by
  obtain ⟨N, hN⟩ := exists_forall_ge_disjoint_coordProj_image ht_dense hK₁ hK₂ hdisj
  have hlim_union := tendsto_fddGaussian_image_compactPhi t (hK₁.union hK₂)
  have hlim_sum : Tendsto
      (fun n : ℕ ↦ fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K₁) +
        fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K₂))
      atTop (𝓝 (compactPhi t K₁ + compactPhi t K₂)) :=
    (tendsto_fddGaussian_image_compactPhi t hK₁).add
      (tendsto_fddGaussian_image_compactPhi t hK₂)
  have hev :
      (fun n : ℕ ↦ fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' (K₁ ∪ K₂))) =ᶠ[atTop]
      fun n : ℕ ↦ fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K₁) +
        fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K₂) := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hmeas₂ : MeasurableSet (coordProj (prefixTime t n) '' K₂) :=
      (isCompact_coordProj_image (prefixTime t n) hK₂).isClosed.measurableSet
    dsimp only
    rw [Set.image_union, measure_union (hN n hn) hmeas₂]
  exact tendsto_nhds_unique hlim_union (hlim_sum.congr' hev.symm)

/-- Additivity of $\varphi$ on two disjoint compact subsets of $\mathbf{C}$:
$\varphi(K_1 \cup K_2) = \varphi(K_1) + \varphi(K_2)$. -/
theorem compactPhiReal_union {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {K₁ K₂ : Set WienerPath0} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) :
    compactPhiReal t (K₁ ∪ K₂) = compactPhiReal t K₁ + compactPhiReal t K₂ := by
  rw [compactPhiReal_def, compactPhiReal_def, compactPhiReal_def,
    compactPhi_union ht_dense hK₁ hK₂ hdisj,
    ENNReal.toReal_add (compactPhi_ne_top t K₁) (compactPhi_ne_top t K₂)]

/-- Finite additivity of `compactPhi` over any pairwise disjoint finite family of compact subsets
of $\mathbf{C}$. -/
theorem compactPhi_biUnion_finset {ι : Type*} {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {s : Finset ι} {K : ι → Set WienerPath0}
    (hK : ∀ i ∈ s, IsCompact (K i)) (hdisj : (s : Set ι).PairwiseDisjoint K) :
    compactPhi t (⋃ i ∈ s, K i) = ∑ i ∈ s, compactPhi t (K i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [← Finset.set_biUnion_coe, Finset.coe_cons, Set.biUnion_insert, Finset.set_biUnion_coe,
      Finset.sum_cons]
    have hKa : IsCompact (K a) := hK a (Finset.mem_cons_self a s)
    have hKs : IsCompact (⋃ i ∈ s, K i) :=
      s.isCompact_biUnion fun i hi ↦ hK i (Finset.mem_cons_of_mem hi)
    have hdisj_as : Disjoint (K a) (⋃ i ∈ s, K i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi)
          (ne_of_mem_of_not_mem hi ha).symm
    rw [compactPhi_union ht_dense hKa hKs hdisj_as,
      ih (fun i hi ↦ hK i (Finset.mem_cons_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_cons ha)))]

/-- Finite additivity of $\varphi$ over any pairwise disjoint finite family of compact subsets of
$\mathbf{C}$. -/
theorem compactPhiReal_biUnion_finset {ι : Type*} {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {s : Finset ι} {K : ι → Set WienerPath0}
    (hK : ∀ i ∈ s, IsCompact (K i)) (hdisj : (s : Set ι).PairwiseDisjoint K) :
    compactPhiReal t (⋃ i ∈ s, K i) = ∑ i ∈ s, compactPhiReal t (K i) := by
  rw [compactPhiReal_def, compactPhi_biUnion_finset ht_dense hK hdisj,
    ENNReal.toReal_sum fun i _ ↦ compactPhi_ne_top t (K i)]
  simp_rw [← compactPhiReal_def]

/-! ### 4. Boundary sets in $\mathbf{C}$, repaired vanishing theorems, and continuity from above -/

/-- Because `WienerPath0` is infinite-dimensional, every compact subset $K \subseteq \mathbf{C}$ is
a topological boundary set (`IsClosed K ∧ interior K = ∅`). -/
theorem IsCompact.isBoundarySet_wienerPath0 {K : Set WienerPath0} (hK : IsCompact K) :
    IsBoundarySet K :=
  IsCompact.isBoundarySet_of_not_finiteDimensional not_finiteDimensional_wienerPath0 hK

/-- For an injective sequence $t : \mathbb{N} \to (0, 1]$, if some finite-dimensional coordinate
projection $\pi_{t_0, \dots, t_r}(E)$ has Lebesgue measure zero in $\mathbb{R}^{r + 1}$, then
`compactPhi t E = 0`. -/
theorem compactPhi_eq_zero_of_volume_coordProj_image_eq_zero {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t) {E : Set WienerPath0}
    (hvol : ∃ r : ℕ, volume (coordProj (prefixTime t r) '' E) = 0) :
    compactPhi t E = 0 := by
  obtain ⟨r, hr⟩ := hvol
  refine le_antisymm ?_ zero_le
  rw [compactPhi_def]
  refine (iInf_le _ r).trans ?_
  rw [fddGaussian_eq_zero_of_volume_eq_zero (prefixTime_pos ht_pos r)
    (injective_prefixTime ht_inj r) hr]

/-- Real-valued companion to `compactPhi_eq_zero_of_volume_coordProj_image_eq_zero`: if some
coordinate projection $\pi_{t_0, \dots, t_r}(E)$ has Lebesgue measure zero, then
$\varphi(E) = 0$. -/
theorem compactPhiReal_eq_zero_of_volume_coordProj_image_eq_zero {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t) {E : Set WienerPath0}
    (hvol : ∃ r : ℕ, volume (coordProj (prefixTime t r) '' E) = 0) :
    compactPhiReal t E = 0 := by
  rw [compactPhiReal_def,
    compactPhi_eq_zero_of_volume_coordProj_image_eq_zero ht_pos ht_inj hvol,
    ENNReal.toReal_zero]

/-- Countable-cover extension of `compactPhi_eq_zero_of_volume_coordProj_image_eq_zero`: if
$E \subseteq \bigcup_n F_n$ and there is a coordinate level $r$ at which every projection
$\pi_{t_0, \dots, t_r}(F_n)$ has Lebesgue measure zero, then `compactPhi t E = 0`. -/
theorem compactPhi_eq_zero_of_iUnion_volume_coordProj_image_eq_zero {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t)
    {F : ℕ → Set WienerPath0} {E : Set WienerPath0} (hEF : E ⊆ ⋃ n : ℕ, F n)
    (hvol : ∃ r : ℕ, ∀ n : ℕ, volume (coordProj (prefixTime t r) '' F n) = 0) :
    compactPhi t E = 0 := by
  obtain ⟨r, hr⟩ := hvol
  refine compactPhi_eq_zero_of_volume_coordProj_image_eq_zero ht_pos ht_inj ⟨r, ?_⟩
  refine measure_mono_null ((Set.image_mono hEF).trans ?_) (measure_iUnion_null hr)
  rw [Set.image_iUnion]

/-- Real-valued companion to `compactPhi_eq_zero_of_iUnion_volume_coordProj_image_eq_zero`. -/
theorem compactPhiReal_eq_zero_of_iUnion_volume_coordProj_image_eq_zero {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t)
    {F : ℕ → Set WienerPath0} {E : Set WienerPath0} (hEF : E ⊆ ⋃ n : ℕ, F n)
    (hvol : ∃ r : ℕ, ∀ n : ℕ, volume (coordProj (prefixTime t r) '' F n) = 0) :
    compactPhiReal t E = 0 := by
  rw [compactPhiReal_def,
    compactPhi_eq_zero_of_iUnion_volume_coordProj_image_eq_zero ht_pos ht_inj hEF hvol,
    ENNReal.toReal_zero]

/-- For an injective sequence $t : \mathbb{N} \to (0, 1]$, every subset $E$ contained in a
finite-dimensional linear subspace $V \le \mathbf{C}$ satisfies `compactPhi t E = 0`. -/
theorem compactPhi_eq_zero_of_subset_finiteDimensional {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t)
    {V : Submodule ℝ WienerPath0} [FiniteDimensional ℝ V]
    {E : Set WienerPath0} (hEV : E ⊆ (V : Set WienerPath0)) :
    compactPhi t E = 0 := by
  let r : ℕ := Module.finrank ℝ V
  let L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (r + 1)) :=
    { toFun := fun v ↦ coordProj (prefixTime t r) v.1
      map_add' := fun u v ↦ coordProj_add (prefixTime t r) u.1 v.1
      map_smul' := fun c v ↦ coordProj_smul (prefixTime t r) c v.1 }
  have hrange_ne : LinearMap.range L ≠ ⊤ := by
    intro htop
    have hle : Module.finrank ℝ (EuclideanSpace ℝ (Fin (r + 1))) ≤ r := by
      calc Module.finrank ℝ (EuclideanSpace ℝ (Fin (r + 1)))
          = Module.finrank ℝ ↥(⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (r + 1)))) :=
            (finrank_top ℝ _).symm
        _ = Module.finrank ℝ ↥(LinearMap.range L) := by rw [htop]
        _ ≤ Module.finrank ℝ V := LinearMap.finrank_range_le L
    rw [finrank_euclideanSpace_fin] at hle
    omega
  have hvol_range : volume (LinearMap.range L : Set (EuclideanSpace ℝ (Fin (r + 1)))) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.range L) hrange_ne
  have hsub : coordProj (prefixTime t r) '' E ⊆
      (LinearMap.range L : Set (EuclideanSpace ℝ (Fin (r + 1)))) := by
    rintro _ ⟨x, hxE, rfl⟩
    exact ⟨⟨x, hEV hxE⟩, rfl⟩
  exact compactPhi_eq_zero_of_volume_coordProj_image_eq_zero ht_pos ht_inj
    ⟨r, measure_mono_null hsub hvol_range⟩

/-- For an injective sequence $t : \mathbb{N} \to (0, 1]$, every subset $E$ contained in a
finite-dimensional linear subspace $V \le \mathbf{C}$ satisfies $\varphi(E) = 0$. -/
theorem compactPhiReal_eq_zero_of_subset_finiteDimensional {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t)
    {V : Submodule ℝ WienerPath0} [FiniteDimensional ℝ V]
    {E : Set WienerPath0} (hEV : E ⊆ (V : Set WienerPath0)) :
    compactPhiReal t E = 0 := by
  rw [compactPhiReal_def, compactPhi_eq_zero_of_subset_finiteDimensional ht_pos ht_inj hEV,
    ENNReal.toReal_zero]

/-- Coordinate projections commute with countable intersections of antitone sequences of compact
subsets of $\mathbf{C}$. -/
theorem coordProj_image_iInter_of_antitone {k : ℕ} (u : Fin k → unitInterval)
    {K : ℕ → Set WienerPath0} (hK : ∀ n, IsCompact (K n)) (hant : Antitone K) :
    coordProj u '' (⋂ n : ℕ, K n) = ⋂ n : ℕ, coordProj u '' K n := by
  refine Set.Subset.antisymm (Set.image_iInter_subset K (coordProj u)) fun y hy ↦ ?_
  let F : ℕ → Set WienerPath0 := fun n ↦ K n ∩ coordProj u ⁻¹' {y}
  have hF_step : ∀ n : ℕ, F (n + 1) ⊆ F n :=
    fun n ↦ Set.inter_subset_inter_left _ (hant (Nat.le_succ n))
  have hF_nonempty : ∀ n : ℕ, (F n).Nonempty := by
    intro n
    obtain ⟨x, hxK, rfl⟩ := Set.mem_iInter.mp hy n
    exact ⟨x, hxK, rfl⟩
  have hcl : IsClosed (coordProj u ⁻¹' ({y} : Set (EuclideanSpace ℝ (Fin k)))) :=
    isClosed_singleton.preimage (continuous_coordProj u)
  have hF0_compact : IsCompact (F 0) := (hK 0).inter_right hcl
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦ (hK n).isClosed.inter hcl
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hF_step hF_nonempty
      hF0_compact hF_closed
  refine ⟨x, Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hx n).1, ?_⟩
  exact (Set.mem_iInter.mp hx 0).2

/-- If $K : \mathbb{N} \to \mathrm{Set}\;\mathbf{C}$ is antitone, then `n ↦ compactPhi t (K n)` is
antitone. -/
theorem antitone_compactPhi_of_antitone {t : ℕ → unitInterval} {K : ℕ → Set WienerPath0}
    (hant : Antitone K) : Antitone fun n : ℕ ↦ compactPhi t (K n) :=
  fun _ _ hmn ↦ compactPhi_mono (hant hmn)

/-- If $K : \mathbb{N} \to \mathrm{Set}\;\mathbf{C}$ is antitone, then
$n \mapsto \varphi(K_n)$ is antitone. -/
theorem antitone_compactPhiReal_of_antitone {t : ℕ → unitInterval} {K : ℕ → Set WienerPath0}
    (hant : Antitone K) : Antitone fun n : ℕ ↦ compactPhiReal t (K n) :=
  fun _ _ hmn ↦ compactPhiReal_mono (hant hmn)

/-- Continuity of `compactPhi` from above on compact sets: for any antitone sequence $K_n$ of
compact subsets of $\mathbf{C}$, `compactPhi t (⋂ n, K n) = ⨅ n, compactPhi t (K n)`. -/
theorem compactPhi_iInter_of_antitone {t : ℕ → unitInterval} {K : ℕ → Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hant : Antitone K) :
    compactPhi t (⋂ n : ℕ, K n) = ⨅ n : ℕ, compactPhi t (K n) := by
  rw [compactPhi_def]
  simp_rw [compactPhi_def, coordProj_image_iInter_of_antitone _ hK hant]
  have hmeas (m n : ℕ) :
      NullMeasurableSet (coordProj (prefixTime t m) '' K n) (fddGaussian (prefixTime t m)) :=
    (isCompact_coordProj_image (prefixTime t m) (hK n)).isClosed.measurableSet.nullMeasurableSet
  have hant_img (m : ℕ) : Antitone (fun n : ℕ ↦ coordProj (prefixTime t m) '' K n) :=
    fun _ _ hjk ↦ Set.image_mono (hant hjk)
  simp_rw [(hant_img _).measure_iInter (hmeas _) ⟨0, measure_ne_top _ _⟩]
  exact iInf_comm

/-- Convergence of `compactPhi t (K n)` to `compactPhi t (⋂ n, K n)` in `ℝ≥0∞` for any antitone
sequence of compact subsets of $\mathbf{C}$. -/
theorem tendsto_compactPhi_iInter_of_antitone {t : ℕ → unitInterval}
    {K : ℕ → Set WienerPath0} (hK : ∀ n, IsCompact (K n)) (hant : Antitone K) :
    Tendsto (fun n : ℕ ↦ compactPhi t (K n)) atTop (𝓝 (compactPhi t (⋂ n : ℕ, K n))) := by
  rw [compactPhi_iInter_of_antitone hK hant]
  exact tendsto_atTop_iInf (antitone_compactPhi_of_antitone hant)

/-- Continuity of $\varphi$ from above along decreasing compact sets: if $K_n$ ($n \in \mathbb{N}$)
are compact subsets of $\mathbf{C}$ with $K_n \downarrow \bigcap_n K_n$, then
$\varphi(K_n) \to \varphi(\bigcap_n K_n)$ as $n \to \infty$. -/
theorem tendsto_compactPhiReal_iInter_of_antitone {t : ℕ → unitInterval}
    {K : ℕ → Set WienerPath0} (hK : ∀ n, IsCompact (K n)) (hant : Antitone K) :
    Tendsto (fun n : ℕ ↦ compactPhiReal t (K n)) atTop
      (𝓝 (compactPhiReal t (⋂ n : ℕ, K n))) := by
  rw [compactPhiReal_def]
  simp_rw [compactPhiReal_def]
  exact (ENNReal.tendsto_toReal (compactPhi_ne_top t (⋂ n : ℕ, K n))).comp
    (tendsto_compactPhi_iInter_of_antitone hK hant)

end Papers.arxiv_2011_05584
