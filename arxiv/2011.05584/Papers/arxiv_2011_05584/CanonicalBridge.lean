module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. P. Pakshirajan and M. Sreehari,
"An elementary construction of the Wiener measure", arXiv:2011.05584 (v1),
https://arxiv.org/abs/2011.05584. Original paper copyright (c) 2020 R. P. Pakshirajan and
M. Sreehari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2011_05584.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Monotone Compact Approximation, Ray Examples, and Canonical Wiener Bridge (`arXiv:2011.05584v1`)

This module formalizes the inner-regular approximation properties and radial segment examples
following Equation `(4)` in Section 2 of R. P. Pakshirajan and M. Sreehari, *An elementary
construction of the Wiener measure* (`arXiv:2011.05584v1`), together with the canonical standard
Wiener probability measure on `WienerPath0` induced from `ProbabilityTheory.stdWienerMeasure`, its
finite-dimensional Gaussian coordinate laws `fddGaussian`, and its Polish inner regularity over
compact sets. All declarations reside in `namespace Papers.arxiv_2011_05584`.

Monotonicity of `wienerOuterSetFun` and `wienerSetFunReal` with respect to set inclusion is
established in `Papers.arxiv_2011_05584.Defs` (`wienerOuterSetFun_mono`, `wienerSetFunReal_mono`).

## Main declarations

- **Monotone compact inner approximation**:
  `exists_monotone_isCompact_subset_tendsto_wienerSetFunReal`,
  `exists_monotone_isCompact_subset_tendsto_wienerOuterSetFun`.
- **Unit-norm ramp path and radial segment examples**:
  `unitRampPath`, `unitRampPath_def`, `unitRampPath_apply`, `norm_unitRampPath`,
  `unitRampPath_ne_zero`, `rayTruncSet`, `rayTruncSet_def`, `mem_rayTruncSet_iff`, `rayUnitSet`,
  `rayUnitSet_def`, `mem_rayUnitSet_iff`, `rayTruncAugSet`, `rayTruncAugSet_def`,
  `mem_rayTruncAugSet_iff`, `isCompact_rayTruncSet`, `isCompact_rayUnitSet`,
  `isCompact_rayTruncAugSet`, `monotone_rayTruncSet`, `monotone_rayTruncAugSet`,
  `rayTruncSet_subset_rayUnitSet`, `mem_rayUnitSet_self`, `notMem_iUnion_rayTruncSet_self`,
  `iUnion_rayTruncSet_ssubset_rayUnitSet`, `iUnion_rayTruncSet_unitRampPath_ssubset`,
  `compactPhi_rayUnitSet_eq_zero`, `wienerOuterSetFun_rayUnitSet_eq_zero`,
  `wienerSetFunReal_rayUnitSet_eq_zero`, `tendsto_wienerSetFunReal_rayTruncSet`,
  `iUnion_rayTruncAugSet_eq_rayUnitSet`.
- **Canonical Wiener probability measure on `WienerPath0` and Polish inner regularity**:
  `canonicalWienerMeasure0`, `canonicalWienerMeasure0_def`, `canonicalWienerMeasure0_apply`,
  `isProbabilityMeasure_canonicalWienerMeasure0`, `map_subtype_val_canonicalWienerMeasure0`,
  `map_coordProj_canonicalWienerMeasure0`, `canonicalWienerMeasure0_preimage_coordProj`,
  `canonicalWienerMeasure0_eq_iSup_isCompact`.

## Source correspondence

- `main.tex` (`arXiv:2011.05584v1`, Section 2, Equation (4), lines 180–182):
  monotone compact inner approximation of $\mu(A)$
  (`exists_monotone_isCompact_subset_tendsto_wienerSetFunReal`,
  `exists_monotone_isCompact_subset_tendsto_wienerOuterSetFun`; set-inclusion monotonicity is in
  `Defs.lean` as `wienerOuterSetFun_mono` and `wienerSetFunReal_mono`).
- `main.tex` (`arXiv:2011.05584v1`, Section 2, Remark 2, lines 183–184):
  truncated radial segments $K_n = \{\lambda v : 0 \le \lambda \le 1 - 1/(n+1)\}$
  and $A = \{\lambda v : 0 \le \lambda \le 1\}$ for $\|v\| = 1$ with $\bigcup_n K_n \subsetneq A$,
  $\mu(K_n) \to \mu(A)$, and $(K_n \cup \{v\}) \uparrow A$ (`unitRampPath`, `rayTruncSet`,
  `rayUnitSet`, `rayTruncAugSet`, `iUnion_rayTruncSet_ssubset_rayUnitSet`,
  `tendsto_wienerSetFunReal_rayTruncSet`, `iUnion_rayTruncAugSet_eq_rayUnitSet`).
- `main.tex` (`arXiv:2011.05584v1`, Section 1 line 58 and Section 2 lines 175–179, 248–251):
  canonical standard Wiener probability measure on $\mathbf{C}$ with
  Gaussian coordinate projections $\pi_{u_1, \dots, u_k} \sim \nu_{u_1, \dots, u_k}$ and compact
  inner regularity (`canonicalWienerMeasure0`, `map_coordProj_canonicalWienerMeasure0`,
  `canonicalWienerMeasure0_preimage_coordProj`, `canonicalWienerMeasure0_eq_iSup_isCompact`).

## Formalization notes

`canonicalWienerMeasure0` is constructed by restricting `ProbabilityTheory.stdWienerMeasure`
(from `PaperLib.Probability.FunctionalLimit.Donsker`, proved via Donsker's invariance principle and
Prokhorov compactness) to `WienerPath0` rather than giving a standalone elementary construction.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_05584

/-! ### 1. Monotone compact inner approximation of $\mu(A)$ -/

/-- For every subset $A \subseteq \mathbf{C}$, there exists a monotone increasing sequence $(K_n)$
of compact subsets $K_n \subseteq A$ such that `wienerSetFunReal t (K n)` converges to
`wienerSetFunReal t A` as $n \to \infty$. -/
theorem exists_monotone_isCompact_subset_tendsto_wienerSetFunReal
    (t : ℕ → unitInterval) (A : Set WienerPath0) :
    ∃ K : ℕ → Set WienerPath0, Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ A) ∧
      Filter.Tendsto (fun n ↦ wienerSetFunReal t (K n)) Filter.atTop
        (𝓝 (wienerSetFunReal t A)) := by
  let S : Set ℝ := {r : ℝ | ∃ C ⊆ A, IsCompact C ∧ compactPhiReal t C = r}
  have hS_ne : S.Nonempty := ⟨0, ∅, Set.empty_subset A, isCompact_empty, compactPhiReal_empty t⟩
  have hS_bdd : BddAbove S := ⟨1, by
    rintro r ⟨C, _, _, rfl⟩
    exact compactPhiReal_le_one t C⟩
  have hex : ∀ m : ℕ, ∃ C : Set WienerPath0, C ⊆ A ∧ IsCompact C ∧
      wienerSetFunReal t A - 1 / ((m : ℝ) + 1) < compactPhiReal t C := by
    intro m
    have hlt : sSup S - 1 / ((m : ℝ) + 1) < sSup S :=
      sub_lt_self _ (by positivity)
    obtain ⟨r, ⟨C, hCA, hC_comp, rfl⟩, hr_lt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
    rw [← wienerSetFunReal_eq_sSup t A] at hr_lt
    exact ⟨C, hCA, hC_comp, hr_lt⟩
  choose C hCA hC_comp hC_lt using hex
  let K : ℕ → Set WienerPath0 := fun n ↦ ⋃ m ∈ Finset.range (n + 1), C m
  have hK_mono : Monotone K := fun m n hmn ↦
    Set.biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
    (Finset.range (n + 1)).isCompact_biUnion fun m _ ↦ hC_comp m
  have hK_sub : ∀ n, K n ⊆ A := fun n ↦
    Set.iUnion₂_subset fun m _ ↦ hCA m
  refine ⟨K, hK_mono, hK_comp, hK_sub, ?_⟩
  have hlow_lim : Filter.Tendsto (fun n : ℕ ↦ wienerSetFunReal t A - 1 / ((n : ℝ) + 1))
      Filter.atTop (𝓝 (wienerSetFunReal t A)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ wienerSetFunReal_mono (hK_sub n))
  have hCn_sub : C n ⊆ K n :=
    Set.subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))
  calc wienerSetFunReal t A - 1 / ((n : ℝ) + 1)
      ≤ compactPhiReal t (C n) := (hC_lt n).le
    _ ≤ compactPhiReal t (K n) := compactPhiReal_mono hCn_sub
    _ = wienerSetFunReal t (K n) :=
        (wienerSetFunReal_eq_compactPhiReal_of_isCompact (hK_comp n)).symm

/-- For every subset $A \subseteq \mathbf{C}$, there exists a monotone increasing sequence $(K_n)$
of compact subsets $K_n \subseteq A$ such that `wienerOuterSetFun t (K n)` converges to
`wienerOuterSetFun t A` in `ℝ≥0∞` as $n \to \infty$. -/
theorem exists_monotone_isCompact_subset_tendsto_wienerOuterSetFun
    (t : ℕ → unitInterval) (A : Set WienerPath0) :
    ∃ K : ℕ → Set WienerPath0, Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ A) ∧
      Filter.Tendsto (fun n ↦ wienerOuterSetFun t (K n)) Filter.atTop
        (𝓝 (wienerOuterSetFun t A)) := by
  obtain ⟨K, hK_mono, hK_comp, hK_sub, hK_lim⟩ :=
    exists_monotone_isCompact_subset_tendsto_wienerSetFunReal t A
  refine ⟨K, hK_mono, hK_comp, hK_sub, ?_⟩
  have hofReal : ∀ B : Set WienerPath0, ENNReal.ofReal (wienerSetFunReal t B) =
      wienerOuterSetFun t B := fun B ↦ by
    rw [wienerSetFunReal_def, ENNReal.ofReal_toReal (wienerOuterSetFun_ne_top t B)]
  simpa only [hofReal] using ENNReal.tendsto_ofReal hK_lim

/-! ### 2. Unit-norm ramp path and radial segment examples -/

/-- The unit-slope linear path $s \mapsto s$ on $[0, 1]$, an explicit element of `WienerPath0` of
supremum norm $1$. -/
def unitRampPath : WienerPath0 :=
  ⟨⟨fun s : unitInterval ↦ (s : ℝ), continuous_subtype_val⟩, mem_wienerSubmodule0_iff.mpr rfl⟩

/-- Unfolding identity for `unitRampPath`. -/
theorem unitRampPath_def :
    unitRampPath =
      ⟨⟨fun s : unitInterval ↦ (s : ℝ), continuous_subtype_val⟩,
        mem_wienerSubmodule0_iff.mpr rfl⟩ :=
  (rfl)

@[simp, grind =]
theorem unitRampPath_apply (s : unitInterval) :
    (unitRampPath : C(unitInterval, ℝ)) s = (s : ℝ) :=
  (rfl)

/-- The path `unitRampPath` has supremum norm equal to $1$. -/
theorem norm_unitRampPath : ‖unitRampPath‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [WienerPath0.norm_eq_coe]
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun s ↦ ?_
    rw [unitRampPath_apply, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    exact s.2.2
  · have h1 := WienerPath0.abs_eval_le_norm unitRampPath 1
    simpa only [unitRampPath_apply, Set.Icc.coe_one, abs_one] using h1

/-- The path `unitRampPath` is nonzero in `WienerPath0`. -/
theorem unitRampPath_ne_zero : unitRampPath ≠ 0 := by
  intro h
  have h1 : (unitRampPath : C(unitInterval, ℝ)) 1 = 0 := by
    rw [h]
    rfl
  rw [unitRampPath_apply, Set.Icc.coe_one] at h1
  exact one_ne_zero h1

/-- The $n$-th truncated radial segment
$K_n(v) = \{\lambda v : 0 \le \lambda \le 1 - 1/(n + 1)\}$ in `WienerPath0`. -/
noncomputable def rayTruncSet (v : WienerPath0) (n : ℕ) : Set WienerPath0 :=
  (fun lam : ℝ ↦ lam • v) '' Set.Icc 0 (1 - 1 / ((n : ℝ) + 1))

/-- Unfolding identity for `rayTruncSet`. -/
theorem rayTruncSet_def (v : WienerPath0) (n : ℕ) :
    rayTruncSet v n = (fun lam : ℝ ↦ lam • v) '' Set.Icc 0 (1 - 1 / ((n : ℝ) + 1)) :=
  (rfl)

@[simp, grind =]
theorem mem_rayTruncSet_iff {v x : WienerPath0} {n : ℕ} :
    x ∈ rayTruncSet v n ↔
      ∃ lam ∈ Set.Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)), lam • v = x :=
  (Iff.rfl)

/-- The full unit radial segment $A(v) = \{\lambda v : 0 \le \lambda \le 1\}$ in `WienerPath0`. -/
def rayUnitSet (v : WienerPath0) : Set WienerPath0 :=
  (fun lam : ℝ ↦ lam • v) '' Set.Icc 0 1

/-- Unfolding identity for `rayUnitSet`. -/
theorem rayUnitSet_def (v : WienerPath0) :
    rayUnitSet v = (fun lam : ℝ ↦ lam • v) '' Set.Icc 0 1 :=
  (rfl)

@[simp, grind =]
theorem mem_rayUnitSet_iff {v x : WienerPath0} :
    x ∈ rayUnitSet v ↔ ∃ lam ∈ Set.Icc (0 : ℝ) 1, lam • v = x :=
  (Iff.rfl)

/-- The endpoint-augmented truncated radial segment $K_n(v) \cup \{v\}$ in `WienerPath0`. -/
noncomputable def rayTruncAugSet (v : WienerPath0) (n : ℕ) : Set WienerPath0 :=
  rayTruncSet v n ∪ {v}

/-- Unfolding identity for `rayTruncAugSet`. -/
theorem rayTruncAugSet_def (v : WienerPath0) (n : ℕ) :
    rayTruncAugSet v n = rayTruncSet v n ∪ {v} :=
  (rfl)

@[simp, grind =]
theorem mem_rayTruncAugSet_iff {v x : WienerPath0} {n : ℕ} :
    x ∈ rayTruncAugSet v n ↔ x ∈ rayTruncSet v n ∨ x = v :=
  Set.mem_union x (rayTruncSet v n) {v}

/-- Every truncated radial segment `rayTruncSet v n` is compact in `WienerPath0`. -/
theorem isCompact_rayTruncSet (v : WienerPath0) (n : ℕ) : IsCompact (rayTruncSet v n) := by
  rw [rayTruncSet_def]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

/-- The unit radial segment `rayUnitSet v` is compact in `WienerPath0`. -/
theorem isCompact_rayUnitSet (v : WienerPath0) : IsCompact (rayUnitSet v) := by
  rw [rayUnitSet_def]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

/-- Every endpoint-augmented radial segment `rayTruncAugSet v n` is compact in `WienerPath0`. -/
theorem isCompact_rayTruncAugSet (v : WienerPath0) (n : ℕ) : IsCompact (rayTruncAugSet v n) := by
  rw [rayTruncAugSet_def]
  exact (isCompact_rayTruncSet v n).union isCompact_singleton

/-- The sequence `rayTruncSet v` is monotone increasing in $n$. -/
theorem monotone_rayTruncSet (v : WienerPath0) : Monotone (rayTruncSet v) := by
  intro m n hmn
  rw [rayTruncSet_def, rayTruncSet_def]
  refine Set.image_mono (Set.Icc_subset_Icc_right ?_)
  have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  linarith

/-- The sequence `rayTruncAugSet v` is monotone increasing in $n$. -/
theorem monotone_rayTruncAugSet (v : WienerPath0) : Monotone (rayTruncAugSet v) :=
  fun _ _ hmn ↦ Set.union_subset_union_left {v} (monotone_rayTruncSet v hmn)

/-- Each truncated radial segment `rayTruncSet v n` is contained in `rayUnitSet v`. -/
theorem rayTruncSet_subset_rayUnitSet (v : WienerPath0) (n : ℕ) :
    rayTruncSet v n ⊆ rayUnitSet v := by
  rw [rayTruncSet_def, rayUnitSet_def]
  refine Set.image_mono (Set.Icc_subset_Icc_right ?_)
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The vector $v$ belongs to `rayUnitSet v`. -/
theorem mem_rayUnitSet_self (v : WienerPath0) : v ∈ rayUnitSet v :=
  mem_rayUnitSet_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ v⟩

/-- For any nonzero path $v \in \mathbf{C}$, $v$ does not belong to $\bigcup_{n \ge 0} K_n(v)$. -/
theorem notMem_iUnion_rayTruncSet_self {v : WienerPath0} (hv : v ≠ 0) :
    v ∉ ⋃ n : ℕ, rayTruncSet v n := by
  rw [Set.mem_iUnion]
  rintro ⟨n, hn⟩
  obtain ⟨lam, ⟨_, hlam_hi⟩, hlam_eq⟩ := mem_rayTruncSet_iff.mp hn
  have hv_coe : (v : C(unitInterval, ℝ)) ≠ 0 := fun hc ↦ hv (Subtype.ext hc)
  have hlam_coe : lam • (v : C(unitInterval, ℝ)) = (v : C(unitInterval, ℝ)) :=
    congr_arg Subtype.val hlam_eq
  have hsub : (lam - 1) • (v : C(unitInterval, ℝ)) = 0 := by
    rw [sub_smul, hlam_coe, one_smul, sub_self]
  have hlam1 : lam = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_coe)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- For any unit-norm path $v \in \mathbf{C}$ ($\|v\| = 1$), the union
$\bigcup_{n \ge 0} K_n(v)$ is a proper subset of `rayUnitSet v`. -/
theorem iUnion_rayTruncSet_ssubset_rayUnitSet {v : WienerPath0} (hv : ‖v‖ = 1) :
    (⋃ n : ℕ, rayTruncSet v n) ⊂ rayUnitSet v := by
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoe : (v : C(unitInterval, ℝ)) = 0 := congr_arg Subtype.val h0
    rw [WienerPath0.norm_eq_coe, hcoe, norm_zero] at hv
    exact zero_ne_one hv
  exact Set.ssubset_iff_subset_ne.mpr
    ⟨Set.iUnion_subset (rayTruncSet_subset_rayUnitSet v), fun h ↦
      notMem_iUnion_rayTruncSet_self hv_ne (h.symm ▸ mem_rayUnitSet_self v)⟩

/-- Concrete instance of `iUnion_rayTruncSet_ssubset_rayUnitSet` at `unitRampPath`. -/
theorem iUnion_rayTruncSet_unitRampPath_ssubset :
    (⋃ n : ℕ, rayTruncSet unitRampPath n) ⊂ rayUnitSet unitRampPath :=
  iUnion_rayTruncSet_ssubset_rayUnitSet norm_unitRampPath

/-- For any injective sequence $t : \mathbb{N} \to (0, 1]$, the set function `compactPhi t`
assigns measure $0$ to the radial segment `rayUnitSet v`. -/
theorem compactPhi_rayUnitSet_eq_zero {t : ℕ → unitInterval}
    (ht_pos : ∀ m, 0 < (t m : ℝ)) (ht_inj : Function.Injective t) (v : WienerPath0) :
    compactPhi t (rayUnitSet v) = 0 := by
  let u : Fin 2 → unitInterval := prefixTime t 1
  have hu_pos : ∀ j : Fin 2, 0 < (u j : ℝ) := fun j ↦ by
    simpa only [u, prefixTime_apply] using ht_pos j
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    simp only [u, prefixTime_apply] at hij
    exact Fin.ext (ht_inj hij)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ coordProj u v
  have hSne : S ≠ ⊤ := by
    intro htop
    have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he0
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp he1
    have ha0 : a * coordProj u v 0 = 1 := by
      simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) ha
    have ha1 : a * coordProj u v 1 = 0 := by
      simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ha
    have hb1 : b * coordProj u v 1 = 1 := by
      simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hb
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul_eq_one ha0
    have hv1 : coordProj u v 1 = 0 := (mul_eq_zero.mp ha1).resolve_left ha_ne
    rw [hv1, mul_zero] at hb1
    exact zero_ne_one hb1
  have hsub : coordProj u '' rayUnitSet v ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨lam, _, rfl⟩ := mem_rayUnitSet_iff.mp hx
    rw [coordProj_smul]
    exact Submodule.mem_span_singleton.mpr ⟨lam, rfl⟩
  have hvol : volume (coordProj u '' rayUnitSet v) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule volume S hSne)
  have hfdd : fddGaussian u (coordProj u '' rayUnitSet v) = 0 :=
    fddGaussian_eq_zero_of_volume_eq_zero hu_pos hu_inj hvol
  refine le_antisymm ?_ zero_le
  rw [compactPhi_def, ← hfdd]
  exact iInf_le _ 1

/-- For any injective sequence $t : \mathbb{N} \to (0, 1]$, `wienerOuterSetFun t (rayUnitSet v)`
equals $0$. -/
theorem wienerOuterSetFun_rayUnitSet_eq_zero {t : ℕ → unitInterval}
    (ht_pos : ∀ m, 0 < (t m : ℝ)) (ht_inj : Function.Injective t) (v : WienerPath0) :
    wienerOuterSetFun t (rayUnitSet v) = 0 := by
  rw [wienerOuterSetFun_eq_compactPhi_of_isCompact (isCompact_rayUnitSet v),
    compactPhi_rayUnitSet_eq_zero ht_pos ht_inj v]

/-- For any injective sequence $t : \mathbb{N} \to (0, 1]$, `wienerSetFunReal t (rayUnitSet v)`
equals $0$. -/
theorem wienerSetFunReal_rayUnitSet_eq_zero {t : ℕ → unitInterval}
    (ht_pos : ∀ m, 0 < (t m : ℝ)) (ht_inj : Function.Injective t) (v : WienerPath0) :
    wienerSetFunReal t (rayUnitSet v) = 0 := by
  rw [wienerSetFunReal_def, wienerOuterSetFun_rayUnitSet_eq_zero ht_pos ht_inj v,
    ENNReal.toReal_zero]

/-- For any injective sequence $t : \mathbb{N} \to (0, 1]$ and any $v \in \mathbf{C}$,
`wienerSetFunReal t (rayTruncSet v n)` converges to `wienerSetFunReal t (rayUnitSet v)` as
$n \to \infty$ even when $\bigcup_n K_n(v) \subsetneq A(v)$. -/
theorem tendsto_wienerSetFunReal_rayTruncSet {t : ℕ → unitInterval}
    (ht_pos : ∀ m, 0 < (t m : ℝ)) (ht_inj : Function.Injective t) (v : WienerPath0) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (rayTruncSet v n)) Filter.atTop
      (𝓝 (wienerSetFunReal t (rayUnitSet v))) := by
  have hA : wienerSetFunReal t (rayUnitSet v) = 0 :=
    wienerSetFunReal_rayUnitSet_eq_zero ht_pos ht_inj v
  have hKn : ∀ n, wienerSetFunReal t (rayTruncSet v n) = 0 := fun n ↦
    le_antisymm
      ((wienerSetFunReal_mono (rayTruncSet_subset_rayUnitSet v n)).trans_eq hA)
      (wienerSetFunReal_nonneg t (rayTruncSet v n))
  simp_rw [hKn, hA]
  exact tendsto_const_nhds

/-- Endpoint augmentation repairs setwise exhaustion: $\bigcup_{n \ge 0} (K_n(v) \cup \{v\})$
equals `rayUnitSet v`. -/
theorem iUnion_rayTruncAugSet_eq_rayUnitSet (v : WienerPath0) :
    (⋃ n : ℕ, rayTruncAugSet v n) = rayUnitSet v := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion_subset fun n ↦ ?_
    rw [rayTruncAugSet_def]
    exact Set.union_subset (rayTruncSet_subset_rayUnitSet v n)
      (Set.singleton_subset_iff.mpr (mem_rayUnitSet_self v))
  · rintro _ ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩
    rw [Set.mem_iUnion]
    rcases eq_or_lt_of_le hlam1 with rfl | hlt
    · refine ⟨0, mem_rayTruncAugSet_iff.mpr (Or.inr (one_smul ℝ v))⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine ⟨n, mem_rayTruncAugSet_iff.mpr (Or.inl ?_)⟩
      exact mem_rayTruncSet_iff.mpr ⟨lam, ⟨hlam0, by linarith⟩, rfl⟩

/-! ### 3. Canonical Wiener probability measure on `WienerPath0` and Polish inner regularity -/

/-- The canonical standard Wiener probability measure on `WienerPath0`, defined as the subtype
pullback of `ProbabilityTheory.stdWienerMeasure` along
`Subtype.val : WienerPath0 → C([0, 1], ℝ)`. -/
noncomputable def canonicalWienerMeasure0 : Measure WienerPath0 :=
  (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).comap Subtype.val

/-- Unfolding identity for `canonicalWienerMeasure0`. -/
theorem canonicalWienerMeasure0_def :
    canonicalWienerMeasure0 =
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).comap Subtype.val :=
  (rfl)

/-- On any Borel subset $A \subseteq \mathbf{C}$, `canonicalWienerMeasure0 A` equals the ambient
standard Wiener measure of `Subtype.val '' A` in $C([0, 1], \mathbb{R})$. -/
theorem canonicalWienerMeasure0_apply {A : Set WienerPath0} (hA : MeasurableSet A) :
    canonicalWienerMeasure0 A =
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) (Subtype.val '' A) := by
  rw [canonicalWienerMeasure0_def]
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦
      (MeasurableEmbedding.subtype_coe measurableSet_wienerSubmodule0).measurableSet_image.mpr hs)
    (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) hA

/-- `canonicalWienerMeasure0` is a probability measure on `WienerPath0`. -/
instance isProbabilityMeasure_canonicalWienerMeasure0 :
    IsProbabilityMeasure canonicalWienerMeasure0 := by
  refine ⟨?_⟩
  rw [canonicalWienerMeasure0_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  have hset : (wienerSubmodule0 : Set C(unitInterval, ℝ)) =
      {γ : C(unitInterval, ℝ) | γ 0 = 0} := by
    ext γ
    exact mem_wienerSubmodule0_iff
  rw [hset]
  exact ProbabilityTheory.wienerMeasure_eval_zero_eq_one 1

/-- Pushing `canonicalWienerMeasure0` forward along `Subtype.val` recovers
`ProbabilityTheory.stdWienerMeasure` on $C([0, 1], \mathbb{R})$. -/
theorem map_subtype_val_canonicalWienerMeasure0 :
    canonicalWienerMeasure0.map Subtype.val =
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  have hemb : MeasurableEmbedding (Subtype.val : WienerPath0 → C(unitInterval, ℝ)) :=
    MeasurableEmbedding.subtype_coe measurableSet_wienerSubmodule0
  rw [canonicalWienerMeasure0_def, hemb.map_comap, Subtype.range_coe]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  filter_upwards [ProbabilityTheory.ae_eval_zero_wienerMeasure 1] with γ hγ
  exact mem_wienerSubmodule0_iff.mpr hγ

/-- Pushing `canonicalWienerMeasure0` forward along `coordProj u` yields the centered
$k$-dimensional Brownian Gaussian measure `fddGaussian u` for every time tuple
$u : \mathrm{Fin}\; k \to [0, 1]$. -/
theorem map_coordProj_canonicalWienerMeasure0 {k : ℕ} (u : Fin k → unitInterval) :
    canonicalWienerMeasure0.map (coordProj u) = fddGaussian u := by
  classical
  let J : Finset unitInterval := Finset.univ.image u
  let L : (J → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun f ↦ WithLp.toLp 2
        (fun j : Fin k ↦ f ⟨u j, Finset.mem_image_of_mem u (Finset.mem_univ j)⟩)
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl
      cont := by fun_prop }
  have hcomp : coordProj u = (L ∘ ContinuousMap.evalFinset J) ∘ Subtype.val := by
    ext x j
    simp only [coordProj_apply, Function.comp_apply, L, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.evalFinset_apply]
  have hmap : canonicalWienerMeasure0.map (coordProj u) = (wienerFDD 1 J).map L := by
    rw [hcomp, ← Measure.map_map (L.measurable.comp (ContinuousMap.measurable_evalFinset J))
        measurable_subtype_coe,
      map_subtype_val_canonicalWienerMeasure0,
      ← Measure.map_map L.measurable (ContinuousMap.measurable_evalFinset J),
      ProbabilityTheory.map_evalFinset_wienerMeasure 1 J]
  rw [hmap]
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_wienerFDD, map_zero, fddGaussian_def,
      integral_id_multivariateGaussian]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) L.measurable.aemeasurable]
    have heval (m : Fin k) :
        (fun y ↦ ⟪(EuclideanSpace.basisFun (Fin k) ℝ).toBasis m, y⟫) ∘ L =
          fun f : J → ℝ ↦ f ⟨u m, Finset.mem_image_of_mem u (Finset.mem_univ m)⟩ := by
      ext f
      simp [L, PiLp.inner_apply]
    rw [heval i, heval j, ProbabilityTheory.covariance_eval_wienerFDD, fddGaussian_def,
      covarianceBilin_multivariateGaussian (posSemidef_bmCovMatrix u)]
    simp [bmCovMatrix_apply]

/-- For every time tuple $u : \mathrm{Fin}\; k \to [0, 1]$ and Borel set
$B \subseteq \mathbb{R}^k$, the `canonicalWienerMeasure0`-measure of $\pi_u^{-1}(B)$ equals
`fddGaussian u B`. -/
theorem canonicalWienerMeasure0_preimage_coordProj {k : ℕ} (u : Fin k → unitInterval)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : MeasurableSet B) :
    canonicalWienerMeasure0 (coordProj u ⁻¹' B) = fddGaussian u B := by
  rw [← Measure.map_apply (measurable_coordProj u) hB, map_coordProj_canonicalWienerMeasure0]

/-- Inner regularity of `canonicalWienerMeasure0` on the Polish Borel space `WienerPath0`: for
every Borel subset $A \subseteq \mathbf{C}$, `canonicalWienerMeasure0 A` is the supremum of
`canonicalWienerMeasure0 K` over all compact subsets $K \subseteq A$. -/
theorem canonicalWienerMeasure0_eq_iSup_isCompact {A : Set WienerPath0}
    (hA : MeasurableSet A) :
    canonicalWienerMeasure0 A =
      ⨆ (K : Set WienerPath0) (_ : K ⊆ A) (_ : IsCompact K), canonicalWienerMeasure0 K := by
  have hreg :=
    (MeasureTheory.innerRegular_isCompact_isClosed_measurableSet_of_finite
      canonicalWienerMeasure0).measure_eq_iSup hA
  rw [hreg]
  exact iSup_congr fun K ↦ iSup_congr fun _ ↦
    iSup_congr_Prop (and_iff_left_of_imp IsCompact.isClosed) fun _ ↦ rfl

end Papers.arxiv_2011_05584
