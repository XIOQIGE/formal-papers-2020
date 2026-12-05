module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import Papers.arxiv_2008_10097.Concentration

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Sym.Card

/-!
# Edge-Count Difference Test for Weak Detection (`rmk:weak_detection`, Appendix A.1)

Formalization of Remark 1 (`rmk:weak_detection`, `main.tex:1117-1125`) and Appendix A.1
(`sec:pf-weak_detection`, `main.tex:7517-7540`) of *Testing Correlation of Unlabeled Random Graphs*
(Wu, Xu, Yu, `arXiv:2008.10097`):
1. **Edge counts and unlabeled invariance**: `edgeCount`, `unlabeledEdgeCount`, `edgeCountDiff`,
   `negAbsEdgeDiffStat`, `unlabeledNegAbsEdgeDiffStat`, and `erEdgeDiffThreshold`.
2. **Symmetric Berry–Esseen approximation on `Bool × Bool` edge pairs**: via
   `ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le` for any swap-invariant
   probability measure on `Bool × Bool`, unified for `erPlantedCondMeasure` (variance
   `2 m p s (1 - s)`) and `erNullMeasure` (variance `2 m p s (1 - p s)`).
3. **Weak detection in `p = ω(1 / n ^ 2)`, `p ≤ 1 - c`, `c_s ≤ s`**: explicit edge-count
   difference test (`achievesWeakDetection_negAbsEdgeDiffStat_er`,
   `achievesWeakDetection_unlabeledNegAbsEdgeDiffStat_er`) for `c_s ≤ s ≤ 1 - c'_s`, and
   monotonicity extension (`liminf_probTvDist_erPlanted_pos`,
   `liminf_probTvDist_erUnlabeledPlanted_pos`, `exists_achievesWeakDetection_er`,
   `exists_achievesWeakDetection_erUnlabeled`) for all `c_s ≤ s`.

## Main declarations

- `edgeCount`, `unlabeledEdgeCount`, `edgeCountDiff`, `negAbsEdgeDiffStat`,
  `unlabeledNegAbsEdgeDiffStat`, `erEdgeDiffThreshold`.
- `achievesWeakDetection_negAbsEdgeDiffStat_er`,
  `achievesWeakDetection_unlabeledNegAbsEdgeDiffStat_er`.
- `liminf_probTvDist_erPlanted_pos`, `liminf_probTvDist_erUnlabeledPlanted_pos`,
  `exists_achievesWeakDetection_er`, `exists_achievesWeakDetection_erUnlabeled`.

## Source correspondence

Source: `main.tex` (,
, `main.tex:1117-1125, 7517-7540`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Edge-Count Statistics and Unlabeled Invariance -/

section EdgeCountDefs

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- Total number of edges in a simple graph represented by `A : OffDiagSym2 V → Bool`. -/
def edgeCount (A : OffDiagSym2 V → Bool) : ℕ :=
  ∑ e : OffDiagSym2 V, if A e then 1 else 0

theorem edgeCount_def (A : OffDiagSym2 V → Bool) :
    edgeCount V A = ∑ e : OffDiagSym2 V, if A e then 1 else 0 := by
  unfold edgeCount; rfl

@[simp, grind =]
theorem edgeCount_relabelGraph (π : Equiv.Perm V)
    (A : OffDiagSym2 V → Bool) : edgeCount V (relabelGraph π A) = edgeCount V A := by
  simp only [edgeCount_def, relabelGraph_apply]
  exact Fintype.sum_equiv (graphEdgePerm π) _ _ fun _ ↦ rfl

/-- Edge count lifted to `UnlabeledGraph V Bool`. -/
def unlabeledEdgeCount (G : UnlabeledGraph V Bool) : ℕ :=
  Quotient.lift (edgeCount V) (fun _ _ h ↦ by
    obtain ⟨π, rfl⟩ := h
    exact edgeCount_relabelGraph V π _) G

@[simp, grind =]
theorem unlabeledEdgeCount_mk (A : OffDiagSym2 V → Bool) :
    unlabeledEdgeCount V (toUnlabeledGraph A) = edgeCount V A := by
  unfold unlabeledEdgeCount; rfl

/-- Edge-count difference `|E(G₁)| - |E(G₂)|` as a real number. -/
def edgeCountDiff (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) : ℝ :=
  (edgeCount V q.1 : ℝ) - (edgeCount V q.2 : ℝ)

theorem edgeCountDiff_def (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    edgeCountDiff V q = (edgeCount V q.1 : ℝ) - (edgeCount V q.2 : ℝ) := by
  unfold edgeCountDiff; rfl

/-- Negated absolute edge-count difference `-||E(G₁)| - |E(G₂)||`, so smaller values correspond to
larger `||E(G₁)| - |E(G₂)||` under `H₀` in `AchievesWeakDetection`. -/
def negAbsEdgeDiffStat (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) : ℝ :=
  -|edgeCountDiff V q|

/-- Unlabeled negated absolute edge-count difference statistic. -/
def unlabeledNegAbsEdgeDiffStat (u : UnlabeledGraph V Bool × UnlabeledGraph V Bool) : ℝ :=
  -|(unlabeledEdgeCount V u.1 : ℝ) - (unlabeledEdgeCount V u.2 : ℝ)|

@[simp, grind =]
theorem unlabeledNegAbsEdgeDiffStat_mk (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    unlabeledNegAbsEdgeDiffStat V (toUnlabeledGraph q.1, toUnlabeledGraph q.2) =
      negAbsEdgeDiffStat V q := by
  unfold unlabeledNegAbsEdgeDiffStat negAbsEdgeDiffStat edgeCountDiff unlabeledEdgeCount; rfl

@[fun_prop]
theorem measurable_unlabeledNegAbsEdgeDiffStat :
    Measurable (unlabeledNegAbsEdgeDiffStat V) :=
  measurable_unlabeledPair_of_finite _

end EdgeCountDefs

section EdgeCountDefsNegAbs

theorem negAbsEdgeDiffStat_def {V : Type*} [Fintype V] [DecidableEq V]
    (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    negAbsEdgeDiffStat V q = -|edgeCountDiff V q| := by
  unfold negAbsEdgeDiffStat; rfl

@[fun_prop]
theorem measurable_negAbsEdgeDiffStat (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (negAbsEdgeDiffStat V) :=
  measurable_of_finite _

/-- Negated standard-deviation threshold `-√(2 * C(n, 2) * p_n * s_n * (1 - s_n))` for
`negAbsEdgeDiffStat` (`sec:pf-weak_detection`, `main.tex:7530-7539`). -/
noncomputable def erEdgeDiffThreshold (p s : ℕ → unitInterval) (n : ℕ) : ℝ :=
  -√(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (s n : ℝ)))

theorem erEdgeDiffThreshold_def (p s : ℕ → unitInterval) (n : ℕ) :
    erEdgeDiffThreshold p s n =
      -√(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (s n : ℝ))) := by
  unfold erEdgeDiffThreshold; rfl

end EdgeCountDefsNegAbs

/-! ### 2. Symmetric Berry–Esseen Approximation on Product `Bool × Bool` Edge Pairs -/

section SymmetricBerryEsseen

private def boolDiff (x : Bool × Bool) : ℝ :=
  (if x.1 then 1 else 0) - (if x.2 then 1 else 0)

private lemma edgeCountDiff_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (π : Equiv.Perm V)
    (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    edgeCountDiff V q = ∑ e : OffDiagSym2 V, boolDiff (q.1 e, q.2 (graphEdgePerm π e)) := by
  rw [edgeCountDiff_def, ← edgeCount_relabelGraph V π q.2, edgeCount_def, edgeCount_def]
  push_cast
  rw [← Finset.sum_sub_distrib]
  rfl

private lemma boolDiff_swap (x : Bool × Bool) : boolDiff x.swap = -boolDiff x := by
  dsimp [boolDiff]; ring

private lemma boolDiff_sq_eq (x : Bool × Bool) :
    boolDiff x ^ 2 = if x = (true, false) ∨ x = (false, true) then 1 else 0 := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [boolDiff]

private lemma boolDiff_abs_cube_eq_sq (x : Bool × Bool) :
    |boolDiff x| ^ 3 = boolDiff x ^ 2 := by
  rcases x with ⟨_ | _, _ | _⟩ <;> norm_num [boolDiff]

private lemma integral_boolDiff_eq_zero {ν : Measure (Bool × Bool)} [IsProbabilityMeasure ν]
    (hswap : ν.map Prod.swap = ν) : ∫ x : Bool × Bool, boolDiff x ∂ν = 0 := by
  have hi : Integrable boolDiff ν := Integrable.of_finite
  have h1 : ∫ x : Bool × Bool, boolDiff x.swap ∂ν = ∫ x : Bool × Bool, boolDiff x ∂ν := by
    have hm := integral_map (μ := ν) (φ := Prod.swap) measurable_swap.aemeasurable
      (f := boolDiff) Measurable.of_discrete.aestronglyMeasurable
    rw [hswap] at hm; exact hm.symm
  have h2 : ∫ x : Bool × Bool, boolDiff x.swap ∂ν = -∫ x : Bool × Bool, boolDiff x ∂ν := by
    simp_rw [boolDiff_swap, integral_neg]
  linarith

private lemma integral_boolDiff_sq_eq {ν : Measure (Bool × Bool)} [IsProbabilityMeasure ν]
    (hswap : ν.map Prod.swap = ν) :
    ∫ x : Bool × Bool, boolDiff x ^ 2 ∂ν = 2 * ν.real {(true, false)} := by
  have hft : ν.real {(false, true)} = ν.real {(true, false)} := by
    conv_lhs => rw [← hswap, map_measureReal_apply measurable_swap (measurableSet_singleton _)]
    rw [show (Prod.swap ⁻¹' {(false, true)} : Set (Bool × Bool)) = {(true, false)} by
      ext ⟨_ | _, _ | _⟩ <;> simp]
  rw [integral_fintype Integrable.of_finite]
  simp [Fintype.sum_prod_type, boolDiff, hft]; ring

private lemma integral_boolDiff_abs_cube_eq {ν : Measure (Bool × Bool)} [IsProbabilityMeasure ν]
    (hswap : ν.map Prod.swap = ν) :
    ∫ x : Bool × Bool, |boolDiff x| ^ 3 ∂ν = 2 * ν.real {(true, false)} := by
  simp_rw [boolDiff_abs_cube_eq_sq]; exact integral_boolDiff_sq_eq hswap

private lemma pi_boolPair_abs_sum_le_eq {ι : Type*} [Fintype ι]
    {ν : Measure (Bool × Bool)} [IsProbabilityMeasure ν] (hswap : ν.map Prod.swap = ν)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ ν).real {f | |∑ i : ι, boolDiff (f i)| ≤ t} =
      2 * (Measure.pi fun _ : ι ↦ ν).real {f | ∑ i : ι, boolDiff (f i) ≤ t} - 1 := by
  set P := Measure.pi fun _ : ι ↦ ν
  set S : (ι → Bool × Bool) → ℝ := fun f ↦ ∑ i : ι, boolDiff (f i)
  have hP_swap : P.map (fun f i ↦ (f i).swap) = P := by
    dsimp [P]; rw [Measure.pi_map_pi fun _ ↦ measurable_swap.aemeasurable]
    simp_rw [hswap]
  have hS_swap (f : ι → Bool × Bool) : S (fun i ↦ (f i).swap) = -S f := by
    simp [S, boolDiff_swap]
  have hlt_eq : P.real {f | S f < -t} = 1 - P.real {f | S f ≤ t} := by
    have hpre : (fun f i ↦ (f i).swap) ⁻¹' {f | t < S f} = {f | S f < -t} := by
      ext f; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hS_swap]; constructor <;> intro <;>
        linarith
    have h1 : P.real {f | S f < -t} = P.real {f | t < S f} := by
      conv_rhs => rw [← hP_swap, map_measureReal_apply (measurable_of_finite _)
        MeasurableSet.of_discrete, hpre]
    have hcompl : {f | t < S f} = ({f | S f ≤ t} : Set (ι → Bool × Bool))ᶜ := by
      ext f; simp [not_le]
    rw [h1, hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hunion : {f | |S f| ≤ t} ∪ {f | S f < -t} = {f | S f ≤ t} := by
    ext f; simp only [Set.mem_union, Set.mem_ofPred_eq, abs_le]
    constructor
    · rintro (⟨_, h2⟩ | h) <;> linarith
    · intro h2; rcases lt_or_ge (S f) (-t) with h1 | h1
      · exact Or.inr h1
      · exact Or.inl ⟨h1, h2⟩
  have hdisj : Disjoint {f | |S f| ≤ t} {f | S f < -t} :=
    Set.disjoint_left.mpr fun f hf1 hf2 ↦ by
      simp only [Set.mem_ofPred_eq, abs_le] at hf1 hf2; linarith
  have hadd : P.real {f | |S f| ≤ t} + P.real {f | S f < -t} = P.real {f | S f ≤ t} := by
    rw [← measureReal_union hdisj MeasurableSet.of_discrete, hunion]
  linarith

private lemma pi_boolPair_berryEsseen_abs {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : Measure (Bool × Bool)} [IsProbabilityMeasure ν] (hswap : ν.map Prod.swap = ν)
    (hq : 0 < ν.real {(true, false)}) {z : ℝ} (hz : 0 ≤ z) :
    |(Measure.pi fun _ : ι ↦ ν).real
        {f | |∑ i : ι, boolDiff (f i)| ≤
          √(2 * (Fintype.card ι : ℝ) * ν.real {(true, false)}) * z} -
        (2 * cdf (gaussianReal 0 1) z - 1)| ≤
      54 / √(2 * (Fintype.card ι : ℝ) * ν.real {(true, false)}) := by
  set m : ℕ := Fintype.card ι
  have hm_pos : 0 < m := Fintype.card_pos
  set q : ℝ := ν.real {(true, false)}
  set B : ℝ := 2 * (m : ℝ) * q
  have hB_pos : 0 < B := by positivity
  have hsqrtB_pos : 0 < √B := Real.sqrt_pos.mpr hB_pos
  set P := Measure.pi fun _ : ι ↦ ν
  set e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let X : ℕ → (ι → Bool × Bool) → ℝ := fun j f ↦
    if hj : j < m then boolDiff (f (e ⟨j, hj⟩)) else 0
  have hX_meas (j : ℕ) : Measurable (X j) := Measurable.of_discrete
  have hind_base : iIndepFun (fun (i : ι) (f : ι → Bool × Bool) ↦ boolDiff (f i)) P :=
    iIndepFun_pi (μ := fun _ : ι ↦ ν) (X := fun _ ↦ boolDiff)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have h_inj : Function.Injective (fun k : Finset.range m ↦ e ⟨k.1, Finset.mem_range.mp k.2⟩) :=
    fun a b hab ↦ Subtype.ext (by
      have h1 : (⟨a.1, Finset.mem_range.mp a.2⟩ : Fin m) = ⟨b.1, Finset.mem_range.mp b.2⟩ :=
        e.injective hab
      exact congrArg Fin.val h1)
  have hind : iIndepFun ((Finset.range m).restrict X) P := by
    have hpre := hind_base.precomp h_inj
    refine hpre.congr ?_
    intro k
    exact EventuallyEq.of_eq (funext fun f ↦ by simp [Finset.restrict, X, Finset.mem_range.mp k.2])
  have hlaw (i : ι) : (Measure.pi fun _ : ι ↦ ν).map (fun f ↦ f i) = ν :=
    (measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq
  have hX_term {j : ℕ} (hj : j < m) (φ : ℝ → ℝ) :
      ∫ f, φ (X j f) ∂P = ∫ x : Bool × Bool, φ (boolDiff x) ∂ν := by
    have hfx : (fun f : ι → Bool × Bool ↦ φ (X j f)) =
        fun f ↦ φ (boolDiff (f (e ⟨j, hj⟩))) := by ext f; simp [X, hj]
    rw [hfx]
    have hm := integral_map (μ := P) (φ := fun f ↦ f (e ⟨j, hj⟩))
      (measurable_pi_apply _).aemeasurable (f := fun x : Bool × Bool ↦ φ (boolDiff x))
      Measurable.of_discrete.aestronglyMeasurable
    rw [hlaw (e ⟨j, hj⟩)] at hm; exact hm.symm
  have hint3 (j : ℕ) (_ : j < m) : Integrable (fun f ↦ |X j f| ^ 3) P :=
    (integrable_const (1 : ℝ)).mono' (Measurable.of_discrete.aestronglyMeasurable)
      (ae_of_all _ fun f ↦ by
        simp only [Real.norm_eq_abs, abs_pow, abs_abs, X]
        split_ifs
        · rw [boolDiff_abs_cube_eq_sq, boolDiff_sq_eq]; split_ifs <;> norm_num)
  have hmean (j : ℕ) (hj : j < m) : ∫ f, X j f ∂P = 0 := by
    simpa [id_def, integral_boolDiff_eq_zero hswap] using hX_term hj id
  have hsum_sq : ∑ j ∈ Finset.range m, ∫ f, X j f ^ 2 ∂P = B := by
    have hterm : ∀ j ∈ Finset.range m, ∫ f, X j f ^ 2 ∂P = 2 * q := fun j hj ↦
      (hX_term (Finset.mem_range.mp hj) (· ^ 2)).trans (integral_boolDiff_sq_eq hswap)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [B]; ring
  have hsum_cube : ∑ j ∈ Finset.range m, ∫ f, |X j f| ^ 3 ∂P = B := by
    have hterm : ∀ j ∈ Finset.range m, ∫ f, |X j f| ^ 3 ∂P = 2 * q := fun j hj ↦
      (hX_term (Finset.mem_range.mp hj) (fun u ↦ |u| ^ 3)).trans
        (integral_boolDiff_abs_cube_eq hswap)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [B]; ring
  have hsum_X (f : ι → Bool × Bool) :
      ∑ j ∈ Finset.range m, X j f = ∑ i : ι, boolDiff (f i) := by
    have h1 : ∑ j ∈ Finset.range m, X j f =
        ∑ k : Fin m, boolDiff (f (e k)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [X, k.isLt]
    rw [h1]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    (fun j _ ↦ (hX_meas j).aemeasurable) hind hint3 hmean (hsum_sq.symm ▸ hB_pos) z
  have hset : {f | (√(∑ j ∈ Finset.range m, ∫ f', X j f' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range m, X j f ≤ z} =
      {f | ∑ i : ι, boolDiff (f i) ≤ √B * z} := by
    ext f; simp only [Set.mem_ofPred_eq, hsum_sq, hsum_X]
    rw [inv_mul_le_iff₀ hsqrtB_pos]
  have hrhs : 27 * (∑ j ∈ Finset.range m, ∫ f, X j f ^ 2 ∂P) ^ (-(3 / 2 : ℝ)) *
      ∑ j ∈ Finset.range m, ∫ f, |X j f| ^ 3 ∂P = 27 / √B := by
    rw [hsum_sq, hsum_cube, show -(3 / 2 : ℝ) = (-1 / 2 : ℝ) + (-1 : ℝ) by norm_num,
      Real.rpow_add hB_pos, Real.rpow_neg hB_pos.le, Real.rpow_one,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hB_pos.le,
      ← Real.sqrt_eq_rpow]
    field_simp [hB_pos.ne', hsqrtB_pos.ne']
  rw [hset, hrhs] at hbe
  rw [pi_boolPair_abs_sum_le_eq hswap (mul_nonneg hsqrtB_pos.le hz)]
  have heq_diff : (2 * P.real {f | ∑ i : ι, boolDiff (f i) ≤ √B * z} - 1) -
      (2 * cdf (gaussianReal 0 1) z - 1) =
      2 * (P.real {f | ∑ i : ι, boolDiff (f i) ≤ √B * z} - cdf (gaussianReal 0 1) z) := by ring
  rw [heq_diff, abs_mul, abs_of_pos two_pos]
  have hbe2 : 2 * |P.real {f | ∑ i : ι, boolDiff (f i) ≤ √B * z} - cdf (gaussianReal 0 1) z| ≤
      2 * (27 / √B) := mul_le_mul_of_nonneg_left hbe zero_le_two
  exact hbe2.trans_eq (by ring)

end SymmetricBerryEsseen

/-! ### 3. Planted and Null Edge-Count Tail Estimates via Berry–Esseen -/

section EdgeCountBerryEsseen

private lemma correlatedBernoulli_swap (p s : unitInterval) :
    (correlatedBernoulli p s).map Prod.swap = correlatedBernoulli p s := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [Measure.map_apply measurable_swap (measurableSet_singleton _),
    show (Prod.swap ⁻¹' {(a, b)} : Set (Bool × Bool)) = {(b, a)} by
      ext ⟨x, y⟩; simp [and_comm]]
  cases a <;> cases b <;> simp

private lemma bernoulliProd_swap (q : unitInterval) :
    ((bernoulliMeasure true false q).prod (bernoulliMeasure true false q)).map Prod.swap =
      (bernoulliMeasure true false q).prod (bernoulliMeasure true false q) :=
  Measure.prod_swap

private lemma correlatedBernoulli_real_tf (p s : unitInterval) :
    (correlatedBernoulli p s).real {(true, false)} = (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) := by
  rw [measureReal_def, correlatedBernoulli_singleton, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg p.2.1 s.2.1) (sub_nonneg.mpr s.2.2)

private lemma bernoulliProd_real_tf (q : unitInterval) :
    ((bernoulliMeasure true false q).prod (bernoulliMeasure true false q)).real {(true, false)} =
      (q : ℝ) * (1 - (q : ℝ)) := by
  have h10 : ({(true, false)} : Set (Bool × Bool)) = {true} ×ˢ {false} := by
    ext ⟨x, y⟩; simp
  rw [measureReal_def, h10, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def,
    measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true)
      rfl (by simp),
    measureReal_def, bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false)
      (by simp) rfl]
  simp

private lemma erPlanted_abs_edgeDiff_berryEsseen {n : ℕ} (hn : 2 ≤ n) (p s : unitInterval)
    (hp : 0 < (p : ℝ)) (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) {z : ℝ} (hz : 0 ≤ z) :
    |(erPlantedMeasure (Fin n) p s).real
        {q | |edgeCountDiff (Fin n) q| ≤
          √(2 * (n.choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (1 - (s : ℝ))) * z} -
        (2 * cdf (gaussianReal 0 1) z - 1)| ≤
      54 / √(2 * (n.choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (1 - (s : ℝ))) := by
  have _ : Nonempty (OffDiagSym2 (Fin n)) := by
    rw [← Fintype.card_pos_iff, Sym2.card_subtype_not_diag, Fintype.card_fin]
    exact Nat.choose_pos hn
  have hcard : (Fintype.card (OffDiagSym2 (Fin n)) : ℝ) = (n.choose 2 : ℝ) := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  set ν := correlatedBernoulli p s
  have hq_eq : ν.real {(true, false)} = (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) :=
    correlatedBernoulli_real_tf p s
  have hq_pos : 0 < ν.real {(true, false)} := by
    rw [hq_eq]; exact mul_pos (mul_pos hp hs0) (sub_pos.mpr hs1)
  set B : ℝ := 2 * (n.choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (1 - (s : ℝ))
  have hB_eq : 2 * (Fintype.card (OffDiagSym2 (Fin n)) : ℝ) * ν.real {(true, false)} = B := by
    rw [hcard, hq_eq]; ring
  set S_target := 2 * cdf (gaussianReal 0 1) z - 1
  set E : Set ((OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool)) :=
    {q | |edgeCountDiff (Fin n) q| ≤ √B * z}
  have hcond (π : Equiv.Perm (Fin n)) :
      |(erPlantedCondMeasure (Fin n) p s π).real E - S_target| ≤ 54 / √B := by
    have hlaw : (erPlantedCondMeasure (Fin n) p s π).real E =
        (Measure.pi fun _ : OffDiagSym2 (Fin n) ↦ ν).real
          {f | |∑ e : OffDiagSym2 (Fin n), boolDiff (f e)| ≤ √B * z} := by
      rw [erPlantedCondMeasure_def, map_measureReal_apply (measurable_of_finite _)
        MeasurableSet.of_discrete]
      congr 1; ext f
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
      rw [edgeCountDiff_eq_sum π]
      have hsum : (∑ e : OffDiagSym2 (Fin n),
          boolDiff ((f e).1, (f ((graphEdgePerm π)⁻¹ (graphEdgePerm π e))).2)) =
          ∑ e : OffDiagSym2 (Fin n), boolDiff (f e) :=
        Finset.sum_congr rfl fun e _ ↦ by simp
      rw [hsum]
    rw [hlaw]
    simpa only [ν, hB_eq] using
      pi_boolPair_berryEsseen_abs (ι := OffDiagSym2 (Fin n)) (correlatedBernoulli_swap p s)
        hq_pos hz
  have hbind : (erPlantedMeasure (Fin n) p s).real E =
      ∫ π, (erPlantedCondMeasure (Fin n) p s π).real E ∂Equiv.Perm.uniformMeasure (Fin n) := by
    have hE : MeasurableSet E := MeasurableSet.of_discrete
    have hm : AEMeasurable (fun π ↦ (erPlantedCondMeasure (Fin n) p s π).real E)
        (Equiv.Perm.uniformMeasure (Fin n)) := (measurable_of_finite _).aemeasurable
    have hint : Integrable (fun π ↦ (erPlantedCondMeasure (Fin n) p s π).real E)
        (Equiv.Perm.uniformMeasure (Fin n)) := Integrable.of_finite
    change ((Equiv.Perm.uniformMeasure (Fin n)).bind (erPlantedCondMeasure (Fin n) p s)).real E = _
    rw [measureReal_def, Measure.bind_apply hE (measurable_of_finite _).aemeasurable,
      show (fun π ↦ erPlantedCondMeasure (Fin n) p s π E) =
        fun π ↦ ENNReal.ofReal ((erPlantedCondMeasure (Fin n) p s π).real E) from
          funext fun π ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  rw [hbind]
  have hsub : (∫ π, (erPlantedCondMeasure (Fin n) p s π).real E
      ∂Equiv.Perm.uniformMeasure (Fin n)) - S_target =
      ∫ π, ((erPlantedCondMeasure (Fin n) p s π).real E - S_target)
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [hsub]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ π, |(erPlantedCondMeasure (Fin n) p s π).real E - S_target|
        ∂Equiv.Perm.uniformMeasure (Fin n)
      ≤ ∫ _π : Equiv.Perm (Fin n), (54 / √B) ∂Equiv.Perm.uniformMeasure (Fin n) :=
          integral_mono Integrable.of_finite (integrable_const _) hcond
    _ = 54 / √B := by rw [integral_const, probReal_univ, one_smul]

private lemma erNull_abs_edgeDiff_berryEsseen {n : ℕ} (hn : 2 ≤ n) (p s : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hs0 : 0 < (s : ℝ)) (hps1 : (p : ℝ) * (s : ℝ) < 1) {z : ℝ} (hz : 0 ≤ z) :
    |(erNullMeasure (Fin n) p s).real
        {q | |edgeCountDiff (Fin n) q| ≤
          √(2 * (n.choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ))) * z} -
        (2 * cdf (gaussianReal 0 1) z - 1)| ≤
      54 / √(2 * (n.choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ))) := by
  have _ : Nonempty (OffDiagSym2 (Fin n)) := by
    rw [← Fintype.card_pos_iff, Sym2.card_subtype_not_diag, Fintype.card_fin]
    exact Nat.choose_pos hn
  have hcard : (Fintype.card (OffDiagSym2 (Fin n)) : ℝ) = (n.choose 2 : ℝ) := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  set ps := unitIntervalMul p s
  set β := bernoulliMeasure true false ps
  set ν := β.prod β
  have hq_eq : ν.real {(true, false)} = (p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ)) := by
    rw [bernoulliProd_real_tf ps, coe_unitIntervalMul]
  have hq_pos : 0 < ν.real {(true, false)} := by
    rw [hq_eq]; exact mul_pos (mul_pos hp0 hs0) (sub_pos.mpr hps1)
  have hB_eq : 2 * (Fintype.card (OffDiagSym2 (Fin n)) : ℝ) * ν.real {(true, false)} =
      2 * (n.choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ)) := by
    rw [hcard, hq_eq]; ring
  have hmp := measurePreserving_arrowProdEquivProdArrow Bool Bool (OffDiagSym2 (Fin n))
    (fun _ ↦ β) (fun _ ↦ β)
  have hnull : (erNullMeasure (Fin n) p s).real
      {q | |edgeCountDiff (Fin n) q| ≤
        √(2 * (n.choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ))) * z} =
      (Measure.pi fun _ : OffDiagSym2 (Fin n) ↦ ν).real
        {f | |∑ e : OffDiagSym2 (Fin n), boolDiff (f e)| ≤
          √(2 * (n.choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ))) * z} := by
    rw [erNullMeasure_def, ← hmp.map_eq,
      map_measureReal_apply (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).measurable
        MeasurableSet.of_discrete]
    congr 1; ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [edgeCountDiff_eq_sum (1 : Equiv.Perm (Fin n))]
    have hsum : (∑ e : OffDiagSym2 (Fin n),
        boolDiff ((MeasurableEquiv.arrowProdEquivProdArrow Bool Bool (OffDiagSym2 (Fin n)) f).1 e,
          (MeasurableEquiv.arrowProdEquivProdArrow Bool Bool (OffDiagSym2 (Fin n)) f).2
            (graphEdgePerm (1 : Equiv.Perm (Fin n)) e))) =
        ∑ e : OffDiagSym2 (Fin n), boolDiff (f e) :=
      Finset.sum_congr rfl fun e _ ↦ by
        simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    rw [hsum]
  rw [hnull]
  simpa only [ν, β, hB_eq] using
    pi_boolPair_berryEsseen_abs (ι := OffDiagSym2 (Fin n)) (bernoulliProd_swap ps) hq_pos hz

end EdgeCountBerryEsseen

/-! ### 4. Main Weak-Detection Theorems (`rmk:weak_detection`, `sec:pf-weak_detection`) -/

section WeakDetectionMain

private lemma cdf_gaussian_strict_gap {r : ℝ} (hr : r < 1) :
    cdf (gaussianReal 0 1) r < cdf (gaussianReal 0 1) 1 := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [cdf_eq_real, cdf_eq_real]
  set r0 : ℝ := max r 0
  have hr0_ge : r ≤ r0 := le_max_left r 0
  have hr0_lt : r0 < 1 := max_lt hr zero_lt_one
  have hsub : Iic r0 ∪ Ioc r0 1 = Iic 1 := Set.Iic_union_Ioc_eq_Iic hr0_lt.le
  have hdisj : Disjoint (Iic r0) (Ioc r0 1) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    exact absurd (h1.trans_lt h2.1) (lt_irrefl x)
  have hmono_r : (gaussianReal 0 1).real (Iic r) ≤ (gaussianReal 0 1).real (Iic r0) :=
    measureReal_mono (Set.Iic_subset_Iic.mpr hr0_ge)
  have hadd : (gaussianReal 0 1).real (Iic 1) =
      (gaussianReal 0 1).real (Iic r0) + (gaussianReal 0 1).real (Ioc r0 1) := by
    rw [← hsub, measureReal_union hdisj measurableSet_Ioc]
  have hpos_Ioc : 0 < (gaussianReal 0 1).real (Ioc r0 1) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 h1 (Ioc r0 1)]
    have hint_pos : 0 < ∫ x in Ioc r0 1, gaussianPDFReal 0 1 x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x)
          ((integrable_gaussianPDFReal 0 1).restrict)]
      have hsupp : Function.support (gaussianPDFReal 0 1) ∩ Ioc r0 1 = Ioc r0 1 :=
        Set.inter_eq_right.mpr fun x _ ↦ (gaussianPDFReal_pos 0 1 x h1).ne'
      rw [hsupp, Real.volume_Ioc, ENNReal.ofReal_pos]
      exact sub_pos.mpr hr0_lt
    rw [ENNReal.toReal_ofReal hint_pos.le]; exact hint_pos
  linarith

/-- **Remark 1 (`rmk:weak_detection`) and Appendix A.1 (`sec:pf-weak_detection`) explicit edge-count
weak detection**: under `n ^ 2 * p_n → ∞`, `0 < p_n ≤ 1 - c` (`c > 0`), and
`c_s ≤ s_n ≤ 1 - c_s'` (`c_s, c_s' > 0`), thresholding `-||E(G₁)| - |E(G₂)||` at
`-√(2 * C(n, 2) * p_n * s_n * (1 - s_n))` achieves `AchievesWeakDetection`. -/
theorem achievesWeakDetection_negAbsEdgeDiffStat_er {p s : ℕ → unitInterval}
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop)
    {c c_s c_s' : ℝ} (hc : 0 < c) (hcs : 0 < c_s) (hcs' : 0 < c_s')
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c)
    (hs : ∀ᶠ (n : ℕ) in atTop, c_s ≤ (s n : ℝ) ∧ (s n : ℝ) ≤ 1 - c_s') :
    AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
      (fun n ↦ erNullMeasure (Fin n) (p n) (s n))
      (fun n ↦ negAbsEdgeDiffStat (Fin n)) (erEdgeDiffThreshold p s) := by
  rw [achievesWeakDetection_iff]
  set r₀ : ℝ := √(max 0 (1 - c * c_s))
  have hr₀_lt : r₀ < 1 := by
    have hprod : 0 < c * c_s := mul_pos hc hcs
    have hmax : max 0 (1 - c * c_s) < 1 := max_lt zero_lt_one (by linarith)
    exact (Real.sqrt_lt' one_pos).mpr (by simpa [one_pow] using hmax)
  have hcdf_gap : 0 < cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) r₀ :=
    sub_pos.mpr (cdf_gaussian_strict_gap hr₀_lt)
  set Δ : ℝ := cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) r₀
  set errFn : ℕ → ℝ := fun n ↦
    (erPlantedMeasure (Fin n) (p n) (s n)).real
      {q | negAbsEdgeDiffStat (Fin n) q < erEdgeDiffThreshold p s n} +
    (erNullMeasure (Fin n) (p n) (s n)).real
      {q | erEdgeDiffThreshold p s n ≤ negAbsEdgeDiffStat (Fin n) q}
  have hsmall_inv : Tendsto (fun n : ℕ ↦ 1 / √((n.choose 2 : ℝ) * (p n : ℝ))) atTop (𝓝 0) := by
    have hmp_top : Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) * (p n : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hnp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [eventually_ge_atTop 2] with n hn
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hchoose : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two n)
        push_cast at h; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hchoose (p n).2.1
      change (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * (p n : ℝ)) ≤ (n.choose 2 : ℝ) * (p n : ℝ)
      linarith
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hmp_top)
  have hbe_vanish : Tendsto (fun n : ℕ ↦
      54 / √(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (s n : ℝ))) +
      54 / √(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (p n : ℝ) * (s n : ℝ))))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (108 / √(2 * c_s * min c_s' (c * c_s))) *
        (1 / √((n.choose 2 : ℝ) * (p n : ℝ)))) atTop (𝓝 0) :=
      (hsmall_inv.const_mul (108 / √(2 * c_s * min c_s' (c * c_s)))).trans_eq
        (by rw [mul_zero])
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 2, hp, hs] with n hn ⟨hp0, hp1⟩ ⟨hs0, hs1⟩
    have hm_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hcs_min : 0 < min c_s' (c * c_s) := lt_min hcs' (mul_pos hc hcs)
    have h1s : min c_s' (c * c_s) ≤ 1 - (s n : ℝ) := (min_le_left _ _).trans (by linarith)
    have h1ps : min c_s' (c * c_s) ≤ 1 - (p n : ℝ) * (s n : ℝ) := by
      have h_le : (p n : ℝ) * (s n : ℝ) ≤ 1 - c * c_s := by
        have h1 : (p n : ℝ) * (s n : ℝ) ≤ (1 - c) * 1 :=
          mul_le_mul hp1 (s n).2.2 (s n).2.1 (by linarith)
        nlinarith [mul_nonneg hc.le (sub_nonneg.mpr (s n).2.2)]
      exact (min_le_right _ _).trans (by linarith)
    have hb1 : 2 * c_s * min c_s' (c * c_s) * ((n.choose 2 : ℝ) * (p n : ℝ)) ≤
        2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (s n : ℝ)) := by
      have h' : 2 * ((n.choose 2 : ℝ) * (p n : ℝ)) * (c_s * min c_s' (c * c_s)) ≤
          2 * ((n.choose 2 : ℝ) * (p n : ℝ)) * ((s n : ℝ) * (1 - (s n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hs0 h1s hcs_min.le (hcs.le.trans hs0))
          (by positivity)
      linarith
    have hb2 : 2 * c_s * min c_s' (c * c_s) * ((n.choose 2 : ℝ) * (p n : ℝ)) ≤
        2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (p n : ℝ) * (s n : ℝ)) := by
      have h' : 2 * ((n.choose 2 : ℝ) * (p n : ℝ)) * (c_s * min c_s' (c * c_s)) ≤
          2 * ((n.choose 2 : ℝ) * (p n : ℝ)) * ((s n : ℝ) * (1 - (p n : ℝ) * (s n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hs0 h1ps hcs_min.le (hcs.le.trans hs0))
          (by positivity)
      linarith
    have hden_pos : 0 < √(2 * c_s * min c_s' (c * c_s) * ((n.choose 2 : ℝ) * (p n : ℝ))) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsqrt_eq : √(2 * c_s * min c_s' (c * c_s) * ((n.choose 2 : ℝ) * (p n : ℝ))) =
        √(2 * c_s * min c_s' (c * c_s)) * √((n.choose 2 : ℝ) * (p n : ℝ)) :=
      Real.sqrt_mul (by positivity) _
    have h1 : 54 / √(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (s n : ℝ))) ≤
        54 / (√(2 * c_s * min c_s' (c * c_s)) * √((n.choose 2 : ℝ) * (p n : ℝ))) := by
      rw [← hsqrt_eq]
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos (Real.sqrt_le_sqrt hb1)
    have h2 :
        54 / √(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (p n : ℝ) * (s n : ℝ))) ≤
          54 / (√(2 * c_s * min c_s' (c * c_s)) * √((n.choose 2 : ℝ) * (p n : ℝ))) := by
      rw [← hsqrt_eq]
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos (Real.sqrt_le_sqrt hb2)
    have hsum : 54 / (√(2 * c_s * min c_s' (c * c_s)) * √((n.choose 2 : ℝ) * (p n : ℝ))) +
        54 / (√(2 * c_s * min c_s' (c * c_s)) * √((n.choose 2 : ℝ) * (p n : ℝ))) =
        108 / √(2 * c_s * min c_s' (c * c_s)) * (1 / √((n.choose 2 : ℝ) * (p n : ℝ))) := by ring
    linarith
  have hev_be : ∀ᶠ (n : ℕ) in atTop,
      54 / √(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (s n : ℝ))) +
      54 / √(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (p n : ℝ) * (s n : ℝ))) ≤ Δ :=
    (tendsto_order.mp hbe_vanish).2 Δ hcdf_gap |>.mono fun _ h ↦ h.le
  have hev_err : ∀ᶠ (n : ℕ) in atTop, errFn n ≤ 1 - Δ := by
    filter_upwards [eventually_ge_atTop 2, hp, hs, hev_be] with n hn ⟨hp0, hp1⟩ ⟨hs0, hs1⟩ hbe
    set P := erPlantedMeasure (Fin n) (p n) (s n)
    set Q := erNullMeasure (Fin n) (p n) (s n)
    set t : ℝ := √(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (s n : ℝ)))
    set σ_Q : ℝ := √(2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (p n : ℝ) * (s n : ℝ)))
    have ht_eq : erEdgeDiffThreshold p s n = -t := erEdgeDiffThreshold_def p s n
    have hs_lt1 : (s n : ℝ) < 1 := by linarith
    have hps_lt1 : (p n : ℝ) * (s n : ℝ) < 1 := by
      have : (p n : ℝ) * (s n : ℝ) ≤ (1 - c) * 1 :=
        mul_le_mul hp1 (s n).2.2 (s n).2.1 (by linarith)
      linarith
    have hP_set : {q | negAbsEdgeDiffStat (Fin n) q < erEdgeDiffThreshold p s n} =
        ({q | |edgeCountDiff (Fin n) q| ≤ t} : Set _)ᶜ := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, negAbsEdgeDiffStat_def, ht_eq]
      constructor <;> intro h <;> linarith
    have hQ_set : {q | erEdgeDiffThreshold p s n ≤ negAbsEdgeDiffStat (Fin n) q} =
        {q | |edgeCountDiff (Fin n) q| ≤ t} := by
      ext q; simp only [Set.mem_ofPred_eq, negAbsEdgeDiffStat_def, ht_eq]
      constructor <;> intro h <;> linarith
    have hP_compl : P.real {q | negAbsEdgeDiffStat (Fin n) q < erEdgeDiffThreshold p s n} =
        1 - P.real {q | |edgeCountDiff (Fin n) q| ≤ t} := by
      rw [hP_set, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    have hQ_eq : Q.real {q | erEdgeDiffThreshold p s n ≤ negAbsEdgeDiffStat (Fin n) q} =
        Q.real {q | |edgeCountDiff (Fin n) q| ≤ t} := by rw [hQ_set]
    have hP_be := erPlanted_abs_edgeDiff_berryEsseen hn (p n) (s n) hp0 (hcs.trans_le hs0) hs_lt1
      (z := 1) zero_le_one
    rw [mul_one] at hP_be
    have hP_lb : 2 * cdf (gaussianReal 0 1) 1 - 1 - 54 / t ≤
        P.real {q | |edgeCountDiff (Fin n) q| ≤ t} := (abs_le.mp hP_be).1 |> fun h ↦ by linarith
    have hσQ_pos : 0 < σ_Q := by
      have hm_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
      exact Real.sqrt_pos.mpr (by
        have := mul_pos (mul_pos (mul_pos (mul_pos two_pos hm_pos) hp0) (hcs.trans_le hs0))
          (sub_pos.mpr hps_lt1)
        linarith)
    set z_n : ℝ := t / σ_Q
    have hz_nn : 0 ≤ z_n := div_nonneg (Real.sqrt_nonneg _) hσQ_pos.le
    have hz_le_r₀ : z_n ≤ r₀ := by
      have hsq_le : z_n ^ 2 ≤ max 0 (1 - c * c_s) := by
        have ht2 : t ^ 2 = 2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (s n : ℝ)) :=
          Real.sq_sqrt (by
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
              hp0.le) (s n).2.1) (sub_nonneg.mpr (s n).2.2))
        have hσ2 : σ_Q ^ 2 =
            2 * (n.choose 2 : ℝ) * (p n : ℝ) * (s n : ℝ) * (1 - (p n : ℝ) * (s n : ℝ)) :=
          Real.sq_sqrt (by
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
              hp0.le) (s n).2.1) (sub_pos.mpr hps_lt1).le)
        have hratio : z_n ^ 2 = (1 - (s n : ℝ)) / (1 - (p n : ℝ) * (s n : ℝ)) := by
          dsimp [z_n]; rw [div_pow, ht2, hσ2]
          have hm_ne : (n.choose 2 : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (Nat.choose_pos hn)).ne'
          have h1ps_ne : 1 - (p n : ℝ) * (s n : ℝ) ≠ 0 := (sub_pos.mpr hps_lt1).ne'
          have hs_ne : (s n : ℝ) ≠ 0 := (hcs.trans_le hs0).ne'
          field_simp [hm_ne, hp0.ne', hs_ne, h1ps_ne]
        rw [hratio]
        refine le_trans ?_ (le_max_right 0 (1 - c * c_s))
        rw [div_le_iff₀ (sub_pos.mpr hps_lt1)]
        have hdiff : (1 - c * c_s) * (1 - (p n : ℝ) * (s n : ℝ)) - (1 - (s n : ℝ)) =
            (s n : ℝ) * (1 - (p n : ℝ)) - c * c_s * (1 - (p n : ℝ) * (s n : ℝ)) := by ring
        have h1p : c ≤ 1 - (p n : ℝ) := by linarith
        have hs1p : c * c_s ≤ (s n : ℝ) * (1 - (p n : ℝ)) := by
          have := mul_le_mul hs0 h1p hc.le (s n).2.1; linarith
        have h1ps_le1 : 1 - (p n : ℝ) * (s n : ℝ) ≤ 1 := by
          linarith [mul_nonneg hp0.le (s n).2.1]
        have hcc_le : c * c_s * (1 - (p n : ℝ) * (s n : ℝ)) ≤ c * c_s :=
          mul_le_of_le_one_right (mul_nonneg hc.le hcs.le) h1ps_le1
        linarith
      exact (Real.sqrt_sq hz_nn) ▸ Real.sqrt_le_sqrt hsq_le
    have hQ_be := erNull_abs_edgeDiff_berryEsseen hn (p n) (s n) hp0 (hcs.trans_le hs0) hps_lt1
      hz_nn
    rw [show σ_Q * z_n = t by dsimp [z_n]; exact mul_div_cancel₀ t hσQ_pos.ne'] at hQ_be
    have hQ_ub : Q.real {q | |edgeCountDiff (Fin n) q| ≤ t} ≤
        2 * cdf (gaussianReal 0 1) z_n - 1 + 54 / σ_Q := (abs_le.mp hQ_be).2 |> fun h ↦ by linarith
    have hcdf_mono : cdf (gaussianReal 0 1) z_n ≤ cdf (gaussianReal 0 1) r₀ :=
      monotone_cdf (μ := gaussianReal 0 1) hz_le_r₀
    dsimp [errFn]
    rw [hP_compl, hQ_eq]
    have hcomb : 1 - P.real {q | |edgeCountDiff (Fin n) q| ≤ t} +
        Q.real {q | |edgeCountDiff (Fin n) q| ≤ t} ≤
        1 - 2 * Δ + (54 / t + 54 / σ_Q) := by
      dsimp [Δ]; linarith
    exact hcomb.trans (by linarith)
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) errFn :=
    isCoboundedUnder_le_of_le atTop fun _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg
  exact (limsup_le_of_le hcob hev_err).trans_lt (by linarith)

/-- **Unlabeled Remark 1 explicit edge-count weak detection**: `unlabeledNegAbsEdgeDiffStat`
achieves `AchievesWeakDetection` under the hypotheses of
`achievesWeakDetection_negAbsEdgeDiffStat_er`. -/
theorem achievesWeakDetection_unlabeledNegAbsEdgeDiffStat_er {p s : ℕ → unitInterval}
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop)
    {c c_s c_s' : ℝ} (hc : 0 < c) (hcs : 0 < c_s) (hcs' : 0 < c_s')
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c)
    (hs : ∀ᶠ (n : ℕ) in atTop, c_s ≤ (s n : ℝ) ∧ (s n : ℝ) ≤ 1 - c_s') :
    AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
      (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n))
      (fun n ↦ unlabeledNegAbsEdgeDiffStat (Fin n)) (erEdgeDiffThreshold p s) := by
  simp_rw [erUnlabeledPlantedMeasure_def, erUnlabeledNullMeasure_def]
  rw [achievesWeakDetection_unlabeled_iff_comp _ _ _
    (fun n ↦ measurable_unlabeledNegAbsEdgeDiffStat _)]
  exact achievesWeakDetection_negAbsEdgeDiffStat_er hnp hc hcs hcs' hp hs

/-- **Remark 1 (`rmk:weak_detection`, `main.tex:1117-1125`) TV lower bound**: under
`n ^ 2 * p_n → ∞`, `0 < p_n ≤ 1 - c` (`c > 0`), and `c_s ≤ s_n ≤ 1` (`c_s > 0`), the total
variation distance has strictly positive `liminf` (using ER monotonicity at `s' n = min (s n) (1/2)`
so no upper bound on `s n` is needed). -/
theorem liminf_probTvDist_erPlanted_pos {p s : ℕ → unitInterval}
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop)
    {c c_s : ℝ} (hc : 0 < c) (hcs : 0 < c_s)
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c)
    (hs : ∀ᶠ (n : ℕ) in atTop, c_s ≤ (s n : ℝ)) :
    0 < liminf (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
      (erNullMeasure (Fin n) (p n) (s n))) atTop := by
  let s' : ℕ → unitInterval := fun n ↦
    ⟨min (s n : ℝ) (1 / 2), le_min (s n).2.1 (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
  have hss' : ∀ n, (s' n : ℝ) ≤ (s n : ℝ) := fun _ ↦ min_le_left _ _
  have hs' : ∀ᶠ (n : ℕ) in atTop, min c_s (1 / 2) ≤ (s' n : ℝ) ∧ (s' n : ℝ) ≤ 1 - (1 / 2 : ℝ) :=
    hs.mono fun n hn ↦ ⟨le_min ((min_le_left _ _).trans hn) (min_le_right _ _),
      (min_le_right (s n : ℝ) (1 / 2)).trans (by norm_num)⟩
  have hweak := achievesWeakDetection_negAbsEdgeDiffStat_er hnp hc
    (lt_min hcs (by norm_num)) (by norm_num : (0 : ℝ) < 1 / 2) hp hs'
  rw [achievesWeakDetection_iff] at hweak
  set errFn' : ℕ → ℝ := fun n ↦
    (erPlantedMeasure (Fin n) (p n) (s' n)).real
      {q | negAbsEdgeDiffStat (Fin n) q < erEdgeDiffThreshold p s' n} +
    (erNullMeasure (Fin n) (p n) (s' n)).real
      {q | erEdgeDiffThreshold p s' n ≤ negAbsEdgeDiffStat (Fin n) q}
  have hbdd_err : IsBoundedUnder (· ≤ ·) atTop errFn' := isBoundedUnder_of ⟨2, fun n ↦ by
    have h1 : (erPlantedMeasure (Fin n) (p n) (s' n)).real
        {q | negAbsEdgeDiffStat (Fin n) q < erEdgeDiffThreshold p s' n} ≤ 1 := by
      simpa only [probReal_univ] using
        measureReal_mono (μ := erPlantedMeasure (Fin n) (p n) (s' n)) (Set.subset_univ _)
    have h2 : (erNullMeasure (Fin n) (p n) (s' n)).real
        {q | erEdgeDiffThreshold p s' n ≤ negAbsEdgeDiffStat (Fin n) q} ≤ 1 := by
      simpa only [probReal_univ] using
        measureReal_mono (μ := erNullMeasure (Fin n) (p n) (s' n)) (Set.subset_univ _)
    linarith⟩
  set L := limsup errFn' atTop
  set δ := (1 - L) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hev_err := eventually_lt_of_limsup_lt (by dsimp [δ]; linarith : L < 1 - δ) hbdd_err
  have hev_tv : ∀ᶠ (n : ℕ) in atTop,
      δ ≤ probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)) :=
    hev_err.mono fun n hn ↦ by
      have hnp_le := one_sub_probTvDist_le_testingError (erPlantedMeasure (Fin n) (p n) (s' n))
        (erNullMeasure (Fin n) (p n) (s' n)) (measurable_negAbsEdgeDiffStat (Fin n))
        (erEdgeDiffThreshold p s' n)
      have hmono := probTvDist_erPlanted_mono (Fin n) (p n) (hss' n)
      linarith
  have hcob := isCoboundedUnder_ge_of_le atTop
    (fun n ↦ probTvDist_le_one (erPlantedMeasure (Fin n) (p n) (s n))
      (erNullMeasure (Fin n) (p n) (s n)))
  exact hδ_pos.trans_le (le_liminf_of_le hcob hev_tv)

/-- **Unlabeled Remark 1 TV lower bound**: `0 < liminf probTvDist` for unlabeled Erdős–Rényi
graphs under `n ^ 2 * p_n → ∞`, `0 < p_n ≤ 1 - c`, and `c_s ≤ s_n`. -/
theorem liminf_probTvDist_erUnlabeledPlanted_pos {p s : ℕ → unitInterval}
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop)
    {c c_s : ℝ} (hc : 0 < c) (hcs : 0 < c_s)
    (hp : ∀ᶠ (n : ℕ) in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c)
    (hs : ∀ᶠ (n : ℕ) in atTop, c_s ≤ (s n : ℝ)) :
    0 < liminf (fun n ↦ probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
      (erUnlabeledNullMeasure (Fin n) (p n) (s n))) atTop := by
  simp_rw [probTvDist_erUnlabeled_eq]
  exact liminf_probTvDist_erPlanted_pos hnp hc hcs hp hs

/-- **Remark 1 existence of measurable weak-detection tests (unlabeled Erdős–Rényi model)**. -/
theorem exists_achievesWeakDetection_erUnlabeled {p s : ℕ → unitInterval}
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop)
    {c c_s : ℝ} (hc : 0 < c) (hcs : 0 < c_s)
    (hp : ∀ n : ℕ, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c)
    (hs : ∀ᶠ (n : ℕ) in atTop, c_s ≤ (s n : ℝ)) :
    ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ := by
  have hpos := liminf_probTvDist_erUnlabeledPlanted_pos hnp hc hcs (Eventually.of_forall hp) hs
  have hac : ∀ n, erUnlabeledPlantedMeasure (Fin n) (p n) (s n) ≪
      erUnlabeledNullMeasure (Fin n) (p n) (s n) := fun n ↦ by
    rw [erUnlabeledPlantedMeasure_def, erUnlabeledNullMeasure_def]
    have hps : (p n : ℝ) * (s n : ℝ) < 1 := by
      have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
      have h1 : (p n : ℝ) * (s n : ℝ) ≤ (p n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (s n).2.2 hp0
      linarith [(hp n).2]
    exact (erPlanted_absolutelyContinuous (Fin n) (hp n).1 hps).map
      (measurable_toUnlabeledGraph.prodMap measurable_toUnlabeledGraph)
  exact (exists_achievesWeakDetection_iff_liminf_pos _ _ hac).mpr hpos

/-- **Remark 1 existence of measurable weak-detection tests (labeled Erdős–Rényi model)**. -/
theorem exists_achievesWeakDetection_er {p s : ℕ → unitInterval}
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop atTop)
    {c c_s : ℝ} (hc : 0 < c) (hcs : 0 < c_s)
    (hp : ∀ n : ℕ, 0 < (p n : ℝ) ∧ (p n : ℝ) ≤ 1 - c)
    (hs : ∀ᶠ (n : ℕ) in atTop, c_s ≤ (s n : ℝ)) :
    ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ := by
  obtain ⟨T, τ, hT, hdet⟩ := exists_achievesWeakDetection_erUnlabeled hnp hc hcs hp hs
  simp_rw [erUnlabeledPlantedMeasure_def, erUnlabeledNullMeasure_def] at hdet
  rw [achievesWeakDetection_unlabeled_iff_comp _ _ _ hT] at hdet
  exact ⟨fun n q ↦ T n (toUnlabeledGraph q.1, toUnlabeledGraph q.2), τ,
    fun _ ↦ measurable_of_finite _, hdet⟩

end WeakDetectionMain

end Papers.arxiv_2008_10097
