module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.SpectralBounds
public import Papers.arxiv_2012_13087.Trajectory

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Greedy Sketching, Greedy Capped Sketching, and Spectral Sandwich Bounds

Formalizes the state-dependent greedy sketching rules and their spectral and convexity properties
from Morshed–Ahmad–Noor-E-Alam (`arXiv:2012.13087v1`):

1. **Combinatorial hockey-stick identity** (`hockey_stick_choose`):
   $\sum_{j=0}^{q-\tau} \binom{\tau - 1 + j}{\tau - 1} = \binom{q}{\tau}$ for $1 \le \tau \le q$.
2. **Greedy Sketching (`GS`)** (`SketchProblem.gsWinner`, `SketchProblem.gsSubsetPMF`,
   `SketchProblem.gsRule`, `SketchProblem.gsObj`):
   - Uniform sampling of a $\tau$-subset $\phi \in \binom{\{1,\dots,q\}}{\tau}$ pushed forward by
     selecting the canonical argmax index $\arg\max_{i \in \phi} f_i(x)$.
   - Exact order-statistic / hockey-stick expectation identity via `Tuple.sort`, Borel
     measurability of `gsRule`, special cases $\tau = 1$ (uniform sketching) and $\tau = q$
     (maximum-distance sketching), variational maximum bound `gsRule_variational_max`, and genuine
     convexity `convexOn_gsObj` on $\mathbb{R}^n$.
3. **Greedy Capped Sketching (`GCS`)** (`SketchProblem.gcsThreshold`, `SketchProblem.gcsSet`,
   `SketchProblem.gcsUniformRule`, `gcs_expectedObj_not_convexOn`):
   - Convex-combination threshold between two `GS` objectives, nonemptiness of the active index
     set $\mathcal{W}(x)$, Borel measurability of the canonical uniform capped rule, support-sum
     representation for arbitrary probability rules supported on $\mathcal{W}(x)$, and an explicit
     consistent $3 \times 3$ rational `SketchProblem` proving that the `GCS` expected objective
     is not convex on $\mathbb{R}^n$ due to discontinuous jumps of $\mathcal{W}(x)$.
4. **Spectral sandwich bounds** (`SketchProblem.zeroSketchCount`, `SketchProblem.qBar`,
   `SketchProblem.gsObj_spectral_bounds`, `SketchProblem.gcs_spectral_bounds`):
   - Exact state-dependent spectral bounds with $\bar{q}_k(\tau) = \max\{q - s_k, q - \tau + 1\}
     \ge 1$ (well-defined everywhere including $x = x^*$), together with state-independent uniform
     lower bounds $\lambda_{\min}^+(\mathbf{T}) / q$.
5. **Quasi-strong convexity and restricted secant identity**
   (`SketchProblem.expectedGradG_inner_eq_two_expectedObj`,
   `SketchProblem.quasiStrongConvexity_and_rsi`):
   - Exact identity $\langle \mathbb{E}_i[\nabla^G f_i(x)], x - x^* \rangle_G = 2 f(x)$ and
     centered quadratic sandwich around any solution $A x^* = b$.

## Main declarations

- `Papers.«arxiv-2012.13087».hockey_stick_choose`
- `Papers.«arxiv-2012.13087».SketchProblem.gsWinner`,
  `Papers.«arxiv-2012.13087».SketchProblem.gsRule`,
  `Papers.«arxiv-2012.13087».SketchProblem.gsObj`,
  `Papers.«arxiv-2012.13087».SketchProblem.gsObj_eq_sorted_sum`,
  `Papers.«arxiv-2012.13087».SketchProblem.measurable_gsRule`,
  `Papers.«arxiv-2012.13087».SketchProblem.gsRule_variational_max`,
  `Papers.«arxiv-2012.13087».SketchProblem.convexOn_gsObj`
- `Papers.«arxiv-2012.13087».SketchProblem.gcsThreshold`,
  `Papers.«arxiv-2012.13087».SketchProblem.gcsSet`,
  `Papers.«arxiv-2012.13087».SketchProblem.gcsUniformRule`,
  `Papers.«arxiv-2012.13087».SketchProblem.measurable_gcsUniformRule`,
  `Papers.«arxiv-2012.13087».gcs_expectedObj_not_convexOn`
- `Papers.«arxiv-2012.13087».SketchProblem.zeroSketchCount`,
  `Papers.«arxiv-2012.13087».SketchProblem.qBar`,
  `Papers.«arxiv-2012.13087».SketchProblem.gsObj_spectral_bounds`,
  `Papers.«arxiv-2012.13087».SketchProblem.gcs_spectral_bounds`
- `Papers.«arxiv-2012.13087».SketchProblem.expectedGradG_inner_eq_two_expectedObj`,
  `Papers.«arxiv-2012.13087».SketchProblem.quasiStrongConvexity_and_rsi`

## Source correspondence

- `sample.tex`:
  - Subsection 4.3 (`ss`), eqs. `(15)–(18)`: `gsWinner`, `gsSubsetPMF`, `gsRule`, `gsObj`,
    `gsObj_eq_sorted_sum`, `gsObj_eq_sorted_normSq_Z`, `gsRule_one_apply`, `gsObj_one`,
    `gsObj_self`, `gsRule_variational_max`, `convexOn_sketchObj`, `convexOn_gsObj`
  - Subsection 4.4 (`gs`), eqs. `(19)–(20)`: `gcsThreshold`, `gcsSet`, `gcsSet_nonempty`,
    `gcsUniformRule`, `expectedObj_eq_sum_gcsSet`, `gcs_expectedObj_not_convexOn`
  - Section 5, Theorem 5 (`lem:mu`), eqs. `(21)–(23)` & Appendix proof lines 1039–1073:
    `hockey_stick_choose`, `zeroSketchCount`, `qBar`, `qBar_pos`, `qBar_le_q`,
    `gsObj_spectral_bounds_of_mem_range`, `gsObj_spectral_bounds`, `gsObj_uniform_spectral_bounds`,
    `gcs_spectral_bounds_of_mem_range`, `gcs_spectral_bounds`
  - Section 5, Remark 6, eqs. `(24)–(25)` (`eq:strongm`, `eq:rsi`):
    `expectedGradG_inner_eq_two_expectedObj`, `quasiStrongConvexity_and_rsi`

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2012_13087

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder InnerProductSpace

section HockeyStick

private theorem sum_range_choose_add (k m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Nat.choose (k + j) k = Nat.choose (k + 1 + m) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + (m + 1) = k + 1 + m := by omega
    have h2 : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

/-- Combinatorial hockey-stick (column-sum) identity for binomial coefficients: for `1 ≤ τ ≤ q`,
`∑ j ∈ Finset.range (q - τ + 1), Nat.choose (τ - 1 + j) (τ - 1) = Nat.choose q τ`. -/
theorem hockey_stick_choose {τ q : ℕ} (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    ∑ j ∈ Finset.range (q - τ + 1), Nat.choose (τ - 1 + j) (τ - 1) = Nat.choose q τ := by
  have h := sum_range_choose_add (τ - 1) (q - τ)
  rwa [show (τ - 1) + 1 + (q - τ) = q by omega, show (τ - 1) + 1 = τ by omega] at h

/-- Real-cast `Fin`-indexed form of the hockey-stick identity for `1 ≤ τ ≤ q`. -/
theorem hockey_stick_choose_fin_real {τ q : ℕ} (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    ∑ j : Fin (q - τ + 1), (Nat.choose (τ - 1 + j.1) (τ - 1) : ℝ) = (Nat.choose q τ : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (Nat.choose (τ - 1 + j) (τ - 1) : ℝ)) (q - τ + 1)]
  exact_mod_cast hockey_stick_choose hτ_pos hτ_le

end HockeyStick

section ProbabilityAndOrderHelpers

private theorem mem_powersetCard_nonempty {α : Type*} {s : Finset α} {τ : ℕ} (hτ : 1 ≤ τ)
    {φ : Finset α} (hφ : φ ∈ s.powersetCard τ) : φ.Nonempty :=
  Finset.card_pos.mp ((Finset.mem_powersetCard.mp hφ).2 ▸ hτ)

private theorem dotProduct_self_nonneg_real {n : ℕ} (r : Fin n → ℝ) : 0 ≤ r ⬝ᵥ r :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (r i)

private theorem continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_sup'_finset {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    simp only [Finset.sup'_cons hne]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem pmf_sum_toReal_eq_one {q : ℕ} (μ : PMF (Fin q)) :
    ∑ i : Fin q, (μ i).toReal = 1 := by
  have htsum : ∑ i : Fin q, μ i = 1 := by simpa [tsum_fintype] using μ.tsum_coe
  have hreal := congrArg ENNReal.toReal htsum
  rwa [ENNReal.toReal_sum fun i _ ↦ μ.apply_ne_top i, ENNReal.toReal_one] at hreal

private theorem measurable_toMeasure_of_measurable_apply {α : Type*} [MeasurableSpace α]
    {q : ℕ} {rule : α → PMF (Fin q)} (h : ∀ i : Fin q, Measurable fun x ↦ rule x i) :
    Measurable fun x ↦ (rule x).toMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hs_fin : s.Finite := Set.toFinite s
  have heq : (fun x ↦ (rule x).toMeasure s) = fun x ↦ ∑ i ∈ hs_fin.toFinset, rule x i := by
    ext x
    calc (rule x).toMeasure s = (rule x).toMeasure ↑hs_fin.toFinset := by
          congr 1; exact hs_fin.coe_toFinset.symm
      _ = ∑ i ∈ hs_fin.toFinset, rule x i := PMF.toMeasure_apply_finset _ _
  rw [heq]
  exact Finset.measurable_sum hs_fin.toFinset fun i _ ↦ h i

private theorem measurable_of_measurableSet_fibers {α β : Type*} [MeasurableSpace α]
    [Finite β] {f : α → β} (hf : ∀ b : β, MeasurableSet {x | f x = b})
    (g : β → ℝ≥0∞) : Measurable fun x ↦ g (f x) := by
  classical
  have : Fintype β := Fintype.ofFinite β
  have heq : (fun x ↦ g (f x)) = fun x ↦ ∑ b : β, if f x = b then g b else 0 := by ext x; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun b _ ↦
    Measurable.ite (hf b) measurable_const measurable_const

private theorem sort_symm_le_iff {q : ℕ} (f : Fin q → ℝ) (i j : Fin q) :
    (Tuple.sort f).symm i ≤ (Tuple.sort f).symm j ↔ f i < f j ∨ (f i = f j ∧ i ≤ j) := by
  set π := Tuple.sort f
  have hmono : Monotone (f ∘ π) := Tuple.monotone_sort f
  have hstab := (Tuple.isStable_iff f π).mp (Tuple.isStable_sort f)
  refine ⟨fun hle ↦ ?_, ?_⟩
  · have hf_le : f i ≤ f j := by simpa [Function.comp_apply, π] using hmono hle
    rcases lt_or_eq_of_le hf_le with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, (hstab heq).mpr hle⟩
  · rintro (hlt | ⟨heq, hij⟩)
    · by_contra hnot
      have hf_ge : f j ≤ f i := by
        simpa [Function.comp_apply, π] using hmono (lt_of_not_ge hnot).le
      linarith
    · exact (hstab heq).mp hij

end ProbabilityAndOrderHelpers

namespace SketchProblem

variable {m n p q : ℕ} (P : SketchProblem m n p q)

/-! ### Convexity and Measurability of Sketch Objectives -/

/-- Each individual sketch objective `sketchObj i` is convex on `ℝ^n`. -/
theorem convexOn_sketchObj (i : Fin q) : ConvexOn ℝ Set.univ (P.sketchObj i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : Fin n → ℝ := a • x + b • y
  have hzx := P.sketchObj_convex_subgrad i z x
  have hzy := P.sketchObj_convex_subgrad i z y
  have hvec : a • (z - x) + b • (z - y) = 0 := by
    calc a • (z - x) + b • (z - y) = (a + b) • z - (a • x + b • y) := by module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hlin : a * (P.sketchGrad i z ⬝ᵥ (z - x)) + b * (P.sketchGrad i z ⬝ᵥ (z - y)) = 0 := by
    calc a * (P.sketchGrad i z ⬝ᵥ (z - x)) + b * (P.sketchGrad i z ⬝ᵥ (z - y))
        = P.sketchGrad i z ⬝ᵥ (a • (z - x) + b • (z - y)) := by
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      _ = 0 := by rw [hvec, dotProduct_zero]
  have hcomb : (a + b) * P.sketchObj i z - (a * P.sketchObj i x + b * P.sketchObj i y) ≤ 0 := by
    calc (a + b) * P.sketchObj i z - (a * P.sketchObj i x + b * P.sketchObj i y)
        = a * (P.sketchObj i z - P.sketchObj i x) +
            b * (P.sketchObj i z - P.sketchObj i y) := by ring
      _ ≤ a * (P.sketchGrad i z ⬝ᵥ (z - x)) + b * (P.sketchGrad i z ⬝ᵥ (z - y)) :=
          add_le_add (mul_le_mul_of_nonneg_left hzx ha) (mul_le_mul_of_nonneg_left hzy hb)
      _ = 0 := hlin
  rw [hab, one_mul] at hcomb
  simp only [smul_eq_mul]; linarith

/-- Borel measurability of the state-dependent expected objective under any measurable sketching
rule `rule : (Fin n → ℝ) → PMF (Fin q)`. -/
theorem measurable_expectedObj_of_measurable_rule {rule : (Fin n → ℝ) → PMF (Fin q)}
    (hrule : Measurable fun x ↦ (rule x).toMeasure) :
    Measurable fun x ↦ P.expectedObj (fun i ↦ (rule x i).toReal) x := by
  have heq : (fun x ↦ P.expectedObj (fun i ↦ (rule x i).toReal) x) =
      fun x ↦ ∑ i : Fin q, (rule x i).toReal * P.sketchObj i x :=
    funext fun x ↦ P.expectedObj_def _ x
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hprob : Measurable fun x ↦ (rule x i).toReal := by
    have h1 : (fun x ↦ rule x i) = fun x ↦ (rule x).toMeasure {i} := by
      ext x; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    exact ENNReal.measurable_toReal.comp
      (h1 ▸ (Measure.measurable_coe (measurableSet_singleton i)).comp hrule)
  exact hprob.mul (P.measurable_sketchObj i)

/-! ### Greedy Sketching (`GS`) -/

private theorem gsWinner_filter_nonempty (φ : Finset (Fin q)) (hφ : φ.Nonempty)
    (x : Fin n → ℝ) :
    (φ.filter fun i ↦ P.sketchObj i x = φ.sup' hφ (fun j ↦ P.sketchObj j x)).Nonempty := by
  obtain ⟨i, hi, hmax⟩ := φ.exists_mem_eq_sup' hφ (fun j ↦ P.sketchObj j x)
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, hmax.symm⟩⟩

/-- Canonical greedy argmax selector on a nonempty subset `φ ⊆ Fin q`, choosing the largest index
in `φ` attaining `max_{j ∈ φ} f_j(x)` (matching the stable tie-breaking order of `Tuple.sort`). -/
noncomputable def gsWinner (φ : Finset (Fin q)) (hφ : φ.Nonempty) (x : Fin n → ℝ) : Fin q :=
  (φ.filter fun i ↦ P.sketchObj i x = φ.sup' hφ (fun j ↦ P.sketchObj j x)).max'
    (P.gsWinner_filter_nonempty φ hφ x)

/-- The greedy winner `gsWinner φ hφ x` belongs to `φ`. -/
theorem gsWinner_mem (φ : Finset (Fin q)) (hφ : φ.Nonempty) (x : Fin n → ℝ) :
    P.gsWinner φ hφ x ∈ φ := by
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (P.gsWinner_filter_nonempty φ hφ x))).1

/-- Evaluating `sketchObj` at `gsWinner φ hφ x` equals `sup'_{i ∈ φ} f_i(x)`. -/
@[simp]
theorem sketchObj_gsWinner (φ : Finset (Fin q)) (hφ : φ.Nonempty) (x : Fin n → ℝ) :
    P.sketchObj (P.gsWinner φ hφ x) x = φ.sup' hφ (fun i ↦ P.sketchObj i x) := by
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (P.gsWinner_filter_nonempty φ hφ x))).2

/-- Every index `i ∈ φ` has `sketchObj i x ≤ sketchObj (gsWinner φ hφ x) x`. -/
theorem sketchObj_le_sketchObj_gsWinner (φ : Finset (Fin q)) (hφ : φ.Nonempty) (x : Fin n → ℝ)
    {i : Fin q} (hi : i ∈ φ) :
    P.sketchObj i x ≤ P.sketchObj (P.gsWinner φ hφ x) x := by
  rw [P.sketchObj_gsWinner φ hφ x]
  exact Finset.le_sup' (fun j ↦ P.sketchObj j x) hi

/-- Exact tie-broken argmax characterization of `gsWinner φ hφ x`. -/
theorem gsWinner_eq_iff (φ : Finset (Fin q)) (hφ : φ.Nonempty) (x : Fin n → ℝ) (i₀ : Fin q) :
    P.gsWinner φ hφ x = i₀ ↔
      i₀ ∈ φ ∧ ∀ j ∈ φ, P.sketchObj j x < P.sketchObj i₀ x ∨
        (P.sketchObj j x = P.sketchObj i₀ x ∧ j ≤ i₀) := by
  set S := φ.filter fun i ↦ P.sketchObj i x = φ.sup' hφ (fun j ↦ P.sketchObj j x)
  have hSne := P.gsWinner_filter_nonempty φ hφ x
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨P.gsWinner_mem φ hφ x, fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le (P.sketchObj_le_sketchObj_gsWinner φ hφ x hj) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Finset.le_max' S j
        (Finset.mem_filter.mpr ⟨hj, heq.trans (P.sketchObj_gsWinner φ hφ x)⟩)⟩
  · rintro ⟨hi₀, hall⟩
    have hsup_le : φ.sup' hφ (fun j ↦ P.sketchObj j x) ≤ P.sketchObj i₀ x :=
      Finset.sup'_le hφ _ fun j hj ↦ (hall j hj).elim le_of_lt fun h ↦ h.1.le
    have hsup_eq : P.sketchObj i₀ x = φ.sup' hφ (fun j ↦ P.sketchObj j x) :=
      le_antisymm (Finset.le_sup' (fun j ↦ P.sketchObj j x) hi₀) hsup_le
    apply le_antisymm
    · rcases Finset.mem_filter.mp (Finset.max'_mem S hSne) with ⟨hmφ, hm_eq⟩
      rcases hall (S.max' hSne) hmφ with hlt | ⟨_, hle⟩
      · linarith [hsup_eq]
      · exact hle
    · exact Finset.le_max' S i₀ (Finset.mem_filter.mpr ⟨hi₀, hsup_eq⟩)

private theorem gsWinner_eq_sort_iff (φ : Finset (Fin q)) (hφ : φ.Nonempty) (x : Fin n → ℝ)
    (r : Fin q) :
    P.gsWinner φ hφ x = Tuple.sort (fun i : Fin q ↦ P.sketchObj i x) r ↔
      Tuple.sort (fun i : Fin q ↦ P.sketchObj i x) r ∈ φ ∧
        ∀ j ∈ φ, (Tuple.sort (fun i : Fin q ↦ P.sketchObj i x)).symm j ≤ r := by
  set π := Tuple.sort (fun i : Fin q ↦ P.sketchObj i x)
  rw [P.gsWinner_eq_iff φ hφ x (π r)]
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  simpa [π] using (sort_symm_le_iff (fun i : Fin q ↦ P.sketchObj i x) j (π r)).symm

private theorem measurableSet_gsWinner_eq (φ : Finset (Fin q)) (hφ : φ.Nonempty) (i₀ : Fin q) :
    MeasurableSet {x : Fin n → ℝ | P.gsWinner φ hφ x = i₀} := by
  by_cases hi₀ : i₀ ∈ φ
  · have heq : {x : Fin n → ℝ | P.gsWinner φ hφ x = i₀} =
        ⋂ j ∈ φ, ({x | P.sketchObj j x < P.sketchObj i₀ x} ∪
          ({x | P.sketchObj j x = P.sketchObj i₀ x} ∩ {x | j ≤ i₀})) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
        P.gsWinner_eq_iff φ hφ x i₀, hi₀, true_and]
    rw [heq]
    refine Finset.measurableSet_biInter φ fun j _ ↦ ?_
    exact (isOpen_lt (P.continuous_sketchObj j) (P.continuous_sketchObj i₀)).measurableSet.union
      ((isClosed_eq (P.continuous_sketchObj j) (P.continuous_sketchObj i₀)).measurableSet.inter
        (MeasurableSet.const (j ≤ i₀)))
  · have hemp : {x : Fin n → ℝ | P.gsWinner φ hφ x = i₀} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hi₀ (h ▸ P.gsWinner_mem φ hφ x)
    rw [hemp]
    exact MeasurableSet.empty

/-- Uniform probability mass function over all `τ`-subsets `φ ∈ powersetCard τ univ` (`τ ≤ q`). -/
noncomputable def gsSubsetPMF (τ : ℕ) (hτ_le : τ ≤ q) :
    PMF {φ : Finset (Fin q) // φ ∈ (Finset.univ : Finset (Fin q)).powersetCard τ} :=
  PMF.ofFintype (fun _ ↦ (Nat.choose q τ : ℝ≥0∞)⁻¹) (by
    have hcard :
        Fintype.card {φ : Finset (Fin q) // φ ∈ (Finset.univ : Finset (Fin q)).powersetCard τ} =
          Nat.choose q τ := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hpos : (Nat.choose q τ : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hτ_le).ne'
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _))

/-- Greedy Sketching (`GS`) Markov rule with subset sample size `τ` (`1 ≤ τ ≤ q`), defined as the
pushforward of the uniform distribution over `{φ ⊆ Fin q | φ.card = τ}` along `gsWinner`. -/
noncomputable def gsRule (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) :
    PMF (Fin q) :=
  (gsSubsetPMF (q := q) τ hτ_le).map fun φ ↦
    P.gsWinner φ.1
      (Finset.card_pos.mp (hτ_pos.trans_eq (Finset.mem_powersetCard.mp φ.2).2.symm)) x

/-- Definitional unfolding of `gsRule`. -/
theorem gsRule_def (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    P.gsRule τ hτ_pos hτ_le = fun x ↦
      (gsSubsetPMF (q := q) τ hτ_le).map fun φ ↦
        P.gsWinner φ.1
          (Finset.card_pos.mp (hτ_pos.trans_eq (Finset.mem_powersetCard.mp φ.2).2.symm)) x := by
  rfl

/-- Exact probability mass assigned to index `i` by `gsRule`: proportional to the number of
`τ`-subsets `φ ⊆ Fin q` whose greedy winner at `x` is `i`. -/
theorem gsRule_apply (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) (i : Fin q) :
    P.gsRule τ hτ_pos hτ_le x i =
      (((Finset.univ : Finset (Fin q)).powersetCard τ).attach.filter
        (fun φ ↦ P.gsWinner φ.1
          (Finset.card_pos.mp (hτ_pos.trans_eq (Finset.mem_powersetCard.mp φ.2).2.symm))
          x = i)).card *
        (Nat.choose q τ : ℝ≥0∞)⁻¹ := by
  rw [gsRule, gsSubsetPMF, PMF.map_ofFintype, PMF.ofFintype_apply]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.univ_eq_attach]
  congr 2
  congr 1
  apply Finset.filter_congr_decidable

/-- Real-valued probability mass of `gsRule` at index `i`. -/
theorem gsRule_apply_toReal (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ)
    (i : Fin q) :
    (P.gsRule τ hτ_pos hτ_le x i).toReal =
      ((((Finset.univ : Finset (Fin q)).powersetCard τ).attach.filter
        (fun φ ↦ P.gsWinner φ.1
          (Finset.card_pos.mp (hτ_pos.trans_eq (Finset.mem_powersetCard.mp φ.2).2.symm))
          x = i)).card : ℝ) /
        (Nat.choose q τ : ℝ) := by
  rw [P.gsRule_apply τ hτ_pos hτ_le x i, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Borel measurability of the Greedy Sketching kernel `x ↦ (P.gsRule τ hτ_pos hτ_le x).toMeasure`,
enabling direct composition with `ssdTrajLaw` and `ssdmTrajLaw`. -/
theorem measurable_gsRule (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    Measurable fun x : Fin n → ℝ ↦ (P.gsRule τ hτ_pos hτ_le x).toMeasure := by
  refine measurable_toMeasure_of_measurable_apply fun i ↦ ?_
  have heq : (fun x ↦ P.gsRule τ hτ_pos hτ_le x i) = fun x ↦
      ∑ φ ∈ ((Finset.univ : Finset (Fin q)).powersetCard τ).attach,
        if P.gsWinner φ.1 (mem_powersetCard_nonempty hτ_pos φ.2) x = i then
          (Nat.choose q τ : ℝ≥0∞)⁻¹
        else 0 := by
    ext x
    rw [P.gsRule_apply τ hτ_pos hτ_le x i, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum _ fun φ _ ↦ measurable_of_measurableSet_fibers
    (P.measurableSet_gsWinner_eq φ.1 (mem_powersetCard_nonempty hτ_pos φ.2))
    (fun j ↦ if j = i then (Nat.choose q τ : ℝ≥0∞)⁻¹ else 0)

/-- Expectation identity for any observable `g : Fin q → ℝ` under `gsRule` as a uniform average
over all `τ`-subsets `φ ⊆ Fin q`. -/
theorem gsRule_sum_mul (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ)
    (g : Fin q → ℝ) :
    ∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le x i).toReal * g i =
      (Nat.choose q τ : ℝ)⁻¹ *
        ∑ φ ∈ ((Finset.univ : Finset (Fin q)).powersetCard τ).attach,
          g (P.gsWinner φ.1
            (Finset.card_pos.mp (hτ_pos.trans_eq (Finset.mem_powersetCard.mp φ.2).2.symm))
            x) := by
  simp only [P.gsRule_apply_toReal τ hτ_pos hτ_le x, div_eq_mul_inv]
  set S := ((Finset.univ : Finset (Fin q)).powersetCard τ).attach
  set w : {φ // φ ∈ (Finset.univ : Finset (Fin q)).powersetCard τ} → Fin q :=
    fun φ ↦ P.gsWinner φ.1 (mem_powersetCard_nonempty hτ_pos φ.2) x
  have hfib : ∑ i : Fin q, ((S.filter fun φ ↦ w φ = i).card : ℝ) * g i = ∑ φ ∈ S, g (w φ) := by
    calc ∑ i : Fin q, ((S.filter fun φ ↦ w φ = i).card : ℝ) * g i
        = ∑ i ∈ Finset.univ, ∑ φ ∈ S with w φ = i, g (w φ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]]
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ φ ∈ S, g (w φ) := Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  calc ∑ i : Fin q,
          (((S.filter fun φ ↦ w φ = i).card : ℝ) * (Nat.choose q τ : ℝ)⁻¹) * g i
      = (Nat.choose q τ : ℝ)⁻¹ * ∑ i : Fin q, ((S.filter fun φ ↦ w φ = i).card : ℝ) * g i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (Nat.choose q τ : ℝ)⁻¹ * ∑ φ ∈ S, g (w φ) := by rw [hfib]

/-- Greedy Sketching expected objective `f(x) = E_{i ~ gsRule}[f_i(x)]`. -/
noncomputable def gsObj (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) : ℝ :=
  P.expectedObj (fun i ↦ (P.gsRule τ hτ_pos hτ_le x i).toReal) x

/-- Definitional unfolding of `gsObj`. -/
theorem gsObj_def (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    P.gsObj τ hτ_pos hτ_le =
      fun x ↦ P.expectedObj (fun i ↦ (P.gsRule τ hτ_pos hτ_le x i).toReal) x := by rfl

/-- Pointwise expansion of `gsObj` as a weighted sum over `Fin q`. -/
@[simp]
theorem gsObj_apply (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) :
    P.gsObj τ hτ_pos hτ_le x =
      ∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le x i).toReal * P.sketchObj i x := by
  rw [gsObj, expectedObj_def]

/-- Representation of `gsObj` as the uniform average over `τ`-subsets `φ ⊆ Fin q` of
`max_{i ∈ φ} f_i(x)`. -/
theorem gsObj_eq_subset_avg (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) :
    P.gsObj τ hτ_pos hτ_le x =
      (Nat.choose q τ : ℝ)⁻¹ *
        ∑ φ ∈ ((Finset.univ : Finset (Fin q)).powersetCard τ).attach,
          φ.1.sup' (Finset.card_pos.mp (hτ_pos.trans_eq (Finset.mem_powersetCard.mp φ.2).2.symm))
            (fun i ↦ P.sketchObj i x) := by
  rw [gsObj_apply, P.gsRule_sum_mul τ hτ_pos hτ_le x]
  congr 1
  exact Finset.sum_congr rfl fun φ _ ↦
    P.sketchObj_gsWinner φ.1 (mem_powersetCard_nonempty hτ_pos φ.2) x

/-- Nonnegativity of `gsObj`. -/
theorem gsObj_nonneg (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) :
    0 ≤ P.gsObj τ hτ_pos hτ_le x := by
  rw [gsObj_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (P.sketchObj_nonneg i x)

/-- At any solution `A *ᵥ xStar = b`, `gsObj` vanishes. -/
theorem gsObj_eq_zero_of_sol (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) :
    P.gsObj τ hτ_pos hτ_le xStar = 0 := by
  simp [gsObj_apply, sketchObj_def, hxStar]

/-- Continuity of `gsObj` on `Fin n → ℝ`. -/
theorem continuous_gsObj (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    Continuous (P.gsObj τ hτ_pos hτ_le) := by
  have heq : P.gsObj τ hτ_pos hτ_le = fun x ↦
      (Nat.choose q τ : ℝ)⁻¹ *
        ∑ φ ∈ ((Finset.univ : Finset (Fin q)).powersetCard τ).attach,
          φ.1.sup' (mem_powersetCard_nonempty hτ_pos φ.2) (fun i ↦ P.sketchObj i x) :=
    funext (P.gsObj_eq_subset_avg τ hτ_pos hτ_le)
  rw [heq]
  refine continuous_const.mul (continuous_sum_finset _ fun φ _ ↦ ?_)
  exact continuous_sup'_finset (mem_powersetCard_nonempty hτ_pos φ.2)
    fun i _ ↦ P.continuous_sketchObj i

/-- Borel measurability of `gsObj` on `Fin n → ℝ`. -/
theorem measurable_gsObj (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    Measurable (P.gsObj τ hτ_pos hτ_le) :=
  (P.continuous_gsObj τ hτ_pos hτ_le).measurable

/-- **Variational maximum inequality for `gsRule`**:
For any states `x, y : Fin n → ℝ`, evaluating the sketch objectives at `y` under the `GS`
distribution selected at `x` never exceeds `gsObj` at `y`:
`∑ i, (gsRule τ ... x i).toReal * sketchObj i y ≤ gsObj τ ... y`. -/
theorem gsRule_variational_max (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x y : Fin n → ℝ) :
    ∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le x i).toReal * P.sketchObj i y ≤
      P.gsObj τ hτ_pos hτ_le y := by
  rw [P.gsRule_sum_mul τ hτ_pos hτ_le x (fun i ↦ P.sketchObj i y),
    P.gsObj_eq_subset_avg τ hτ_pos hτ_le y]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun φ _ ↦ ?_) (by positivity)
  exact Finset.le_sup' (fun i ↦ P.sketchObj i y)
    (P.gsWinner_mem φ.1 (mem_powersetCard_nonempty hτ_pos φ.2) x)

/-- **Convexity of the Greedy Sketching objective `gsObj`**:
Unlike general state-dependent sampling rules, `gsObj` is genuinely convex on all of `ℝ^n`. -/
theorem convexOn_gsObj (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    ConvexOn ℝ Set.univ (P.gsObj τ hτ_pos hτ_le) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : Fin n → ℝ := a • x + b • y
  simp only [smul_eq_mul]
  calc P.gsObj τ hτ_pos hτ_le z
      = ∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le z i).toReal * P.sketchObj i z :=
        P.gsObj_apply τ hτ_pos hτ_le z
    _ ≤ ∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le z i).toReal *
          (a * P.sketchObj i x + b * P.sketchObj i y) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        simpa only [smul_eq_mul] using
          (P.convexOn_sketchObj i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    _ = a * (∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le z i).toReal * P.sketchObj i x) +
          b * (∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le z i).toReal * P.sketchObj i y) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ a * P.gsObj τ hτ_pos hτ_le x + b * P.gsObj τ hτ_pos hτ_le y :=
        add_le_add (mul_le_mul_of_nonneg_left (P.gsRule_variational_max τ hτ_pos hτ_le z x) ha)
          (mul_le_mul_of_nonneg_left (P.gsRule_variational_max τ hτ_pos hτ_le z y) hb)

/-! ### Exact Order-Statistic / Hockey-Stick Characterization of `GS` -/

private theorem card_gsWinner_eq_sort (τ : ℕ) (hτ_pos : 1 ≤ τ)
    (x : Fin n → ℝ) (r : Fin q) :
    (((Finset.univ : Finset (Fin q)).powersetCard τ).attach.filter
      (fun φ ↦ P.gsWinner φ.1 (mem_powersetCard_nonempty hτ_pos φ.2) x =
        Tuple.sort (fun i ↦ P.sketchObj i x) r)).card =
      Nat.choose r.1 (τ - 1) := by
  classical
  set π := Tuple.sort (fun i ↦ P.sketchObj i x)
  have hcard₂ : ((Finset.Iio r).powersetCard (τ - 1)).card = Nat.choose r.1 (τ - 1) := by
    rw [Finset.card_powersetCard, Fin.card_Iio]
  rw [← hcard₂]
  refine Finset.card_bij (fun φ _ ↦ (φ.1.map π.symm.toEmbedding).erase r) ?_ ?_ ?_
  · intro φ hφ
    obtain ⟨hmem_r, hall_le⟩ :=
      (P.gsWinner_eq_sort_iff φ.1 (mem_powersetCard_nonempty hτ_pos φ.2) x r).mp
        (Finset.mem_filter.mp hφ).2
    have hr_map : r ∈ φ.1.map π.symm.toEmbedding := Finset.mem_map.mpr ⟨π r, hmem_r, by simp⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rcases Finset.mem_erase.mp hs with ⟨hne, hs_map⟩
      rcases Finset.mem_map.mp hs_map with ⟨j, hj, rfl⟩
      exact Finset.mem_Iio.mpr (lt_of_le_of_ne (hall_le j hj) hne)
    · rw [Finset.card_erase_of_mem hr_map, Finset.card_map, (Finset.mem_powersetCard.mp φ.2).2]
  · intro φ₁ hφ₁ φ₂ hφ₂ heq
    have hr₁ : r ∈ φ₁.1.map π.symm.toEmbedding :=
      Finset.mem_map.mpr ⟨π r, ((P.gsWinner_eq_sort_iff φ₁.1
        (mem_powersetCard_nonempty hτ_pos φ₁.2) x r).mp (Finset.mem_filter.mp hφ₁).2).1, by simp⟩
    have hr₂ : r ∈ φ₂.1.map π.symm.toEmbedding :=
      Finset.mem_map.mpr ⟨π r, ((P.gsWinner_eq_sort_iff φ₂.1
        (mem_powersetCard_nonempty hτ_pos φ₂.2) x r).mp (Finset.mem_filter.mp hφ₂).2).1, by simp⟩
    have hmap_eq : φ₁.1.map π.symm.toEmbedding = φ₂.1.map π.symm.toEmbedding := by
      rw [← Finset.insert_erase hr₁, ← Finset.insert_erase hr₂, heq]
    exact Subtype.ext (Finset.map_injective π.symm.toEmbedding hmap_eq)
  · intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hS_sub, hS_card⟩
    have hr_not_mem : r ∉ S := fun hrS ↦ (Finset.mem_Iio.mp (hS_sub hrS)).false
    let ψ : Finset (Fin q) := insert r S
    let φ₀ : Finset (Fin q) := ψ.map π.toEmbedding
    have hφ₀_mem : φ₀ ∈ (Finset.univ : Finset (Fin q)).powersetCard τ := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_map, Finset.card_insert_of_notMem hr_not_mem, hS_card]; omega
    have hmap_back : φ₀.map π.symm.toEmbedding = ψ := by ext s; simp [φ₀, ψ]
    refine ⟨⟨φ₀, hφ₀_mem⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
      rw [P.gsWinner_eq_sort_iff φ₀ (mem_powersetCard_nonempty hτ_pos hφ₀_mem) x r]
      refine ⟨Finset.mem_map.mpr ⟨r, Finset.mem_insert_self r S, rfl⟩, fun j hj ↦ ?_⟩
      rcases Finset.mem_map.mp hj with ⟨s, hs, rfl⟩
      change π.symm (π s) ≤ r
      rw [Equiv.symm_apply_apply]
      exact (Finset.mem_insert.mp hs).elim (fun h ↦ h.le)
        fun hsS ↦ (Finset.mem_Iio.mp (hS_sub hsS)).le
    · dsimp only; rw [hmap_back, Finset.erase_insert hr_not_mem]

/-- Exact probability mass of `gsRule` at the `r`-th sorted index `Tuple.sort f r`:
`((gsRule τ ... x) (π r)).toReal = r.choose (τ - 1) / q.choose τ`. -/
theorem gsRule_apply_sort_toReal (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ)
    (r : Fin q) :
    (P.gsRule τ hτ_pos hτ_le x (Tuple.sort (fun i ↦ P.sketchObj i x) r)).toReal =
      (Nat.choose r.1 (τ - 1) : ℝ) / (Nat.choose q τ : ℝ) := by
  rw [P.gsRule_apply_toReal τ hτ_pos hτ_le x, P.card_gsWinner_eq_sort τ hτ_pos x r]

/-- **Order-statistic hockey-stick formula for `gsObj`**:
Sorting `[f_0(x), ..., f_{q-1}(x)]` in nondecreasing order via `π = Tuple.sort`, `gsObj` equals
`(q.choose τ)⁻¹ * ∑_{j=0}^{q-τ} (τ - 1 + j).choose (τ - 1) * f_{π(τ - 1 + j)}(x)`. -/
theorem gsObj_eq_sorted_sum (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) :
    let π := Tuple.sort (fun i : Fin q ↦ P.sketchObj i x)
    P.gsObj τ hτ_pos hτ_le x =
      (Nat.choose q τ : ℝ)⁻¹ *
        ∑ j : Fin (q - τ + 1),
          (Nat.choose (τ - 1 + j.1) (τ - 1) : ℝ) *
            P.sketchObj (π ⟨τ - 1 + j.1, by omega⟩) x := by
  intro π
  rw [gsObj_apply, ← Equiv.sum_comp π]
  have hrew : ∀ r : Fin q,
      (P.gsRule τ hτ_pos hτ_le x (π r)).toReal =
        (Nat.choose r.1 (τ - 1) : ℝ) * (Nat.choose q τ : ℝ)⁻¹ := fun r ↦ by
    rw [P.gsRule_apply_sort_toReal τ hτ_pos hτ_le x r, div_eq_mul_inv]
  simp only [hrew]
  have hsplit : ∑ r : Fin q,
        ((Nat.choose r.1 (τ - 1) : ℝ) * (Nat.choose q τ : ℝ)⁻¹) * P.sketchObj (π r) x =
      (Nat.choose q τ : ℝ)⁻¹ *
        ∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ τ - 1 ≤ r.1),
          (Nat.choose r.1 (τ - 1) : ℝ) * P.sketchObj (π r) x := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : r.1 < τ - 1)]
  rw [hsplit]
  congr 1; symm
  refine Finset.sum_bij (fun (j : Fin (q - τ + 1)) _ ↦ (⟨τ - 1 + j.1, by omega⟩ : Fin q))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun j₁ _ j₂ _ h ↦ by have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega))
    (fun r hr ↦ ⟨⟨r.1 - (τ - 1), by have := (Finset.mem_filter.mp hr).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

/-- Order-statistic representation of `gsObj` in terms of the sketch Gram norms
`‖x - x*‖_{Z_{π(τ - 1 + j)}}^2` for any solution `A *ᵥ xStar = b`. -/
theorem gsObj_eq_sorted_normSq_Z (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    let π := Tuple.sort (fun i : Fin q ↦ P.sketchObj i x)
    P.gsObj τ hτ_pos hτ_le x =
      (2 * (Nat.choose q τ : ℝ))⁻¹ *
        ∑ j : Fin (q - τ + 1),
          (Nat.choose (τ - 1 + j.1) (τ - 1) : ℝ) *
            matNormSq (P.sketchZ (π ⟨τ - 1 + j.1, by omega⟩)) (x - xStar) := by
  intro π
  rw [P.gsObj_eq_sorted_sum τ hτ_pos hτ_le x, _root_.mul_inv_rev, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [P.sketchObj_eq_normSq_Z (π ⟨τ - 1 + j.1, by omega⟩) hxStar x]
  ring

/-! ### Special Cases `τ = 1` (Uniform) and `τ = q` (Maximum Distance) -/

/-- When `τ = 1`, `gsRule` assigns uniform probability `q⁻¹` to every sketch index `i : Fin q`. -/
theorem gsRule_one_apply_toReal (hq : 1 ≤ q) (x : Fin n → ℝ) (i : Fin q) :
    (P.gsRule 1 le_rfl hq x i).toReal = (q : ℝ)⁻¹ := by
  set π := Tuple.sort (fun j : Fin q ↦ P.sketchObj j x)
  have hi : i = π (π.symm i) := (Equiv.apply_symm_apply π i).symm
  rw [hi, P.gsRule_apply_sort_toReal 1 le_rfl hq x (π.symm i)]
  simp [Nat.choose_zero_right, Nat.choose_one_right, one_div]

/-- When `τ = 1`, `gsRule` in `ℝ≥0∞` equals `(q : ℝ≥0∞)⁻¹` on every index `i : Fin q`. -/
theorem gsRule_one_apply (hq : 1 ≤ q) (x : Fin n → ℝ) (i : Fin q) :
    P.gsRule 1 le_rfl hq x i = (q : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.ofReal_toReal ((P.gsRule 1 le_rfl hq x).apply_ne_top i),
    P.gsRule_one_apply_toReal hq x i, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hq),
    ENNReal.ofReal_natCast]

/-- Special case `τ = 1` (uniform sketching rule): `gsObj 1` is the arithmetic mean of all `q`
sketch objectives. -/
theorem gsObj_one (hq : 1 ≤ q) (x : Fin n → ℝ) :
    P.gsObj 1 le_rfl hq x = (q : ℝ)⁻¹ * ∑ i : Fin q, P.sketchObj i x := by
  rw [gsObj_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [P.gsRule_one_apply_toReal hq x i]

/-- Special case `τ = q` (maximum-distance sketching rule): `gsObj q` equals
`max_{i ∈ Fin q} f_i(x)`. -/
theorem gsObj_self (hq : 1 ≤ q) (x : Fin n → ℝ) :
    P.gsObj q hq le_rfl x =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq))
        (fun i ↦ P.sketchObj i x) := by
  rw [P.gsObj_eq_subset_avg q hq le_rfl x]
  have hpow : (Finset.univ : Finset (Fin q)).powersetCard q = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin q))
  have hatt : ((Finset.univ : Finset (Fin q)).powersetCard q).attach =
      {⟨Finset.univ, by rw [hpow]; exact Finset.mem_singleton_self _⟩} := by
    ext ⟨φ, hφ⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp (hpow ▸ hφ)
  simp [hatt]

/-- Upper bound `gsObj τ ... x ≤ max_{i ∈ Fin q} f_i(x)` for every `1 ≤ τ ≤ q`. -/
theorem gsObj_le_sup (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) :
    P.gsObj τ hτ_pos hτ_le x ≤
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hτ_pos.trans hτ_le)))
        (fun i ↦ P.sketchObj i x) := by
  set M := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hτ_pos.trans hτ_le)))
    (fun i ↦ P.sketchObj i x)
  calc P.gsObj τ hτ_pos hτ_le x
      = ∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le x i).toReal * P.sketchObj i x :=
        P.gsObj_apply τ hτ_pos hτ_le x
    _ ≤ ∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le x i).toReal * M :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ P.sketchObj j x) (Finset.mem_univ i)) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

/-! ### Greedy Capped Sketching (`GCS`) -/

/-- Threshold `θ * gsObj τ₁ x + (1 - θ) * gsObj τ₂ x` defining the active index set of Greedy
Capped Sketching. -/
noncomputable def gcsThreshold (θ : ℝ) (τ₁ τ₂ : ℕ)
    (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ) : ℝ :=
  θ * P.gsObj τ₁ hτ₁_pos hτ₁_le x + (1 - θ) * P.gsObj τ₂ hτ₂_pos hτ₂_le x

/-- Definitional unfolding of `gcsThreshold`. -/
theorem gcsThreshold_def (θ : ℝ) (τ₁ τ₂ : ℕ)
    (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) :
    P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le =
      fun x ↦ θ * P.gsObj τ₁ hτ₁_pos hτ₁_le x + (1 - θ) * P.gsObj τ₂ hτ₂_pos hτ₂_le x := by rfl

/-- Pointwise evaluation formula for `gcsThreshold`. -/
@[simp]
theorem gcsThreshold_apply (θ : ℝ) (τ₁ τ₂ : ℕ)
    (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ) :
    P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x =
      θ * P.gsObj τ₁ hτ₁_pos hτ₁_le x + (1 - θ) * P.gsObj τ₂ hτ₂_pos hτ₂_le x := by rfl

/-- Continuity of `gcsThreshold` on `Fin n → ℝ`. -/
theorem continuous_gcsThreshold (θ : ℝ) (τ₁ τ₂ : ℕ)
    (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) :
    Continuous (P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le) := by
  rw [gcsThreshold_def]
  exact (continuous_const.mul (P.continuous_gsObj τ₁ hτ₁_pos hτ₁_le)).add
    (continuous_const.mul (P.continuous_gsObj τ₂ hτ₂_pos hτ₂_le))

/-- Active index set `W(x) = {i : Fin q | gcsThreshold ... x ≤ f_i(x)}` of Greedy Capped
Sketching. -/
noncomputable def gcsSet (θ : ℝ) (τ₁ τ₂ : ℕ)
    (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun i ↦
    P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x ≤ P.sketchObj i x

/-- Membership characterization of `gcsSet`. -/
@[simp]
theorem mem_gcsSet_iff (θ : ℝ) (τ₁ τ₂ : ℕ)
    (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ) (i : Fin q) :
    i ∈ P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x ↔
      P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x ≤ P.sketchObj i x := by
  rw [gcsSet]; simp

/-- For `0 ≤ θ ≤ 1`, `gcsThreshold` never exceeds `max_{i ∈ Fin q} f_i(x)`. -/
theorem gcsThreshold_le_sup {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ) :
    P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x ≤
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hτ₁_pos.trans hτ₁_le)))
        (fun i ↦ P.sketchObj i x) := by
  rw [gcsThreshold_apply]
  set M := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hτ₁_pos.trans hτ₁_le)))
    (fun i ↦ P.sketchObj i x)
  calc θ * P.gsObj τ₁ hτ₁_pos hτ₁_le x + (1 - θ) * P.gsObj τ₂ hτ₂_pos hτ₂_le x
      ≤ θ * M + (1 - θ) * M := add_le_add
          (mul_le_mul_of_nonneg_left (P.gsObj_le_sup τ₁ hτ₁_pos hτ₁_le x) hθ₀)
          (mul_le_mul_of_nonneg_left (P.gsObj_le_sup τ₂ hτ₂_pos hτ₂_le x) (sub_nonneg.mpr hθ₁))
    _ = M := by ring

/-- Nonemptiness of the Greedy Capped Sketching active set `gcsSet` when `0 ≤ θ ≤ 1` (witnessed
by the global maximizer of `f_i(x)`). -/
theorem gcsSet_nonempty {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ) :
    (P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x).Nonempty := by
  have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hτ₁_pos.trans hτ₁_le))
  refine ⟨P.gsWinner Finset.univ hne x, ?_⟩
  rw [P.mem_gcsSet_iff, P.sketchObj_gsWinner Finset.univ hne x]
  exact P.gcsThreshold_le_sup hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x

/-- Canonical uniform Greedy Capped Sketching rule assigning equal mass `(|W(x)|)⁻¹` to each
index in `W(x) = gcsSet ... x`. -/
noncomputable def gcsUniformRule (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ) : PMF (Fin q) := by
  classical
  let W := P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x
  exact PMF.ofFinset (fun i ↦ if i ∈ W then (W.card : ℝ≥0∞)⁻¹ else 0) W
    (by
      have hne : W.Nonempty := P.gcsSet_nonempty hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x
      have hcard_ne : (W.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hni ↦ (hni hi).elim]
      simp [Finset.sum_const, ENNReal.mul_inv_cancel hcard_ne (ENNReal.natCast_ne_top _)])
    (fun i hi ↦ ite_eq_right_iff.mpr fun him ↦ (hi him).elim)

/-- Pointwise evaluation of `gcsUniformRule`. -/
@[simp]
theorem gcsUniformRule_apply (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ) (i : Fin q) :
    P.gcsUniformRule θ hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x i =
      if i ∈ P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x then
        ((P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x).card : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  simp [gcsUniformRule]

/-- `gcsUniformRule` assigns zero probability to every index outside `gcsSet`. -/
theorem gcsUniformRule_apply_of_notMem (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ) {i : Fin q}
    (hi : i ∉ P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x) :
    P.gcsUniformRule θ hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x i = 0 := by
  simp [hi]

/-- Borel measurability of the canonical uniform Greedy Capped Sketching kernel
`x ↦ (P.gcsUniformRule ... x).toMeasure`. -/
theorem measurable_gcsUniformRule (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) :
    Measurable fun x : Fin n → ℝ ↦
      (P.gcsUniformRule θ hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x).toMeasure := by
  classical
  refine measurable_toMeasure_of_measurable_apply fun i ↦ ?_
  have hfib : ∀ S : Finset (Fin q),
      MeasurableSet {x : Fin n → ℝ |
        P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x = S} := fun S ↦ by
    have heq : {x : Fin n → ℝ |
          P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x = S} =
        ⋂ j : Fin q, if j ∈ S then
          {x | P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x ≤ P.sketchObj j x}
        else
          {x | P.sketchObj j x < P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x} := by
      ext x
      simp only [Finset.ext_iff, P.mem_gcsSet_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun j ↦ ?_
      split_ifs with hj <;> simp [hj, not_le]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact (isClosed_le
        (P.continuous_gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le)
        (P.continuous_sketchObj j)).measurableSet
    · exact (isOpen_lt (P.continuous_sketchObj j)
        (P.continuous_gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le)).measurableSet
  have hmeas := measurable_of_measurableSet_fibers hfib
    (fun S : Finset (Fin q) ↦ if i ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0)
  simpa only [P.gcsUniformRule_apply] using hmeas

/-- Active-set expectation formula for any probability mass function `μ : PMF (Fin q)` supported
on `gcsSet`: `expectedObj (fun i ↦ (μ i).toReal) x = ∑ i ∈ gcsSet ... x, (μ i).toReal * f_i(x)`. -/
theorem expectedObj_eq_sum_gcsSet (θ : ℝ) (τ₁ τ₂ : ℕ)
    (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ)
    {μ : PMF (Fin q)}
    (hsupp : ∀ i : Fin q, i ∉ P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x → μ i = 0) :
    P.expectedObj (fun i ↦ (μ i).toReal) x =
      ∑ i ∈ P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x,
        (μ i).toReal * P.sketchObj i x := by
  rw [expectedObj_def]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hsupp i hi]

/-- Every probability rule `μ : PMF (Fin q)` supported on `gcsSet` dominates `gcsThreshold` in
expectation: `gcsThreshold ... x ≤ expectedObj (fun i ↦ (μ i).toReal) x`. -/
theorem gcsThreshold_le_expectedObj (θ : ℝ) (τ₁ τ₂ : ℕ)
    (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q) (x : Fin n → ℝ)
    {μ : PMF (Fin q)}
    (hsupp : ∀ i : Fin q, i ∉ P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x → μ i = 0) :
    P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x ≤
      P.expectedObj (fun i ↦ (μ i).toReal) x := by
  set W := P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x
  set T := P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x
  have h1 : ∑ i : Fin q, (μ i).toReal * T ≤ ∑ i : Fin q, (μ i).toReal * P.sketchObj i x := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ W
    · exact mul_le_mul_of_nonneg_left ((P.mem_gcsSet_iff _ _ _ _ _ _ _ x i).mp hi)
        ENNReal.toReal_nonneg
    · simp [hsupp i hi]
  rwa [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul, ← expectedObj_def] at h1

/-! ### Spectral Sandwich Bounds for `GS` and `GCS` -/

/-- Number `s_k` of vanishing sketch objectives in `[f_0(x), ..., f_{q-1}(x)]`. -/
noncomputable def zeroSketchCount (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin q ↦ P.sketchObj i x = 0).card

/-- Definitional unfolding of `zeroSketchCount`. -/
theorem zeroSketchCount_def (x : Fin n → ℝ) :
    P.zeroSketchCount x = by
      classical
      exact (Finset.univ.filter fun i : Fin q ↦ P.sketchObj i x = 0).card := by rfl

/-- `zeroSketchCount x` never exceeds the dictionary size `q`. -/
theorem zeroSketchCount_le_q (x : Fin n → ℝ) : P.zeroSketchCount x ≤ q := by
  classical
  rw [zeroSketchCount_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)

/-- Effective sketch denominator `qBar τ x = max (q - zeroSketchCount x) (q - τ + 1)`. -/
noncomputable def qBar (τ : ℕ) (x : Fin n → ℝ) : ℕ :=
  max (q - P.zeroSketchCount x) (q - τ + 1)

/-- Definitional unfolding of `qBar`. -/
theorem qBar_def (τ : ℕ) (x : Fin n → ℝ) :
    P.qBar τ x = max (q - P.zeroSketchCount x) (q - τ + 1) := by rfl

/-- `qBar τ x` is strictly positive for every `τ` and every `x` (including optimal solutions
`A x* = b` where `zeroSketchCount x* = q`, since `q - τ + 1 ≥ 1`). -/
theorem qBar_pos (τ : ℕ) (x : Fin n → ℝ) : 0 < P.qBar τ x := by
  rw [qBar_def]; omega

/-- When `1 ≤ τ ≤ q`, `qBar τ x ≤ q`. -/
theorem qBar_le_q {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) :
    P.qBar τ x ≤ q := by
  have hz := P.zeroSketchCount_le_q x
  rw [qBar_def]; omega

/-- State-independent lower bound `minPosEigenvalue P.totalT / q ≤
minPosEigenvalue P.totalT / P.qBar τ x` for `1 ≤ τ ≤ q`. -/
theorem div_q_le_div_qBar {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) :
    minPosEigenvalue P.totalT / (q : ℝ) ≤ minPosEigenvalue P.totalT / (P.qBar τ x : ℝ) :=
  div_le_div_of_nonneg_left minPosEigenvalue_nonneg (Nat.cast_pos.mpr (P.qBar_pos τ x))
    (Nat.cast_le.mpr (P.qBar_le_q hτ_pos hτ_le x))

private theorem sorted_sketchObj_eq_zero_of_lt_zeroSketchCount (x : Fin n → ℝ) (r : Fin q)
    (hr : r.1 < P.zeroSketchCount x) :
    P.sketchObj (Tuple.sort (fun i : Fin q ↦ P.sketchObj i x) r) x = 0 := by
  classical
  set f := fun i : Fin q ↦ P.sketchObj i x
  set π := Tuple.sort f
  have hmono : Monotone (f ∘ π) := Tuple.monotone_sort f
  by_contra hne
  have hpos : 0 < f (π r) := lt_of_le_of_ne (P.sketchObj_nonneg (π r) x) (Ne.symm hne)
  have hcard_eq : (Finset.univ.filter fun u : Fin q ↦ f (π u) = 0).card = P.zeroSketchCount x := by
    rw [zeroSketchCount_def]
    exact Finset.card_bij (fun u _ ↦ π u)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun i hi ↦ ⟨π.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [π] using (Finset.mem_filter.mp hi).2⟩, Equiv.apply_symm_apply π i⟩)
  have hsub : (Finset.univ.filter fun u : Fin q ↦ f (π u) = 0) ⊆ Finset.Iio r := fun u hu ↦ by
    rw [Finset.mem_Iio]
    by_contra hnot
    have hle : f (π r) ≤ f (π u) := hmono (le_of_not_gt hnot)
    linarith [(Finset.mem_filter.mp hu).2]
  have hle_card : (Finset.univ.filter fun u : Fin q ↦ f (π u) = 0).card ≤ r.1 :=
    (Finset.card_le_card hsub).trans_eq (Fin.card_Iio r)
  omega

private theorem sum_all_div_qBar_le_tail_avg (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q)
    (x : Fin n → ℝ) :
    let π := Tuple.sort (fun i : Fin q ↦ P.sketchObj i x)
    (∑ i : Fin q, 2 * P.sketchObj i x) / (P.qBar τ x : ℝ) ≤
      (∑ j : Fin (q - τ + 1), 2 * P.sketchObj (π ⟨τ - 1 + j.1, by omega⟩) x) /
        (q - τ + 1 : ℕ) := by
  classical
  intro π
  set s := P.zeroSketchCount x
  set g : Fin q → ℝ := fun r ↦ 2 * P.sketchObj (π r) x
  have hg_mono : Monotone g := fun r₁ r₂ hle ↦
    mul_le_mul_of_nonneg_left (Tuple.monotone_sort (fun i ↦ P.sketchObj i x) hle) (by norm_num)
  have hg_zero : ∀ r : Fin q, r.1 < s → g r = 0 := fun r hr ↦ by
    dsimp only [g, π]
    rw [P.sorted_sketchObj_eq_zero_of_lt_zeroSketchCount x r hr, mul_zero]
  have hsum_perm : ∑ i : Fin q, 2 * P.sketchObj i x = ∑ r : Fin q, g r :=
    (Equiv.sum_comp π (fun i ↦ 2 * P.sketchObj i x)).symm
  set B : Finset (Fin q) := Finset.univ.filter fun r : Fin q ↦ τ - 1 ≤ r.1
  have hB_sum : ∑ j : Fin (q - τ + 1), g ⟨τ - 1 + j.1, by omega⟩ = ∑ r ∈ B, g r :=
    Finset.sum_bij (fun (j : Fin (q - τ + 1)) _ ↦ (⟨τ - 1 + j.1, by omega⟩ : Fin q))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun j₁ _ j₂ _ h ↦ by have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega))
      (fun r hr ↦ ⟨⟨r.1 - (τ - 1), by have := (Finset.mem_filter.mp hr).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  have hB_card : B.card = q - τ + 1 := by
    have hbij : (Finset.univ : Finset (Fin (q - τ + 1))).card = B.card :=
      Finset.card_bij (fun (j : Fin (q - τ + 1)) _ ↦ (⟨τ - 1 + j.1, by omega⟩ : Fin q))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun j₁ _ j₂ _ h ↦ by have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega))
        (fun r hr ↦ ⟨⟨r.1 - (τ - 1), by have := (Finset.mem_filter.mp hr).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
    simpa using hbij.symm
  rw [hsum_perm, hB_sum]
  by_cases hs : τ - 1 ≤ s
  · have hqBar : P.qBar τ x = q - τ + 1 := by rw [qBar_def]; dsimp only [s] at hs ⊢; omega
    have hall_eq : ∑ r : Fin q, g r = ∑ r ∈ B, g r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · rfl
      · exact hg_zero r (by omega)
    rw [hqBar, hall_eq]
  · have hs_lt : s < τ - 1 := by omega
    have hqBar : P.qBar τ x = q - s := by rw [qBar_def]; dsimp only [s] at hs_lt ⊢; omega
    set A : Finset (Fin q) := Finset.univ.filter fun r : Fin q ↦ s ≤ r.1 ∧ r.1 < τ - 1
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ hA hB ↦ by omega
    have hAB_sum : ∑ r : Fin q, g r = ∑ r ∈ A, g r + ∑ r ∈ B, g r := by
      rw [← Finset.sum_union hdisj]; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ hg_zero r ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hr; omega
    have hA_card : A.card = (τ - 1) - s := by
      have hbij : (Finset.univ : Finset (Fin ((τ - 1) - s))).card = A.card :=
        Finset.card_bij (fun (j : Fin ((τ - 1) - s)) _ ↦ (⟨s + j.1, by omega⟩ : Fin q))
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun j₁ _ j₂ _ h ↦ by
            have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega))
          (fun r hr ↦ ⟨⟨r.1 - s, by have := (Finset.mem_filter.mp hr).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
      simpa using hbij.symm
    have hcross : (B.card : ℝ) * (∑ u ∈ A, g u) ≤ (A.card : ℝ) * (∑ v ∈ B, g v) := by
      calc (B.card : ℝ) * (∑ u ∈ A, g u)
          = ∑ _v ∈ B, ∑ u ∈ A, g u := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ B, ∑ _u ∈ A, g v := Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun u hu ↦
            hg_mono (Fin.le_def.mpr (by
              have := (Finset.mem_filter.mp hu).2.2; have := (Finset.mem_filter.mp hv).2; omega))
        _ = (A.card : ℝ) * (∑ v ∈ B, g v) := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hK_pos : (0 : ℝ) < (q - τ + 1 : ℕ) := by exact_mod_cast (show 0 < q - τ + 1 by omega)
    have hM_pos : (0 : ℝ) < (q - s : ℕ) := by exact_mod_cast (show 0 < q - s by omega)
    rw [hqBar, div_le_div_iff₀ hM_pos hK_pos, hAB_sum]
    have hcards : (A.card : ℝ) + (B.card : ℝ) = ((q - s : ℕ) : ℝ) := by
      rw [hA_card, hB_card]; exact_mod_cast (show (τ - 1 - s) + (q - τ + 1) = q - s by omega)
    have hB_real : ((q - τ + 1 : ℕ) : ℝ) = (B.card : ℝ) := by rw [hB_card]
    rw [hB_real, ← hcards]; linarith

/-- **Greedy Sketching spectral sandwich on `range(totalT)`**:
For any solution `A *ᵥ xStar = b` and any `x` with `r = errTransform x xStar ∈ range(totalT)`,
`(minPosEigenvalue P.totalT / qBar τ x) * (r ⬝ᵥ r) ≤ 2 * gsObj τ ... x` and
`2 * gsObj τ ... x ≤ min globalMu2 (τ * maxEigenvalueReal P.totalT / q) * (r ⬝ᵥ r)`. -/
theorem gsObj_spectral_bounds_of_mem_range (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {x : Fin n → ℝ}
    (hr_range : P.errTransform x xStar ∈ LinearMap.range P.totalT.mulVecLin) :
    let r := P.errTransform x xStar
    (minPosEigenvalue P.totalT / (P.qBar τ x : ℝ)) * (r ⬝ᵥ r) ≤
      2 * P.gsObj τ hτ_pos hτ_le x ∧
    2 * P.gsObj τ hτ_pos hτ_le x ≤
      min P.globalMu2 ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ)) * (r ⬝ᵥ r) := by
  classical
  intro r
  set π := Tuple.sort (fun i : Fin q ↦ P.sketchObj i x)
  have hq_pos : 0 < q := hτ_pos.trans hτ_le
  have hchoose_pos : (0 : ℝ) < (Nat.choose q τ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hτ_le)
  have htwo_gs : 2 * P.gsObj τ hτ_pos hτ_le x =
      (Nat.choose q τ : ℝ)⁻¹ *
        ∑ j : Fin (q - τ + 1),
          (Nat.choose (τ - 1 + j.1) (τ - 1) : ℝ) *
            (2 * P.sketchObj (π ⟨τ - 1 + j.1, by omega⟩) x) := by
    rw [P.gsObj_eq_sorted_sum τ hτ_pos hτ_le x, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_totalT : ∑ i : Fin q, 2 * P.sketchObj i x = r ⬝ᵥ (P.totalT *ᵥ r) := by
    calc ∑ i : Fin q, 2 * P.sketchObj i x
        = ∑ i : Fin q, r ⬝ᵥ (P.sketchT i *ᵥ r) := Finset.sum_congr rfl fun i _ ↦ by
          rw [P.sketchObj_eq_normSq_T i hxStar x, matNormSq_def]; ring
      _ = r ⬝ᵥ (P.totalT *ᵥ r) := by rw [totalT_def, Matrix.sum_mulVec, dotProduct_sum]
  refine ⟨?_, ?_⟩
  · let a : Fin (q - τ + 1) → ℝ := fun j ↦ (Nat.choose (τ - 1 + j.1) (τ - 1) : ℝ)
    let y : Fin (q - τ + 1) → ℝ := fun j ↦ 2 * P.sketchObj (π ⟨τ - 1 + j.1, by omega⟩) x
    have ha_mono : Monotone a := fun j₁ j₂ hle ↦
      Nat.cast_le.mpr (Nat.choose_le_choose (τ - 1) (by have : j₁.1 ≤ j₂.1 := hle; omega))
    have hy_mono : Monotone y := fun j₁ j₂ hle ↦
      mul_le_mul_of_nonneg_left (Tuple.monotone_sort (fun i ↦ P.sketchObj i x)
        (Fin.le_def.mpr (by have : j₁.1 ≤ j₂.1 := hle; dsimp; omega))) (by norm_num)
    have hcheb := skmSeqWeightedSum (N := q - τ + 1) (by omega) ha_mono hy_mono
    rw [hockey_stick_choose_fin_real hτ_pos hτ_le] at hcheb
    have hstep1 : (∑ j : Fin (q - τ + 1), y j) / ((q - τ + 1 : ℕ) : ℝ) ≤
        2 * P.gsObj τ hτ_pos hτ_le x := by
      rw [htwo_gs]
      have hmul := mul_le_mul_of_nonneg_left hcheb (inv_nonneg.mpr hchoose_pos.le)
      have hcancel : (Nat.choose q τ : ℝ)⁻¹ *
          ((Nat.choose q τ : ℝ) / ((q - τ + 1 : ℕ) : ℝ) * ∑ j : Fin (q - τ + 1), y j) =
          (∑ j : Fin (q - τ + 1), y j) / ((q - τ + 1 : ℕ) : ℝ) := by
        field_simp [hchoose_pos.ne']
      linarith
    have hcf := minPosEigenvalue_mul_dotProduct_le_of_range P.posSemidef_totalT hr_range
    have hqBar_pos : (0 : ℝ) < (P.qBar τ x : ℝ) := Nat.cast_pos.mpr (P.qBar_pos τ x)
    have hstep3 : (minPosEigenvalue P.totalT / (P.qBar τ x : ℝ)) * (r ⬝ᵥ r) ≤
        (∑ i : Fin q, 2 * P.sketchObj i x) / (P.qBar τ x : ℝ) := by
      rw [hsum_totalT, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hcf hqBar_pos.le
    exact hstep3.trans ((P.sum_all_div_qBar_le_tail_avg τ hτ_pos hτ_le x).trans hstep1)
  · have hr_nonneg : 0 ≤ r ⬝ᵥ r := dotProduct_self_nonneg_real r
    rw [min_mul_of_nonneg _ _ hr_nonneg]
    refine le_min ?_ ?_
    · calc 2 * P.gsObj τ hτ_pos hτ_le x
          = ∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le x i).toReal * (2 * P.sketchObj i x) := by
            rw [gsObj_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ i : Fin q, (P.gsRule τ hτ_pos hτ_le x i).toReal * (P.globalMu2 * (r ⬝ᵥ r)) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have h1 : 2 * P.sketchObj i x = r ⬝ᵥ (P.sketchT i *ᵥ r) := by
              rw [P.sketchObj_eq_normSq_T i hxStar x, matNormSq_def]; ring
            rw [h1]
            exact (dotProduct_le_maxEigenvalueReal_mul (P.posSemidef_sketchT i).isHermitian r).trans
              (mul_le_mul_of_nonneg_right (P.mu2Of_le_globalMu2 i) hr_nonneg)
        _ = P.globalMu2 * (r ⬝ᵥ r) := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    · have habs : (Nat.choose q τ : ℝ)⁻¹ * (Nat.choose (q - 1) (τ - 1) : ℝ) =
          (τ : ℝ) / (q : ℝ) := by
        have hnat : q * Nat.choose (q - 1) (τ - 1) = Nat.choose q τ * τ := by
          have h1 := Nat.add_one_mul_choose_eq (q - 1) (τ - 1)
          rwa [show q - 1 + 1 = q by omega, show τ - 1 + 1 = τ by omega] at h1
        have hreal : (q : ℝ) * (Nat.choose (q - 1) (τ - 1) : ℝ) =
            (Nat.choose q τ : ℝ) * (τ : ℝ) := by exact_mod_cast hnat
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        field_simp [hchoose_pos.ne', hq_ne]; linarith
      have htail_le_all :
          ∑ j : Fin (q - τ + 1), 2 * P.sketchObj (π ⟨τ - 1 + j.1, by omega⟩) x ≤
            ∑ i : Fin q, 2 * P.sketchObj i x := by
        rw [← Equiv.sum_comp π (fun i ↦ 2 * P.sketchObj i x)]
        have hbij : ∑ j : Fin (q - τ + 1), 2 * P.sketchObj (π ⟨τ - 1 + j.1, by omega⟩) x =
            ∑ u ∈ Finset.univ.filter (fun u : Fin q ↦ τ - 1 ≤ u.1),
              2 * P.sketchObj (π u) x :=
          Finset.sum_bij (fun (j : Fin (q - τ + 1)) _ ↦ (⟨τ - 1 + j.1, by omega⟩ : Fin q))
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun j₁ _ j₂ _ h ↦ by
              have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega))
            (fun u hu ↦ ⟨⟨u.1 - (τ - 1), by have := (Finset.mem_filter.mp hu).2; omega⟩,
              Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hu).2; dsimp; omega)⟩)
            (fun _ _ ↦ rfl)
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun u _ _ ↦ mul_nonneg (by norm_num) (P.sketchObj_nonneg (π u) x)
      calc 2 * P.gsObj τ hτ_pos hτ_le x
          ≤ (Nat.choose q τ : ℝ)⁻¹ *
              ∑ j : Fin (q - τ + 1),
                (Nat.choose (q - 1) (τ - 1) : ℝ) *
                  (2 * P.sketchObj (π ⟨τ - 1 + j.1, by omega⟩) x) := by
            rw [htwo_gs]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (inv_nonneg.mpr hchoose_pos.le)
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.choose_le_choose (τ - 1) (by omega)))
              (mul_nonneg (by norm_num) (P.sketchObj_nonneg _ x))
        _ = ((τ : ℝ) / (q : ℝ)) *
              ∑ j : Fin (q - τ + 1), 2 * P.sketchObj (π ⟨τ - 1 + j.1, by omega⟩) x := by
            rw [← Finset.mul_sum, ← mul_assoc, habs]
        _ ≤ ((τ : ℝ) / (q : ℝ)) * (r ⬝ᵥ (P.totalT *ᵥ r)) := by
            rw [← hsum_totalT]
            exact mul_le_mul_of_nonneg_left htail_le_all (by positivity)
        _ ≤ ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ)) * (r ⬝ᵥ r) := by
            have hray := dotProduct_le_maxEigenvalueReal_mul P.posSemidef_totalT.isHermitian r
            have hmul := mul_le_mul_of_nonneg_left hray (show 0 ≤ (τ : ℝ) / (q : ℝ) by positivity)
            linarith [show ((τ : ℝ) / (q : ℝ)) * (maxEigenvalueReal P.totalT * (r ⬝ᵥ r)) =
              ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ)) * (r ⬝ᵥ r) by ring]

/-- **Greedy Sketching spectral sandwich under `Exactness` and centered range invariance**:
When `A *ᵥ xStar = b` and `x - t, xStar - t ∈ range(G⁻¹ Aᵀ)`, `gsObj` satisfies the full
state-dependent spectral bounds with `qBar τ x`. -/
theorem gsObj_spectral_bounds (hEx : P.Exactness) (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {x : Fin n → ℝ}
    (hx_range : x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
    (hxStar_range : xStar - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) :
    let r := P.errTransform x xStar
    (minPosEigenvalue P.totalT / (P.qBar τ x : ℝ)) * (r ⬝ᵥ r) ≤
      2 * P.gsObj τ hτ_pos hτ_le x ∧
    2 * P.gsObj τ hτ_pos hτ_le x ≤
      min P.globalMu2 ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ)) * (r ⬝ᵥ r) :=
  P.gsObj_spectral_bounds_of_mem_range τ hτ_pos hτ_le hxStar
    (errTransform_mem_range_totalT P hEx hx_range hxStar_range)

/-- **Uniform state-independent spectral sandwich for `GS`**:
Replacing `qBar τ x ≤ q` by `q` yields constant spectral parameters
`λ_1^+ = minPosEigenvalue P.totalT / q` and `λ_2 = min globalMu2 (τ * λ_max(totalT) / q)`. -/
theorem gsObj_uniform_spectral_bounds (hEx : P.Exactness) (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {x : Fin n → ℝ}
    (hx_range : x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
    (hxStar_range : xStar - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) :
    let r := P.errTransform x xStar
    (minPosEigenvalue P.totalT / (q : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.gsObj τ hτ_pos hτ_le x ∧
    2 * P.gsObj τ hτ_pos hτ_le x ≤
      min P.globalMu2 ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ)) * (r ⬝ᵥ r) := by
  have hb := P.gsObj_spectral_bounds hEx τ hτ_pos hτ_le hxStar hx_range hxStar_range
  exact ⟨(mul_le_mul_of_nonneg_right (P.div_q_le_div_qBar hτ_pos hτ_le x)
    (dotProduct_self_nonneg_real _)).trans hb.1, hb.2⟩

/-- **Greedy Capped Sketching spectral sandwich on `range(totalT)`**:
For `0 ≤ θ ≤ 1`, any probability rule `μ : PMF (Fin q)` supported on `gcsSet`, any solution
`A *ᵥ xStar = b`, and any `x` with `r = errTransform x xStar ∈ range(totalT)`,
`(θ * (λ_min^+(T) / qBar τ₁ x) + (1 - θ) * (λ_min^+(T) / qBar τ₂ x)) * (r ⬝ᵥ r) ≤
2 * expectedObj_μ x ≤ globalMu2 * (r ⬝ᵥ r)`. -/
theorem gcs_spectral_bounds_of_mem_range {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {x : Fin n → ℝ}
    (hr_range : P.errTransform x xStar ∈ LinearMap.range P.totalT.mulVecLin)
    {μ : PMF (Fin q)}
    (hsupp : ∀ i : Fin q, i ∉ P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x → μ i = 0) :
    let r := P.errTransform x xStar
    (θ * (minPosEigenvalue P.totalT / (P.qBar τ₁ x : ℝ)) +
        (1 - θ) * (minPosEigenvalue P.totalT / (P.qBar τ₂ x : ℝ))) * (r ⬝ᵥ r) ≤
      2 * P.expectedObj (fun i ↦ (μ i).toReal) x ∧
    2 * P.expectedObj (fun i ↦ (μ i).toReal) x ≤ P.globalMu2 * (r ⬝ᵥ r) ∧
    minPosEigenvalue P.totalT / (q : ℝ) ≤
      θ * (minPosEigenvalue P.totalT / (P.qBar τ₁ x : ℝ)) +
        (1 - θ) * (minPosEigenvalue P.totalT / (P.qBar τ₂ x : ℝ)) := by
  intro r
  have hgs₁ := (P.gsObj_spectral_bounds_of_mem_range τ₁ hτ₁_pos hτ₁_le hxStar hr_range).1
  have hgs₂ := (P.gsObj_spectral_bounds_of_mem_range τ₂ hτ₂_pos hτ₂_le hxStar hr_range).1
  have hdom := P.gcsThreshold_le_expectedObj θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x hsupp
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  refine ⟨?_, ?_, ?_⟩
  · calc (θ * (minPosEigenvalue P.totalT / (P.qBar τ₁ x : ℝ)) +
            (1 - θ) * (minPosEigenvalue P.totalT / (P.qBar τ₂ x : ℝ))) * (r ⬝ᵥ r)
        = θ * ((minPosEigenvalue P.totalT / (P.qBar τ₁ x : ℝ)) * (r ⬝ᵥ r)) +
            (1 - θ) * ((minPosEigenvalue P.totalT / (P.qBar τ₂ x : ℝ)) * (r ⬝ᵥ r)) := by ring
      _ ≤ θ * (2 * P.gsObj τ₁ hτ₁_pos hτ₁_le x) +
            (1 - θ) * (2 * P.gsObj τ₂ hτ₂_pos hτ₂_le x) :=
          add_le_add (mul_le_mul_of_nonneg_left hgs₁ hθ₀) (mul_le_mul_of_nonneg_left hgs₂ hθ')
      _ = 2 * P.gcsThreshold θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x := by
          rw [gcsThreshold_apply]; ring
      _ ≤ 2 * P.expectedObj (fun i ↦ (μ i).toReal) x := by linarith
  · have hr_nonneg : 0 ≤ r ⬝ᵥ r := dotProduct_self_nonneg_real r
    calc 2 * P.expectedObj (fun i ↦ (μ i).toReal) x
        = ∑ i : Fin q, (μ i).toReal * (2 * P.sketchObj i x) := by
          rw [expectedObj_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : Fin q, (μ i).toReal * (P.globalMu2 * (r ⬝ᵥ r)) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 : 2 * P.sketchObj i x = r ⬝ᵥ (P.sketchT i *ᵥ r) := by
            rw [P.sketchObj_eq_normSq_T i hxStar x, matNormSq_def]; ring
          rw [h1]
          exact (dotProduct_le_maxEigenvalueReal_mul (P.posSemidef_sketchT i).isHermitian r).trans
            (mul_le_mul_of_nonneg_right (P.mu2Of_le_globalMu2 i) hr_nonneg)
      _ = P.globalMu2 * (r ⬝ᵥ r) := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  · calc minPosEigenvalue P.totalT / (q : ℝ)
        = θ * (minPosEigenvalue P.totalT / (q : ℝ)) +
            (1 - θ) * (minPosEigenvalue P.totalT / (q : ℝ)) := by ring
      _ ≤ θ * (minPosEigenvalue P.totalT / (P.qBar τ₁ x : ℝ)) +
            (1 - θ) * (minPosEigenvalue P.totalT / (P.qBar τ₂ x : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (P.div_q_le_div_qBar hτ₁_pos hτ₁_le x) hθ₀)
            (mul_le_mul_of_nonneg_left (P.div_q_le_div_qBar hτ₂_pos hτ₂_le x) hθ')

/-- **Greedy Capped Sketching spectral sandwich under `Exactness` and centered range invariance**:
Full state-dependent and state-independent spectral bounds for any probability rule supported on
`gcsSet`. -/
theorem gcs_spectral_bounds (hEx : P.Exactness) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {x : Fin n → ℝ}
    (hx_range : x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
    (hxStar_range : xStar - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
    {μ : PMF (Fin q)}
    (hsupp : ∀ i : Fin q, i ∉ P.gcsSet θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x → μ i = 0) :
    let r := P.errTransform x xStar
    (θ * (minPosEigenvalue P.totalT / (P.qBar τ₁ x : ℝ)) +
        (1 - θ) * (minPosEigenvalue P.totalT / (P.qBar τ₂ x : ℝ))) * (r ⬝ᵥ r) ≤
      2 * P.expectedObj (fun i ↦ (μ i).toReal) x ∧
    2 * P.expectedObj (fun i ↦ (μ i).toReal) x ≤ P.globalMu2 * (r ⬝ᵥ r) ∧
    minPosEigenvalue P.totalT / (q : ℝ) ≤
      θ * (minPosEigenvalue P.totalT / (P.qBar τ₁ x : ℝ)) +
        (1 - θ) * (minPosEigenvalue P.totalT / (P.qBar τ₂ x : ℝ)) :=
  P.gcs_spectral_bounds_of_mem_range hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le hxStar
    (errTransform_mem_range_totalT P hEx hx_range hxStar_range) hsupp

/-! ### Quasi-Strong Convexity and Restricted Secant Identity -/

/-- Exact restricted secant identity for any sampling weights `p : Fin q → ℝ` and any solution
`A *ᵥ xStar = b`: `⟪∑ i, p i • ∇^G f_i(x), x - x*⟫_G = 2 * expectedObj p x`. -/
theorem expectedGradG_inner_eq_two_expectedObj (p : Fin q → ℝ) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    matInner P.G (∑ i : Fin q, p i • P.sketchGradG i x) (x - xStar) = 2 * P.expectedObj p x := by
  have hGdet : IsUnit P.G.det := (Matrix.isUnit_iff_isUnit_det _).mp P.G_posDef.isUnit
  have hsingle : ∀ i : Fin q, matInner P.G (P.sketchGradG i x) (x - xStar) = 2 * P.sketchObj i x :=
    fun i ↦ by
      rw [matInner_def, symm_dotProduct_mulVec_comm P.G_posDef.isHermitian.isSymm,
        sketchGradG_def, mulVec_mulVec, Matrix.mul_nonsing_inv P.G hGdet, one_mulVec,
        P.sketchGrad_eq_Z_mulVec i hxStar x, P.sketchObj_eq_normSq_Z i hxStar x, matNormSq_def]
      ring
  calc matInner P.G (∑ i : Fin q, p i • P.sketchGradG i x) (x - xStar)
      = ∑ i : Fin q, p i * matInner P.G (P.sketchGradG i x) (x - xStar) := by
        simp only [matInner_def, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    _ = ∑ i : Fin q, p i * (2 * P.sketchObj i x) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hsingle i]
    _ = 2 * P.expectedObj p x := by
        rw [expectedObj_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Centered quasi-strong convexity, quadratic upper bound, and restricted secant inequality
along `[x, x*]` for any state-dependent weight rule `w : (Fin n → ℝ) → Fin q → ℝ`:
at any solution `A *ᵥ xStar = b`, both `f(x*) = 0` and `∇ f(x*) = 0`, and any spectral sandwich
`ε₁ * ‖x - x*‖_G^2 ≤ 2 * f(x) ≤ ε₂ * ‖x - x*‖_G^2` yields
`(ε₁ / 2) * ‖x - x*‖_G^2 ≤ f(x) - f(x*) - ∇ f(x*) ⬝ᵥ (x - x*) ≤ (ε₂ / 2) * ‖x - x*‖_G^2`
together with `⟪E[∇^G f_i(x)], x - x*⟫_G = 2 * f(x) ≥ ε₁ * ‖x - x*‖_G^2`. -/
theorem quasiStrongConvexity_and_rsi (w : (Fin n → ℝ) → Fin q → ℝ)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {x : Fin n → ℝ}
    {ε₁ ε₂ : ℝ}
    (hlo : ε₁ * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (w x) x)
    (hhi : 2 * P.expectedObj (w x) x ≤ ε₂ * matNormSq P.G (x - xStar)) :
    P.expectedObj (w xStar) xStar = 0 ∧
    (∑ i : Fin q, w xStar i • P.sketchGrad i xStar) = 0 ∧
    (ε₁ / 2) * matNormSq P.G (x - xStar) ≤
      P.expectedObj (w x) x - P.expectedObj (w xStar) xStar -
        (∑ i : Fin q, w xStar i • P.sketchGrad i xStar) ⬝ᵥ (x - xStar) ∧
    P.expectedObj (w x) x - P.expectedObj (w xStar) xStar -
        (∑ i : Fin q, w xStar i • P.sketchGrad i xStar) ⬝ᵥ (x - xStar) ≤
      (ε₂ / 2) * matNormSq P.G (x - xStar) ∧
    matInner P.G (∑ i : Fin q, w x i • P.sketchGradG i x) (x - xStar) =
      2 * P.expectedObj (w x) x ∧
    ε₁ * matNormSq P.G (x - xStar) ≤
      matInner P.G (∑ i : Fin q, w x i • P.sketchGradG i x) (x - xStar) := by
  have hf_star : P.expectedObj (w xStar) xStar = 0 := by
    simp [expectedObj_def, sketchObj_def, hxStar]
  have hg_star : (∑ i : Fin q, w xStar i • P.sketchGrad i xStar) = 0 := by
    simp [sketchGrad_def, hxStar]
  have hrsi := P.expectedGradG_inner_eq_two_expectedObj (w x) hxStar x
  refine ⟨hf_star, hg_star, ?_, ?_, hrsi, by linarith⟩ <;>
    · rw [hf_star, hg_star, zero_dotProduct, sub_zero, sub_zero]; linarith

end SketchProblem

section GCSNonConvexityCounterexample

/-- **Non-convexity of the expected objective under Greedy Capped Sketching (`GCS`)**:
There exists an exact consistent `3 × 3` coordinate `SketchProblem` (`A = I_3`, `b = 0`,
`G = B = I_3`, `S_i = e_i`, so `f_i(x) = (1 / 2) x_i^2`) with `q = 3`, `τ₁ = 1`, `τ₂ = 3`, and
`θ = 1 / 2` such that `x ↦ P.expectedObj (fun i ↦ (P.gcsUniformRule ... x i).toReal) x` is
**not** convex on `ℝ^3`: at `x = ![0, 9, 10]` and `y = ![0, 7, 10]`, index `1` belongs to
`gcsSet` at `x` (dropping the active average to `181 / 4`), whereas at `y` and at the midpoint
`(x + y) / 2 = ![0, 8, 10]` only index `2` belongs to `gcsSet` (giving
`50 > (181 / 4 + 50) / 2 = 381 / 8`). -/
theorem gcs_expectedObj_not_convexOn :
    ∃ (P : SketchProblem 3 3 1 3),
      P.Exactness ∧
      ¬ ConvexOn ℝ Set.univ
          (fun x : Fin 3 → ℝ ↦
            P.expectedObj
              (fun i ↦
                (P.gcsUniformRule (1 / 2) (by norm_num) (by norm_num)
                  1 3 le_rfl (by decide) (by decide) le_rfl x i).toReal) x) := by
  classical
  let S : Fin 3 → Matrix (Fin 3) (Fin 1) ℝ :=
    fun i ↦ Matrix.of fun r _ ↦ if r = i then 1 else 0
  have hcons : ∃ x : Fin 3 → ℝ, (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = 0 := ⟨0, by simp⟩
  have hrows : ∀ r : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ).row r ≠ 0 := fun r h ↦ by
    have hr := congrFun h r; simp [Matrix.row_apply] at hr
  let P : SketchProblem 3 3 1 3 :=
    { A := 1, b := 0, t := 0, G := 1, B := 1, S := S,
      G_posDef := Matrix.PosDef.one, B_posDef := Matrix.PosDef.one,
      consistent := hcons, no_zero_rows := hrows }
  have hgram : ∀ i : Fin 3, (P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun i ↦ by
    simp only [P, Matrix.transpose_one, Matrix.mul_one, inv_one]
    ext a b; fin_cases a; fin_cases b
    fin_cases i <;> norm_num [S, Matrix.mul_apply, Fin.sum_univ_three]
  have hH : ∀ i : Fin 3, P.sketchProjH i = S i * (S i)ᵀ := fun i ↦ by
    rw [SketchProblem.sketchProjH_def, hgram i, symmPinv_def,
      covariancePseudoInverse_of_posDef Matrix.PosDef.one]; simp [P]
  have hsumH : P.sumH = 1 := by
    rw [SketchProblem.sumH_def]; ext r c
    simp only [Matrix.sum_apply, hH, Fin.sum_univ_three]
    fin_cases r <;> fin_cases c <;> norm_num [S, Matrix.mul_apply, Fin.sum_univ_one]
  have hEx : P.Exactness := Or.inl (hsumH ▸ Matrix.PosDef.one)
  have hf : ∀ (i : Fin 3) (v : Fin 3 → ℝ), P.sketchObj i v = (1 / 2 : ℝ) * (v i) ^ 2 := by
    intro i v
    rw [SketchProblem.sketchObj_def, hH i]
    have hv : P.A *ᵥ v - P.b = v := by simp [P]
    rw [hv, matNormSq_def]
    fin_cases i <;> simp [S, Matrix.mul_apply, mulVec, dotProduct] <;> ring
  refine ⟨P, hEx, fun hconv ↦ ?_⟩
  let x : Fin 3 → ℝ := ![0, 9, 10]
  let y : Fin 3 → ℝ := ![0, 7, 10]
  let z : Fin 3 → ℝ := ![0, 8, 10]
  have hz_mid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = z := by
    ext i; fin_cases i <;> norm_num [x, y, z]
  have hsup : ∀ v : Fin 3 → ℝ, v 0 ≤ v 1 → v 1 ≤ v 2 → 0 ≤ v 0 →
      P.gsObj 3 (by decide) le_rfl v = (1 / 2 : ℝ) * (v 2) ^ 2 := by
    intro v h01 h12 h0
    rw [P.gsObj_self (by decide) v]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [hf i v]
      fin_cases i <;> dsimp at * <;> nlinarith
    · have hle := Finset.le_sup' (f := fun i ↦ P.sketchObj i v) (Finset.mem_univ (2 : Fin 3))
      rwa [hf 2 v] at hle
  have hgs1 : ∀ v : Fin 3 → ℝ,
      P.gsObj 1 le_rfl (by decide) v =
        ((1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 2 : ℝ) * (v 1) ^ 2 + (1 / 2 : ℝ) * (v 2) ^ 2) / 3 := by
    intro v
    rw [P.gsObj_one (by decide) v, Fin.sum_univ_three, hf 0 v, hf 1 v, hf 2 v]; ring
  have hthr_x : P.gcsThreshold (1 / 2) 1 3 le_rfl (by decide) (by decide) le_rfl x = 481 / 12 := by
    rw [P.gcsThreshold_apply, hgs1 x,
      hsup x (by norm_num [x]) (by norm_num [x]) (by norm_num [x])]; norm_num [x]
  have hthr_y : P.gcsThreshold (1 / 2) 1 3 le_rfl (by decide) (by decide) le_rfl y = 449 / 12 := by
    rw [P.gcsThreshold_apply, hgs1 y,
      hsup y (by norm_num [y]) (by norm_num [y]) (by norm_num [y])]; norm_num [y]
  have hthr_z : P.gcsThreshold (1 / 2) 1 3 le_rfl (by decide) (by decide) le_rfl z = 116 / 3 := by
    rw [P.gcsThreshold_apply, hgs1 z,
      hsup z (by norm_num [z]) (by norm_num [z]) (by norm_num [z])]; norm_num [z]
  have hset_x : P.gcsSet (1 / 2) 1 3 le_rfl (by decide) (by decide) le_rfl x = {1, 2} := by
    ext i; rw [P.mem_gcsSet_iff, hthr_x, hf i x]; fin_cases i <;> norm_num [x]
  have hset_y : P.gcsSet (1 / 2) 1 3 le_rfl (by decide) (by decide) le_rfl y = {2} := by
    ext i; rw [P.mem_gcsSet_iff, hthr_y, hf i y]; fin_cases i <;> norm_num [y]
  have hset_z : P.gcsSet (1 / 2) 1 3 le_rfl (by decide) (by decide) le_rfl z = {2} := by
    ext i; rw [P.mem_gcsSet_iff, hthr_z, hf i z]; fin_cases i <;> norm_num [z]
  set F : (Fin 3 → ℝ) → ℝ := fun v ↦
    P.expectedObj
      (fun i ↦
        (P.gcsUniformRule (1 / 2) (by norm_num) (by norm_num)
          1 3 le_rfl (by decide) (by decide) le_rfl v i).toReal) v
  have hFx : F x = 181 / 4 := by
    dsimp only [F]; rw [SketchProblem.expectedObj_def, Fin.sum_univ_three]
    simp only [P.gcsUniformRule_apply, hset_x, hf]; norm_num [x]
  have hFy : F y = 50 := by
    dsimp only [F]; rw [SketchProblem.expectedObj_def, Fin.sum_univ_three]
    simp only [P.gcsUniformRule_apply, hset_y, hf]; norm_num [y]
  have hFz : F z = 50 := by
    dsimp only [F]; rw [SketchProblem.expectedObj_def, Fin.sum_univ_three]
    simp only [P.gcsUniformRule_apply, hset_z, hf]; norm_num [z]
  have hjensen := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  change F ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (1 / 2 : ℝ) * F x + (1 / 2 : ℝ) * F y at hjensen
  rw [hz_mid, hFx, hFy, hFz] at hjensen
  norm_num at hjensen

end GCSNonConvexityCounterexample

end Papers.arxiv_2012_13087
