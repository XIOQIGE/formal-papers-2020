module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Lu, "A Note on John Simplex with
   Positive Dilation", arXiv:2012.03427, https://arxiv.org/abs/2012.03427. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03427.LowerBound
public import Papers.arxiv_2012_03427.MaxVolumeSimplex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source Discrepancies and Repaired Statements for arXiv:2012.03427

This module formalizes three statement and computation discrepancies found in the compiled source
`main.tex` of Zhou Lu, *A Note on John Simplex with Positive
Dilation* (`arXiv:2012.03427`), together with their repaired forms:

1. **Full affine-span assumption in Lemma `\ref{lem1}` (`main.tex:77-79`)**:
   On the compact, convex, connected, nontrivial planar segment `X = [-1, 1] × {0} ⊂ ℝ²`, the
   constant zero triple `v = 0` is a maximum volume simplex of volume `0`, yet no translate of
   `(-2) • convexHull ℝ (Set.range v)` contains `X` (`degenerate_segment_counterexample_lem1`).
   Under `affineSpan ℝ X = ⊤`, `IsMaxVolSimplex.exists_subset_vadd_neg_dim_smul` (from
   `MaxVolumeSimplex`) provides the repaired `-d` covering statement.
2. **Case 6 extended vertex `D'` (`main.tex:156`)**:
   Extending `AD` by factor `2` from `A = (-1, 0)` through `D = (ε + δ, 1)` gives
   `(1 + 2ε + 2δ, 2)` rather than `(1 + 2ε + 2δ, 1)` (`case6_extended_DPrime_eq`,
   `case6_extended_DPrime_ne_typo`). The subsequent slope `(2 - ε) / (ε + δ)` in `main.tex:165`
   uses the true point `(1 + 2ε + 2δ, 2)`.
3. **Case 6 horizontal intercept simplification (`main.tex:175-177`)**:
   In `main.tex:176`, a factor of `2` is omitted in the middle term, giving `paperCase6Line176`
   and its simplified form `paperCase6Line177`. Under `ε < 1` and `0 < ε + δ`, `case6Intercept`
   exceeds `paperCase6Line177` by `(ε + δ) * (1 - ε) / (2 - ε)`
   (`case6Intercept_sub_paperCase6Line177`, `case6Intercept_ne_paperCase6Line177`). The repaired
   expression `2 - 2ε(ε + δ) / (1 - ε)` still satisfies `< 2` (`case6_intercept_repaired_lt_two`).

## Main declarations

- `Papers.arxiv_2012_03427.degenerate_segment_counterexample_lem1`
- `Papers.arxiv_2012_03427.degenerate_segment_affineSpan_ne_top`
- `Papers.arxiv_2012_03427.exists_isMaxVolSimplex_subset_vadd_neg_dim_smul_of_affineSpan_eq_top`
- `Papers.arxiv_2012_03427.paperCase6DPrimeTypo`, `paperCase6DPrimeTypo_def`,
  `paperCase6DPrimeTypo_zero`, `paperCase6DPrimeTypo_one`
- `Papers.arxiv_2012_03427.case6_extended_DPrime_eq`,
  `Papers.arxiv_2012_03427.case6_extended_DPrime_ne_typo`
- `Papers.arxiv_2012_03427.paperCase6Line176`, `paperCase6Line176_def`,
  `Papers.arxiv_2012_03427.paperCase6Line177`, `paperCase6Line177_def`,
  `Papers.arxiv_2012_03427.paperCase6Line176_eq_line177`
- `Papers.arxiv_2012_03427.case6Intercept_sub_paperCase6Line177`,
  `Papers.arxiv_2012_03427.paperCase6Line177_sub_case6Intercept`,
  `Papers.arxiv_2012_03427.case6Intercept_ne_paperCase6Line177`,
  `Papers.arxiv_2012_03427.case6Intercept_witness_quarter_eighth`,
  `Papers.arxiv_2012_03427.case6_intercept_repaired_lt_two`

## Source correspondence

- `main.tex:77-79`: `degenerate_segment_counterexample_lem1`,
  `degenerate_segment_affineSpan_ne_top`, and
  `exists_isMaxVolSimplex_subset_vadd_neg_dim_smul_of_affineSpan_eq_top` (via
  `IsMaxVolSimplex.exists_subset_vadd_neg_dim_smul`).
- `main.tex:156` (Case 6 vertex `D'`): `paperCase6DPrimeTypo`, `case6_extended_DPrime_eq`,
  `case6_extended_DPrime_ne_typo`.
- `main.tex:175-177` (Case 6 horizontal intercept): `paperCase6Line176`, `paperCase6Line177`,
  `paperCase6Line176_eq_line177`, `case6Intercept_sub_paperCase6Line177`,
  `case6Intercept_ne_paperCase6Line177`, `case6Intercept_witness_quarter_eighth`,
  `case6_intercept_repaired_lt_two`.

## Formalization Notes

See the three discrepancies documented above; each item includes a formal witness and repaired
statement.
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace Papers.arxiv_2012_03427

/-! ### 1. Full affine-span assumption in the `-d` covering lemma -/

section LemmaOneCounterexample

/-- Counterexample showing that `-d` covering for an arbitrary maximum volume simplex fails without
full affine span `affineSpan ℝ X = ⊤`: on the compact, convex, connected, nontrivial planar
segment `X = segment ℝ (-e₀) e₀` (`[-1, 1] × {0} ⊂ ℝ²`), `v = 0` is a maximum volume simplex of
volume `0`, yet no translate of `(-2) • convexHull ℝ (Set.range v)` covers `X`. -/
theorem degenerate_segment_counterexample_lem1 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let X : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ (-e₀) e₀
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    IsCompact X ∧ Convex ℝ X ∧ IsConnected X ∧ X.Nontrivial ∧ IsMaxVolSimplex X v ∧
      ∀ c : EuclideanSpace ℝ (Fin 2),
        ¬ (X ⊆ c +ᵥ ((-(2 : ℝ)) • convexHull ℝ (Set.range v))) := by
  intro e₀ X v
  have hX_comp : IsCompact X := by
    rw [show X = convexHull ℝ ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 2))) from
      (convexHull_pair (-e₀) e₀).symm]
    exact ((Set.finite_singleton e₀).insert (-e₀)).isCompact_convexHull ℝ
  have hX_conv : Convex ℝ X := convex_segment (-e₀) e₀
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have hX_conn : IsConnected X := hX_conv.isConnected ⟨0, h0_mem⟩
  have hleft : -e₀ ∈ X := left_mem_segment ℝ (-e₀) e₀
  have hright : e₀ ∈ X := right_mem_segment ℝ (-e₀) e₀
  have hne : -e₀ ≠ e₀ := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [e₀] at h0
    norm_num at h0
  have hX_nontriv : X.Nontrivial := ⟨-e₀, hleft, e₀, hright, hne⟩
  have hcoord1 : ∀ x ∈ X, x 1 = 0 := by
    rintro x ⟨a, b, _, _, _, rfl⟩
    simp [e₀]
  have hv_mvs : IsMaxVolSimplex X v := by
    rw [isMaxVolSimplex_iff_abs_det_vertexDiffLinearMap]
    refine ⟨fun _ ↦ h0_mem, fun w hw ↦ ?_⟩
    have hker : LinearMap.ker (Convex.vertexDiffLinearMap w) ≠ ⊥ := by
      intro hbot
      have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
          LinearMap.ker (Convex.vertexDiffLinearMap w) := by
        rw [LinearMap.mem_ker]
        ext k
        rw [Convex.vertexDiffLinearMap_apply, PiLp.zero_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [hcoord1 _ (hw _)]
      rw [hbot, Submodule.mem_bot] at he1
      have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) he1
      simp at h1
    have hdet0 : LinearMap.det (Convex.vertexDiffLinearMap w) = 0 :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker
    simp [hdet0]
  refine ⟨hX_comp, hX_conv, hX_conn, hX_nontriv, hv_mvs, fun c hc ↦ ?_⟩
  have hhull : convexHull ℝ (Set.range v) = {0} := by
    rw [show Set.range v = {0} from Set.range_const, convexHull_singleton]
  have hcov : c +ᵥ ((-(2 : ℝ)) • convexHull ℝ (Set.range v)) = {c} := by
    rw [hhull, Set.smul_set_singleton, smul_zero, Set.vadd_set_singleton, vadd_eq_add, add_zero]
  rw [hcov] at hc
  have hc_left : -e₀ = c := Set.mem_singleton_iff.mp (hc hleft)
  have hc_right : e₀ = c := Set.mem_singleton_iff.mp (hc hright)
  exact hne (hc_left.trans hc_right.symm)

/-- The segment `segment ℝ (-e₀) e₀` in `ℝ²` fails to have full affine span. -/
theorem degenerate_segment_affineSpan_ne_top :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    affineSpan ℝ (segment ℝ (-e₀) e₀) ≠ ⊤ := by
  intro e₀ htop
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_mem : e₁ ∈ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := trivial
  rw [← htop] at he₁_mem
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ affineSpan ℝ (segment ℝ (-e₀) e₀) := by
    refine subset_affineSpan ℝ _ ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num,
      ?_⟩
    module
  have hv : e₁ -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈ vectorSpan ℝ (segment ℝ (-e₀) e₀) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction he₁_mem h0_mem
  rw [vectorSpan_def] at hv
  have hcoord1 : ∀ z ∈ vectorSpan ℝ (segment ℝ (-e₀) e₀), z 1 = 0 := by
    rw [vectorSpan_def]
    intro z hz
    refine Submodule.span_induction (p := fun w _ ↦ w 1 = 0) ?_ rfl
      (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun a x _ hx ↦ by simp [hx]) hz
    rintro _ ⟨x, ⟨ax, bx, _, _, _, rfl⟩, y, ⟨ay, by_, _, _, _, rfl⟩, rfl⟩
    simp [e₀]
  have h1 := hcoord1 _ (by rwa [vectorSpan_def])
  simp [e₁] at h1

/-- Repaired `-d` covering theorem under full affine span (`affineSpan ℝ X = ⊤`): every compact
set `X ⊆ ℝ^d` with `affineSpan ℝ X = ⊤` admits a maximum volume simplex `v` and a translate `c`
covering `X` by `(-d) • convexHull ℝ (Set.range v)`. -/
theorem exists_isMaxVolSimplex_subset_vadd_neg_dim_smul_of_affineSpan_eq_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X) (hspan : affineSpan ℝ X = ⊤) :
    ∃ v : Fin (d + 1) → EuclideanSpace ℝ (Fin d), IsMaxVolSimplex X v ∧
      ∃ c : EuclideanSpace ℝ (Fin d),
        X ⊆ c +ᵥ ((-(d : ℝ)) • convexHull ℝ (Set.range v)) := by
  have hX_ne : X.Nonempty := (affineSpan_nonempty ℝ).mp ⟨0, by simp [hspan]⟩
  obtain ⟨v, hv⟩ := exists_isMaxVolSimplex hX_comp hX_ne
  exact ⟨v, hv, hv.exists_subset_vadd_neg_dim_smul hspan⟩

end LemmaOneCounterexample

/-! ### 2. Case 6 extended vertex `D'` -/

section Case6ExtendedDPrime

/-- The second-coordinate typo `(1 + 2ε + 2δ, 1)` printed for `D'` in Case 6 (`main.tex:156`). -/
def paperCase6DPrimeTypo (ε δ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (1 + 2 * ε + 2 * δ) 1

/-- Definitional unfolding of `paperCase6DPrimeTypo`. -/
theorem paperCase6DPrimeTypo_def (ε δ : ℝ) :
    paperCase6DPrimeTypo ε δ = pt2 (1 + 2 * ε + 2 * δ) 1 :=
  rfl

@[simp]
theorem paperCase6DPrimeTypo_zero (ε δ : ℝ) :
    paperCase6DPrimeTypo ε δ 0 = 1 + 2 * ε + 2 * δ :=
  rfl

@[simp]
theorem paperCase6DPrimeTypo_one (ε δ : ℝ) :
    paperCase6DPrimeTypo ε δ 1 = 1 :=
  rfl

/-- Extending `AD` by factor `2` from `A = (-1, 0)` through `D = (ε + δ, 1)` yields
`D' = (1 + 2ε + 2δ, 2)`. -/
theorem case6_extended_DPrime_eq (ε δ : ℝ) :
    pointA + (2 : ℝ) • (pointD ε δ - pointA) = pt2 (1 + 2 * ε + 2 * δ) 2 := by
  rw [eq_iff_coord_eq]
  constructor
  · simp
    ring
  · simp

/-- The true extended vertex `D' = A + 2 • (D - A)` never equals `paperCase6DPrimeTypo ε δ` for any
real parameters `ε, δ`. -/
theorem case6_extended_DPrime_ne_typo :
    ∀ ε δ : ℝ, pointA + (2 : ℝ) • (pointD ε δ - pointA) ≠ paperCase6DPrimeTypo ε δ := by
  intro ε δ h
  have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
  rw [case6_extended_DPrime_eq] at h1
  simp at h1

end Case6ExtendedDPrime

/-! ### 3. Case 6 horizontal intercept simplification -/

section Case6InterceptDiscrepancy

/-- Intermediate horizontal-intercept expression printed on the middle line of `main.tex:175-177`,
which omits a factor of `2` in the second term. -/
def paperCase6Line176 (ε δ : ℝ) : ℝ :=
  2 + (ε + δ) * (1 - ε) / (2 - ε) - 2 * (ε + δ) / ((1 - ε) * (2 - ε))

/-- Definitional unfolding of `paperCase6Line176`. -/
theorem paperCase6Line176_def (ε δ : ℝ) :
    paperCase6Line176 ε δ =
      2 + (ε + δ) * (1 - ε) / (2 - ε) - 2 * (ε + δ) / ((1 - ε) * (2 - ε)) :=
  rfl

/-- Simplified horizontal-intercept expression printed on the final line of `main.tex:175-177`. -/
def paperCase6Line177 (ε δ : ℝ) : ℝ :=
  2 - (ε + δ) * (1 + 2 * ε - ε ^ 2) / ((1 - ε) * (2 - ε))

/-- Definitional unfolding of `paperCase6Line177`. -/
theorem paperCase6Line177_def (ε δ : ℝ) :
    paperCase6Line177 ε δ =
      2 - (ε + δ) * (1 + 2 * ε - ε ^ 2) / ((1 - ε) * (2 - ε)) :=
  rfl

/-- The printed intermediate expression `paperCase6Line176` simplifies algebraically to
`paperCase6Line177` whenever `ε ≠ 1` and `ε ≠ 2`. -/
theorem paperCase6Line176_eq_line177 {ε δ : ℝ} (hε1 : ε ≠ 1) (hε2 : ε ≠ 2) :
    paperCase6Line176 ε δ = paperCase6Line177 ε δ := by
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.symm
  have h2 : 2 - ε ≠ 0 := sub_ne_zero.mpr hε2.symm
  rw [paperCase6Line176_def, paperCase6Line177_def]
  field_simp
  ring

/-- Under `ε < 1` and `0 < ε + δ`, the true Case 6 horizontal intercept `case6Intercept ε δ`
exceeds `paperCase6Line177 ε δ` by `(ε + δ) * (1 - ε) / (2 - ε)`. -/
theorem case6Intercept_sub_paperCase6Line177 {ε δ : ℝ} (hε1 : ε < 1) (hεδ0 : 0 < ε + δ) :
    case6Intercept ε δ - paperCase6Line177 ε δ = (ε + δ) * (1 - ε) / (2 - ε) := by
  rw [case6_intercept_formula hε1 hεδ0, paperCase6Line177_def]
  have h1 : 1 - ε ≠ 0 := by linarith
  have h2 : 2 - ε ≠ 0 := by linarith
  field_simp
  ring

/-- Equivalent negated difference: `paperCase6Line177 ε δ - case6Intercept ε δ` equals
`-((ε + δ) * (1 - ε) / (2 - ε))` under `ε < 1` and `0 < ε + δ`. -/
theorem paperCase6Line177_sub_case6Intercept {ε δ : ℝ} (hε1 : ε < 1) (hεδ0 : 0 < ε + δ) :
    paperCase6Line177 ε δ - case6Intercept ε δ = -((ε + δ) * (1 - ε) / (2 - ε)) := by
  rw [← neg_sub, case6Intercept_sub_paperCase6Line177 hε1 hεδ0]

/-- For all `ε ∈ (0, 1)` and `δ > 0`, the true horizontal intercept `case6Intercept ε δ` is
strictly greater than and therefore distinct from `paperCase6Line177 ε δ`. -/
theorem case6Intercept_ne_paperCase6Line177 {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) :
    case6Intercept ε δ ≠ paperCase6Line177 ε δ := by
  have hεδ0 : 0 < ε + δ := add_pos hε0 hδ0
  have hdiff := case6Intercept_sub_paperCase6Line177 hε1 hεδ0
  have hpos : 0 < (ε + δ) * (1 - ε) / (2 - ε) :=
    div_pos (mul_pos hεδ0 (by linarith)) (by linarith)
  intro heq
  rw [heq, sub_self] at hdiff
  linarith

/-- Concrete witness at `ε = 1 / 4`, `δ = 1 / 8`: `case6Intercept` evaluates to `7 / 4`, whereas
`paperCase6Line177` evaluates to `89 / 56`. -/
theorem case6Intercept_witness_quarter_eighth :
    case6Intercept (1 / 4) (1 / 8) = 7 / 4 ∧
      paperCase6Line177 (1 / 4) (1 / 8) = 89 / 56 ∧
      case6Intercept (1 / 4) (1 / 8) ≠ paperCase6Line177 (1 / 4) (1 / 8) := by
  have h1 : case6Intercept (1 / 4) (1 / 8) = 7 / 4 := by
    rw [case6_intercept_formula (by norm_num) (by norm_num)]
    norm_num
  have h2 : paperCase6Line177 (1 / 4) (1 / 8) = 89 / 56 := by
    rw [paperCase6Line177_def]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Repaired Case 6 horizontal intercept formula and strict `< 2` bound from `LowerBound`, linking
`case6_intercept_formula` and `case6_intercept_lt_two`. -/
theorem case6_intercept_repaired_lt_two {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) :
    case6Intercept ε δ = 2 - 2 * ε * (ε + δ) / (1 - ε) ∧ case6Intercept ε δ < 2 :=
  ⟨case6_intercept_formula hε1 (add_pos hε0 hδ0), case6_intercept_lt_two hε0 hε1 hδ0⟩

end Case6InterceptDiscrepancy

end Papers.arxiv_2012_03427
