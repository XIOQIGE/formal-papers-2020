module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Generalization of the
   Hausdorff Dimension Theorem for Fractals", arXiv:2007.07991v1 (submitted 2020-07-15, updated
   2021-06-05), https://arxiv.org/abs/2007.07991, DOI: https://doi.org/10.3390/math9131546.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_07991.OneDimFractals

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Higher-Dimensional Fractals and the General Hausdorff Dimension Theorem

Formalization of Section 3 (`Lemma 3.3`, `Tables 1–2`, `Theorem 3.4`, equations `16`–`20`, and the
Section 3 remarks on central symmetry, codimension-$1$ hyperplane embeddings, and $\beth_2$
cardinality of non-fractals) of Mohsen Soltanifar, *A Generalization of the Hausdorff Dimension
Theorem for Fractals* (`arXiv:2007.07991v1`).

## Main declarations

- `not_table2_unscaled_power_volume`: counterexample showing the literal scaling $(1/l)^{n-1}$ in
  `Table 2` yields $n$-dimensional Lebesgue measure $l^{-n(n-2)} \ne l$ for $n \ge 2$ and
  $l \notin \{0, 1\}$, whereas $(1/l)^{(n-1)/n}$ yields Lebesgue measure $l$.
- `euclideanFractalFamily`, `exists_continuum_fractals_euclidean`: `Lemma 3.3`, existence of a
  continuum $\mathfrak{c}$ of distinct fractals in $\mathbb{R}^n$ ($-\lfloor -r \rfloor \le n$)
  with Hausdorff dimension $1_{\{0\}}(l) \cdot r + 1_{(0,\infty)}(l) \cdot n$ and measure $l$.
- `thinCantorDustSeed`, `generalFractalFamily`, `general_hausdorff_dimension_theorem`:
  `Theorem 3.4` (The General Hausdorff Dimension Theorem, eqs. `16`–`20`), establishing a family
  of cardinality $\beth_2$ (`Cardinal.beth 2`) of distinct fractals in $\mathbb{R}^n$ with
  Hausdorff dimension $1_{\{0\}}(l) \cdot r + 1_{(0,\infty)}(l) \cdot n$ and Lebesgue measure $l$.
- `symmetrizeUnit`, `symmetrizeUnit_centrallySymmetric`: central symmetrization
  $\frac{1}{2}((F \cup (-F)) + 1)$ around $c_1 = \frac{1}{2}$ (`main.tex:305`).
- `embedHyperplane`, `dimH_embedHyperplane`, `smallInductiveDimension_embedHyperplane`:
  codimension-$1$ isometric embedding into $\mathbb{R}^n \times \{0\} \subset \mathbb{R}^{n+1}$
  (`main.tex:305`).
- `nonFractalUnitCubeFamily`, `mk_nonFractal_euclidean_eq_beth_two`: $\beth_2$ cardinality of
  non-fractals in $\mathbb{R}^n$ (`main.tex:341`).

## Source correspondence

- `Lemma 3.3` (`main.tex:264-303`, `Tables 1–2`):
  `not_table2_unscaled_power_volume`, `euclideanFractalFamily`,
  `exists_continuum_fractals_euclidean`.
- `Theorem 3.4` (`main.tex:307-340`, eqs. `16`–`20`):
  `thinCantorDustSeed`, `generalFractalFamily`, `general_hausdorff_dimension_theorem`.
- Section 3 remarks (`main.tex:305`, `341`):
  `symmetrizeUnit`, `embedHyperplane`, `nonFractalUnitCubeFamily`,
  `mk_nonFractal_euclidean_eq_beth_two`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Cardinal ENNReal Pointwise

namespace Papers.arxiv_2007_07991

/-! ### Ceiling Condition, Cardinality, and Euclidean Box Helpers -/

/-- Equivalence between the paper's ceiling condition $-[-r] \le n$ (`main.tex:266`, `309`)
and $r \le n$ for $n \in \mathbb{N}$. -/
theorem neg_floor_neg_le_iff {r : ℝ} {n : ℕ} :
    -⌊-r⌋ ≤ (n : ℤ) ↔ r ≤ (n : ℝ) := by
  constructor
  · intro h
    have h1 : (-n : ℤ) ≤ ⌊-r⌋ := by omega
    have h2 : ((-n : ℤ) : ℝ) ≤ -r := Int.le_floor.mp h1
    push_cast at h2
    linarith
  · intro h
    have h1 : ((-n : ℤ) : ℝ) ≤ -r := by push_cast; linarith
    have h2 : (-n : ℤ) ≤ ⌊-r⌋ := Int.le_floor.mpr h1
    omega

private lemma continuum_pow_nat {n : ℕ} (hn : 1 ≤ n) : 𝔠 ^ n = 𝔠 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ, ih (by omega), Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]

private lemma two_pow_continuum_eq_beth_two : (2 : Cardinal) ^ 𝔠 = Cardinal.beth 2 := by
  have h2 : (2 : Ordinal) = 1 + 1 := one_add_one_eq_two.symm
  rw [← Cardinal.beth_one, h2, Cardinal.beth_add_one]

/-- Cartesian box $\{x \in \mathbb{R}^n \mid \forall j, x_j \in A_j\}$. -/
def euclideanBox {n : ℕ} (A : Fin n → Set ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j, x j ∈ A j}

lemma euclideanBox_def {n : ℕ} (A : Fin n → Set ℝ) :
    euclideanBox A = {x | ∀ j, x j ∈ A j} := by
  unfold euclideanBox
  rfl

private lemma measurableSet_euclideanBox {n : ℕ} {A : Fin n → Set ℝ}
    (hA : ∀ j, MeasurableSet (A j)) :
    MeasurableSet (euclideanBox A) := by
  have hpre : euclideanBox A = (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' (Set.univ.pi A) := by
    ext x
    simp [euclideanBox_def]
  rw [hpre]
  exact (MeasurableSet.univ_pi hA).preimage
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable

private lemma volume_euclideanBox {n : ℕ} {A : Fin n → Set ℝ}
    (hA : ∀ j, MeasurableSet (A j)) :
    volume (euclideanBox A) = ∏ j : Fin n, volume (A j) := by
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' euclideanBox A = Set.univ.pi A := by
    ext f
    simp [euclideanBox_def]
  rw [← hmp.measure_preimage (measurableSet_euclideanBox hA).nullMeasurableSet,
    hpre, volume_pi_pi]

private lemma volume_smul_euclidean_of_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume (c • S) = ENNReal.ofReal (c ^ n) * volume S := by
  have hsmul := Measure.addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) c S
  rw [hsmul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc n)]

private lemma volume_image_add_right_real {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ) :
    volume ((fun y : ℝ ↦ y + c) '' S) = volume S := by
  have hpre : (fun y : ℝ ↦ y + c) '' S = (fun y : ℝ ↦ y + (-c)) ⁻¹' S := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; convert hx using 1; ring
    · intro hy; refine ⟨y + (-c), hy, by ring⟩
  rw [hpre]
  exact (measurePreserving_add_right volume (-c)).measure_preimage hS.nullMeasurableSet

private lemma smallInductiveDimension_eq_zero_of_le_zero_euclidean {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty)
    (hle : smallInductiveDimension S ≤ 0) :
    smallInductiveDimension S = 0 := by
  have : Nonempty S := hS.to_subtype
  have : ZeroDimensionalSpace S :=
    smallInductiveDimension_le_zero_iff_zeroDimensionalSpace.mp hle
  exact smallInductiveDimension_eq_zero_of_zeroDimensionalSpace (X := S)

private lemma dimH_diag_affine_image_euclideanBox {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j, c j ≠ 0)
    (d : Fin n → ℝ) (A : Fin n → Set ℝ) :
    dimH (euclideanBox fun j ↦ (fun x : ℝ ↦ c j * x + d j) '' A j) = dimH (euclideanBox A) := by
  let dVec : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm d
  have himg : euclideanBox (fun j ↦ (fun x : ℝ ↦ c j * x + d j) '' A j) =
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ c j * x j + dVec j) ''
        euclideanBox A := by
    ext x
    simp only [euclideanBox_def, mem_ofPred_eq, mem_image, dVec]
    constructor
    · intro hx
      choose z hz heq using hx
      refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm z, fun j ↦ by simpa using hz j, ?_⟩
      ext j
      simpa using heq j
    · rintro ⟨z, hz, rfl⟩ j
      exact ⟨z j, hz j, by simp⟩
  rw [himg]
  exact dimH_diag_affine_image_euclidean c hc dVec (euclideanBox A)

/-! ### Lemma 3.3: Table 2 Scaling Adjustment and Continuum Families in `ℝ^n` -/

/-- Counterexample demonstrating the scaling discrepancy in `Table 2` (`main.tex:296`): in
$\mathbb{R}^n$ ($n \ge 2$), scaling a set of $n$-dimensional Lebesgue measure $l^n$ by
$(1/l)^{n-1}$ yields Lebesgue measure $((1/l)^{n-1})^n \cdot l^n = l^{-n(n-2)} \ne l$ whenever
$l > 0$ and $l \ne 1$, whereas scaling by $(1/l)^{(n-1)/n}$ yields Lebesgue measure $l$. -/
theorem not_table2_unscaled_power_volume {n : ℕ} (hn : 2 ≤ n) {l : ℝ} (hl0 : 0 < l)
    (hl1 : l ≠ 1) :
    ENNReal.ofReal (((1 / l) ^ (n - 1)) ^ n) * ENNReal.ofReal (l ^ n) ≠ ENNReal.ofReal l := by
  intro h
  have hprod : (((1 / l) ^ (n - 1)) ^ n) * (l ^ n) = l := by
    have h1 : ENNReal.ofReal ((((1 / l) ^ (n - 1)) ^ n) * (l ^ n)) = ENNReal.ofReal l := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact h
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (le_of_lt hl0)).mp h1
  have hpow : (((1 / l) ^ (n - 1)) ^ n) * (l ^ n) = (l ^ (n * (n - 1)))⁻¹ * (l ^ n) := by
    rw [one_div, inv_pow, inv_pow, ← pow_mul, mul_comm (n - 1) n]
  rw [hpow] at hprod
  have hlt : n < n * (n - 1) + 1 := by
    have : 2 ≤ n := hn
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hmul_eq : l ^ n = l ^ (n * (n - 1) + 1) := by
    have hne : l ^ (n * (n - 1)) ≠ 0 := pow_ne_zero _ hl0.ne'
    calc l ^ n = l ^ (n * (n - 1)) * ((l ^ (n * (n - 1)))⁻¹ * l ^ n) := by
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      _ = l ^ (n * (n - 1)) * l := by rw [hprod]
      _ = l ^ (n * (n - 1) + 1) := by rw [pow_succ]
  have heq_exp : n = n * (n - 1) + 1 := by
    rcases lt_trichotomy l 1 with hl_lt | rfl | hl_gt
    · exact (pow_right_strictAnti₀ hl0 hl_lt).injective hmul_eq
    · exact absurd rfl hl1
    · exact (pow_right_strictMono₀ hl_gt).injective hmul_eq
  omega

/-- Coordinate-level family from `Table 1` (`main.tex:272-286`) for `Lemma 3.3`:
for $r > 0$, $l \ge 0$, $n \ge 1$ with $r \le n$, and $I \subseteq \mathbb{N}$:
- if $l = 0$ and $r < n$, returns $F_{r/n, 0}^I$ (`eq. 13`);
- if $l = 0$ and $r = n$, returns ${F^*}_{1, 0}^I$ (`eq. 14`);
- if $l > 0$, returns ${F^*}_{1, l}^I$ (`eq. 15`). -/
noncomputable def tableOneCoordFractal (r l : ℝ) (n : ℕ) (I : Set ℕ) : Set ℝ :=
  if l = 0 then
    if r < (n : ℝ) then
      oneDimFractalZeroMeasureFamily (r / (n : ℝ)) I
    else
      oneDimFractalFullDimZeroMeasureFamily I
  else
    oneDimFractalPosMeasureFamily l I

/-- Repaired scaling factor $(1 / l)^{(n - 1)/n}$ for `Table 2` (`main.tex:296`, cell
$(r \in \mathbb{N}, l > 0)$), whose $n$-th power equals $(1 / l)^{n - 1}$ so that scaling
$\prod_{j=1}^n {F^*}_{1,l}^{I_j}$ produces $n$-dimensional Lebesgue measure $l$. -/
noncomputable def tableTwoPosMeasureScale (l : ℝ) (n : ℕ) : ℝ :=
  (1 / l) ^ (((n : ℝ) - 1) / (n : ℝ))

theorem tableTwoPosMeasureScale_pos {l : ℝ} (hl0 : 0 < l) (n : ℕ) :
    0 < tableTwoPosMeasureScale l n :=
  Real.rpow_pos_of_pos (one_div_pos.mpr hl0) _

theorem tableTwoPosMeasureScale_pow {l : ℝ} (hl0 : 0 < l) {n : ℕ} (hn : 1 ≤ n) :
    tableTwoPosMeasureScale l n ^ n * l ^ n = l := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow_n : tableTwoPosMeasureScale l n ^ n = (1 / l) ^ (n - 1) := by
    unfold tableTwoPosMeasureScale
    rw [← Real.rpow_natCast ((1 / l) ^ (((n : ℝ) - 1) / (n : ℝ))) n,
      ← Real.rpow_mul (by positivity)]
    have hdiv : (((n : ℝ) - 1) / (n : ℝ)) * (n : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp [hn_pos.ne']
    rw [hdiv, Real.rpow_natCast]
  rw [hpow_n, one_div, inv_pow]
  have hsplit : l ^ n = l ^ (n - 1) * l := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ]
  rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hl0.ne'), one_mul]

/-- Construction of the continuum family of fractals in $\mathbb{R}^n$ (`Table 2`,
`main.tex:289-302`) for `Lemma 3.3`:
- if $l = 0$, the Cartesian box $\prod_{j=1}^n \text{tableOneCoordFractal } r\ 0\ n\ I_j$;
- if $l > 0$, the scaled Cartesian box
  $(1 / l)^{(n - 1)/n} \cdot \prod_{j=1}^n {F^*}_{1, l}^{I_j}$. -/
noncomputable def euclideanFractalFamily (r l : ℝ) (n : ℕ) (I : Fin n → Set ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  if l = 0 then
    euclideanBox fun j ↦ tableOneCoordFractal r 0 n (I j)
  else
    tableTwoPosMeasureScale l n • euclideanBox fun j ↦ oneDimFractalPosMeasureFamily l (I j)

private lemma tableOneCoordFractal_nonempty {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) {I : Set ℕ} (hI : I.Nonempty) :
    (tableOneCoordFractal r l n I).Nonempty := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold tableOneCoordFractal
  split_ifs with hl hlt
  · obtain ⟨m, hm⟩ := hI
    have hr'0 : 0 < r / (n : ℝ) := div_pos hr0 hn_pos
    have hr'1 : r / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hlt
    refine ⟨(1 / 2 : ℝ) ^ (m + 1) * 0 + (1 / 2 : ℝ) ^ (m + 1), ?_⟩
    rw [oneDimFractalZeroMeasureFamily_def]
    exact mem_iUnion₂.mpr ⟨m, hm,
      ⟨0, zero_mem_oneDimFractalZeroMeasure hr'0 hr'1 (by omega : 1 ≤ m + 1), rfl⟩⟩
  · obtain ⟨m, hm⟩ := hI
    have hr0' : 0 < ((0 : ℕ) + 1 : ℝ) / ((0 : ℕ) + 2 : ℝ) := by positivity
    have hr1' : ((0 : ℕ) + 1 : ℝ) / ((0 : ℕ) + 2 : ℝ) < 1 := by norm_num
    refine ⟨(1 / 2 : ℝ) ^ ((0 : ℕ) + 1) *
        ((1 / 2 : ℝ) ^ (m + 1) * 0 + (1 / 2 : ℝ) ^ (m + 1)) +
        (1 / 2 : ℝ) ^ ((0 : ℕ) + 1), ?_⟩
    rw [oneDimFractalFullDimZeroMeasureFamily_def]
    refine mem_iUnion.mpr ⟨0, ⟨_, ?_, rfl⟩⟩
    rw [oneDimFractalZeroMeasureFamily_def]
    exact mem_iUnion₂.mpr ⟨m, hm,
      ⟨0, zero_mem_oneDimFractalZeroMeasure hr0' hr1' (by omega : 1 ≤ m + 1), rfl⟩⟩
  · exact oneDimFractalPosMeasureFamily_nonempty (lt_of_le_of_ne hl0 (Ne.symm hl)) hI

private lemma euclideanFractalFamily_nonempty {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) {I : Fin n → Set ℕ} (hI : ∀ j, (I j).Nonempty) :
    (euclideanFractalFamily r l n I).Nonempty := by
  have hex : ∀ j : Fin n, ∃ y : ℝ, y ∈ tableOneCoordFractal r l n (I j) :=
    fun j ↦ tableOneCoordFractal_nonempty hr0 hl0 hn (hI j)
  choose y hy using hex
  unfold euclideanFractalFamily
  split_ifs with hl
  · exact ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm y, fun j ↦ by simpa [hl] using hy j⟩
  · refine ⟨tableTwoPosMeasureScale l n • (EuclideanSpace.equiv (Fin n) ℝ).symm y,
      ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm y, fun j ↦ ?_, rfl⟩⟩
    have hyj := hy j
    unfold tableOneCoordFractal at hyj
    simpa [hl] using hyj

private lemma measurableSet_tableOneCoordFractal (r l : ℝ) (n : ℕ) (I : Set ℕ) :
    MeasurableSet (tableOneCoordFractal r l n I) := by
  unfold tableOneCoordFractal
  split_ifs with hl hlt
  · rw [oneDimFractalZeroMeasureFamily_def, biUnion_eq_iUnion]
    refine MeasurableSet.iUnion fun m ↦ ?_
    have hc_ne : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (m.1 + 1)) hc_ne).trans
      (Homeomorph.addRight ((1 / 2 : ℝ) ^ (m.1 + 1)))
    have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m.1 + 1) * x + (1 / 2 : ℝ) ^ (m.1 + 1)) ''
        oneDimFractalZeroMeasure (r / (n : ℝ)) (m.1 + 1) =
        e '' oneDimFractalZeroMeasure (r / (n : ℝ)) (m.1 + 1) := by
      ext y; simp [e]
    rw [heq]
    exact (e.isClosed_image.mpr (isClosed_oneDimFractalZeroMeasure _ _)).measurableSet
  · rw [oneDimFractalFullDimZeroMeasureFamily_def]
    refine MeasurableSet.iUnion fun k ↦ ?_
    rw [oneDimFractalZeroMeasureFamily_def, biUnion_eq_iUnion]
    have hunion : (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (k + 1) * x + (1 / 2 : ℝ) ^ (k + 1)) ''
        (⋃ m : I, (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m.1 + 1) * x + (1 / 2 : ℝ) ^ (m.1 + 1)) ''
          oneDimFractalZeroMeasure ((k + 1 : ℝ) / (k + 2 : ℝ)) (m.1 + 1)) =
        ⋃ m : I, (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (k + 1) * x + (1 / 2 : ℝ) ^ (k + 1)) ''
          ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m.1 + 1) * x + (1 / 2 : ℝ) ^ (m.1 + 1)) ''
            oneDimFractalZeroMeasure ((k + 1 : ℝ) / (k + 2 : ℝ)) (m.1 + 1)) :=
      image_iUnion
    rw [hunion]
    refine MeasurableSet.iUnion fun m ↦ ?_
    have hc1 : ((1 / 2 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
    have hc2 : ((1 / 2 : ℝ) ^ (m.1 + 1)) ≠ 0 := by positivity
    let e1 : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (k + 1)) hc1).trans
      (Homeomorph.addRight ((1 / 2 : ℝ) ^ (k + 1)))
    let e2 : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (m.1 + 1)) hc2).trans
      (Homeomorph.addRight ((1 / 2 : ℝ) ^ (m.1 + 1)))
    have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (k + 1) * x + (1 / 2 : ℝ) ^ (k + 1)) ''
          ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m.1 + 1) * x + (1 / 2 : ℝ) ^ (m.1 + 1)) ''
            oneDimFractalZeroMeasure ((k + 1 : ℝ) / (k + 2 : ℝ)) (m.1 + 1)) =
        e1 '' (e2 '' oneDimFractalZeroMeasure ((k + 1 : ℝ) / (k + 2 : ℝ)) (m.1 + 1)) := by
      ext y; simp [e1, e2]
    rw [heq]
    exact (e1.isClosed_image.mpr
      (e2.isClosed_image.mpr (isClosed_oneDimFractalZeroMeasure _ _))).measurableSet
  · exact measurableSet_oneDimFractalPosMeasureFamily l I

theorem volume_euclideanFractalFamily {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) {I : Fin n → Set ℕ} (hI : ∀ j, (I j).Nonempty) :
    volume (euclideanFractalFamily r l n I) = ENNReal.ofReal l := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfin0 : Fin n := ⟨0, by omega⟩
  unfold euclideanFractalFamily
  split_ifs with hl
  · subst hl
    have hmeas : ∀ j, MeasurableSet (tableOneCoordFractal r 0 n (I j)) :=
      fun j ↦ measurableSet_tableOneCoordFractal r 0 n (I j)
    rw [volume_euclideanBox hmeas, ENNReal.ofReal_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ hfin0) ?_
    unfold tableOneCoordFractal
    simp only [↓reduceIte]
    split_ifs with hlt
    · exact volume_oneDimFractalZeroMeasureFamily
        (div_pos hr0 hn_pos) ((div_lt_one hn_pos).mpr hlt) (I hfin0)
    · exact volume_oneDimFractalFullDimZeroMeasureFamily (I hfin0)
  · have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl)
    have hmeas : ∀ j, MeasurableSet (oneDimFractalPosMeasureFamily l (I j)) :=
      fun j ↦ measurableSet_oneDimFractalPosMeasureFamily l (I j)
    rw [volume_smul_euclidean_of_pos (tableTwoPosMeasureScale_pos hl_pos n),
      volume_euclideanBox hmeas]
    simp_rw [volume_oneDimFractalPosMeasureFamily hl_pos (hI _)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (le_of_lt hl_pos),
      ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt (tableTwoPosMeasureScale_pos hl_pos n)) n),
      tableTwoPosMeasureScale_pow hl_pos hn]

theorem smallInductiveDimension_euclideanFractalFamily {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) {I : Fin n → Set ℕ} (hI : ∀ j, (I j).Nonempty) :
    smallInductiveDimension (euclideanFractalFamily r l n I) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine smallInductiveDimension_eq_zero_of_le_zero_euclidean
    (euclideanFractalFamily_nonempty hr0 hl0 hn hI) ?_
  have hz_coord : ∀ j : Fin n, ZeroDimensionalSpace (tableOneCoordFractal r l n (I j)) := by
    intro j
    rw [← smallInductiveDimension_le_zero_iff_zeroDimensionalSpace]
    by_cases hl : l = 0
    · by_cases hlt : r < (n : ℝ)
      · have h_eq : tableOneCoordFractal r l n (I j) =
            oneDimFractalZeroMeasureFamily (r / (n : ℝ)) (I j) := by
          unfold tableOneCoordFractal
          simp [hl, hlt]
        rw [h_eq]
        exact (smallInductiveDimension_oneDimFractalZeroMeasureFamily
          (div_pos hr0 hn_pos) ((div_lt_one hn_pos).mpr hlt) (hI j)).le
      · have h_eq : tableOneCoordFractal r l n (I j) =
            oneDimFractalFullDimZeroMeasureFamily (I j) := by
          unfold tableOneCoordFractal
          simp [hl, hlt]
        rw [h_eq]
        exact (smallInductiveDimension_oneDimFractalFullDimZeroMeasureFamily (hI j)).le
    · have h_eq : tableOneCoordFractal r l n (I j) = oneDimFractalPosMeasureFamily l (I j) := by
        unfold tableOneCoordFractal
        simp [hl]
      rw [h_eq]
      exact (smallInductiveDimension_oneDimFractalPosMeasureFamily
        (lt_of_le_of_ne hl0 (Ne.symm hl)) (hI j)).le
  by_cases hl : l = 0
  · subst hl
    have heq : euclideanFractalFamily r 0 n I =
        euclideanBox fun j ↦ tableOneCoordFractal r 0 n (I j) := by
      unfold euclideanFractalFamily
      simp
    rw [heq, euclideanBox_def, smallInductiveDimension_le_zero_iff_zeroDimensionalSpace]
    exact zeroDimensionalSpace_euclideanBox _ fun j ↦ hz_coord j
  · have hc_ne : tableTwoPosMeasureScale l n ≠ 0 :=
      (tableTwoPosMeasureScale_pos (lt_of_le_of_ne hl0 (Ne.symm hl)) n).ne'
    have heq : euclideanFractalFamily r l n I =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ tableTwoPosMeasureScale l n • x + 0) ''
          euclideanBox fun j ↦ oneDimFractalPosMeasureFamily l (I j) := by
      ext x
      simp only [euclideanFractalFamily, hl, ↓reduceIte, mem_smul_set, mem_image, add_zero]
    rw [heq, smallInductiveDimension_affine_image_euclidean hc_ne 0,
      euclideanBox_def, smallInductiveDimension_le_zero_iff_zeroDimensionalSpace]
    exact zeroDimensionalSpace_euclideanBox _ fun j ↦ by
      have hz := hz_coord j
      have h_eq : tableOneCoordFractal r l n (I j) = oneDimFractalPosMeasureFamily l (I j) := by
        unfold tableOneCoordFractal
        simp [hl]
      rwa [← h_eq]

theorem dimH_euclideanFractalFamily {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) (hrn : r ≤ (n : ℝ)) {I : Fin n → Set ℕ} (hI : ∀ j, (I j).Nonempty) :
    dimH (euclideanFractalFamily r l n I) =
      if l = 0 then ENNReal.ofReal r else (n : ℝ≥0∞) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  split_ifs with hl
  · subst hl
    by_cases hlt : r < (n : ℝ)
    · have hr'0 : 0 < r / (n : ℝ) := div_pos hr0 hn_pos
      have hr'1 : r / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hlt
      have hbox_eq : euclideanFractalFamily r 0 n I =
          ⋃ m : ∀ j : Fin n, I j, euclideanBox fun j ↦
            (fun x : ℝ ↦ (1 / 2 : ℝ) ^ ((m j).1 + 1) * x + (1 / 2 : ℝ) ^ ((m j).1 + 1)) ''
              oneDimFractalZeroMeasure (r / (n : ℝ)) ((m j).1 + 1) := by
        ext x
        simp only [euclideanFractalFamily, ↓reduceIte, euclideanBox_def, tableOneCoordFractal,
          hlt, oneDimFractalZeroMeasureFamily_def, mem_ofPred_eq, mem_iUnion, mem_image]
        constructor
        · intro hx
          choose m hm_ex using hx
          have hm : ∀ j, m j ∈ I j := fun j ↦ (hm_ex j).1
          choose z hz heq using fun j ↦ (hm_ex j).2
          exact ⟨fun j ↦ ⟨m j, hm j⟩, fun j ↦ ⟨z j, hz j, heq j⟩⟩
        · rintro ⟨m, hx⟩ j
          rcases hx j with ⟨z, hz, heq⟩
          exact ⟨(m j).1, (m j).2, ⟨z, hz, heq⟩⟩
      have : Nonempty (∀ j : Fin n, I j) := ⟨fun j ↦ ⟨(hI j).some, (hI j).some_mem⟩⟩
      rw [hbox_eq, dimH_iUnion_countable]
      have hpiece : ∀ m : ∀ j : Fin n, I j,
          dimH (euclideanBox fun j ↦
            (fun x : ℝ ↦ (1 / 2 : ℝ) ^ ((m j).1 + 1) * x + (1 / 2 : ℝ) ^ ((m j).1 + 1)) ''
              oneDimFractalZeroMeasure (r / (n : ℝ)) ((m j).1 + 1)) =
            ENNReal.ofReal r := by
        intro m
        rw [dimH_diag_affine_image_euclideanBox (fun _ ↦ by positivity)]
        have hbox_cantor : euclideanBox (fun j ↦
              oneDimFractalZeroMeasure (r / (n : ℝ)) ((m j).1 + 1)) =
            {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n,
              x j ∈ uniformCantorSet (geometricRemovingSeq ((m j).1 + 1)
                (geometricRatioOfDimH (r / (n : ℝ)) ((m j).1 + 1)) 0) ((m j).1 + 1)} := by
          ext x
          simp [euclideanBox_def, oneDimFractalZeroMeasure_def]
        rw [hbox_cantor, dimH_euclideanBox_geometricCantor
          (fun j ↦ (m j).1 + 1) (fun _ ↦ by omega)
          (fun j ↦ geometricRatioOfDimH (r / (n : ℝ)) ((m j).1 + 1))
          (fun _ ↦ 0)
          (fun _ ↦ geometricRatioOfDimH_pos _ _)
          (fun _ ↦ geometricRatioOfDimH_lt hr'0 hr'1 (by omega))
          (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one)]
        have hcoord_dim : ∀ j : Fin n,
            dimH (uniformCantorSet (geometricRemovingSeq ((m j).1 + 1)
              (geometricRatioOfDimH (r / (n : ℝ)) ((m j).1 + 1)) 0) ((m j).1 + 1)) =
              ENNReal.ofReal (r / (n : ℝ)) := fun j ↦ by
          rw [← oneDimFractalZeroMeasure_def, dimH_oneDimFractalZeroMeasure hr'0 hr'1 (by omega)]
        simp_rw [hcoord_dim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
          mul_div_cancel₀ r hn_pos.ne']
      simp_rw [hpiece]
      exact ciSup_const
    · have hr_eq : r = (n : ℝ) := le_antisymm hrn (le_of_not_gt hlt)
      subst hr_eq
      have hbox_eq : euclideanFractalFamily (n : ℝ) 0 n I =
          ⋃ p : (Fin n → ℕ) × (∀ j : Fin n, I j), euclideanBox fun j ↦
            (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (p.1 j + 1) * x + (1 / 2 : ℝ) ^ (p.1 j + 1)) ''
              ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ ((p.2 j).1 + 1) * x +
                (1 / 2 : ℝ) ^ ((p.2 j).1 + 1)) ''
                oneDimFractalZeroMeasure ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) ((p.2 j).1 + 1)) := by
        ext x
        simp only [euclideanFractalFamily, ↓reduceIte, euclideanBox_def, tableOneCoordFractal,
          lt_self_iff_false, oneDimFractalFullDimZeroMeasureFamily_def,
          oneDimFractalZeroMeasureFamily_def, mem_ofPred_eq, mem_iUnion, mem_image,
          exists_prop, Prod.exists]
        constructor
        · intro hx
          choose k y hm_ex heq1 using hx
          choose m hm z hz heq2 using hm_ex
          exact ⟨k, fun j ↦ ⟨m j, hm j⟩, fun j ↦ ⟨_, ⟨z j, hz j, heq2 j⟩, heq1 j⟩⟩
        · rintro ⟨k, m, hx⟩ j
          rcases hx j with ⟨_, ⟨z, hz, heq2⟩, heq1⟩
          exact ⟨k j, _, ⟨(m j).1, (m j).2, z, hz, heq2⟩, heq1⟩
      have : Nonempty ((Fin n → ℕ) × (∀ j : Fin n, I j)) :=
        ⟨(fun _ ↦ 0, fun j ↦ ⟨(hI j).some, (hI j).some_mem⟩)⟩
      rw [hbox_eq, dimH_iUnion_countable]
      have hpiece : ∀ p : (Fin n → ℕ) × (∀ j : Fin n, I j),
          dimH (euclideanBox fun j ↦
            (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (p.1 j + 1) * x + (1 / 2 : ℝ) ^ (p.1 j + 1)) ''
              ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ ((p.2 j).1 + 1) * x +
                (1 / 2 : ℝ) ^ ((p.2 j).1 + 1)) ''
                oneDimFractalZeroMeasure ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) ((p.2 j).1 + 1))) =
            ENNReal.ofReal (∑ j : Fin n, ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ))) := by
        intro p
        rw [dimH_diag_affine_image_euclideanBox (fun _ ↦ by positivity),
          dimH_diag_affine_image_euclideanBox (fun _ ↦ by positivity)]
        have hbox_cantor : euclideanBox (fun j ↦
              oneDimFractalZeroMeasure ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) ((p.2 j).1 + 1)) =
            {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n,
              x j ∈ uniformCantorSet (geometricRemovingSeq ((p.2 j).1 + 1)
                (geometricRatioOfDimH ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) ((p.2 j).1 + 1)) 0)
                ((p.2 j).1 + 1)} := by
          ext x
          simp [euclideanBox_def, oneDimFractalZeroMeasure_def]
        rw [hbox_cantor, dimH_euclideanBox_geometricCantor
          (fun j ↦ (p.2 j).1 + 1) (fun _ ↦ by omega)
          (fun j ↦ geometricRatioOfDimH ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) ((p.2 j).1 + 1))
          (fun _ ↦ 0)
          (fun _ ↦ geometricRatioOfDimH_pos _ _)
          (fun j ↦ geometricRatioOfDimH_lt
            (by positivity) (by rw [div_lt_one (by positivity)]; linarith) (by omega))
          (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one)]
        have hcoord_dim : ∀ j : Fin n,
            dimH (uniformCantorSet (geometricRemovingSeq ((p.2 j).1 + 1)
              (geometricRatioOfDimH ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) ((p.2 j).1 + 1)) 0)
              ((p.2 j).1 + 1)) =
              ENNReal.ofReal ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) := fun j ↦ by
          rw [← oneDimFractalZeroMeasure_def,
            dimH_oneDimFractalZeroMeasure (by positivity)
              (by rw [div_lt_one (by positivity)]; linarith) (by omega)]
        simp_rw [hcoord_dim]
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      simp_rw [hpiece]
      apply le_antisymm
      · refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
        calc (∑ j : Fin n, ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)))
            ≤ ∑ _ : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ le_of_lt (by rw [div_lt_one (by positivity)]; linarith)
          _ = (n : ℝ) := by simp
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) / (ε : ℝ))
        have hN_pos : (0 : ℝ) < N + 2 := by positivity
        have hmul : (n : ℝ) < (N : ℝ) * (ε : ℝ) := (div_lt_iff₀ hε_pos).mp hN
        have h1 : (n : ℝ) / (N + 2 : ℝ) ≤ (ε : ℝ) := by
          rw [div_le_iff₀ hN_pos]; nlinarith
        have hsum_ge : (n : ℝ) ≤
            (∑ _ : Fin n, ((N + 1 : ℝ) / (N + 2 : ℝ))) + (ε : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsub : (n : ℝ) - (n : ℝ) * ((N + 1 : ℝ) / (N + 2 : ℝ)) =
              (n : ℝ) / (N + 2 : ℝ) := by
            field_simp [hN_pos.ne']; ring
          linarith
        let p₀ : (Fin n → ℕ) × (∀ j : Fin n, I j) :=
          (fun _ ↦ N, fun j ↦ ⟨(hI j).some, (hI j).some_mem⟩)
        calc ENNReal.ofReal (n : ℝ) ≤
              ENNReal.ofReal ((∑ j : Fin n, ((p₀.1 j + 1 : ℝ) / (p₀.1 j + 2 : ℝ))) + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal hsum_ge
          _ = ENNReal.ofReal (∑ j : Fin n, ((p₀.1 j + 1 : ℝ) / (p₀.1 j + 2 : ℝ))) +
                (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
          _ ≤ (⨆ p : (Fin n → ℕ) × (∀ j : Fin n, I j),
                ENNReal.ofReal (∑ j : Fin n, ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)))) +
                (ε : ℝ≥0∞) := by
            gcongr
            exact le_iSup (fun p : (Fin n → ℕ) × (∀ j : Fin n, I j) ↦
              ENNReal.ofReal (∑ j : Fin n, ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)))) p₀
  · have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl)
    have hvol_pos : 0 < volume (euclideanFractalFamily r l n I) := by
      rw [volume_euclideanFractalFamily hr0 hl0 hn hI]
      exact ENNReal.ofReal_pos.mpr hl_pos
    exact dimH_eq_finrank_of_volume_pos hvol_pos

theorem isFractal_euclideanFractalFamily {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) (hrn : r ≤ (n : ℝ)) {I : Fin n → Set ℕ} (hI : ∀ j, (I j).Nonempty) :
    IsFractal (euclideanFractalFamily r l n I) := by
  refine isFractal_of_smallInductiveDimension_eq_zero
    (euclideanFractalFamily_nonempty hr0 hl0 hn hI)
    (smallInductiveDimension_euclideanFractalFamily hr0 hl0 hn hI) ?_
  rw [dimH_euclideanFractalFamily hr0 hl0 hn hrn hI]
  split_ifs
  · exact ENNReal.ofReal_pos.mpr hr0
  · exact Nat.cast_pos.mpr (by omega)

theorem euclideanFractalFamily_injOn {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) :
    InjOn (euclideanFractalFamily r l n)
      {I : Fin n → Set ℕ | ∀ j, 0 ∈ I j ∧ (I j).Infinite} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  intro I₁ hI₁ I₂ hI₂ h
  have hI₁_ne : ∀ j, (I₁ j).Nonempty := fun j ↦ ⟨0, (hI₁ j).1⟩
  by_cases hl : l = 0
  · have hcoord_eq : ∀ j : Fin n,
        tableOneCoordFractal r 0 n (I₁ j) = tableOneCoordFractal r 0 n (I₂ j) := by
      intro j
      have hex : ∀ k : Fin n, ∃ y : ℝ, y ∈ tableOneCoordFractal r 0 n (I₁ k) :=
        fun k ↦ tableOneCoordFractal_nonempty hr0 le_rfl hn (hI₁_ne k)
      choose y hy using hex
      ext x
      let z : EuclideanSpace ℝ (Fin n) :=
        (EuclideanSpace.equiv (Fin n) ℝ).symm (Function.update y j x)
      have hz_iff : ∀ I : Fin n → Set ℕ,
          (∀ k, k ≠ j → y k ∈ tableOneCoordFractal r 0 n (I k)) →
          (x ∈ tableOneCoordFractal r 0 n (I j) ↔ z ∈ euclideanFractalFamily r l n I) := by
        intro I hother
        simp only [euclideanFractalFamily, hl, ↓reduceIte, euclideanBox_def, mem_ofPred_eq, z]
        constructor
        · intro hx k
          by_cases hkj : k = j
          · subst hkj; simpa using hx
          · simpa [hkj] using hother k hkj
        · intro hz
          simpa using hz j
      have hy_in_I₂ : ∀ k, k ≠ j → y k ∈ tableOneCoordFractal r 0 n (I₂ k) := by
        intro k _
        have hz0 : (EuclideanSpace.equiv (Fin n) ℝ).symm y ∈ euclideanFractalFamily r l n I₁ := by
          simp only [euclideanFractalFamily, hl, ↓reduceIte, euclideanBox_def, mem_ofPred_eq]
          intro m; simpa using hy m
        rw [h] at hz0
        simp only [euclideanFractalFamily, hl, ↓reduceIte, euclideanBox_def, mem_ofPred_eq] at hz0
        simpa using hz0 k
      rw [hz_iff I₁ (fun k _ ↦ hy k), hz_iff I₂ hy_in_I₂, h]
    funext j
    have hj := hcoord_eq j
    unfold tableOneCoordFractal at hj
    simp only [↓reduceIte] at hj
    split_ifs at hj with hlt
    · exact oneDimFractalZeroMeasureFamily_injective
        (div_pos hr0 hn_pos) ((div_lt_one hn_pos).mpr hlt) hj
    · exact oneDimFractalFullDimZeroMeasureFamily_injective hj
  · have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl)
    have hbox_eq : euclideanBox (fun j ↦ oneDimFractalPosMeasureFamily l (I₁ j)) =
        euclideanBox (fun j ↦ oneDimFractalPosMeasureFamily l (I₂ j)) := by
      have hc_ne : tableTwoPosMeasureScale l n ≠ 0 := (tableTwoPosMeasureScale_pos hl_pos n).ne'
      ext x
      constructor
      · intro hx
        have hmem : tableTwoPosMeasureScale l n • x ∈ euclideanFractalFamily r l n I₂ := by
          rw [← h]
          simp only [euclideanFractalFamily, hl, ↓reduceIte]
          exact ⟨x, hx, rfl⟩
        simp only [euclideanFractalFamily, hl, ↓reduceIte, mem_smul_set] at hmem
        rcases hmem with ⟨y, hy, heq⟩
        rwa [← smul_right_injective _ hc_ne heq]
      · intro hx
        have hmem : tableTwoPosMeasureScale l n • x ∈ euclideanFractalFamily r l n I₁ := by
          rw [h]
          simp only [euclideanFractalFamily, hl, ↓reduceIte]
          exact ⟨x, hx, rfl⟩
        simp only [euclideanFractalFamily, hl, ↓reduceIte, mem_smul_set] at hmem
        rcases hmem with ⟨y, hy, heq⟩
        rwa [← smul_right_injective _ hc_ne heq]
    have hcoord_eq : ∀ j : Fin n, oneDimFractalPosMeasureFamily l (I₁ j) =
        oneDimFractalPosMeasureFamily l (I₂ j) := by
      intro j
      have hex : ∀ k : Fin n, ∃ y : ℝ, y ∈ oneDimFractalPosMeasureFamily l (I₁ k) := by
        intro k
        obtain ⟨y, hy⟩ := tableOneCoordFractal_nonempty hr0 hl0 hn (hI₁_ne k)
        unfold tableOneCoordFractal at hy
        simp only [hl, ↓reduceIte] at hy
        exact ⟨y, hy⟩
      choose y hy using hex
      ext x
      let z : EuclideanSpace ℝ (Fin n) :=
        (EuclideanSpace.equiv (Fin n) ℝ).symm (Function.update y j x)
      have hy_in_I₂ : ∀ k, k ≠ j → y k ∈ oneDimFractalPosMeasureFamily l (I₂ k) := by
        intro k _
        have hz0 : (EuclideanSpace.equiv (Fin n) ℝ).symm y ∈
            euclideanBox (fun m ↦ oneDimFractalPosMeasureFamily l (I₁ m)) := by
          intro m; simpa using hy m
        rw [hbox_eq] at hz0
        simpa using hz0 k
      constructor
      · intro hx
        have hz1 : z ∈ euclideanBox (fun m ↦ oneDimFractalPosMeasureFamily l (I₁ m)) := by
          intro m
          by_cases hmj : m = j
          · subst hmj; simpa [z] using hx
          · simpa [z, hmj] using hy m
        rw [hbox_eq] at hz1
        simpa [z] using hz1 j
      · intro hx
        have hz2 : z ∈ euclideanBox (fun m ↦ oneDimFractalPosMeasureFamily l (I₂ m)) := by
          intro m
          by_cases hmj : m = j
          · subst hmj; simpa [z] using hx
          · simpa [z, hmj] using hy_in_I₂ m hmj
        rw [← hbox_eq] at hz2
        simpa [z] using hz2 j
    funext j
    exact oneDimFractalPosMeasureFamily_injOn hl_pos (hI₁ j) (hI₂ j) (hcoord_eq j)

/-- `Lemma 3.3` (`main.tex:264-303`): for any real $r > 0$, $l \ge 0$, and $n \in \mathbb{N}$ with
$-\lfloor -r \rfloor \le n$, there exists a continuum (`𝔠`) of distinct fractals in $\mathbb{R}^n$
with Hausdorff dimension $1_{\{0\}}(l) \cdot r + 1_{(0,\infty)}(l) \cdot n$ and Lebesgue
measure $l$. -/
theorem exists_continuum_fractals_euclidean {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : -⌊-r⌋ ≤ (n : ℤ)) :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin n))),
      #ℱ = 𝔠 ∧
      ∀ F ∈ ℱ,
        IsFractal F ∧
        dimH F = (if l = 0 then ENNReal.ofReal r else (n : ℝ≥0∞)) ∧
        volume F = ENNReal.ofReal l := by
  have hrn : r ≤ (n : ℝ) := neg_floor_neg_le_iff.mp hn
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hrn
    linarith
  let ℐ : Set (Set ℕ) := {I : Set ℕ | 0 ∈ I ∧ I.Infinite}
  let ℐn : Set (Fin n → Set ℕ) := {I : Fin n → Set ℕ | ∀ j, I j ∈ ℐ}
  have hmk_ℐn : #ℐn = 𝔠 := by
    have hequiv : ℐn ≃ (Fin n → ℐ) :=
      { toFun := fun I j ↦ ⟨I.1 j, I.2 j⟩
        invFun := fun f ↦ ⟨fun j ↦ (f j).1, fun j ↦ (f j).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.mk_congr hequiv, Cardinal.mk_pi, Cardinal.prod_const]
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.power_natCast]
    dsimp only [ℐ]
    rw [mk_infinite_zero_mem_set_nat, continuum_pow_nat hn1]
  refine ⟨euclideanFractalFamily r l n '' ℐn, ?_, ?_⟩
  · rw [Cardinal.mk_image_eq_of_injOn (euclideanFractalFamily r l n) ℐn
      (euclideanFractalFamily_injOn hr0 hl0 hn1)]
    exact hmk_ℐn
  · rintro _ ⟨I, hI, rfl⟩
    have hIne : ∀ j, (I j).Nonempty := fun j ↦ ⟨0, (hI j).1⟩
    exact ⟨isFractal_euclideanFractalFamily hr0 hl0 hn1 hrn hIne,
      dimH_euclideanFractalFamily hr0 hl0 hn1 hrn hIne,
      volume_euclideanFractalFamily hr0 hl0 hn1 hIne⟩

/-! ### Theorem 3.4: The General Hausdorff Dimension Theorem (`beth 2` Fractals in `ℝ^n`) -/

/-- Upper coordinate bound $M(l, n) > 0$ ensuring every fractal in
`euclideanFractalFamily r l n I` (for $0 \in I_j$) lies inside $[0, M(l, n)]^n$ and is strictly
disjoint from the translated thin Cantor dust seed `thinCantorDustSeed r l n` (`Theorem 3.4`). -/
noncomputable def euclideanFractalUpperBound (l : ℝ) (n : ℕ) : ℝ :=
  if l = 0 then 1 else 2 * tableTwoPosMeasureScale l n * (Nat.floor l + 1 : ℝ)

private lemma euclideanFractalFamily_subset_box {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) {I : Fin n → Set ℕ} (hI0 : ∀ j, 0 ∈ I j) :
    euclideanFractalFamily r l n I ⊆
      euclideanBox fun _ ↦ Icc 0 (euclideanFractalUpperBound l n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold euclideanFractalFamily euclideanFractalUpperBound
  split_ifs with hl
  · subst hl
    intro x hx j
    have hxj := hx j
    unfold tableOneCoordFractal at hxj
    simp only [↓reduceIte] at hxj
    split_ifs at hxj with hlt
    · exact oneDimFractalZeroMeasureFamily_subset_unit
        (div_pos hr0 hn_pos) ((div_lt_one hn_pos).mpr hlt) (I j) hxj
    · exact oneDimFractalFullDimZeroMeasureFamily_subset_unit (I j) hxj
  · have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl)
    have hscale_pos : 0 < tableTwoPosMeasureScale l n := tableTwoPosMeasureScale_pos hl_pos n
    rintro _ ⟨x, hx, rfl⟩ j
    have hxj := oneDimFractalPosMeasureFamily_subset_Icc hl_pos (hI0 j) (hx j)
    rw [mem_Icc] at hxj
    simp only [PiLp.smul_apply, smul_eq_mul, mem_Icc]
    refine ⟨mul_nonneg (le_of_lt hscale_pos) hxj.1, ?_⟩
    calc tableTwoPosMeasureScale l n * x j
        ≤ tableTwoPosMeasureScale l n * (2 * (Nat.floor l + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hxj.2 (le_of_lt hscale_pos)
      _ = 2 * tableTwoPosMeasureScale l n * (Nat.floor l + 1 : ℝ) := by ring

/-- Equation `(16)` seed $F_{00} = (C_{\{\beta_k(1, \beta_{00}, 0)\}}(1, 0) + M(l, n) + 1)^n
\subseteq \mathbb{R}^n$ in `Theorem 3.4` (`main.tex:316`), having $\dim_H(F_{00}) = r / 4 < r / 2$,
$\lambda_n(F_{00}) = 0$, $\dim_{\mathrm{ind}}(F_{00}) = 0$, cardinality $\mathfrak{c}$, and
$F_{00} \cap F_2 = \emptyset$ for every $F_2$ in the `Lemma 3.3` family. -/
noncomputable def thinCantorDustSeed (r l : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  euclideanBox fun _ ↦
    (fun x : ℝ ↦ x + (euclideanFractalUpperBound l n + 1)) ''
      oneDimFractalZeroMeasure (r / (4 * (n : ℝ))) 1

private lemma thinCantorDustSeed_properties {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) (hrn : r ≤ (n : ℝ)) :
    (thinCantorDustSeed r l n).Nonempty ∧
    IsClosed (thinCantorDustSeed r l n) ∧
    volume (thinCantorDustSeed r l n) = 0 ∧
    smallInductiveDimension (thinCantorDustSeed r l n) = 0 ∧
    dimH (thinCantorDustSeed r l n) < ENNReal.ofReal (r / 2) ∧
    #(thinCantorDustSeed r l n) = 𝔠 ∧
    ∀ I : Fin n → Set ℕ, (∀ j, 0 ∈ I j) →
      Disjoint (thinCantorDustSeed r l n) (euclideanFractalFamily r l n I) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr4_0 : 0 < r / (4 * (n : ℝ)) := by positivity
  have hr4_1 : r / (4 * (n : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hfin0 : Fin n := ⟨0, by omega⟩
  set shift : ℝ := euclideanFractalUpperBound l n + 1
  have hshift_gt : euclideanFractalUpperBound l n < shift := by dsimp [shift]; linarith
  have hne : (thinCantorDustSeed r l n).Nonempty := by
    refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm fun _ ↦ 0 + shift, fun _ ↦ ?_⟩
    simp only [mem_image]
    exact ⟨0, zero_mem_oneDimFractalZeroMeasure hr4_0 hr4_1 le_rfl, rfl⟩
  have hclosed : IsClosed (thinCantorDustSeed r l n) := by
    have heq : thinCantorDustSeed r l n =
        ⋂ j : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) ⁻¹'
          ((fun y : ℝ ↦ y + shift) '' oneDimFractalZeroMeasure (r / (4 * (n : ℝ))) 1) := by
      ext x
      simp [thinCantorDustSeed, euclideanBox_def, shift]
    rw [heq]
    refine isClosed_iInter fun j ↦ IsClosed.preimage (PiLp.continuous_apply 2 _ j) ?_
    exact (Homeomorph.addRight shift).isClosed_image.mpr (isClosed_oneDimFractalZeroMeasure _ 1)
  have hvol : volume (thinCantorDustSeed r l n) = 0 := by
    have hmeas : ∀ _ : Fin n, MeasurableSet
        ((fun y : ℝ ↦ y + shift) '' oneDimFractalZeroMeasure (r / (4 * (n : ℝ))) 1) := fun _ ↦
      ((Homeomorph.addRight shift).isClosed_image.mpr
        (isClosed_oneDimFractalZeroMeasure _ 1)).measurableSet
    rw [thinCantorDustSeed, volume_euclideanBox hmeas]
    refine Finset.prod_eq_zero (Finset.mem_univ hfin0) ?_
    rw [volume_image_add_right_real (isClosed_oneDimFractalZeroMeasure _ 1).measurableSet shift,
      volume_oneDimFractalZeroMeasure hr4_0 hr4_1 le_rfl]
  have hind : smallInductiveDimension (thinCantorDustSeed r l n) = 0 := by
    refine smallInductiveDimension_eq_zero_of_le_zero_euclidean hne ?_
    rw [thinCantorDustSeed, euclideanBox_def,
      smallInductiveDimension_le_zero_iff_zeroDimensionalSpace]
    refine zeroDimensionalSpace_euclideanBox _ fun _ ↦ ?_
    rw [← smallInductiveDimension_le_zero_iff_zeroDimensionalSpace]
    have himg : (fun y : ℝ ↦ y + shift) '' oneDimFractalZeroMeasure (r / (4 * (n : ℝ))) 1 =
        (fun y : ℝ ↦ 1 * y + shift) '' oneDimFractalZeroMeasure (r / (4 * (n : ℝ))) 1 := by
      ext y; simp
    rw [himg, smallInductiveDimension_affine_image_real one_ne_zero shift]
    exact (smallInductiveDimension_oneDimFractalZeroMeasure hr4_0 hr4_1 le_rfl).le
  have hdimH : dimH (thinCantorDustSeed r l n) < ENNReal.ofReal (r / 2) := by
    have hseed_eq : thinCantorDustSeed r l n =
        euclideanBox fun _ : Fin n ↦
          (fun x : ℝ ↦ 1 * x + shift) '' oneDimFractalZeroMeasure (r / (4 * (n : ℝ))) 1 := by
      ext x
      simp [thinCantorDustSeed, euclideanBox_def, shift]
    rw [hseed_eq, dimH_diag_affine_image_euclideanBox (fun _ ↦ one_ne_zero)]
    have hbox_cantor : euclideanBox (fun _ : Fin n ↦
          oneDimFractalZeroMeasure (r / (4 * (n : ℝ))) 1) =
        {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n,
          x j ∈ uniformCantorSet (geometricRemovingSeq 1
            (geometricRatioOfDimH (r / (4 * (n : ℝ))) 1) 0) 1} := by
      ext x
      simp [euclideanBox_def, oneDimFractalZeroMeasure_def]
    rw [hbox_cantor, dimH_euclideanBox_geometricCantor
      (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun _ ↦ geometricRatioOfDimH (r / (4 * (n : ℝ))) 1)
      (fun _ ↦ 0)
      (fun _ ↦ geometricRatioOfDimH_pos _ _)
      (fun _ ↦ geometricRatioOfDimH_lt hr4_0 hr4_1 le_rfl)
      (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one)]
    have hcoord_dim : ∀ j : Fin n,
        dimH (uniformCantorSet (geometricRemovingSeq 1
          (geometricRatioOfDimH (r / (4 * (n : ℝ))) 1) 0) 1) =
          ENNReal.ofReal (r / (4 * (n : ℝ))) := fun _ ↦ by
      rw [← oneDimFractalZeroMeasure_def, dimH_oneDimFractalZeroMeasure hr4_0 hr4_1 le_rfl]
    rw [Finset.sum_congr rfl fun j _ ↦ hcoord_dim j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    have hmul : (n : ℝ) * (r / (4 * (n : ℝ))) = r / 4 := by
      field_simp [hn_pos.ne']
    rw [hmul, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have hmk : #(thinCantorDustSeed r l n) = 𝔠 := by
    have hrem := isRemovingSeq_geometricRemovingSeq
      (geometricRatioOfDimH_pos (r / (4 * (n : ℝ))) 1)
      (geometricRatioOfDimH_lt hr4_0 hr4_1 le_rfl) le_rfl zero_lt_one
    have hmk_coord : #((fun y : ℝ ↦ y + shift) ''
        oneDimFractalZeroMeasure (r / (4 * (n : ℝ))) 1) = 𝔠 := by
      rw [Cardinal.mk_image_eq (add_left_injective shift), oneDimFractalZeroMeasure_def]
      exact mk_uniformCantorSet hrem le_rfl
    have hequiv : thinCantorDustSeed r l n ≃
        (Fin n → (fun y : ℝ ↦ y + shift) '' oneDimFractalZeroMeasure (r / (4 * (n : ℝ))) 1) :=
      { toFun := fun x j ↦ ⟨x.1 j, x.2 j⟩
        invFun := fun f ↦ ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (f j).1,
          fun j ↦ by simpa [shift] using (f j).2⟩
        left_inv := fun x ↦ by ext j; simp
        right_inv := fun f ↦ by ext j; simp }
    rw [Cardinal.mk_congr hequiv, Cardinal.mk_pi, Cardinal.prod_const]
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.power_natCast]
    rw [hmk_coord, continuum_pow_nat hn]
  have hdisj : ∀ I : Fin n → Set ℕ, (∀ j, 0 ∈ I j) →
      Disjoint (thinCantorDustSeed r l n) (euclideanFractalFamily r l n I) := by
    intro I hI0
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 hfin0 with ⟨y, hy, heqy⟩
    have hy01 := oneDimFractalZeroMeasure_subset_unit hr4_0 hr4_1 le_rfl hy
    have hx2_0 := euclideanFractalFamily_subset_box hr0 hl0 hn hI0 hx2 hfin0
    dsimp only at hx2_0 heqy
    linarith [hy01.1, hx2_0.2]
  exact ⟨hne, hclosed, hvol, hind, hdimH, hmk, hdisj⟩

private lemma isClosed_euclideanBox {n : ℕ} {A : Fin n → Set ℝ} (hA : ∀ j, IsClosed (A j)) :
    IsClosed (euclideanBox A) := by
  have heq : euclideanBox A = ⋂ j : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) ⁻¹' A j := by
    ext x
    simp [euclideanBox_def]
  rw [heq]
  exact isClosed_iInter fun j ↦ (hA j).preimage (PiLp.continuous_apply 2 _ j)

private lemma exists_countable_isClosed_cover_euclideanFractalFamily (r l : ℝ) (n : ℕ)
    (I : Fin n → Set ℕ) :
    ∃ (κ : Type) (_ : Countable κ) (B : κ → Set (EuclideanSpace ℝ (Fin n))),
      (∀ k, IsClosed (B k)) ∧ euclideanFractalFamily r l n I = ⋃ k, B k := by
  by_cases hl : l = 0
  · by_cases hlt : r < (n : ℝ)
    · refine ⟨∀ j : Fin n, I j, inferInstance,
        fun m ↦ euclideanBox fun j ↦
          (fun x : ℝ ↦ (1 / 2 : ℝ) ^ ((m j).1 + 1) * x + (1 / 2 : ℝ) ^ ((m j).1 + 1)) ''
            oneDimFractalZeroMeasure (r / (n : ℝ)) ((m j).1 + 1),
        fun m ↦ isClosed_euclideanBox fun j ↦ ?_, ?_⟩
      · have hc_ne : ((1 / 2 : ℝ) ^ ((m j).1 + 1)) ≠ 0 := by positivity
        let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ ((m j).1 + 1)) hc_ne).trans
          (Homeomorph.addRight ((1 / 2 : ℝ) ^ ((m j).1 + 1)))
        have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) ^ ((m j).1 + 1) * x +
              (1 / 2 : ℝ) ^ ((m j).1 + 1)) ''
            oneDimFractalZeroMeasure (r / (n : ℝ)) ((m j).1 + 1) =
            e '' oneDimFractalZeroMeasure (r / (n : ℝ)) ((m j).1 + 1) := by
          ext y; simp [e]
        rw [heq]
        exact e.isClosed_image.mpr (isClosed_oneDimFractalZeroMeasure _ _)
      · ext x
        simp only [euclideanFractalFamily, hl, ↓reduceIte, euclideanBox_def,
          tableOneCoordFractal, hlt, oneDimFractalZeroMeasureFamily_def, mem_ofPred_eq,
          mem_iUnion, mem_image]
        constructor
        · intro hx
          choose m hm_ex using hx
          choose z hz heq using fun j ↦ (hm_ex j).2
          exact ⟨fun j ↦ ⟨m j, (hm_ex j).1⟩, fun j ↦ ⟨z j, hz j, heq j⟩⟩
        · rintro ⟨m, hx⟩ j
          rcases hx j with ⟨z, hz, heq⟩
          exact ⟨(m j).1, (m j).2, ⟨z, hz, heq⟩⟩
    · refine ⟨(Fin n → ℕ) × (∀ j : Fin n, I j), inferInstance,
        fun p ↦ euclideanBox fun j ↦
          (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (p.1 j + 1) * x + (1 / 2 : ℝ) ^ (p.1 j + 1)) ''
            ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ ((p.2 j).1 + 1) * x +
              (1 / 2 : ℝ) ^ ((p.2 j).1 + 1)) ''
              oneDimFractalZeroMeasure ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) ((p.2 j).1 + 1)),
        fun p ↦ isClosed_euclideanBox fun j ↦ ?_, ?_⟩
      · have hc1 : ((1 / 2 : ℝ) ^ (p.1 j + 1)) ≠ 0 := by positivity
        have hc2 : ((1 / 2 : ℝ) ^ ((p.2 j).1 + 1)) ≠ 0 := by positivity
        let e1 : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ (p.1 j + 1)) hc1).trans
          (Homeomorph.addRight ((1 / 2 : ℝ) ^ (p.1 j + 1)))
        let e2 : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((1 / 2 : ℝ) ^ ((p.2 j).1 + 1)) hc2).trans
          (Homeomorph.addRight ((1 / 2 : ℝ) ^ ((p.2 j).1 + 1)))
        have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (p.1 j + 1) * x +
              (1 / 2 : ℝ) ^ (p.1 j + 1)) ''
            ((fun x : ℝ ↦ (1 / 2 : ℝ) ^ ((p.2 j).1 + 1) * x +
              (1 / 2 : ℝ) ^ ((p.2 j).1 + 1)) ''
              oneDimFractalZeroMeasure ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) ((p.2 j).1 + 1)) =
            e1 '' (e2 ''
              oneDimFractalZeroMeasure ((p.1 j + 1 : ℝ) / (p.1 j + 2 : ℝ)) ((p.2 j).1 + 1)) := by
          ext y; simp [e1, e2]
        rw [heq]
        exact e1.isClosed_image.mpr (e2.isClosed_image.mpr (isClosed_oneDimFractalZeroMeasure _ _))
      · ext x
        simp only [euclideanFractalFamily, hl, ↓reduceIte, euclideanBox_def,
          tableOneCoordFractal, hlt, oneDimFractalFullDimZeroMeasureFamily_def,
          oneDimFractalZeroMeasureFamily_def, mem_ofPred_eq, mem_iUnion, mem_image,
          exists_prop, Prod.exists]
        constructor
        · intro hx
          choose k y hm_ex heq1 using hx
          choose m hm z hz heq2 using hm_ex
          exact ⟨k, fun j ↦ ⟨m j, hm j⟩, fun j ↦ ⟨_, ⟨z j, hz j, heq2 j⟩, heq1 j⟩⟩
        · rintro ⟨k, m, hx⟩ j
          rcases hx j with ⟨_, ⟨z, hz, heq2⟩, heq1⟩
          exact ⟨k j, _, ⟨(m j).1, (m j).2, z, hz, heq2⟩, heq1⟩
  · choose B hB_cl hB_eq using fun j ↦
      exists_countable_isClosed_cover_oneDimFractalPosMeasureFamily l (I j)
    refine ⟨∀ j : Fin n, I j, inferInstance,
      fun m ↦ tableTwoPosMeasureScale l n • euclideanBox fun j ↦ B j (m j),
      fun m ↦ ?_, ?_⟩
    · dsimp only
      have hcl : IsClosed (euclideanBox fun j ↦ B j (m j)) :=
        isClosed_euclideanBox fun j ↦ hB_cl j (m j)
      by_cases hc : tableTwoPosMeasureScale l n = 0
      · rw [hc]
        by_cases hne : (euclideanBox fun j ↦ B j (m j)).Nonempty
        · have himg : (0 : ℝ) • (euclideanBox fun j ↦ B j (m j)) = {0} := by
            ext y
            simp only [mem_smul_set, zero_smul, mem_singleton_iff]
            exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hne.some, hne.some_mem, h.symm⟩⟩
          rw [himg]
          exact isClosed_singleton
        · rw [not_nonempty_iff_eq_empty.mp hne, smul_set_empty]
          exact isClosed_empty
      · let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
          Homeomorph.smulOfNeZero (tableTwoPosMeasureScale l n) hc
        have heq : tableTwoPosMeasureScale l n • euclideanBox (fun j ↦ B j (m j)) =
            e '' euclideanBox (fun j ↦ B j (m j)) := by
          ext y; simp [e, mem_smul_set]
        rw [heq]
        exact e.isClosed_image.mpr hcl
    · ext x
      simp only [euclideanFractalFamily, hl, ↓reduceIte, mem_smul_set, euclideanBox_def,
        mem_ofPred_eq, hB_eq, mem_iUnion]
      constructor
      · rintro ⟨y, hy, rfl⟩
        choose m hm using hy
        exact ⟨m, y, hm, rfl⟩
      · rintro ⟨m, y, hy, rfl⟩
        exact ⟨y, fun j ↦ ⟨m j, hy j⟩, rfl⟩

/-- Equation `(18)` family $\mathcal{F}(r, l) = \{F_1 \cup F_2 \mid F_1 \subseteq F_{00},\
F_2 \in \mathcal{F}_2(r, l)\}$ in `Theorem 3.4` (`main.tex:328`), having cardinality
$\beth_2 = 2^{\mathfrak{c}}$. -/
noncomputable def generalFractalFamily (r l : ℝ) (n : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {F | ∃ F₁ F₂, F₁ ⊆ thinCantorDustSeed r l n ∧
    F₂ ∈ euclideanFractalFamily r l n '' {I : Fin n → Set ℕ | ∀ j, 0 ∈ I j ∧ (I j).Infinite} ∧
    F = F₁ ∪ F₂}

/-- `Theorem 3.4` (`main.tex:307-340`, **The General Hausdorff Dimension Theorem**, eqs. `16`–`20`):
for any real $r > 0$, $l \ge 0$, and $n \in \mathbb{N}$ with $-\lfloor -r \rfloor \le n$, there is a
set $\mathcal{F}(r, l)$ of $\beth_2$ (`Cardinal.beth 2`) distinct fractals in $\mathbb{R}^n$, each
having Hausdorff dimension $1_{\{0\}}(l) \cdot r + 1_{(0,\infty)}(l) \cdot n$, small inductive
dimension $0$, and $n$-dimensional Lebesgue measure $l$. -/
theorem general_hausdorff_dimension_theorem {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l)
    {n : ℕ} (hn : -⌊-r⌋ ≤ (n : ℤ)) :
    #(generalFractalFamily r l n) = Cardinal.beth 2 ∧
      ∀ F ∈ generalFractalFamily r l n,
        IsFractal F ∧
        dimH F = (if l = 0 then ENNReal.ofReal r else (n : ℝ≥0∞)) ∧
        volume F = ENNReal.ofReal l := by
  have hrn : r ≤ (n : ℝ) := neg_floor_neg_le_iff.mp hn
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hrn
    linarith
  obtain ⟨_, hseed_closed, hseed_vol, hseed_ind, hseed_dimH, hseed_mk, hseed_disj⟩ :=
    thinCantorDustSeed_properties hr0 hl0 hn1 hrn
  have hmk_family : #(generalFractalFamily r l n) = Cardinal.beth 2 := by
    apply le_antisymm
    · calc #(generalFractalFamily r l n)
          ≤ #(Set (EuclideanSpace ℝ (Fin n))) := Cardinal.mk_subtype_le _
        _ = (2 : Cardinal) ^ #(EuclideanSpace ℝ (Fin n)) := Cardinal.mk_set
        _ = (2 : Cardinal) ^ 𝔠 := by
            have hmk_rn : #(EuclideanSpace ℝ (Fin n)) = 𝔠 := by
              rw [Cardinal.mk_congr (EuclideanSpace.equiv (Fin n) ℝ).toEquiv, Cardinal.mk_pi,
                Cardinal.prod_const]
              simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin,
                Cardinal.power_natCast, Cardinal.mk_real]
              exact continuum_pow_nat hn1
            rw [hmk_rn]
        _ = Cardinal.beth 2 := two_pow_continuum_eq_beth_two
    · let I₀ : Fin n → Set ℕ := fun _ ↦ univ
      have hI₀ : ∀ j, 0 ∈ I₀ j ∧ (I₀ j).Infinite := fun _ ↦ ⟨trivial, Set.infinite_univ⟩
      let F₂₀ := euclideanFractalFamily r l n I₀
      have hdisj₀ : Disjoint (thinCantorDustSeed r l n) F₂₀ := hseed_disj I₀ fun _ ↦ trivial
      let ψ : Set (thinCantorDustSeed r l n) → generalFractalFamily r l n := fun S ↦
        ⟨(Subtype.val '' S) ∪ F₂₀,
          ⟨Subtype.val '' S, F₂₀, Subtype.coe_image_subset _ _, ⟨I₀, hI₀, rfl⟩, rfl⟩⟩
      have hψ_inj : Injective ψ := by
        intro S₁ S₂ h
        have heq : (Subtype.val '' S₁) ∪ F₂₀ = (Subtype.val '' S₂) ∪ F₂₀ :=
          congr_arg Subtype.val h
        have hinter : ((Subtype.val '' S₁) ∪ F₂₀) ∩ thinCantorDustSeed r l n =
            ((Subtype.val '' S₂) ∪ F₂₀) ∩ thinCantorDustSeed r l n := by
          rw [heq]
        rw [union_inter_distrib_right, union_inter_distrib_right,
          hdisj₀.symm.inter_eq, union_empty, union_empty,
          inter_eq_left.mpr (Subtype.coe_image_subset _ _),
          inter_eq_left.mpr (Subtype.coe_image_subset _ _)] at hinter
        ext x
        have hmem : x.1 ∈ (Subtype.val '' S₁) ↔ x.1 ∈ (Subtype.val '' S₂) := by rw [hinter]
        simpa [Subtype.val_injective.mem_set_image] using hmem
      calc Cardinal.beth 2 = (2 : Cardinal) ^ 𝔠 := two_pow_continuum_eq_beth_two.symm
        _ = (2 : Cardinal) ^ #(thinCantorDustSeed r l n) := by rw [hseed_mk]
        _ = #(Set (thinCantorDustSeed r l n)) := Cardinal.mk_set.symm
        _ ≤ #(generalFractalFamily r l n) := Cardinal.mk_le_of_injective hψ_inj
  refine ⟨hmk_family, ?_⟩
  rintro F ⟨F₁, F₂, hF₁_sub, ⟨I, hI, rfl⟩, rfl⟩
  have hIne : ∀ j, (I j).Nonempty := fun j ↦ ⟨0, (hI j).1⟩
  have hF₂_ne := euclideanFractalFamily_nonempty hr0 hl0 hn1 hIne
  have hF₂_vol := volume_euclideanFractalFamily hr0 hl0 hn1 hIne
  have hF₂_ind := smallInductiveDimension_euclideanFractalFamily hr0 hl0 hn1 hIne
  have hF₂_dimH := dimH_euclideanFractalFamily hr0 hl0 hn1 hrn hIne
  have hF₁_vol : volume F₁ = 0 := measure_mono_null hF₁_sub hseed_vol
  have hF₁_dimH : dimH F₁ < dimH (euclideanFractalFamily r l n I) := by
    calc dimH F₁ ≤ dimH (thinCantorDustSeed r l n) := dimH_mono hF₁_sub
      _ < ENNReal.ofReal (r / 2) := hseed_dimH
      _ ≤ dimH (euclideanFractalFamily r l n I) := by
          rw [hF₂_dimH]
          split_ifs with hl
          · exact ENNReal.ofReal_le_ofReal (by linarith)
          · calc ENNReal.ofReal (r / 2) ≤ ENNReal.ofReal (n : ℝ) :=
                  ENNReal.ofReal_le_ofReal (by linarith)
              _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hdimH_union : dimH (F₁ ∪ euclideanFractalFamily r l n I) =
      dimH (euclideanFractalFamily r l n I) := by
    rw [dimH_union]
    exact max_eq_right (le_of_lt hF₁_dimH)
  have hvol_union : volume (F₁ ∪ euclideanFractalFamily r l n I) = ENNReal.ofReal l := by
    apply le_antisymm
    · calc volume (F₁ ∪ euclideanFractalFamily r l n I)
          ≤ volume F₁ + volume (euclideanFractalFamily r l n I) := measure_union_le _ _
        _ = ENNReal.ofReal l := by rw [hF₁_vol, zero_add, hF₂_vol]
    · calc ENNReal.ofReal l = volume (euclideanFractalFamily r l n I) := hF₂_vol.symm
        _ ≤ volume (F₁ ∪ euclideanFractalFamily r l n I) := measure_mono subset_union_right
  have hind_union :
      smallInductiveDimension (↥(F₁ ∪ euclideanFractalFamily r l n I)) = 0 := by
    refine smallInductiveDimension_eq_zero_of_le_zero_euclidean (hF₂_ne.mono subset_union_right) ?_
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      thinCantorDustSeed r l n ∪ euclideanFractalFamily r l n I
    obtain ⟨κ, hκ_count, B, hB_cl, hB_eq⟩ :=
      exists_countable_isClosed_cover_euclideanFractalFamily r l n I
    let piece : Option κ → Set (EuclideanSpace ℝ (Fin n)) :=
      Option.rec (thinCantorDustSeed r l n) B
    calc smallInductiveDimension (↥(F₁ ∪ euclideanFractalFamily r l n I))
        ≤ smallInductiveDimension U :=
          smallInductiveDimension_mono_subset (fun _ hx ↦ hx.imp_left fun h ↦ hF₁_sub h)
      _ ≤ 0 := by
          rw [smallInductiveDimension_le_zero_iff_zeroDimensionalSpace]
          have hsub_zdim : ∀ o : Option κ,
              ZeroDimensionalSpace ((Subtype.val : U → EuclideanSpace ℝ (Fin n)) ⁻¹'
                piece o) := by
            intro o
            rw [← smallInductiveDimension_le_zero_iff_zeroDimensionalSpace]
            let f : ((Subtype.val : U → EuclideanSpace ℝ (Fin n)) ⁻¹' piece o) → piece o :=
              fun x ↦ ⟨x.1.1, x.2⟩
            have hf : Topology.IsInducing f :=
              { eq_induced := by
                  change TopologicalSpace.induced Subtype.val
                    (TopologicalSpace.induced Subtype.val _) =
                    TopologicalSpace.induced f (TopologicalSpace.induced Subtype.val _)
                  rw [induced_compose, induced_compose]
                  rfl }
            calc smallInductiveDimension ((Subtype.val : U → EuclideanSpace ℝ (Fin n)) ⁻¹'
                    piece o)
                ≤ smallInductiveDimension (piece o) := hf.smallInductiveDimension_le
              _ ≤ 0 := by
                  cases o with
                  | none => simp [piece, hseed_ind]
                  | some k =>
                    calc smallInductiveDimension (B k)
                        ≤ smallInductiveDimension (euclideanFractalFamily r l n I) :=
                          smallInductiveDimension_mono_subset
                            (by rw [hB_eq]; exact subset_iUnion B k)
                      _ ≤ 0 := hF₂_ind.le
          refine zeroDimensionalSpace_of_countable_isClosed_cover
            (fun o ↦ by
              cases o with
              | none => exact hseed_closed.preimage continuous_subtype_val
              | some k => exact (hB_cl k).preimage continuous_subtype_val)
            (by
              ext ⟨x, hx⟩
              simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
              rcases hx with hx1 | hx2
              · exact ⟨none, hx1⟩
              · rw [hB_eq] at hx2
                rcases mem_iUnion.mp hx2 with ⟨k, hxk⟩
                exact ⟨some k, hxk⟩)
            hsub_zdim
  refine ⟨?_, by rw [hdimH_union, hF₂_dimH], hvol_union⟩
  refine isFractal_of_smallInductiveDimension_eq_zero (hF₂_ne.mono subset_union_right)
    hind_union ?_
  rw [hdimH_union, hF₂_dimH]
  split_ifs
  · exact ENNReal.ofReal_pos.mpr hr0
  · exact Nat.cast_pos.mpr (by omega)

/-! ### Section 3 Remarks: Central Symmetry, Codimension-1 Embeddings, and Non-Fractals -/

/-- Central symmetrization $\frac{1}{2}((F \cup (-F)) + 1)$ of $F \subseteq \mathbb{R}$ around the
midpoint $c_1 = \frac{1}{2}$ (`main.tex:305`). -/
noncomputable def symmetrizeUnit (F : Set ℝ) : Set ℝ :=
  (fun x : ℝ ↦ (1 / 2 : ℝ) * x + (1 / 2 : ℝ)) '' (F ∪ Neg.neg '' F)

/-- Central symmetry of `symmetrizeUnit F` with respect to $c_1 = \frac{1}{2}$:
$y \in \mathrm{symmetrizeUnit}(F) \implies 1 - y \in \mathrm{symmetrizeUnit}(F)$. -/
theorem symmetrizeUnit_centrallySymmetric (F : Set ℝ) {y : ℝ} (hy : y ∈ symmetrizeUnit F) :
    1 - y ∈ symmetrizeUnit F := by
  rcases hy with ⟨x, hx | ⟨z, hz, rfl⟩, rfl⟩
  · refine ⟨-x, Or.inr ⟨x, hx, rfl⟩, ?_⟩
    ring
  · refine ⟨z, Or.inl hz, ?_⟩
    ring

theorem dimH_symmetrizeUnit (F : Set ℝ) :
    dimH (symmetrizeUnit F) = dimH F := by
  rw [symmetrizeUnit, dimH_affine_image_real (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ),
    dimH_union]
  have hneg : dimH (Neg.neg '' F) = dimH F := by
    have heq : Neg.neg '' F = (fun x : ℝ ↦ (-1 : ℝ) * x + 0) '' F := by
      ext y; simp
    rw [heq, dimH_affine_image_real (by norm_num : (-1 : ℝ) ≠ 0) 0]
  rw [hneg, max_self]

/-- Codimension-$1$ isometric embedding of $S \subseteq \mathbb{R}^n$ into the hyperplane
$\mathbb{R}^n \times \{0\} \subset \mathbb{R}^{n+1}$ (`main.tex:305`). -/
noncomputable def embedHyperplane (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  (fun x : EuclideanSpace ℝ (Fin n) ↦
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.snoc x.ofLp 0)) '' S

private lemma isometry_snoc_zero (n : ℕ) :
    Isometry (fun x : EuclideanSpace ℝ (Fin n) ↦
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.snoc x.ofLp 0)) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp [PiLp.sub_apply]

theorem embedHyperplane_injective (n : ℕ) :
    Injective (embedHyperplane n) :=
  Set.image_injective.mpr (isometry_snoc_zero n).injective

theorem dimH_embedHyperplane (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (embedHyperplane n S) = dimH S :=
  (isometry_snoc_zero n).dimH_image S

theorem smallInductiveDimension_embedHyperplane (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    smallInductiveDimension (embedHyperplane n S) = smallInductiveDimension S :=
  ((isometry_snoc_zero n).isEmbedding.homeomorphImage S).smallInductiveDimension_congr.symm

theorem volume_embedHyperplane_eq_zero (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume (embedHyperplane n S) = 0 := by
  let A : Fin (n + 1) → Set ℝ := Fin.snoc (fun _ : Fin n ↦ (univ : Set ℝ)) ({0} : Set ℝ)
  have hsub : embedHyperplane n S ⊆ euclideanBox A := by
    rintro _ ⟨x, _, rfl⟩ j
    refine Fin.lastCases ?_ ?_ j
    · simp [A]
    · intro i
      simp [A]
  have hmeas : ∀ j : Fin (n + 1), MeasurableSet (A j) := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [A]
    · intro i
      simp [A]
  refine measure_mono_null hsub ?_
  rw [volume_euclideanBox hmeas, Fin.prod_univ_castSucc]
  simp [A]

/-- Family $\mathcal{F}(n) = \{[0, 1]^n \cup P \mid P \subseteq (C_{1/3} + 1)^n\}$ of $\beth_2$
non-fractals in $\mathbb{R}^n$ ($n \ge 1$) (`main.tex:341`). -/
noncomputable def nonFractalUnitCubeFamily (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin n))) :=
  let In : Set (EuclideanSpace ℝ (Fin n)) := euclideanBox fun _ ↦ Icc 0 1
  let Cn : Set (EuclideanSpace ℝ (Fin n)) := euclideanBox fun _ ↦
    (fun x : ℝ ↦ x + 1) '' uniformCantorSet (geometricRemovingSeq 1 (1 / 3) 0) 1
  {F | ∃ P ⊆ Cn, F = In ∪ P}

/-- Section 3 consequence (`main.tex:341`): for every $n \ge 1$, the set of non-fractals in
$\mathbb{R}^n$ has cardinality $\beth_2$ (`Cardinal.beth 2`). -/
theorem mk_nonFractal_euclidean_eq_beth_two {n : ℕ} (hn : 1 ≤ n) :
    #({F : Set (EuclideanSpace ℝ (Fin n)) | ¬ IsFractal F}) = Cardinal.beth 2 := by
  apply le_antisymm
  · calc #({F : Set (EuclideanSpace ℝ (Fin n)) | ¬ IsFractal F})
        ≤ #(Set (EuclideanSpace ℝ (Fin n))) := Cardinal.mk_subtype_le _
      _ = (2 : Cardinal) ^ #(EuclideanSpace ℝ (Fin n)) := Cardinal.mk_set
      _ = (2 : Cardinal) ^ 𝔠 := by
          have hmk_rn : #(EuclideanSpace ℝ (Fin n)) = 𝔠 := by
            rw [Cardinal.mk_congr (EuclideanSpace.equiv (Fin n) ℝ).toEquiv, Cardinal.mk_pi,
              Cardinal.prod_const]
            simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin,
              Cardinal.power_natCast, Cardinal.mk_real]
            exact continuum_pow_nat hn
          rw [hmk_rn]
      _ = Cardinal.beth 2 := two_pow_continuum_eq_beth_two
  · let In : Set (EuclideanSpace ℝ (Fin n)) := euclideanBox fun _ ↦ Icc 0 1
    let Cn : Set (EuclideanSpace ℝ (Fin n)) := euclideanBox fun _ ↦
      (fun x : ℝ ↦ x + 1) '' (uniformCantorSet (geometricRemovingSeq 1 (1 / 3) 0) 1 \ {0})
    have hrem := isRemovingSeq_geometricRemovingSeq
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 : ℝ) / 3 < 1 / ((1 : ℕ) + 1 : ℝ))
      le_rfl zero_lt_one
    have hmk_Cn : #Cn = 𝔠 := by
      have hmk_diff : #(uniformCantorSet (geometricRemovingSeq 1 (1 / 3) 0) 1 \ {0} : Set ℝ) =
          𝔠 := by
        let S : Type := uniformCantorSet (geometricRemovingSeq 1 (1 / 3) 0) 1
        let Z : Set S := {x : S | x.1 = 0}
        have hadd := Cardinal.mk_sum_compl Z
        have hZ_le : #Z ≤ 1 := by
          rw [Cardinal.le_one_iff_subsingleton]
          exact ⟨fun a b ↦ Subtype.ext (Subtype.ext (a.2.trans b.2.symm))⟩
        have hcompl_eq : (Zᶜ : Set S) ≃
            (uniformCantorSet (geometricRemovingSeq 1 (1 / 3) 0) 1 \ {0} : Set ℝ) :=
          { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [mk_uniformCantorSet hrem le_rfl, Cardinal.mk_congr hcompl_eq, add_comm] at hadd
        by_contra hne_c
        have hlt : #(uniformCantorSet (geometricRemovingSeq 1 (1 / 3) 0) 1 \ {0} : Set ℝ) < 𝔠 :=
          lt_of_le_of_ne
            ((Cardinal.mk_le_mk_of_subset sdiff_subset).trans_eq (mk_uniformCantorSet hrem le_rfl))
            hne_c
        have hsum_lt : #(uniformCantorSet (geometricRemovingSeq 1 (1 / 3) 0) 1 \ {0} : Set ℝ) + #Z <
            𝔠 :=
          Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt
            (lt_of_le_of_lt hZ_le (lt_trans Cardinal.one_lt_aleph0 Cardinal.aleph0_lt_continuum))
        exact hsum_lt.ne hadd
      have hmk_c : #((fun x : ℝ ↦ x + 1) ''
          (uniformCantorSet (geometricRemovingSeq 1 (1 / 3) 0) 1 \ {0})) = 𝔠 := by
        rw [Cardinal.mk_image_eq (add_left_injective 1)]
        exact hmk_diff
      have hequiv : Cn ≃ (Fin n → (fun x : ℝ ↦ x + 1) ''
            (uniformCantorSet (geometricRemovingSeq 1 (1 / 3) 0) 1 \ {0})) :=
        { toFun := fun x j ↦ ⟨x.1 j, x.2 j⟩
          invFun := fun f ↦ ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (f j).1,
            fun j ↦ by simpa using (f j).2⟩
          left_inv := fun x ↦ by ext j; simp
          right_inv := fun f ↦ by ext j; simp }
      rw [Cardinal.mk_congr hequiv, Cardinal.mk_pi, Cardinal.prod_const]
      simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.power_natCast]
      rw [hmk_c, continuum_pow_nat hn]
    have hdisj : Disjoint Cn In := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hfin0 : Fin n := ⟨0, by omega⟩
      dsimp only [In, Cn] at hx1 hx2
      rw [euclideanBox_def] at hx1 hx2
      rcases hx1 hfin0 with ⟨y, ⟨hy, hy_ne0⟩, heqy⟩
      rcases mem_uniformCantorStage_iff.mp (mem_uniformCantorSet_iff.mp hy 0) with ⟨w, hw⟩
      have hy01 := cantorInterval_subset_unit hrem le_rfl 0 w hw
      have hx2_0 := hx2 hfin0
      rw [mem_Icc] at hy01 hx2_0
      have hy_pos : 0 < y := lt_of_le_of_ne hy01.1 (Ne.symm hy_ne0)
      dsimp only at heqy
      linarith [hy_pos, hx2_0.2]
    have hIn_vol : 0 < volume In := by
      rw [volume_euclideanBox (fun _ ↦ measurableSet_Icc)]
      simp [Real.volume_Icc]
    have hIn_dimH : dimH In = (n : ℝ≥0∞) := dimH_eq_finrank_of_volume_pos hIn_vol
    have hIn_ind : smallInductiveDimension In = (n : WithBot ℕ∞) := by
      have heq : In = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} :=
        euclideanBox_def _
      rw [heq]
      exact smallInductiveDimension_unitCube n
    let ψ : Set Cn → {F : Set (EuclideanSpace ℝ (Fin n)) | ¬ IsFractal F} := fun P ↦
      ⟨In ∪ (Subtype.val '' P), by
        intro hfrac
        rw [isFractal_def] at hfrac
        have hF_dimH : dimH (In ∪ (Subtype.val '' P)) = (n : ℝ≥0∞) := by
          apply le_antisymm (dimH_mem_Icc_euclidean n _).2
          calc (n : ℝ≥0∞) = dimH In := hIn_dimH.symm
            _ ≤ dimH (In ∪ (Subtype.val '' P)) := dimH_mono subset_union_left
        have hF_ind : smallInductiveDimension (In ∪ (Subtype.val '' P) :
            Set (EuclideanSpace ℝ (Fin n))) = (n : WithBot ℕ∞) := by
          apply le_antisymm (smallInductiveDimension_mem_Icc_euclidean n _).2
          calc (n : WithBot ℕ∞) = smallInductiveDimension In := hIn_ind.symm
            _ ≤ smallInductiveDimension (In ∪ (Subtype.val '' P) :
                Set (EuclideanSpace ℝ (Fin n))) :=
                smallInductiveDimension_mono_subset subset_union_left
        have hlt := hfrac.2 n (by rw [hF_ind])
        rw [hF_dimH] at hlt
        exact lt_irrefl _ hlt⟩
    have hψ_inj : Injective ψ := by
      intro P₁ P₂ h
      have heq : In ∪ (Subtype.val '' P₁) = In ∪ (Subtype.val '' P₂) := congr_arg Subtype.val h
      have hinter : (In ∪ (Subtype.val '' P₁)) ∩ Cn = (In ∪ (Subtype.val '' P₂)) ∩ Cn := by
        rw [heq]
      rw [union_inter_distrib_right, union_inter_distrib_right,
        hdisj.symm.inter_eq, empty_union, empty_union,
        inter_eq_left.mpr (Subtype.coe_image_subset _ _),
        inter_eq_left.mpr (Subtype.coe_image_subset _ _)] at hinter
      ext x
      have hmem : x.1 ∈ (Subtype.val '' P₁) ↔ x.1 ∈ (Subtype.val '' P₂) := by rw [hinter]
      simpa [Subtype.val_injective.mem_set_image] using hmem
    calc Cardinal.beth 2 = (2 : Cardinal) ^ 𝔠 := two_pow_continuum_eq_beth_two.symm
      _ = (2 : Cardinal) ^ #Cn := by rw [hmk_Cn]
      _ = #(Set Cn) := Cardinal.mk_set.symm
      _ ≤ #({F : Set (EuclideanSpace ℝ (Fin n)) | ¬ IsFractal F}) :=
          Cardinal.mk_le_of_injective hψ_inj

end Papers.arxiv_2007_07991
