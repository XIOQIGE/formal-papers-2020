module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin, Bulent Tavli,
"3-D Dynamic UAV Base Station Location Problem", arXiv:2012.04909 (v1),
https://arxiv.org/abs/2012.04909, DOI: 10.1287/ijoc.2020.1034.
Original paper copyright (c) 2020 Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin,
Bulent Tavli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_04909.SystemModel

/-!
# Discrete Formulation (`3MCLP_D`) and Big-$M$ Linearization (`arXiv:2012.04909v1`)

Formalization of Section 4 (`\label{sec:discrete}`, `arxiv.tex`,
lines 193–251) of Cicek–Shen–Gultekin–Tavli, *3-D Dynamic UAV Base Station Location Problem*
(`arXiv:2012.04909v1`), under standard Lean axioms.

## Main declarations

- **Relocation distance and `3MCLP_D`**: `trajExtend`, `relocDist`, `relocDist_nonneg`,
  `convexOn_relocDist`, `concaveOn_neg_mul_relocDist`, `coverageLevel`, `coveredUsers`,
  `discreteObj`, `discreteObj_eq_sum_coverageLevel`, `discreteObj_zero_penalty`,
  `discreteObj_le_of_interval_opt_zero_penalty`.
- **Binary formulation and `\kappa` discrepancy**: `nuParam`, `kappaParam`, `kappaParamPaper`,
  `binaryObj`, `binaryObjNuKappa`, `binaryObjNuKappaPaper`, `binaryObj_eq_nu_kappa`,
  `IsBinaryFeasible`, `canonicalCoverZ`, `binaryObj_le_discreteObj`,
  `isGreatest_binaryObj_eq_discreteObj`.
- **Linearized formulation and Big-$M$ sharpness**: `linearizedObj`, `IsLinearizedFeasible`,
  `linearized_exact_s`, `linearizedObj_eq_binaryObj`, `linearizedObj_le_discreteObj`,
  `canonicalCoverS`, `isLinearizedFeasible_canonical`, `isLinearizedFeasible_canonical_of_bounds`,
  `max_linearizedObj_eq_discreteObj`, `not_isLinearizedFeasible_of_lt_at_one`.
- **Suburban physical instantiations and Section 4 errata counterexamples**:
  `suburban_canonical_linearized_feasible`, `suburban_max_linearizedObj_eq_discreteObj`,
  `suburban_kappaParamPaper_ne_binaryObj`, `suburban_bigM_diff_infeasible_at_z_one`.

## Source correspondence

`arxiv.tex` (`arXiv:2012.04909v1`):
- Eqs. `\label{eqn:reloc}`–`\label{eqn:model1}` (lines 198–226): `trajExtend`, `relocDist`,
  `convexOn_relocDist`, `coverageLevel`, `coveredUsers`, `discreteObj`,
  `discreteObj_zero_penalty`.
- Eqs. `\label{eqn:cons1}`–`\label{eqn:cons6}` (lines 228–251): `nuParam`, `kappaParam`,
  `binaryObj`, `IsBinaryFeasible`, `isGreatest_binaryObj_eq_discreteObj`, `linearizedObj`,
  `IsLinearizedFeasible`, `linearized_exact_s`, `max_linearizedObj_eq_discreteObj`,
  `suburban_canonical_linearized_feasible`, `suburban_max_linearizedObj_eq_discreteObj`.

## Formalization notes

1. **Line 237 `\kappa_{it}`**: `arxiv.tex` writes `1 / (d_{it} - L^-)` instead of
   `w_i / (d_{it} - L^-)`, disagreeing with line 230 (`suburban_kappaParamPaper_ne_binaryObj`).
2. **Line 237 `M = L^+ - L^-`**: when `L^- > 0`, `M = L^+ - L^-` can be strictly less than
   `L(x_t, y_{it})`, making `z_{it} = 1` infeasible (`suburban_bigM_diff_infeasible_at_z_one`).
-/

public section

namespace Papers.arxiv_2012_04909

/-- Binary indicator predicate `x = 0 ∨ x = 1`. -/
def IsBinary (x : ℝ) : Prop := x = 0 ∨ x = 1

lemma isBinary_def (x : ℝ) : IsBinary x = (x = 0 ∨ x = 1) := by rfl

@[simp, grind =] lemma isBinary_iff (x : ℝ) : IsBinary x ↔ x = 0 ∨ x = 1 := by rfl

theorem isBinary_zero : IsBinary 0 := Or.inl rfl

theorem isBinary_one : IsBinary 1 := Or.inr rfl

theorem isBinary_ite (p : Prop) [Decidable p] : IsBinary (if p then (1 : ℝ) else 0) := by
  split_ifs
  · exact isBinary_one
  · exact isBinary_zero

/-! ### 1. Relocation distance and discrete coverage objective (`3MCLP_D`) -/

section DiscreteModel

/-- Extended trajectory `Fin (T + 2) → EuclideanSpace ℝ (Fin 3)` prepending `x0` and appending
`xEnd`. -/
def trajExtend {T : ℕ} (x0 xEnd : EuclideanSpace ℝ (Fin 3))
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (k : Fin (T + 2)) : EuclideanSpace ℝ (Fin 3) :=
  if hk0 : k.val = 0 then x0
  else if hkT : k.val ≤ T then
    X ⟨k.val - 1, by have : 0 < k.val := Nat.pos_of_ne_zero hk0; omega⟩
  else xEnd

lemma trajExtend_def {T : ℕ} (x0 xEnd : EuclideanSpace ℝ (Fin 3))
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (k : Fin (T + 2)) :
    trajExtend x0 xEnd X k = if hk0 : k.val = 0 then x0 else if hkT : k.val ≤ T then
      X ⟨k.val - 1, by have : 0 < k.val := Nat.pos_of_ne_zero hk0; omega⟩ else xEnd := by rfl

private lemma trajExtend_combo {T : ℕ} (x0 xEnd : EuclideanSpace ℝ (Fin 3))
    (X Y : Fin T → EuclideanSpace ℝ (Fin 3)) {a b : ℝ} (hab : a + b = 1) (k : Fin (T + 2)) :
    trajExtend x0 xEnd (a • X + b • Y) k =
      a • trajExtend x0 xEnd X k + b • trajExtend x0 xEnd Y k := by
  simp only [trajExtend_def]
  split_ifs
  · rw [← add_smul, hab, one_smul]
  · simp
  · rw [← add_smul, hab, one_smul]

/-- Total Euclidean relocation distance `\sum_{t=1}^{T+1} ‖x_t - x_{t-1}‖` along `X`. -/
noncomputable def relocDist {T : ℕ} (x0 xEnd : EuclideanSpace ℝ (Fin 3))
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ t : Fin (T + 1), ‖trajExtend x0 xEnd X t.succ - trajExtend x0 xEnd X t.castSucc‖

lemma relocDist_def {T : ℕ} (x0 xEnd : EuclideanSpace ℝ (Fin 3))
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) : relocDist x0 xEnd X =
      ∑ t : Fin (T + 1), ‖trajExtend x0 xEnd X t.succ - trajExtend x0 xEnd X t.castSucc‖ := by rfl

/-- When `T = 1` and `X 0 = x0 = xEnd`, the total relocation distance vanishes. -/
@[simp] theorem relocDist_const_one (x0 : EuclideanSpace ℝ (Fin 3)) :
    relocDist x0 x0 (fun _ : Fin 1 ↦ x0) = 0 := by
  rw [relocDist_def, Fin.sum_univ_two]
  simp [trajExtend_def]

/-- `relocDist x0 xEnd X` is always nonnegative. -/
theorem relocDist_nonneg {T : ℕ} (x0 xEnd : EuclideanSpace ℝ (Fin 3))
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) : 0 ≤ relocDist x0 xEnd X :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `relocDist x0 xEnd` is convex on `Fin T → EuclideanSpace ℝ (Fin 3)`. -/
theorem convexOn_relocDist {T : ℕ} (x0 xEnd : EuclideanSpace ℝ (Fin 3)) :
    ConvexOn ℝ (Set.univ : Set (Fin T → EuclideanSpace ℝ (Fin 3))) (relocDist x0 xEnd) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [relocDist_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hcomb :
      trajExtend x0 xEnd (a • X + b • Y) t.succ - trajExtend x0 xEnd (a • X + b • Y) t.castSucc =
        a • (trajExtend x0 xEnd X t.succ - trajExtend x0 xEnd X t.castSucc) +
          b • (trajExtend x0 xEnd Y t.succ - trajExtend x0 xEnd Y t.castSucc) := by
    rw [trajExtend_combo x0 xEnd X Y hab t.succ, trajExtend_combo x0 xEnd X Y hab t.castSucc,
      smul_sub, smul_sub]
    abel_nf
  rw [hcomb]
  calc
    ‖a • (trajExtend x0 xEnd X t.succ - trajExtend x0 xEnd X t.castSucc) +
        b • (trajExtend x0 xEnd Y t.succ - trajExtend x0 xEnd Y t.castSucc)‖
      ≤ ‖a • (trajExtend x0 xEnd X t.succ - trajExtend x0 xEnd X t.castSucc)‖ +
          ‖b • (trajExtend x0 xEnd Y t.succ - trajExtend x0 xEnd Y t.castSucc)‖ := norm_add_le _ _
    _ = a * ‖trajExtend x0 xEnd X t.succ - trajExtend x0 xEnd X t.castSucc‖ +
          b * ‖trajExtend x0 xEnd Y t.succ - trajExtend x0 xEnd Y t.castSucc‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- For `0 ≤ p`, `X ↦ -p * relocDist x0 xEnd X` is concave. -/
theorem concaveOn_neg_mul_relocDist {T : ℕ} (x0 xEnd : EuclideanSpace ℝ (Fin 3))
    {p : ℝ} (hp : 0 ≤ p) :
    ConcaveOn ℝ (Set.univ : Set (Fin T → EuclideanSpace ℝ (Fin 3)))
      (fun X ↦ -p * relocDist x0 xEnd X) := by
  have hneg : ConcaveOn ℝ (Set.univ : Set (Fin T → EuclideanSpace ℝ (Fin 3)))
      (fun X ↦ -(p • relocDist x0 xEnd X)) :=
    ((convexOn_relocDist x0 xEnd).smul hp).neg
  simpa [smul_eq_mul, neg_mul] using hneg

section CoverageDefs
variable (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ)

/-- Coverage level `\mu(x, y, d) := \max\{0, (d - L(x, y)) / (d - L^-)\}`. -/
noncomputable def coverageLevel (Lmin : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℝ := max 0 ((d - L x y) / (d - Lmin))

lemma coverageLevel_def (Lmin : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    coverageLevel L Lmin x y d = max 0 ((d - L x y) / (d - Lmin)) := by rfl

/-- `coverageLevel` is always nonnegative. -/
theorem coverageLevel_nonneg (Lmin : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : 0 ≤ coverageLevel L Lmin x y d := le_max_left 0 _

/-- When `Lmin < d` and `L x y ≤ d`, `coverageLevel` equals `(d - L x y) / (d - Lmin)`. -/
theorem coverageLevel_eq_div_of_le {Lmin : ℝ} (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : Lmin < d) (hL : L x y ≤ d) :
    coverageLevel L Lmin x y d = (d - L x y) / (d - Lmin) :=
  max_eq_right (div_nonneg (sub_nonneg.mpr hL) (sub_pos.mpr hd).le)

/-- When `Lmin < d` and `d ≤ L x y`, `coverageLevel` vanishes. -/
theorem coverageLevel_eq_zero_of_ge {Lmin : ℝ} (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : Lmin < d) (hL : d ≤ L x y) :
    coverageLevel L Lmin x y d = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hL) (sub_pos.mpr hd).le)

/-- When `Lmin ≤ L x y` and `Lmin < d`, `coverageLevel` is at most `1`. -/
theorem coverageLevel_le_one {Lmin : ℝ} (x : EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : Lmin < d) (hL : Lmin ≤ L x y) :
    coverageLevel L Lmin x y d ≤ 1 := by
  refine max_le zero_le_one ?_; rw [div_le_one (sub_pos.mpr hd)]; linarith

/-- Set of users `C_t(x_t) := \{i : L(x_t, y_{it}) ≤ d_{it}\}` covered in interval `t`. -/
noncomputable def coveredUsers {n T : ℕ} (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2))
    (D : Fin n → Fin T → ℝ) (X : Fin T → EuclideanSpace ℝ (Fin 3)) (t : Fin T) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ L (X t) (Y i t) ≤ D i t)

lemma coveredUsers_def {n T : ℕ} (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2))
    (D : Fin n → Fin T → ℝ) (X : Fin T → EuclideanSpace ℝ (Fin 3)) (t : Fin T) :
    coveredUsers L Y D X t = Finset.univ.filter (fun i ↦ L (X t) (Y i t) ≤ D i t) := by rfl

@[simp, grind =] lemma mem_coveredUsers_iff {n T : ℕ}
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (t : Fin T) (i : Fin n) :
    i ∈ coveredUsers L Y D X t ↔ L (X t) (Y i t) ≤ D i t := by simp [coveredUsers_def]

/-- Objective `\Omega_D(\mathbf{X})` of the discrete maximal covering location problem. -/
noncomputable def discreteObj {n T : ℕ} (Lmin p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -p * g X + ∑ t : Fin T, ∑ i ∈ coveredUsers L Y D X t,
    w i * coverageLevel L Lmin (X t) (Y i t) (D i t)

lemma discreteObj_def {n T : ℕ} (Lmin p : ℝ) (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (w : Fin n → ℝ) (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) : discreteObj L Lmin p g w Y D X = -p * g X +
      ∑ t : Fin T, ∑ i ∈ coveredUsers L Y D X t,
        w i * coverageLevel L Lmin (X t) (Y i t) (D i t) := by rfl

/-- When `Lmin < D i t` for all `i, t`, `discreteObj` sums `w i * coverageLevel` over all users. -/
theorem discreteObj_eq_sum_coverageLevel {n T : ℕ} {Lmin : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) (X : Fin T → EuclideanSpace ℝ (Fin 3)) :
    discreteObj L Lmin p g w Y D X =
      -p * g X + ∑ t : Fin T, ∑ i : Fin n, w i * coverageLevel L Lmin (X t) (Y i t) (D i t) := by
  rw [discreteObj_def]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [coveredUsers_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ L (X t) (Y i t) ≤ D i t)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ L (X t) (Y i t) ≤ D i t),
      w i * coverageLevel L Lmin (X t) (Y i t) (D i t) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    rw [coverageLevel_eq_zero_of_ge L (X t) (Y i t) (hD i t) hi.le, mul_zero]
  rw [hzero, add_zero]

/-- When `p = 0`, `discreteObj` decouples into a pure sum over intervals with zero relocation
penalty. -/
@[simp] theorem discreteObj_zero_penalty {n T : ℕ} (Lmin : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) :
    discreteObj L Lmin 0 g w Y D X =
      ∑ t : Fin T, ∑ i ∈ coveredUsers L Y D X t,
        w i * coverageLevel L Lmin (X t) (Y i t) (D i t) := by
  simp [discreteObj_def]

/-- When `p = 0` and `Lmin < D i t`, maximizing each interval `t` independently over `Q` maximizes
`discreteObj` over `Q^T`. -/
theorem discreteObj_le_of_interval_opt_zero_penalty {n T : ℕ} {Lmin : ℝ}
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) {Q : Set (EuclideanSpace ℝ (Fin 3))}
    {XOpt X : Fin T → EuclideanSpace ℝ (Fin 3)} (hXQ : ∀ t, X t ∈ Q)
    (hopt : ∀ t (x : EuclideanSpace ℝ (Fin 3)), x ∈ Q →
      ∑ i : Fin n, w i * coverageLevel L Lmin x (Y i t) (D i t) ≤
        ∑ i : Fin n, w i * coverageLevel L Lmin (XOpt t) (Y i t) (D i t)) :
    discreteObj L Lmin 0 g w Y D X ≤ discreteObj L Lmin 0 g w Y D XOpt := by
  rw [discreteObj_eq_sum_coverageLevel L 0 g w Y hD X,
    discreteObj_eq_sum_coverageLevel L 0 g w Y hD XOpt]
  simp only [neg_zero, zero_mul, zero_add]
  exact Finset.sum_le_sum fun t _ ↦ hopt t (X t) (hXQ t)

end CoverageDefs

end DiscreteModel

/-! ### 2. Binary reformulation and auxiliary parameter `\kappa` -/

section BinaryFormulation

/-- Auxiliary parameter `\nu_{it} = w_i d_{it} / (d_{it} - L^-)`. -/
noncomputable def nuParam (w d Lmin : ℝ) : ℝ := w * d / (d - Lmin)

lemma nuParam_def (w d Lmin : ℝ) : nuParam w d Lmin = w * d / (d - Lmin) := by rfl

/-- Weighted auxiliary parameter `\kappa_{it} = w_i / (d_{it} - L^-)`. -/
noncomputable def kappaParam (w d Lmin : ℝ) : ℝ := w / (d - Lmin)

lemma kappaParam_def (w d Lmin : ℝ) : kappaParam w d Lmin = w / (d - Lmin) := by rfl

/-- Unweighted auxiliary parameter `1 / (d_{it} - L^-)` omitting the user weight `w_i`. -/
noncomputable def kappaParamPaper (d Lmin : ℝ) : ℝ := 1 / (d - Lmin)

lemma kappaParamPaper_def (d Lmin : ℝ) : kappaParamPaper d Lmin = 1 / (d - Lmin) := by rfl

section BinaryObjectives
variable {n T : ℕ} (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ)
variable (Lmin p : ℝ) (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
variable (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
variable (X : Fin T → EuclideanSpace ℝ (Fin 3)) (Z : Fin n → Fin T → ℝ)

/-- Fractional binary objective `\Omega_D(\mathbf{X}, \mathbf{Z})`. -/
noncomputable def binaryObj : ℝ :=
  -p * g X + ∑ i : Fin n, w i * ∑ t : Fin T,
    ((D i t - L (X t) (Y i t)) / (D i t - Lmin)) * Z i t

lemma binaryObj_def : binaryObj L Lmin p g w Y D X Z = -p * g X +
    ∑ i : Fin n, w i * ∑ t : Fin T, ((D i t - L (X t) (Y i t)) / (D i t - Lmin)) * Z i t := by rfl

/-- Expanded binary objective using `nuParam` and `kappaParam`. -/
noncomputable def binaryObjNuKappa : ℝ :=
  -p * g X + ∑ t : Fin T, ∑ i : Fin n, (nuParam (w i) (D i t) Lmin * Z i t -
    kappaParam (w i) (D i t) Lmin * Z i t * L (X t) (Y i t))

lemma binaryObjNuKappa_def : binaryObjNuKappa L Lmin p g w Y D X Z =
    -p * g X + ∑ t : Fin T, ∑ i : Fin n, (nuParam (w i) (D i t) Lmin * Z i t -
      kappaParam (w i) (D i t) Lmin * Z i t * L (X t) (Y i t)) := by rfl

/-- Expanded binary objective using the unweighted formula `kappaParamPaper`. -/
noncomputable def binaryObjNuKappaPaper : ℝ :=
  -p * g X + ∑ t : Fin T, ∑ i : Fin n, (nuParam (w i) (D i t) Lmin * Z i t -
    kappaParamPaper (D i t) Lmin * Z i t * L (X t) (Y i t))

lemma binaryObjNuKappaPaper_def : binaryObjNuKappaPaper L Lmin p g w Y D X Z =
    -p * g X + ∑ t : Fin T, ∑ i : Fin n, (nuParam (w i) (D i t) Lmin * Z i t -
      kappaParamPaper (D i t) Lmin * Z i t * L (X t) (Y i t)) := by rfl

/-- Exact algebraic identity `binaryObj = binaryObjNuKappa` when `D i t ≠ Lmin` for all `i, t`. -/
theorem binaryObj_eq_nu_kappa (hD : ∀ i t, D i t ≠ Lmin) :
    binaryObj L Lmin p g w Y D X Z = binaryObjNuKappa L Lmin p g w Y D X Z := by
  rw [binaryObj_def, binaryObjNuKappa_def]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hd_ne : D i t - Lmin ≠ 0 := sub_ne_zero.mpr (hD i t)
  rw [nuParam_def, kappaParam_def, sub_div]; ring

end BinaryObjectives

section BinaryFeasibility
variable {n T : ℕ} (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ)

/-- Feasibility of `(X, Z)` for the bilinear binary formulation. -/
def IsBinaryFeasible (M : ℝ) (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2))
    (D : Fin n → Fin T → ℝ) (X : Fin T → EuclideanSpace ℝ (Fin 3))
    (Z : Fin n → Fin T → ℝ) : Prop :=
  ∀ i t, L (X t) (Y i t) - D i t ≤ M * (1 - Z i t) ∧ IsBinary (Z i t)

lemma isBinaryFeasible_def (M : ℝ) (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2))
    (D : Fin n → Fin T → ℝ) (X : Fin T → EuclideanSpace ℝ (Fin 3)) (Z : Fin n → Fin T → ℝ) :
    IsBinaryFeasible L M Y D X Z =
      ∀ i t, L (X t) (Y i t) - D i t ≤ M * (1 - Z i t) ∧ IsBinary (Z i t) := by rfl

@[simp, grind =] lemma isBinaryFeasible_iff (M : ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (Z : Fin n → Fin T → ℝ) :
    IsBinaryFeasible L M Y D X Z ↔
      ∀ i t, L (X t) (Y i t) - D i t ≤ M * (1 - Z i t) ∧ IsBinary (Z i t) := by rfl

/-- Canonical binary coverage indicator `z_{it} = 1` iff `L(x_t, y_{it}) ≤ d_{it}`. -/
noncomputable def canonicalCoverZ (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2))
    (D : Fin n → Fin T → ℝ) (X : Fin T → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : Fin T) : ℝ :=
  if L (X t) (Y i t) ≤ D i t then 1 else 0

lemma canonicalCoverZ_def (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : Fin T) :
    canonicalCoverZ L Y D X i t = if L (X t) (Y i t) ≤ D i t then 1 else 0 := by rfl

/-- `canonicalCoverZ` is binary at every `(i, t)`. -/
theorem isBinary_canonicalCoverZ (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2))
    (D : Fin n → Fin T → ℝ) (X : Fin T → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : Fin T) :
    IsBinary (canonicalCoverZ L Y D X i t) :=
  isBinary_ite (L (X t) (Y i t) ≤ D i t)

/-- Under `∀ i t, L (X t) (Y i t) - D i t ≤ M`, `canonicalCoverZ` is binary-feasible. -/
theorem isBinaryFeasible_canonicalCoverZ {M : ℝ} (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2))
    (D : Fin n → Fin T → ℝ) (X : Fin T → EuclideanSpace ℝ (Fin 3))
    (hM : ∀ i t, L (X t) (Y i t) - D i t ≤ M) :
    IsBinaryFeasible L M Y D X (canonicalCoverZ L Y D X) := by
  intro i t; refine ⟨?_, isBinary_canonicalCoverZ L Y D X i t⟩; rw [canonicalCoverZ_def]
  split_ifs with hle
  · simp only [sub_self, mul_zero, sub_nonpos]; exact hle
  · simp only [sub_zero, mul_one]; exact hM i t

/-- Evaluating `binaryObj` at `canonicalCoverZ` equals `discreteObj` whenever `Lmin < D i t`. -/
theorem binaryObj_canonicalCoverZ_eq_discreteObj {Lmin : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) (X : Fin T → EuclideanSpace ℝ (Fin 3)) :
    binaryObj L Lmin p g w Y D X (canonicalCoverZ L Y D X) = discreteObj L Lmin p g w Y D X := by
  rw [binaryObj_def, discreteObj_eq_sum_coverageLevel L p g w Y hD X]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [canonicalCoverZ_def]
  split_ifs with hle
  · rw [mul_one, coverageLevel_eq_div_of_le L (X t) (Y i t) (hD i t) hle]
  · rw [mul_zero, mul_zero, coverageLevel_eq_zero_of_ge L (X t) (Y i t) (hD i t)
      (not_le.mp hle).le, mul_zero]

/-- For any binary-feasible `Z` with `0 ≤ w` and `Lmin < D i t`, `binaryObj ≤ discreteObj`. -/
theorem binaryObj_le_discreteObj {Lmin M : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) {X : Fin T → EuclideanSpace ℝ (Fin 3)} {Z : Fin n → Fin T → ℝ}
    (hfeas : IsBinaryFeasible L M Y D X Z) :
    binaryObj L Lmin p g w Y D X Z ≤ discreteObj L Lmin p g w Y D X := by
  rw [binaryObj_def, discreteObj_eq_sum_coverageLevel L p g w Y hD X]
  refine add_le_add le_rfl ?_; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hcon, hbin⟩ := hfeas i t
  rcases hbin with hz | hz
  · rw [hz, mul_zero, mul_zero]
    exact mul_nonneg (hw i) (coverageLevel_nonneg L Lmin (X t) (Y i t) (D i t))
  · rw [hz, sub_self, mul_zero, sub_nonpos] at hcon
    rw [hz, mul_one, coverageLevel_eq_div_of_le L (X t) (Y i t) (hD i t) hcon]

/-- For fixed `X`, under `0 ≤ w`, `Lmin < D i t`, and `L (X t) (Y i t) - D i t ≤ M`,
`discreteObj` is the maximum of `binaryObj` over binary-feasible `Z`. -/
theorem isGreatest_binaryObj_eq_discreteObj {Lmin M : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) (X : Fin T → EuclideanSpace ℝ (Fin 3))
    (hM : ∀ i t, L (X t) (Y i t) - D i t ≤ M) : IsGreatest
      {v | ∃ Z, IsBinaryFeasible L M Y D X Z ∧ v = binaryObj L Lmin p g w Y D X Z}
      (discreteObj L Lmin p g w Y D X) := by
  refine ⟨⟨canonicalCoverZ L Y D X, isBinaryFeasible_canonicalCoverZ L Y D X hM,
    (binaryObj_canonicalCoverZ_eq_discreteObj L p g w Y hD X).symm⟩, ?_⟩
  rintro v ⟨Z, hfeas, rfl⟩; exact binaryObj_le_discreteObj L p g hw Y hD hfeas

end BinaryFeasibility

end BinaryFormulation

/-! ### 3. Linearized formulation with `S` variables and Big-$M$ sharpness -/

section LinearizedFormulation

variable {n T : ℕ}

/-- Linearized MINLP objective `-p g(X) + ∑_{t,i} (ν_{it} z_{it} - κ_{it} s_{it})`. -/
noncomputable def linearizedObj (Lmin p : ℝ) (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (w : Fin n → ℝ) (D : Fin n → Fin T → ℝ) (X : Fin T → EuclideanSpace ℝ (Fin 3))
    (Z S : Fin n → Fin T → ℝ) : ℝ :=
  -p * g X + ∑ t : Fin T, ∑ i : Fin n,
    (nuParam (w i) (D i t) Lmin * Z i t - kappaParam (w i) (D i t) Lmin * S i t)

lemma linearizedObj_def (Lmin p : ℝ) (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (w : Fin n → ℝ) (D : Fin n → Fin T → ℝ) (X : Fin T → EuclideanSpace ℝ (Fin 3))
    (Z S : Fin n → Fin T → ℝ) : linearizedObj Lmin p g w D X Z S = -p * g X +
      ∑ t : Fin T, ∑ i : Fin n,
        (nuParam (w i) (D i t) Lmin * Z i t - kappaParam (w i) (D i t) Lmin * S i t) := by rfl

/-- Feasibility of `(X, Z, S)` under binary and Big-$M$ McCormick linearization constraints. -/
def IsLinearizedFeasible (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (M : ℝ) (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (Z S : Fin n → Fin T → ℝ) : Prop :=
  IsBinaryFeasible L M Y D X Z ∧ ∀ i t, S i t ≤ M * Z i t ∧ S i t ≤ L (X t) (Y i t) ∧
    L (X t) (Y i t) - M * (1 - Z i t) ≤ S i t ∧ 0 ≤ S i t

lemma isLinearizedFeasible_def (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (M : ℝ) (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (Z S : Fin n → Fin T → ℝ) :
    IsLinearizedFeasible L M Y D X Z S = (IsBinaryFeasible L M Y D X Z ∧ ∀ i t,
      S i t ≤ M * Z i t ∧ S i t ≤ L (X t) (Y i t) ∧
        L (X t) (Y i t) - M * (1 - Z i t) ≤ S i t ∧ 0 ≤ S i t) := by rfl

@[simp, grind =] lemma isLinearizedFeasible_iff
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (Z S : Fin n → Fin T → ℝ) :
    IsLinearizedFeasible L M Y D X Z S ↔ IsBinaryFeasible L M Y D X Z ∧ ∀ i t,
      S i t ≤ M * Z i t ∧ S i t ≤ L (X t) (Y i t) ∧
        L (X t) (Y i t) - M * (1 - Z i t) ≤ S i t ∧ 0 ≤ S i t := by rfl

/-- Exact McCormick identity: every linearized-feasible `(X, Z, S)` satisfies
`S i t = Z i t * L (X t) (Y i t)`. -/
theorem linearized_exact_s {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    {X : Fin T → EuclideanSpace ℝ (Fin 3)} {Z S : Fin n → Fin T → ℝ}
    (hfeas : IsLinearizedFeasible L M Y D X Z S) (i : Fin n) (t : Fin T) :
    S i t = Z i t * L (X t) (Y i t) := by
  rw [isLinearizedFeasible_iff, isBinaryFeasible_iff] at hfeas
  obtain ⟨hbin, hS⟩ := hfeas; obtain ⟨_, hz⟩ := hbin i t; obtain ⟨hs1, hs2, hs3, hs4⟩ := hS i t
  rcases hz with h0 | h1
  · rw [h0, mul_zero] at hs1; rw [h0, zero_mul]; linarith
  · rw [h1, sub_self, mul_zero, sub_zero] at hs3; rw [h1, one_mul]; linarith

/-- Exact objective equivalence between `linearizedObj` and `binaryObj` when `D i t ≠ Lmin` for
all `i, t`. -/
theorem linearizedObj_eq_binaryObj
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {Lmin M : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, D i t ≠ Lmin) {X : Fin T → EuclideanSpace ℝ (Fin 3)} {Z S : Fin n → Fin T → ℝ}
    (hfeas : IsLinearizedFeasible L M Y D X Z S) :
    linearizedObj Lmin p g w D X Z S = binaryObj L Lmin p g w Y D X Z := by
  rw [binaryObj_eq_nu_kappa L Lmin p g w Y D X Z hD, linearizedObj_def, binaryObjNuKappa_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [linearized_exact_s hfeas i t, mul_assoc]

/-- For every linearized-feasible `(X, Z, S)` with `0 ≤ w` and `Lmin < D i t`,
`linearizedObj ≤ discreteObj`. -/
theorem linearizedObj_le_discreteObj
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {Lmin M : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) {X : Fin T → EuclideanSpace ℝ (Fin 3)}
    {Z S : Fin n → Fin T → ℝ} (hfeas : IsLinearizedFeasible L M Y D X Z S) :
    linearizedObj Lmin p g w D X Z S ≤ discreteObj L Lmin p g w Y D X := by
  rw [linearizedObj_eq_binaryObj p g w (fun i t ↦ (hD i t).ne') hfeas]
  exact binaryObj_le_discreteObj L p g hw Y hD
    ((isLinearizedFeasible_iff L M Y D X Z S).mp hfeas).1

/-- Canonical auxiliary variable `s_{it} = canonicalCoverZ i t * L(x_t, y_{it})`. -/
noncomputable def canonicalCoverS (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : Fin T) : ℝ :=
  canonicalCoverZ L Y D X i t * L (X t) (Y i t)

lemma canonicalCoverS_def (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : Fin T) :
    canonicalCoverS L Y D X i t = canonicalCoverZ L Y D X i t * L (X t) (Y i t) := by rfl

/-- Under `0 ≤ L (X t) (Y i t) ≤ M` and `L - D ≤ M`, `(canonicalCoverZ, canonicalCoverS)`
satisfies `IsLinearizedFeasible`. -/
theorem isLinearizedFeasible_canonical
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ) {M : ℝ}
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (hL0 : ∀ i t, 0 ≤ L (X t) (Y i t))
    (hLM : ∀ i t, L (X t) (Y i t) ≤ M) (hLDM : ∀ i t, L (X t) (Y i t) - D i t ≤ M) :
    IsLinearizedFeasible L M Y D X (canonicalCoverZ L Y D X) (canonicalCoverS L Y D X) := by
  rw [isLinearizedFeasible_iff]
  refine ⟨isBinaryFeasible_canonicalCoverZ L Y D X hLDM, fun i t ↦ ?_⟩
  have hz := isBinary_canonicalCoverZ L Y D X i t; rw [canonicalCoverS_def]
  rcases hz with hz0 | hz1
  · rw [hz0, zero_mul, mul_zero, sub_zero, mul_one]
    exact ⟨le_rfl, hL0 i t, sub_nonpos.mpr (hLM i t), le_rfl⟩
  · rw [hz1, one_mul, mul_one, sub_self, mul_zero, sub_zero]
    exact ⟨hLM i t, le_rfl, le_rfl, hL0 i t⟩

/-- Sufficient box-bound criterion for canonical linearized feasibility: `0 ≤ Lmin ≤ L ≤ Lmax ≤ M`
and `Lmin < D i t`. -/
theorem isLinearizedFeasible_canonical_of_bounds
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ) {Lmin Lmax M : ℝ}
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (hLmin0 : 0 ≤ Lmin)
    (hLo : ∀ i t, Lmin ≤ L (X t) (Y i t)) (hHi : ∀ i t, L (X t) (Y i t) ≤ Lmax)
    (hD : ∀ i t, Lmin < D i t) (hM : Lmax ≤ M) :
    IsLinearizedFeasible L M Y D X (canonicalCoverZ L Y D X) (canonicalCoverS L Y D X) :=
  isLinearizedFeasible_canonical L Y D X (fun i t ↦ hLmin0.trans (hLo i t))
    (fun i t ↦ (hHi i t).trans hM) (fun i t ↦ by linarith [hLmin0, hHi i t, hD i t, hM])

/-- Exact equivalence between `discreteObj` and the linearized maximum over `(Z, S)` for fixed
`X`. -/
theorem max_linearizedObj_eq_discreteObj
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ) {Lmin M : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) (X : Fin T → EuclideanSpace ℝ (Fin 3))
    (hL0 : ∀ i t, 0 ≤ L (X t) (Y i t)) (hLM : ∀ i t, L (X t) (Y i t) ≤ M)
    (hLDM : ∀ i t, L (X t) (Y i t) - D i t ≤ M) : IsGreatest
      {v | ∃ Z S, IsLinearizedFeasible L M Y D X Z S ∧ v = linearizedObj Lmin p g w D X Z S}
      (discreteObj L Lmin p g w Y D X) := by
  have hcan := isLinearizedFeasible_canonical L Y D X hL0 hLM hLDM
  refine ⟨⟨canonicalCoverZ L Y D X, canonicalCoverS L Y D X, hcan, ?_⟩, ?_⟩
  · rw [linearizedObj_eq_binaryObj p g w (fun i t ↦ (hD i t).ne') hcan,
      binaryObj_canonicalCoverZ_eq_discreteObj L p g w Y hD X]
  · rintro v ⟨Z, S, hfeas, rfl⟩; exact linearizedObj_le_discreteObj p g hw hD hfeas

/-- Whenever `M < L (X t) (Y i t)`, `Z i t = 1` is infeasible for `IsLinearizedFeasible`. -/
theorem not_isLinearizedFeasible_of_lt_at_one
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    {X : Fin T → EuclideanSpace ℝ (Fin 3)} {Z S : Fin n → Fin T → ℝ} {i : Fin n} {t : Fin T}
    (hML : M < L (X t) (Y i t)) (hz : Z i t = 1) : ¬ IsLinearizedFeasible L M Y D X Z S := by
  rw [isLinearizedFeasible_iff]
  intro ⟨_, hS⟩; obtain ⟨hs1, _, hs3, _⟩ := hS i t; rw [hz] at hs1 hs3; linarith

end LinearizedFormulation

/-! ### 4. Physical suburban instantiations and Section 4 errata counterexamples -/

section SuburbanDiscreteAndErrata

/-- Canonical Big-$M$ linearized feasibility for the physical suburban Al-Hourani path loss
`pathLoss suburbanChannel` over any trajectory `X` inside `paperRegionQ` and users `Y` inside
`paperRegionS`, using `Lmin = 70`, `M = 131`, and demands `D i t > 70`. -/
theorem suburban_canonical_linearized_feasible {n T : ℕ}
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} (hY : ∀ i t, Y i t ∈ paperRegionS)
    {D : Fin n → Fin T → ℝ} (hD : ∀ i t, 70 < D i t)
    {X : Fin T → EuclideanSpace ℝ (Fin 3)} (hX : ∀ t, X t ∈ paperRegionQ) :
    IsLinearizedFeasible (pathLoss suburbanChannel) 131 Y D X
      (canonicalCoverZ (pathLoss suburbanChannel) Y D X)
      (canonicalCoverS (pathLoss suburbanChannel) Y D X) :=
  isLinearizedFeasible_canonical_of_bounds (pathLoss suburbanChannel) Y D X
    (Lmin := 70) (Lmax := 131) (M := 131) (by norm_num)
    (fun i t ↦ (suburban_pathLoss_bounds (hX t) (hY i t)).1.le)
    (fun i t ↦ (suburban_pathLoss_bounds (hX t) (hY i t)).2.le)
    hD le_rfl

/-- Equivalence between `discreteObj` and the linearized maximum over `(Z, S)` specialized to
`pathLoss suburbanChannel` and `relocDist x0 xEnd` on `paperRegionQ × paperRegionS`. -/
theorem suburban_max_linearizedObj_eq_discreteObj {n T : ℕ} (p : ℝ)
    (x0 xEnd : EuclideanSpace ℝ (Fin 3)) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} (hY : ∀ i t, Y i t ∈ paperRegionS)
    {D : Fin n → Fin T → ℝ} (hD : ∀ i t, 70 < D i t)
    {X : Fin T → EuclideanSpace ℝ (Fin 3)} (hX : ∀ t, X t ∈ paperRegionQ) :
    IsGreatest
      {v | ∃ Z S, IsLinearizedFeasible (pathLoss suburbanChannel) 131 Y D X Z S ∧
        v = linearizedObj 70 p (relocDist x0 xEnd) w D X Z S}
      (discreteObj (pathLoss suburbanChannel) 70 p (relocDist x0 xEnd) w Y D X) :=
  max_linearizedObj_eq_discreteObj (pathLoss suburbanChannel) p (relocDist x0 xEnd) hw Y hD X
    (fun i t ↦ by linarith [(suburban_pathLoss_bounds (hX t) (hY i t)).1])
    (fun i t ↦ (suburban_pathLoss_bounds (hX t) (hY i t)).2.le)
    (fun i t ↦ by linarith [(suburban_pathLoss_bounds (hX t) (hY i t)).2, hD i t])

/-- Physical suburban counterexample inside `paperRegionQ × paperRegionS` on
`pathLoss suburbanChannel` and `relocDist` showing that `kappaParamPaper` (`1 / (d - L^-)`,
omitting `w_i`) makes the objective strictly negative while `binaryObj` is strictly positive for
`w = 0.5`, `d = 105`. -/
theorem suburban_kappaParamPaper_ne_binaryObj :
    let x0 : EuclideanSpace ℝ (Fin 3) := !₂[750, 750, 100]
    let X : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ x0
    let Y : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[750, 750]
    let D : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 105
    let w : Fin 1 → ℝ := fun _ ↦ 0.5
    let Z := canonicalCoverZ (pathLoss suburbanChannel) Y D X
    (∀ t, X t ∈ paperRegionQ) ∧ (∀ i t, Y i t ∈ paperRegionS) ∧
      (∀ i, w i ∈ Set.Icc 0 1) ∧ (∀ i t, 70 < D i t) ∧
      IsBinaryFeasible (pathLoss suburbanChannel) 131 Y D X Z ∧
      0 < binaryObj (pathLoss suburbanChannel) 70 0.5 (relocDist x0 x0) w Y D X Z ∧
      binaryObjNuKappaPaper (pathLoss suburbanChannel) 70 0.5 (relocDist x0 x0) w Y D X Z < 0 ∧
      binaryObjNuKappaPaper (pathLoss suburbanChannel) 70 0.5 (relocDist x0 x0) w Y D X Z ≠
        binaryObj (pathLoss suburbanChannel) 70 0.5 (relocDist x0 x0) w Y D X Z := by
  intro x0 X Y D w Z
  have hXQ : ∀ t, X t ∈ paperRegionQ := fun _ ↦ by simp [mem_paperRegionQ_iff, X, x0]; norm_num
  have hYS : ∀ i t, Y i t ∈ paperRegionS := fun _ _ ↦ by
    simp [mem_paperRegionS_iff, Y]; norm_num
  have hw : ∀ i, w i ∈ Set.Icc 0 1 := fun _ ↦ by simp [w]; norm_num
  have hD : ∀ i t, (70 : ℝ) < D i t := fun _ _ ↦ by norm_num [D]
  obtain ⟨hL_lo, hL_hi⟩ := suburban_pathLoss_center_bounds
  have hZ1 : Z 0 0 = 1 := by
    dsimp only [Z]; rw [canonicalCoverZ_def]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by linarith : pathLoss suburbanChannel
      (X 0) (Y 0 0) ≤ D 0 0) hnot
  have hfeas : IsBinaryFeasible (pathLoss suburbanChannel) 131 Y D X Z :=
    isBinaryFeasible_canonicalCoverZ (pathLoss suburbanChannel) Y D X fun i t ↦ by
      fin_cases i; fin_cases t; dsimp only [X, x0, Y, D]; linarith
  have hreloc : relocDist x0 x0 X = 0 := relocDist_const_one x0
  have hpos : 0 < binaryObj (pathLoss suburbanChannel) 70 0.5 (relocDist x0 x0) w Y D X Z := by
    rw [binaryObj_def, hreloc, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.sum_singleton, hZ1]
    dsimp only [X, x0, Y, D, w]; linarith
  have hneg : binaryObjNuKappaPaper (pathLoss suburbanChannel) 70 0.5 (relocDist x0 x0)
      w Y D X Z < 0 := by
    rw [binaryObjNuKappaPaper_def, hreloc, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.sum_singleton, hZ1, nuParam_def, kappaParamPaper_def]
    dsimp only [X, x0, Y, D, w]; linarith
  exact ⟨hXQ, hYS, hw, hD, hfeas, hpos, hneg, by linarith⟩

/-- Physical suburban counterexample inside `paperRegionQ × paperRegionS` on
`pathLoss suburbanChannel` showing `M = L^+ - L^-` is insufficient: with verified box bounds
`L^- = 70` and `L^+ = 131` (`M = 61`), at `(750, 750, 100) ∈ paperRegionQ` and
`(750, 750) ∈ paperRegionS` with `d = 105`, the user is covered (`Z 0 0 = 1`) yet no auxiliary
matrix `S` satisfies `IsLinearizedFeasible`. -/
theorem suburban_bigM_diff_infeasible_at_z_one :
    let Lmin : ℝ := 70
    let Lmax : ℝ := 131
    let X : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[750, 750, 100]
    let Y : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[750, 750]
    let D : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 105
    let Z := canonicalCoverZ (pathLoss suburbanChannel) Y D X
    (∀ x ∈ paperRegionQ, ∀ y ∈ paperRegionS,
      Lmin ≤ pathLoss suburbanChannel x y ∧ pathLoss suburbanChannel x y ≤ Lmax) ∧
      X 0 ∈ paperRegionQ ∧ Y 0 0 ∈ paperRegionS ∧
      pathLoss suburbanChannel (X 0) (Y 0 0) ≤ D 0 0 ∧ Z 0 0 = 1 ∧
      ∀ S : Fin 1 → Fin 1 → ℝ,
        ¬ IsLinearizedFeasible (pathLoss suburbanChannel) (Lmax - Lmin) Y D X Z S := by
  intro Lmin Lmax X Y D Z
  have hbox : ∀ x ∈ paperRegionQ, ∀ y ∈ paperRegionS,
      Lmin ≤ pathLoss suburbanChannel x y ∧ pathLoss suburbanChannel x y ≤ Lmax :=
    fun x hx y hy ↦ ⟨(suburban_pathLoss_bounds hx hy).1.le, (suburban_pathLoss_bounds hx hy).2.le⟩
  have hx : X 0 ∈ paperRegionQ := by simp [mem_paperRegionQ_iff, X]; norm_num
  have hy : Y 0 0 ∈ paperRegionS := by simp [mem_paperRegionS_iff, Y]; norm_num
  obtain ⟨hL_lo, hL_hi⟩ := suburban_pathLoss_center_bounds
  have hcov : pathLoss suburbanChannel (X 0) (Y 0 0) ≤ D 0 0 := by dsimp only [X, Y, D]; linarith
  have hZ1 : Z 0 0 = 1 := by
    dsimp only [Z]; rw [canonicalCoverZ_def]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hcov hnot
  refine ⟨hbox, hx, hy, hcov, hZ1, fun S ↦ ?_⟩
  exact not_isLinearizedFeasible_of_lt_at_one (i := 0) (t := 0)
    (by dsimp only [Lmin, Lmax, X, Y]; linarith) hZ1

end SuburbanDiscreteAndErrata

end Papers.arxiv_2012_04909
