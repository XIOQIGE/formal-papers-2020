module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Kalpa Madhawa, "Octonionic Quadratic
   Equations", arXiv:2012.15746 (v1), https://arxiv.org/abs/2012.15746. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15746.Algebra
public import Papers.arxiv_2012_15746.RealSystem

/-!
# Octonionic Quadratic Formulas and Worked Examples

This module formalizes the explicit solution formulas for the monic left octonionic quadratic
equation $x^2 + bx + c = 0$ over `TauCeti.DivisionOctonionReal` across all four coefficient regimes,
together with root existence for arbitrary coefficients and the four worked examples.

## Main definitions

* `Papers.arxiv_2012_15746.case3Rho` and `Papers.arxiv_2012_15746.case3Root`: the positive
  auxiliary radial parameter $\rho$ and closed-form roots for real $b$ and non-real $c$.
* `Papers.arxiv_2012_15746.case4B'`, `Papers.arxiv_2012_15746.case4C'`,
  `Papers.arxiv_2012_15746.case4B`, `Papers.arxiv_2012_15746.case4E`, and
  `Papers.arxiv_2012_15746.case4D`: the depressed coefficients $b', c'$ and real invariants
  $B, E, D$ for non-real $b$.

## Main results

* `Papers.arxiv_2012_15746.theorem_2_3_case1`: real-root formula when $b, c \in \mathbb{R}$ and
  $4c \le b^2$.
* `Papers.arxiv_2012_15746.theorem_2_3_case2`, `Papers.arxiv_2012_15746.normSq_eq_of_case2`,
  and `Papers.arxiv_2012_15746.case2_not_full_seven_sphere`: six-sphere solution family in
  the hyperplane $\mathrm{Re}(x) = -b/2$, constant norm $|x|^2 = c$ when $b, c \in \mathbb{R}$
  and $b^2 < 4c$, and counterexample showing the solution set is strictly smaller than the full
  $7$-sphere $|x|^2 = c$.
* `Papers.arxiv_2012_15746.theorem_2_3_case3`: two-root formula when $b \in \mathbb{R}$ and
  $c \notin \mathbb{R}$.
* `Papers.arxiv_2012_15746.theorem_2_3_case4` and
  `Papers.arxiv_2012_15746.theorem_2_3_case4_cases`: solution characterization when
  $b \notin \mathbb{R}$ via quadratic depression and the coupled real system.
* `Papers.arxiv_2012_15746.theorem_2_3`: unified four-case characterization for arbitrary
  $b, c \in \mathbb{O}$.
* `Papers.arxiv_2012_15746.exists_root_quadratic`: existence of at least one octonionic root for
  every monic left octonionic quadratic equation.
* `Papers.arxiv_2012_15746.example_1`, `Papers.arxiv_2012_15746.example_2`,
  `Papers.arxiv_2012_15746.example_2_infinite`, `Papers.arxiv_2012_15746.example_3`, and
  `Papers.arxiv_2012_15746.example_4`: complete solution sets for $x^2 + 5x + 6 = 0$,
  $x^2 + 1 = 0$ (together with infinitude of solutions), $x^2 - x + \mathbf{l} = 0$, and
  $x^2 + \mathbf{l}x + \mathbf{j} = 0$.

## Source correspondence

* `main.tex` (`arXiv:2012.15746v1`), Section 2:
  * Theorem 2.3 (Case 1) -> `theorem_2_3_case1`
  * Theorem 2.3 (Case 2) -> `theorem_2_3_case2`, `normSq_eq_of_case2`,
    `case2_not_full_seven_sphere`
  * Theorem 2.3 (Case 3) -> `case3Rho`, `case3Root`, `theorem_2_3_case3`
  * Theorem 2.3 (Case 4) -> `case4B'`, `case4C'`, `case4B`, `case4E`, `case4D`,
    `theorem_2_3_case4`, `theorem_2_3_case4_cases`
  * Theorem 2.3 (unified) and root existence -> `theorem_2_3`, `exists_root_quadratic`
  * Examples 1–4 -> `example_1`, `example_2`, `example_2_infinite`, `example_3`, `example_4`

## Formalization Notes

* Section 2, Case 2 geometric conclusion (`main.tex`, line 456,
  `arXiv:2012.15746v1`): after showing $|x|^2 = c$ for every solution $x$ of $x^2 + bx + c = 0$
  with $b, c \in \mathbb{R}$ and $b^2 < 4c$, the source states that the solutions are the set of
  all points on the $7$-sphere $S^7$ of radius $\sqrt{c}$. In fact, the solutions satisfy
  $\mathrm{Re}(x) = -b/2$ and form a $6$-sphere section (`theorem_2_3_case2`), which is
  strictly smaller than the full $7$-sphere $\{x \in \mathbb{O} \mid |x|^2 = c\}$ (refuted for
  $b = 0, c = 1$ at $x = 1$ by `case2_not_full_seven_sphere`).
-/

@[expose] public section

namespace Papers.arxiv_2012_15746

/-! ### Case 1: Real Coefficients with Nonnegative Discriminant ($4c \le b^2$) -/

/-- Characterization of roots of $x^2 + bx + c = 0$ in `TauCeti.DivisionOctonionReal` when
$b, c \in \mathbb{R}$ and $4c \le b^2$: the only solutions are the two real roots
$(-b \pm \sqrt{b^2 - 4c}) / 2$. -/
theorem theorem_2_3_case1 (b c : ℝ) (hdisc : 4 * c ≤ b ^ 2)
    (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + octOfReal b * x + octOfReal c = 0 ↔
      x = octOfReal ((-b + √(b ^ 2 - 4 * c)) / 2) ∨
        x = octOfReal ((-b - √(b ^ 2 - 4 * c)) / 2) := by
  rw [oct_quadratic_real_b_iff, octRe_octOfReal, octIm_octOfReal, add_zero]
  set s := √(b ^ 2 - 4 * c)
  have hs_sq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (sub_nonneg.mpr hdisc)
  constructor
  · rintro ⟨hre, him⟩
    have him0 : octIm x = 0 := by
      by_contra him_ne
      have h2 : 2 * octRe x + b = 0 := (smul_eq_zero.mp him).resolve_right him_ne
      have hns_pos : 0 < TauCeti.CayleyDickson.normSq (octIm x) :=
        TauCeti.CayleyDickson.normSq_pos.mpr him_ne
      have hid :
          4 * (octRe x ^ 2 - TauCeti.CayleyDickson.normSq (octIm x) + b * octRe x + c) =
            (2 * octRe x + b) ^ 2 - (b ^ 2 - 4 * c) -
              4 * TauCeti.CayleyDickson.normSq (octIm x) := by
        ring
      rw [h2, zero_pow (by norm_num), zero_sub] at hid
      linarith
    have hx_real : x = octOfReal (octRe x) :=
      (octRe_add_octIm x).symm.trans (by rw [him0, add_zero])
    have hns0 : TauCeti.CayleyDickson.normSq (octIm x) = 0 := by
      rw [him0, map_zero]
    rw [hns0] at hre
    have hprod : (2 * octRe x + b - s) * (2 * octRe x + b + s) = 0 := by
      calc
        (2 * octRe x + b - s) * (2 * octRe x + b + s)
            = 4 * (octRe x ^ 2 - 0 + b * octRe x + c) - (s ^ 2 - (b ^ 2 - 4 * c)) := by ring
        _ = 0 := by rw [hre, hs_sq]; ring
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (hx_real.trans (congrArg octOfReal (by linarith)))
    · exact Or.inr (hx_real.trans (congrArg octOfReal (by linarith)))
  · rintro (rfl | rfl)
    · refine ⟨?_, by rw [octIm_octOfReal, smul_zero]⟩
      rw [octRe_octOfReal, octIm_octOfReal, map_zero]
      calc
        ((-b + s) / 2) ^ 2 - 0 + b * ((-b + s) / 2) + c
            = (s ^ 2 - (b ^ 2 - 4 * c)) / 4 := by ring
        _ = 0 := by rw [hs_sq, sub_self, zero_div]
    · refine ⟨?_, by rw [octIm_octOfReal, smul_zero]⟩
      rw [octRe_octOfReal, octIm_octOfReal, map_zero]
      calc
        ((-b - s) / 2) ^ 2 - 0 + b * ((-b - s) / 2) + c
            = (s ^ 2 - (b ^ 2 - 4 * c)) / 4 := by ring
        _ = 0 := by rw [hs_sq, sub_self, zero_div]

/-! ### Case 2: Real Coefficients with Negative Discriminant ($b^2 < 4c$) -/

/-- Characterization of roots of $x^2 + bx + c = 0$ in `TauCeti.DivisionOctonionReal` when
$b, c \in \mathbb{R}$ and $b^2 < 4c$: the solutions form a $6$-sphere in the $7$-dimensional
affine hyperplane $\mathrm{Re}(x) = -b/2$ (contained in the $7$-sphere $|x|^2 = c$),
parameterized by $(\alpha, \beta, \gamma, \delta, p, q, r) \in \mathbb{R}^7$ with sum of
squares $4c - b^2$. -/
theorem theorem_2_3_case2 (b c : ℝ) (hdisc : b ^ 2 < 4 * c)
    (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + octOfReal b * x + octOfReal c = 0 ↔
      ∃ α β γ δ p q r : ℝ,
        α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 + p ^ 2 + q ^ 2 + r ^ 2 = 4 * c - b ^ 2 ∧
        x = (1 / 2 : ℝ) • (-octOfReal b + α • octI + β • octJ + γ • octK +
          δ • octL + p • octIL + q • octJL + r • octKL) := by
  rw [oct_quadratic_real_b_iff, octRe_octOfReal, octIm_octOfReal, add_zero]
  constructor
  · rintro ⟨hre, him⟩
    have h2 : 2 * octRe x + b = 0 := by
      by_contra h2_ne
      have him0 : octIm x = 0 := (smul_eq_zero.mp him).resolve_left h2_ne
      have hns0 : TauCeti.CayleyDickson.normSq (octIm x) = 0 := by
        rw [him0, map_zero]
      have hpos : 0 < (2 * octRe x + b) ^ 2 + (4 * c - b ^ 2) := by
        nlinarith [sq_nonneg (2 * octRe x + b)]
      have hid :
          4 * (octRe x ^ 2 - TauCeti.CayleyDickson.normSq (octIm x) + b * octRe x + c) =
            (2 * octRe x + b) ^ 2 + (4 * c - b ^ 2) := by
        rw [hns0]
        ring
      linarith
    have hre_eq : octRe x = -b / 2 := by linarith
    have hns_eq : TauCeti.CayleyDickson.normSq (octIm x) = (4 * c - b ^ 2) / 4 := by
      nlinarith
    rw [normSq_octIm_eq_sum_sq] at hns_eq
    refine ⟨2 * x.fst.imI, 2 * x.fst.imJ, 2 * x.fst.imK, 2 * x.snd.re,
      2 * x.snd.imI, 2 * x.snd.imJ, 2 * x.snd.imK, by linarith, ?_⟩
    rw [← octRe_add_octIm x, octIm_eq_basis_sum x, hre_eq]
    ext <;>
      simp [octOfReal_def, octI_def, octJ_def, octK_def, octL_def,
        octIL_def, octJL_def, octKL_def, -Quaternion.coe_div]
    ring
  · rintro ⟨α, β, γ, δ, p, q, r, hsum, rfl⟩
    have hre_val :
        octRe ((1 / 2 : ℝ) • (-octOfReal b + α • octI + β • octJ + γ • octK +
          δ • octL + p • octIL + q • octJL + r • octKL)) = -b / 2 := by
      rw [octRe_def]
      simp [octOfReal_def, octI_def, octJ_def, octK_def, octL_def,
        octIL_def, octJL_def, octKL_def]
      ring
    have hns_val :
        TauCeti.CayleyDickson.normSq (octIm ((1 / 2 : ℝ) • (-octOfReal b + α • octI +
          β • octJ + γ • octK + δ • octL + p • octIL + q • octJL + r • octKL))) =
          (4 * c - b ^ 2) / 4 := by
      rw [normSq_octIm_eq_sum_sq]
      simp [octOfReal_def, octI_def, octJ_def, octK_def, octL_def,
        octIL_def, octJL_def, octKL_def]
      linarith
    refine ⟨?_, ?_⟩
    · rw [hre_val, hns_val]
      ring
    · have h2 : 2 * octRe ((1 / 2 : ℝ) • (-octOfReal b + α • octI + β • octJ + γ • octK +
          δ • octL + p • octIL + q • octJL + r • octKL)) + b = 0 := by
        rw [hre_val]
        ring
      rw [h2, zero_smul]

/-- Every solution $x$ of $x^2 + bx + c = 0$ with $b, c \in \mathbb{R}$ and $b^2 < 4c$ satisfies
$|x|^2 = c$. -/
theorem normSq_eq_of_case2 (b c : ℝ) (hdisc : b ^ 2 < 4 * c)
    {x : TauCeti.DivisionOctonionReal}
    (hx : x ^ 2 + octOfReal b * x + octOfReal c = 0) :
    TauCeti.CayleyDickson.normSq x = c := by
  obtain ⟨α, β, γ, δ, p, q, r, hsum, rfl⟩ := (theorem_2_3_case2 b c hdisc x).mp hx
  rw [normSq_oct_eq_sum_sq]
  simp [octOfReal_def, octI_def, octJ_def, octK_def, octL_def,
    octIL_def, octJL_def, octKL_def]
  linarith

/-- Disproof of the over-broad geometric conclusion in `main.tex:456` claiming that the
Case 2 solution set equals the entire $7$-sphere $\{x \in \mathbb{O} \mid |x|^2 = c\}$:
for $b = 0, c = 1$ ($b^2 < 4c$), the octonion $1$ satisfies $|1|^2 = 1$ yet
$1^2 + 0 \cdot 1 + 1 \neq 0$, so the solution set is strictly smaller than the $7$-sphere
(it is the $6$-sphere section $\mathrm{Re}(x) = -b/2$). -/
theorem case2_not_full_seven_sphere :
    (0 : ℝ) ^ 2 < 4 * 1 ∧
      TauCeti.CayleyDickson.normSq (1 : TauCeti.DivisionOctonionReal) = 1 ∧
      (1 : TauCeti.DivisionOctonionReal) ^ 2 + octOfReal 0 * 1 + octOfReal 1 ≠ 0 ∧
      {x : TauCeti.DivisionOctonionReal |
        x ^ 2 + octOfReal 0 * x + octOfReal 1 = 0} ≠
      {x : TauCeti.DivisionOctonionReal | TauCeti.CayleyDickson.normSq x = 1} := by
  have hns1 : TauCeti.CayleyDickson.normSq (1 : TauCeti.DivisionOctonionReal) = 1 := by simp
  have hne : (1 : TauCeti.DivisionOctonionReal) ^ 2 + octOfReal 0 * 1 + octOfReal 1 ≠ 0 := by
    intro h
    have h0 := congrArg octRe h
    simp [oct_pow_two] at h0
  refine ⟨by norm_num, hns1, hne, fun heq => hne ?_⟩
  change (1 : TauCeti.DivisionOctonionReal) ∈
    {x : TauCeti.DivisionOctonionReal | x ^ 2 + octOfReal 0 * x + octOfReal 1 = 0}
  rw [heq]
  exact hns1

/-! ### Case 3: Real Linear Coefficient and Non-Real Constant Term ($\mathrm{Im}(c) \neq 0$) -/

/-- Auxiliary positive radial parameter
$\rho = \sqrt{\bigl(b^2 - 4c_0 + \sqrt{(b^2 - 4c_0)^2 + 16|\mathrm{Im}(c)|^2}\bigr)/2}$
for solving $x^2 + bx + c = 0$ when $b \in \mathbb{R}$ and $c \notin \mathbb{R}$. -/
noncomputable def case3Rho (b : ℝ) (c : TauCeti.DivisionOctonionReal) : ℝ :=
  √((b ^ 2 - 4 * c.fst.re +
    √((b ^ 2 - 4 * c.fst.re) ^ 2 +
      16 * (c.fst.imI ^ 2 + c.fst.imJ ^ 2 + c.fst.imK ^ 2 +
        c.snd.re ^ 2 + c.snd.imI ^ 2 + c.snd.imJ ^ 2 + c.snd.imK ^ 2))) / 2)

/-- Definitional unfolding lemma for `case3Rho`. -/
theorem case3Rho_def (b : ℝ) (c : TauCeti.DivisionOctonionReal) :
    case3Rho b c =
      √((b ^ 2 - 4 * c.fst.re +
        √((b ^ 2 - 4 * c.fst.re) ^ 2 +
          16 * (c.fst.imI ^ 2 + c.fst.imJ ^ 2 + c.fst.imK ^ 2 +
            c.snd.re ^ 2 + c.snd.imI ^ 2 + c.snd.imJ ^ 2 + c.snd.imK ^ 2))) / 2) :=
  rfl

/-- Coordinate-free expression of `case3Rho` in terms of `octRe c` and `normSq (octIm c)`. -/
theorem case3Rho_eq (b : ℝ) (c : TauCeti.DivisionOctonionReal) :
    case3Rho b c =
      √((b ^ 2 - 4 * octRe c +
        √((b ^ 2 - 4 * octRe c) ^ 2 +
          16 * TauCeti.CayleyDickson.normSq (octIm c))) / 2) := by
  rw [case3Rho_def, octRe_def, normSq_octIm_eq_sum_sq]

/-- Strict positivity of `case3Rho b c` when $\mathrm{Im}(c) \neq 0$. -/
theorem case3Rho_pos {b : ℝ} {c : TauCeti.DivisionOctonionReal} (hc : octIm c ≠ 0) :
    0 < case3Rho b c := by
  rw [case3Rho_eq, Real.sqrt_pos]
  set d := b ^ 2 - 4 * octRe c
  set w2 := TauCeti.CayleyDickson.normSq (octIm c)
  have hw2 : 0 < w2 := TauCeti.CayleyDickson.normSq_pos.mpr hc
  have hlt : |d| < √(d ^ 2 + 16 * w2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith)
  linarith [neg_abs_le d]

/-- Formula for `case3Rho b c ^ 2`. -/
theorem case3Rho_sq (b : ℝ) (c : TauCeti.DivisionOctonionReal) :
    case3Rho b c ^ 2 =
      (b ^ 2 - 4 * octRe c +
        √((b ^ 2 - 4 * octRe c) ^ 2 +
          16 * TauCeti.CayleyDickson.normSq (octIm c))) / 2 := by
  rw [case3Rho_eq]
  set d := b ^ 2 - 4 * octRe c
  set w2 := TauCeti.CayleyDickson.normSq (octIm c)
  have hw2 : 0 ≤ w2 := TauCeti.CayleyDickson.normSq_nonneg
  have hle : |d| ≤ √(d ^ 2 + 16 * w2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  exact Real.sq_sqrt (by linarith [neg_abs_le d])

/-- Quartic polynomial identity $\rho^4 - (b^2 - 4\mathrm{Re}(c))\rho^2 - 4|\mathrm{Im}(c)|^2 = 0$
satisfied by $\rho = \mathrm{case3Rho}\, b\, c$. -/
theorem case3Rho_quartic (b : ℝ) (c : TauCeti.DivisionOctonionReal) :
    case3Rho b c ^ 4 - (b ^ 2 - 4 * octRe c) * case3Rho b c ^ 2 -
      4 * TauCeti.CayleyDickson.normSq (octIm c) = 0 := by
  set ρ := case3Rho b c
  set d := b ^ 2 - 4 * octRe c
  set w2 := TauCeti.CayleyDickson.normSq (octIm c)
  have hw2 : 0 ≤ w2 := TauCeti.CayleyDickson.normSq_nonneg
  have hsq : ρ ^ 2 = (d + √(d ^ 2 + 16 * w2)) / 2 := case3Rho_sq b c
  have hlin : 2 * ρ ^ 2 - d = √(d ^ 2 + 16 * w2) := by linarith
  have hrad : √(d ^ 2 + 16 * w2) ^ 2 = d ^ 2 + 16 * w2 :=
    Real.sq_sqrt (by positivity)
  have hsq2 : (2 * ρ ^ 2 - d) ^ 2 = d ^ 2 + 16 * w2 := by
    rw [hlin, hrad]
  linarith

/-- Rational identity $\rho^2 - 4|\mathrm{Im}(c)|^2 / \rho^2 = b^2 - 4\mathrm{Re}(c)$ for
$\rho = \mathrm{case3Rho}\, b\, c$ when $\mathrm{Im}(c) \neq 0$. -/
theorem case3Rho_sq_eq {b : ℝ} {c : TauCeti.DivisionOctonionReal} (hc : octIm c ≠ 0) :
    case3Rho b c ^ 2 - 4 * TauCeti.CayleyDickson.normSq (octIm c) / case3Rho b c ^ 2 =
      b ^ 2 - 4 * octRe c := by
  have hρ : case3Rho b c ≠ 0 := (case3Rho_pos hc).ne'
  have hq := case3Rho_quartic b c
  field_simp
  linarith

/-- Closed-form root $(-b + s\rho)/2 - (s/\rho)\mathrm{Im}(c)$ (for $s = \pm 1$) of
$x^2 + bx + c = 0$ when $b \in \mathbb{R}$ and $\mathrm{Im}(c) \neq 0$. -/
noncomputable def case3Root (b : ℝ) (c : TauCeti.DivisionOctonionReal) (s : ℝ) :
    TauCeti.DivisionOctonionReal :=
  let ρ := case3Rho b c
  octOfReal ((-b + s * ρ) / 2) - (s / ρ) • octIm c

/-- Definitional unfolding lemma for `case3Root`. -/
theorem case3Root_def (b : ℝ) (c : TauCeti.DivisionOctonionReal) (s : ℝ) :
    case3Root b c s =
      octOfReal ((-b + s * case3Rho b c) / 2) - (s / case3Rho b c) • octIm c :=
  rfl

/-- Real part of `case3Root b c s`. -/
theorem octRe_case3Root (b : ℝ) (c : TauCeti.DivisionOctonionReal) (s : ℝ) :
    octRe (case3Root b c s) = (-b + s * case3Rho b c) / 2 := by
  rw [case3Root_def, octRe_def]
  simp [-Quaternion.coe_div]

/-- Imaginary part of `case3Root b c s`. -/
@[simp]
theorem octIm_case3Root (b : ℝ) (c : TauCeti.DivisionOctonionReal) (s : ℝ) :
    octIm (case3Root b c s) = -(s / case3Rho b c) • octIm c := by
  rw [case3Root_def]
  simp [sub_eq_add_neg]

/-- Expansion of `case3Root b c s` in the eight standard octonion basis elements. -/
theorem case3Root_eq_basis (b : ℝ) (c : TauCeti.DivisionOctonionReal) (s : ℝ) :
    case3Root b c s =
      octOfReal ((-b + s * case3Rho b c) / 2) -
        (s * c.fst.imI / case3Rho b c) • octI -
        (s * c.fst.imJ / case3Rho b c) • octJ -
        (s * c.fst.imK / case3Rho b c) • octK -
        (s * c.snd.re / case3Rho b c) • octL -
        (s * c.snd.imI / case3Rho b c) • octIL -
        (s * c.snd.imJ / case3Rho b c) • octJL -
        (s * c.snd.imK / case3Rho b c) • octKL := by
  rw [case3Root_def]
  ext <;>
    simp [octOfReal_def, octI_def, octJ_def, octK_def, octL_def,
      octIL_def, octJL_def, octKL_def, -Quaternion.coe_div] <;>
    ring

private lemma case3Root_solves {b : ℝ} {c : TauCeti.DivisionOctonionReal} (hc : octIm c ≠ 0)
    {s : ℝ} (hs : s ^ 2 = 1) :
    case3Root b c s ^ 2 + octOfReal b * case3Root b c s + c = 0 := by
  rw [oct_quadratic_real_b_iff, octRe_case3Root, octIm_case3Root]
  set ρ := case3Rho b c
  have hρ : ρ ≠ 0 := (case3Rho_pos hc).ne'
  refine ⟨?_, ?_⟩
  · rw [TauCeti.CayleyDickson.normSq_smul]
    have hq := case3Rho_quartic b c
    have hid :
        4 * ρ ^ 2 *
          (((-b + s * ρ) / 2) ^ 2 -
            (-(s / ρ)) ^ 2 * TauCeti.CayleyDickson.normSq (octIm c) +
            b * ((-b + s * ρ) / 2) + octRe c) =
          s ^ 2 * ρ ^ 4 - (b ^ 2 - 4 * octRe c) * ρ ^ 2 -
            4 * s ^ 2 * TauCeti.CayleyDickson.normSq (octIm c) := by
      field_simp
      ring
    have hrhs :
        s ^ 2 * ρ ^ 4 - (b ^ 2 - 4 * octRe c) * ρ ^ 2 -
          4 * s ^ 2 * TauCeti.CayleyDickson.normSq (octIm c) = 0 := by
      rw [hs]
      linarith
    have hmul :
        4 * ρ ^ 2 *
          (((-b + s * ρ) / 2) ^ 2 -
            (-(s / ρ)) ^ 2 * TauCeti.CayleyDickson.normSq (octIm c) +
            b * ((-b + s * ρ) / 2) + octRe c) = 0 :=
      hid.trans hrhs
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  · rw [smul_smul]
    have hcoef : (2 * ((-b + s * ρ) / 2) + b) * -(s / ρ) = -1 := by
      calc
        (2 * ((-b + s * ρ) / 2) + b) * -(s / ρ) = -(s ^ 2) * (ρ / ρ) := by ring
        _ = -1 := by rw [hs, div_self hρ, mul_one]
    rw [hcoef, neg_one_smul, neg_add_cancel]

/-- Characterization of roots of $x^2 + bx + c = 0$ in `TauCeti.DivisionOctonionReal` when
$b \in \mathbb{R}$ and $c \notin \mathbb{R}$: there are exactly two roots, given by
`case3Root b c 1` and `case3Root b c (-1)`. -/
theorem theorem_2_3_case3 (b : ℝ) (c : TauCeti.DivisionOctonionReal) (hc : octIm c ≠ 0)
    (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + octOfReal b * x + c = 0 ↔ x = case3Root b c 1 ∨ x = case3Root b c (-1) := by
  constructor
  · intro hx
    rw [oct_quadratic_real_b_iff] at hx
    rcases hx with ⟨hre, him⟩
    set t := 2 * octRe x + b
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, zero_smul, zero_add] at him
      exact hc him
    have him_eq : octIm x = -(t⁻¹) • octIm c := by
      have h1 : t • octIm x = -octIm c := eq_neg_of_add_eq_zero_left him
      calc
        octIm x = t⁻¹ • (t • octIm x) := (inv_smul_smul₀ ht_ne (octIm x)).symm
        _ = t⁻¹ • (-octIm c) := by rw [h1]
        _ = -(t⁻¹) • octIm c := by rw [smul_neg, neg_smul]
    set ρ := case3Rho b c
    set d := b ^ 2 - 4 * octRe c
    set w2 := TauCeti.CayleyDickson.normSq (octIm c)
    have hρ_pos : 0 < ρ := case3Rho_pos hc
    have hw2_pos : 0 < w2 := TauCeti.CayleyDickson.normSq_pos.mpr hc
    have hq := case3Rho_quartic b c
    have hns_im : TauCeti.CayleyDickson.normSq (octIm x) = (t⁻¹) ^ 2 * w2 := by
      rw [him_eq, TauCeti.CayleyDickson.normSq_smul, neg_sq]
    have hcancel_t : t ^ 2 * (t⁻¹ ^ 2 * w2) = w2 := by field_simp
    have ht_quartic : t ^ 4 - d * t ^ 2 - 4 * w2 = 0 := by
      have hid :
          4 * t ^ 2 * (octRe x ^ 2 - TauCeti.CayleyDickson.normSq (octIm x) +
            b * octRe x + octRe c) =
            t ^ 4 - d * t ^ 2 - 4 * w2 := by
        rw [hns_im]
        calc
          4 * t ^ 2 * (octRe x ^ 2 - t⁻¹ ^ 2 * w2 + b * octRe x + octRe c)
              = 4 * t ^ 2 * (octRe x ^ 2 + b * octRe x + octRe c) -
                  4 * (t ^ 2 * (t⁻¹ ^ 2 * w2)) := by ring
          _ = t ^ 4 - d * t ^ 2 - 4 * w2 := by
            rw [hcancel_t]
            dsimp only [t, d]
            ring
      rw [hre, mul_zero] at hid
      exact hid.symm
    have hfac : (t ^ 2 - ρ ^ 2) * (t ^ 2 + ρ ^ 2 - d) = 0 := by
      calc
        (t ^ 2 - ρ ^ 2) * (t ^ 2 + ρ ^ 2 - d)
            = (t ^ 4 - d * t ^ 2 - 4 * w2) - (ρ ^ 4 - d * ρ ^ 2 - 4 * w2) := by ring
        _ = 0 := by rw [ht_quartic, hq, sub_self]
    have hsecond_pos : 0 < t ^ 2 + ρ ^ 2 - d := by
      have hmul : 0 < ρ ^ 2 * (t ^ 2 + ρ ^ 2 - d) := by
        have hid : ρ ^ 2 * (t ^ 2 + ρ ^ 2 - d) = ρ ^ 2 * t ^ 2 + 4 * w2 := by
          linarith
        rw [hid]
        positivity
      by_contra! hle
      have hnonpos : ρ ^ 2 * (t ^ 2 + ρ ^ 2 - d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hle
      linarith
    have ht2_eq : (t - ρ) * (t + ρ) = 0 := by
      have hsub : t ^ 2 - ρ ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_right hsecond_pos.ne'
      linarith
    rcases mul_eq_zero.mp ht2_eq with hpos | hneg
    · refine Or.inl ?_
      have ht_val : t = ρ := sub_eq_zero.mp hpos
      have hre_val : octRe x = (-b + 1 * ρ) / 2 := by linarith
      rw [← octRe_add_octIm x, hre_val, him_eq, ht_val, case3Root_def]
      dsimp only [ρ]
      rw [one_div, sub_eq_add_neg, neg_smul]
    · refine Or.inr ?_
      have ht_val : t = -ρ := add_eq_zero_iff_eq_neg.mp hneg
      have hre_val : octRe x = (-b + -1 * ρ) / 2 := by linarith
      rw [← octRe_add_octIm x, hre_val, him_eq, ht_val, case3Root_def]
      dsimp only [ρ]
      rw [inv_neg, neg_neg, sub_eq_add_neg, ← neg_smul, neg_div, neg_neg, one_div]
  · rintro (rfl | rfl)
    · exact case3Root_solves hc (by norm_num)
    · exact case3Root_solves hc (by norm_num)

/-! ### Case 4: Non-Real Linear Coefficient ($\mathrm{Im}(b) \neq 0$) -/

/-- Depressed pure imaginary linear coefficient $b' = b - \mathrm{Re}(b) = \mathrm{Im}(b)$ when
$\mathrm{Im}(b) \neq 0$. -/
def case4B' (b : TauCeti.DivisionOctonionReal) : TauCeti.DivisionOctonionReal :=
  octIm b

/-- Definitional unfolding lemma for `case4B'`. -/
theorem case4B'_def (b : TauCeti.DivisionOctonionReal) : case4B' b = octIm b :=
  rfl

/-- Simplification rule rewriting `case4B' b` to `octIm b`. -/
@[simp]
theorem case4B'_eq (b : TauCeti.DivisionOctonionReal) : case4B' b = octIm b :=
  rfl

/-- The real part of `case4B' b` vanishes. -/
theorem octRe_case4B' (b : TauCeti.DivisionOctonionReal) : octRe (case4B' b) = 0 := by
  simp

/-- Conjugation negates `case4B' b`. -/
theorem star_case4B' (b : TauCeti.DivisionOctonionReal) : star (case4B' b) = -case4B' b := by
  simp

/-- Depressed constant coefficient $c' = c - (\mathrm{Re}(b)/2)(b - \mathrm{Re}(b)/2)$ when
$\mathrm{Im}(b) \neq 0$. -/
noncomputable def case4C' (b c : TauCeti.DivisionOctonionReal) : TauCeti.DivisionOctonionReal :=
  c - octOfReal (octRe b / 2) * (b - octOfReal (octRe b / 2))

/-- Definitional unfolding lemma for `case4C'`. -/
theorem case4C'_def (b c : TauCeti.DivisionOctonionReal) :
    case4C' b c = c - octOfReal (octRe b / 2) * (b - octOfReal (octRe b / 2)) :=
  rfl

/-- Real invariant $B = |b'|^2 + 2\mathrm{Re}(c')$ when $\mathrm{Im}(b) \neq 0$. -/
noncomputable def case4B (b c : TauCeti.DivisionOctonionReal) : ℝ :=
  TauCeti.CayleyDickson.normSq (case4B' b) + 2 * octRe (case4C' b c)

/-- Definitional unfolding lemma for `case4B`. -/
theorem case4B_def (b c : TauCeti.DivisionOctonionReal) :
    case4B b c = TauCeti.CayleyDickson.normSq (case4B' b) + 2 * octRe (case4C' b c) :=
  rfl

/-- Real invariant $E = |c'|^2$ when $\mathrm{Im}(b) \neq 0$. -/
noncomputable def case4E (b c : TauCeti.DivisionOctonionReal) : ℝ :=
  TauCeti.CayleyDickson.normSq (case4C' b c)

/-- Definitional unfolding lemma for `case4E`. -/
theorem case4E_def (b c : TauCeti.DivisionOctonionReal) :
    case4E b c = TauCeti.CayleyDickson.normSq (case4C' b c) :=
  rfl

/-- Real invariant $D = 2\mathrm{Re}(\overline{b'}c')$ when $\mathrm{Im}(b) \neq 0$. -/
noncomputable def case4D (b c : TauCeti.DivisionOctonionReal) : ℝ :=
  2 * octRe (star (case4B' b) * case4C' b c)

/-- Definitional unfolding lemma for `case4D`. -/
theorem case4D_def (b c : TauCeti.DivisionOctonionReal) :
    case4D b c = 2 * octRe (star (case4B' b) * case4C' b c) :=
  rfl

/-- Nonnegativity of $E = |c'|^2$. -/
theorem case4E_nonneg (b c : TauCeti.DivisionOctonionReal) : 0 ≤ case4E b c :=
  TauCeti.CayleyDickson.normSq_nonneg

/-- Strict inequality $B^2 < 4E$ whenever $\mathrm{Im}(b) \neq 0$ and $B < 0$. -/
theorem case4B_sq_lt_four_mul_case4E (b c : TauCeti.DivisionOctonionReal)
    (hb : octIm b ≠ 0) (hB : case4B b c < 0) :
    case4B b c ^ 2 < 4 * case4E b c := by
  have hbp : 0 < TauCeti.CayleyDickson.normSq (case4B' b) :=
    TauCeti.CayleyDickson.normSq_pos.mpr hb
  have hre : 2 * octRe (case4C' b c) < case4B b c := by
    rw [case4B_def]
    linarith
  have hE : octRe (case4C' b c) ^ 2 ≤ case4E b c := by
    rw [case4E_def, normSq_oct_eq_sum_sq, octRe_def]
    nlinarith [sq_nonneg (case4C' b c).fst.imI, sq_nonneg (case4C' b c).fst.imJ,
      sq_nonneg (case4C' b c).fst.imK, sq_nonneg (case4C' b c).snd.re,
      sq_nonneg (case4C' b c).snd.imI, sq_nonneg (case4C' b c).snd.imJ,
      sq_nonneg (case4C' b c).snd.imK]
  have hsq : case4B b c ^ 2 < (2 * octRe (case4C' b c)) ^ 2 := by nlinarith
  linarith

private lemma case4_u_ne_zero {b : TauCeti.DivisionOctonionReal} (hb : octIm b ≠ 0) (T : ℝ) :
    case4B' b + octOfReal T ≠ 0 :=
  oct_imag_add_octOfReal_ne_zero (octIm_fst_re b) hb T

private lemma case4_normSq_u (b : TauCeti.DivisionOctonionReal) (T : ℝ) :
    TauCeti.CayleyDickson.normSq (case4B' b + octOfReal T) =
      T ^ 2 + TauCeti.CayleyDickson.normSq (case4B' b) := by
  rw [TauCeti.CayleyDickson.normSq_add, normSq_octOfReal, star_octOfReal,
    octOfReal_eq_smul_one, mul_smul_comm, mul_one, TauCeti.CayleyDickson.smul_fst,
    Quaternion.re_smul, smul_eq_mul, case4B'_eq, octIm_fst_re, mul_zero, mul_zero, add_zero]
  ring

private lemma case4_normSq_w (b c : TauCeti.DivisionOctonionReal) (N : ℝ) :
    TauCeti.CayleyDickson.normSq (case4C' b c - octOfReal N) =
      N ^ 2 - (case4B b c - TauCeti.CayleyDickson.normSq (case4B' b)) * N + case4E b c := by
  rw [sub_eq_add_neg, ← octOfReal_neg, TauCeti.CayleyDickson.normSq_add,
    ← case4E_def, normSq_octOfReal, star_octOfReal, octOfReal_eq_smul_one, mul_smul_comm,
    mul_one, TauCeti.CayleyDickson.smul_fst, Quaternion.re_smul, smul_eq_mul, ← octRe_def]
  rw [case4B_def]
  ring

private lemma case4_star_u_mul_w_add (b c : TauCeti.DivisionOctonionReal) (T N : ℝ) :
    star (case4B' b + octOfReal T) * (case4C' b c - octOfReal N) +
      star (case4C' b c - octOfReal N) * (case4B' b + octOfReal T) =
      octOfReal (case4D b c + (case4B b c - 2 * N) * T -
        T * TauCeti.CayleyDickson.normSq (case4B' b)) := by
  have hsb : star (case4B' b) = -case4B' b := by
    rw [case4B'_eq, star_octIm]
  set b' := case4B' b
  set c' := case4C' b c
  have hsu : star (b' + octOfReal T) = -b' + octOfReal T := by
    rw [star_add, hsb, star_octOfReal]
  have hsw : star (c' - octOfReal N) = star c' - octOfReal N := by
    rw [star_sub, star_octOfReal]
  rw [hsu, hsw]
  have hexp :
      (-b' + octOfReal T) * (c' - octOfReal N) +
        (star c' - octOfReal N) * (b' + octOfReal T) =
        ((-b') * c' + star c' * b') +
        (b' * octOfReal N - octOfReal N * b') +
        (octOfReal T * c' + star c' * octOfReal T) -
        (octOfReal T * octOfReal N + octOfReal N * octOfReal T) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul]
    abel
  have hterm1 : (-b') * c' + star c' * b' = octOfReal (case4D b c) := by
    have hstar : star (star b' * c') = star c' * b' := by
      rw [star_mul, star_star]
    rw [← hsb, ← hstar, oct_add_star, ← case4D_def]
  have hterm2 : b' * octOfReal N - octOfReal N * b' = 0 := by
    rw [octOfReal_mul_comm N b', sub_self]
  have hterm3 :
      octOfReal T * c' + star c' * octOfReal T =
        octOfReal (T * (case4B b c - TauCeti.CayleyDickson.normSq b')) := by
    rw [← octOfReal_mul_comm T (star c'), ← mul_add, oct_add_star, ← octOfReal_mul, case4B_def]
    dsimp only [b', c']
    ring_nf
  have hterm4 :
      octOfReal T * octOfReal N + octOfReal N * octOfReal T = octOfReal (2 * N * T) := by
    rw [← octOfReal_mul, ← octOfReal_mul, ← octOfReal_add]
    ring_nf
  rw [hexp, hterm1, hterm2, add_zero, hterm3, hterm4, ← octOfReal_add, ← octOfReal_sub]
  dsimp only [b']
  ring_nf

private lemma case4_inv_normSq_iff {b c : TauCeti.DivisionOctonionReal} (hb : octIm b ≠ 0)
    (T N : ℝ) :
    let y := -((case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N))
    TauCeti.CayleyDickson.normSq y = N ↔
      N ^ 2 - (case4B b c + T ^ 2) * N + case4E b c = 0 := by
  intro y
  set u := case4B' b + octOfReal T
  set w := case4C' b c - octOfReal N
  have hu : u ≠ 0 := case4_u_ne_zero hb T
  have hns_pos : 0 < TauCeti.CayleyDickson.normSq u :=
    TauCeti.CayleyDickson.normSq_pos.mpr hu
  have huy : u * y = -w := by
    dsimp only [y]
    rw [mul_neg, TauCeti.CayleyDickson.mul_inv_cancel_left₀ w hu]
  have hmul_ns :
      TauCeti.CayleyDickson.normSq u * TauCeti.CayleyDickson.normSq y =
        TauCeti.CayleyDickson.normSq w := by
    rw [← TauCeti.CayleyDickson.normSq_mul, huy, TauCeti.CayleyDickson.normSq_neg]
  rw [← mul_right_inj' hns_pos.ne', hmul_ns, case4_normSq_w, case4_normSq_u]
  constructor <;> intro h <;> linarith

private lemma case4_inv_trace_iff {b c : TauCeti.DivisionOctonionReal} (hb : octIm b ≠ 0)
    (T N : ℝ) :
    let y := -((case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N))
    2 * octRe y = T ↔ T ^ 3 + (case4B b c - 2 * N) * T + case4D b c = 0 := by
  intro y
  set u := case4B' b + octOfReal T
  set w := case4C' b c - octOfReal N
  set ns := TauCeti.CayleyDickson.normSq u
  have hu : u ≠ 0 := case4_u_ne_zero hb T
  have hns_pos : 0 < ns := TauCeti.CayleyDickson.normSq_pos.mpr hu
  have hns_ne : ns ≠ 0 := hns_pos.ne'
  have hy_eq : y = -(ns⁻¹ • (star u * w)) := by
    dsimp only [y]
    rw [oct_inv_eq hu, smul_mul_assoc]
  have hsy_eq : star y = -(ns⁻¹ • (star w * u)) := by
    rw [hy_eq, star_neg, TauCeti.CayleyDickson.star_smul, star_mul, star_star]
  have hsum :
      octOfReal (2 * octRe y) =
        octOfReal (-(ns⁻¹ * (case4D b c + (case4B b c - 2 * N) * T -
          T * TauCeti.CayleyDickson.normSq (case4B' b)))) := by
    rw [← oct_add_star y]
    conv_lhs => arg 1; rw [hy_eq]
    conv_lhs => arg 2; rw [hsy_eq]
    rw [← neg_add, ← smul_add, case4_star_u_mul_w_add, octOfReal_smul, octOfReal_neg]
  have hre_eq :
      2 * octRe y =
        -(ns⁻¹ * (case4D b c + (case4B b c - 2 * N) * T -
          T * TauCeti.CayleyDickson.normSq (case4B' b))) :=
    octOfReal_inj.mp hsum
  rw [hre_eq, ← mul_right_inj' hns_ne]
  have hcancel :
      ns * -(ns⁻¹ * (case4D b c + (case4B b c - 2 * N) * T -
        T * TauCeti.CayleyDickson.normSq (case4B' b))) =
        -(case4D b c + (case4B b c - 2 * N) * T -
          T * TauCeti.CayleyDickson.normSq (case4B' b)) := by
    field_simp
  rw [hcancel]
  have hns_val : ns = T ^ 2 + TauCeti.CayleyDickson.normSq (case4B' b) :=
    case4_normSq_u b T
  rw [hns_val]
  constructor <;> intro h <;> linarith

private lemma case4_depressed_eq (b c y : TauCeti.DivisionOctonionReal) :
    y ^ 2 + case4B' b * y + case4C' b c =
      (case4B' b + octOfReal (2 * octRe y)) * y +
        (case4C' b c - octOfReal (TauCeti.CayleyDickson.normSq y)) := by
  have hrk := oct_rank_two y
  have hsum :
      (y ^ 2 - octOfReal (2 * octRe y) * y + octOfReal (TauCeti.CayleyDickson.normSq y)) +
        ((case4B' b + octOfReal (2 * octRe y)) * y +
          (case4C' b c - octOfReal (TauCeti.CayleyDickson.normSq y))) =
        y ^ 2 + case4B' b * y + case4C' b c := by
    rw [add_mul]
    abel
  rw [hrk, zero_add] at hsum
  exact hsum.symm

/-- Equivalence between solutions $x$ of $x^2 + bx + c = 0$ (for non-real $b$) and solutions
$(T, N)$ of the coupled real system `IsRealSystemSol`. -/
theorem theorem_2_3_case4_system (b c : TauCeti.DivisionOctonionReal) (hb : octIm b ≠ 0)
    (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + b * x + c = 0 ↔
      ∃ T N : ℝ,
        IsRealSystemSol (case4B b c) (case4E b c) (case4D b c) T N ∧
        x = octOfReal (-octRe b / 2) -
          (case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N) := by
  constructor
  · intro hx
    set y := x + octOfReal (octRe b / 2)
    have hxy : x = y - octOfReal (octRe b / 2) := by
      dsimp only [y]
      abel
    have hy_eq : y ^ 2 + case4B' b * y + case4C' b c = 0 := by
      have hdep := oct_depress_quadratic b c y
      dsimp only at hdep
      rw [← hxy, hx] at hdep
      exact hdep.symm
    set T := 2 * octRe y
    set N := TauCeti.CayleyDickson.normSq y
    have huy : (case4B' b + octOfReal T) * y = -(case4C' b c - octOfReal N) := by
      have hde := case4_depressed_eq b c y
      rw [hy_eq] at hde
      exact eq_neg_of_add_eq_zero_left hde.symm
    have hu : case4B' b + octOfReal T ≠ 0 := case4_u_ne_zero hb T
    have hy_form : y = -((case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N)) := by
      calc
        y = (case4B' b + octOfReal T)⁻¹ * ((case4B' b + octOfReal T) * y) :=
          (TauCeti.CayleyDickson.inv_mul_cancel_left₀ y hu).symm
        _ = (case4B' b + octOfReal T)⁻¹ * -(case4C' b c - octOfReal N) := by rw [huy]
        _ = -((case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N)) := mul_neg _ _
    have hN_eq : N ^ 2 - (case4B b c + T ^ 2) * N + case4E b c = 0 := by
      have hiff := case4_inv_normSq_iff (c := c) hb T N
      dsimp only at hiff
      rw [← hy_form] at hiff
      exact hiff.mp rfl
    have hT_eq : T ^ 3 + (case4B b c - 2 * N) * T + case4D b c = 0 := by
      have hiff := case4_inv_trace_iff (c := c) hb T N
      dsimp only at hiff
      rw [← hy_form] at hiff
      exact hiff.mp rfl
    refine ⟨T, N, ⟨TauCeti.CayleyDickson.normSq_nonneg, hN_eq, hT_eq⟩, ?_⟩
    rw [hxy, hy_form, neg_div, octOfReal_neg]
    abel
  · rintro ⟨T, N, ⟨_, hsys1, hsys2⟩, rfl⟩
    set y := -((case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N))
    have hu : case4B' b + octOfReal T ≠ 0 := case4_u_ne_zero hb T
    have hN_val : TauCeti.CayleyDickson.normSq y = N :=
      (case4_inv_normSq_iff (c := c) hb T N).mpr hsys1
    have hT_val : 2 * octRe y = T :=
      (case4_inv_trace_iff (c := c) hb T N).mpr hsys2
    have huy : (case4B' b + octOfReal T) * y = -(case4C' b c - octOfReal N) := by
      dsimp only [y]
      rw [mul_neg, TauCeti.CayleyDickson.mul_inv_cancel_left₀ _ hu]
    have hy_eq : y ^ 2 + case4B' b * y + case4C' b c = 0 := by
      rw [case4_depressed_eq, hT_val, hN_val, huy, neg_add_cancel]
    have hsub :
        octOfReal (-octRe b / 2) -
          (case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N) =
          y - octOfReal (octRe b / 2) := by
      dsimp only [y]
      rw [neg_div, octOfReal_neg]
      abel
    rw [hsub, oct_depress_quadratic b c y]
    exact hy_eq

/-- Characterization of roots of $x^2 + bx + c = 0$ in `TauCeti.DivisionOctonionReal` when
$\mathrm{Im}(b) \neq 0$ using the closed-form real system predicate `realSystemFormulaSol`. -/
theorem theorem_2_3_case4 (b c : TauCeti.DivisionOctonionReal) (hb : octIm b ≠ 0)
    (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + b * x + c = 0 ↔
      ∃ T N : ℝ,
        realSystemFormulaSol (case4B b c) (case4E b c) (case4D b c) T N ∧
        x = octOfReal (-octRe b / 2) -
          (case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N) := by
  rw [theorem_2_3_case4_system b c hb x]
  refine exists_congr fun T => exists_congr fun N => ?_
  rw [lemma_2_2_iff (case4E_nonneg b c) (case4B_sq_lt_four_mul_case4E b c hb)]

/-- Expanded three-branch characterization of roots of $x^2 + bx + c = 0$ in
`TauCeti.DivisionOctonionReal` when $\mathrm{Im}(b) \neq 0$, corresponding to the three cases
for $(B, E, D)$. -/
theorem theorem_2_3_case4_cases (b c : TauCeti.DivisionOctonionReal) (hb : octIm b ≠ 0)
    (x : TauCeti.DivisionOctonionReal) :
    let B := case4B b c
    let E := case4E b c
    let D := case4D b c
    x ^ 2 + b * x + c = 0 ↔
      (D = 0 ∧ 4 * E ≤ B ^ 2 ∧
        (x = octOfReal (-octRe b / 2) -
            (case4B' b)⁻¹ * (case4C' b c - octOfReal ((B + √(B ^ 2 - 4 * E)) / 2)) ∨
          x = octOfReal (-octRe b / 2) -
            (case4B' b)⁻¹ * (case4C' b c - octOfReal ((B - √(B ^ 2 - 4 * E)) / 2)))) ∨
      (D = 0 ∧ B ^ 2 < 4 * E ∧
        (x = octOfReal (-octRe b / 2) -
            (case4B' b + octOfReal √(2 * √E - B))⁻¹ * (case4C' b c - octOfReal √E) ∨
          x = octOfReal (-octRe b / 2) -
            (case4B' b + octOfReal (-√(2 * √E - B)))⁻¹ *
              (case4C' b c - octOfReal √E))) ∨
      (D ≠ 0 ∧
        (let T := √(uniquePosCubicRoot B E D)
         x = octOfReal (-octRe b / 2) -
             (case4B' b + octOfReal T)⁻¹ *
               (case4C' b c - octOfReal ((T ^ 3 + B * T + D) / (2 * T))) ∨
           x = octOfReal (-octRe b / 2) -
             (case4B' b + octOfReal (-T))⁻¹ *
               (case4C' b c - octOfReal (((-T) ^ 3 + B * (-T) + D) / (2 * (-T)))))) := by
  dsimp only
  rw [theorem_2_3_case4 b c hb x]
  simp only [realSystemFormulaSol_def]
  constructor
  · rintro ⟨T, N, (⟨hD, hdisc, rfl, rfl | rfl⟩ | ⟨hD, hdisc, rfl | rfl, rfl⟩ |
        ⟨hD, rfl | rfl, rfl⟩), rfl⟩
    · exact Or.inl ⟨hD, hdisc, Or.inl (by simp)⟩
    · exact Or.inl ⟨hD, hdisc, Or.inr (by simp)⟩
    · exact Or.inr (Or.inl ⟨hD, hdisc, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨hD, hdisc, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨hD, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨hD, Or.inr rfl⟩)
  · rintro (⟨hD, hdisc, rfl | rfl⟩ | ⟨hD, hdisc, rfl | rfl⟩ | ⟨hD, rfl | rfl⟩)
    · refine ⟨0, (case4B b c + √(case4B b c ^ 2 - 4 * case4E b c)) / 2,
        Or.inl ⟨hD, hdisc, rfl, Or.inl rfl⟩, by simp⟩
    · refine ⟨0, (case4B b c - √(case4B b c ^ 2 - 4 * case4E b c)) / 2,
        Or.inl ⟨hD, hdisc, rfl, Or.inr rfl⟩, by simp⟩
    · refine ⟨√(2 * √(case4E b c) - case4B b c), √(case4E b c),
        Or.inr (Or.inl ⟨hD, hdisc, Or.inl rfl, rfl⟩), rfl⟩
    · refine ⟨-√(2 * √(case4E b c) - case4B b c), √(case4E b c),
        Or.inr (Or.inl ⟨hD, hdisc, Or.inr rfl, rfl⟩), rfl⟩
    · refine ⟨√(uniquePosCubicRoot (case4B b c) (case4E b c) (case4D b c)),
        (√(uniquePosCubicRoot (case4B b c) (case4E b c) (case4D b c)) ^ 3 +
          case4B b c * √(uniquePosCubicRoot (case4B b c) (case4E b c) (case4D b c)) +
          case4D b c) /
          (2 * √(uniquePosCubicRoot (case4B b c) (case4E b c) (case4D b c))),
        Or.inr (Or.inr ⟨hD, Or.inl rfl, rfl⟩), rfl⟩
    · refine ⟨-√(uniquePosCubicRoot (case4B b c) (case4E b c) (case4D b c)),
        ((-√(uniquePosCubicRoot (case4B b c) (case4E b c) (case4D b c))) ^ 3 +
          case4B b c * (-√(uniquePosCubicRoot (case4B b c) (case4E b c) (case4D b c))) +
          case4D b c) /
          (2 * (-√(uniquePosCubicRoot (case4B b c) (case4E b c) (case4D b c)))),
        Or.inr (Or.inr ⟨hD, Or.inr rfl, rfl⟩), rfl⟩

/-! ### Unified Quadratic Formula and Existence of Roots -/

/-- Complete four-case characterization of solutions to $x^2 + bx + c = 0$ in
`TauCeti.DivisionOctonionReal` for arbitrary $b, c \in \mathbb{O}$. -/
theorem theorem_2_3 (b c x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + b * x + c = 0 ↔
      (octIm b = 0 ∧ octIm c = 0 ∧ 4 * octRe c ≤ octRe b ^ 2 ∧
        (x = octOfReal ((-octRe b + √(octRe b ^ 2 - 4 * octRe c)) / 2) ∨
          x = octOfReal ((-octRe b - √(octRe b ^ 2 - 4 * octRe c)) / 2))) ∨
      (octIm b = 0 ∧ octIm c = 0 ∧ octRe b ^ 2 < 4 * octRe c ∧
        ∃ α β γ δ p q r : ℝ,
          α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 + p ^ 2 + q ^ 2 + r ^ 2 =
            4 * octRe c - octRe b ^ 2 ∧
          x = (1 / 2 : ℝ) • (-octOfReal (octRe b) + α • octI + β • octJ + γ • octK +
            δ • octL + p • octIL + q • octJL + r • octKL)) ∨
      (octIm b = 0 ∧ octIm c ≠ 0 ∧
        (x = case3Root (octRe b) c 1 ∨ x = case3Root (octRe b) c (-1))) ∨
      (octIm b ≠ 0 ∧
        ∃ T N : ℝ,
          realSystemFormulaSol (case4B b c) (case4E b c) (case4D b c) T N ∧
          x = octOfReal (-octRe b / 2) -
            (case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N)) := by
  by_cases hb : octIm b = 0
  · have hb_eq : b = octOfReal (octRe b) :=
      (octRe_add_octIm b).symm.trans (by rw [hb, add_zero])
    by_cases hc : octIm c = 0
    · have hc_eq : c = octOfReal (octRe c) :=
        (octRe_add_octIm c).symm.trans (by rw [hc, add_zero])
      by_cases hdisc : 4 * octRe c ≤ octRe b ^ 2
      · conv_lhs => rw [hb_eq, hc_eq]
        rw [theorem_2_3_case1 (octRe b) (octRe c) hdisc x]
        constructor
        · intro h
          exact Or.inl ⟨hb, hc, hdisc, h⟩
        · rintro (⟨_, _, _, h⟩ | ⟨_, _, hlt, _⟩ | ⟨_, hne, _⟩ | ⟨hne, _⟩)
          · exact h
          · linarith
          · exact absurd hc hne
          · exact absurd hb hne
      · push Not at hdisc
        conv_lhs => rw [hb_eq, hc_eq]
        rw [theorem_2_3_case2 (octRe b) (octRe c) hdisc x]
        constructor
        · intro h
          exact Or.inr (Or.inl ⟨hb, hc, hdisc, h⟩)
        · rintro (⟨_, _, hle, _⟩ | ⟨_, _, _, h⟩ | ⟨_, hne, _⟩ | ⟨hne, _⟩)
          · linarith
          · exact h
          · exact absurd hc hne
          · exact absurd hb hne
    · conv_lhs => rw [hb_eq]
      rw [theorem_2_3_case3 (octRe b) c hc x]
      constructor
      · intro h
        exact Or.inr (Or.inr (Or.inl ⟨hb, hc, h⟩))
      · rintro (⟨_, hzero, _⟩ | ⟨_, hzero, _⟩ | ⟨_, _, h⟩ | ⟨hne, _⟩)
        · exact absurd hzero hc
        · exact absurd hzero hc
        · exact h
        · exact absurd hb hne
  · rw [theorem_2_3_case4 b c hb x]
    constructor
    · intro h
      exact Or.inr (Or.inr (Or.inr ⟨hb, h⟩))
    · rintro (⟨hzero, _⟩ | ⟨hzero, _⟩ | ⟨hzero, _⟩ | ⟨_, h⟩)
      · exact absurd hzero hb
      · exact absurd hzero hb
      · exact absurd hzero hb
      · exact h

/-- Every monic left octonionic quadratic equation $x^2 + bx + c = 0$ has at least one solution
$x \in \mathrm{TauCeti.DivisionOctonionReal}$. -/
theorem exists_root_quadratic (b c : TauCeti.DivisionOctonionReal) :
    ∃ x : TauCeti.DivisionOctonionReal, x ^ 2 + b * x + c = 0 := by
  by_cases hb : octIm b = 0
  · have hb_eq : b = octOfReal (octRe b) :=
      (octRe_add_octIm b).symm.trans (by rw [hb, add_zero])
    by_cases hc : octIm c = 0
    · have hc_eq : c = octOfReal (octRe c) :=
        (octRe_add_octIm c).symm.trans (by rw [hc, add_zero])
      by_cases hdisc : 4 * octRe c ≤ octRe b ^ 2
      · refine ⟨octOfReal ((-octRe b + √(octRe b ^ 2 - 4 * octRe c)) / 2), ?_⟩
        rw [hb_eq, hc_eq, theorem_2_3_case1 (octRe b) (octRe c) hdisc]
        exact Or.inl rfl
      · push Not at hdisc
        refine ⟨(1 / 2 : ℝ) • (-octOfReal (octRe b) +
          √(4 * octRe c - octRe b ^ 2) • octI), ?_⟩
        rw [hb_eq, hc_eq, theorem_2_3_case2 (octRe b) (octRe c) hdisc]
        refine ⟨√(4 * octRe c - octRe b ^ 2), 0, 0, 0, 0, 0, 0, ?_, ?_⟩
        · have hsq : √(4 * octRe c - octRe b ^ 2) ^ 2 = 4 * octRe c - octRe b ^ 2 :=
            Real.sq_sqrt (sub_pos.mpr hdisc).le
          rw [hsq]
          ring
        · simp
    · refine ⟨case3Root (octRe b) c 1, ?_⟩
      rw [hb_eq, theorem_2_3_case3 (octRe b) c hc]
      exact Or.inl rfl
  · obtain ⟨T, N, hsys⟩ :=
      lemma_2_2_exists (case4E_nonneg b c) (case4B_sq_lt_four_mul_case4E b c hb)
    have hform :=
      (lemma_2_2_iff (case4E_nonneg b c) (case4B_sq_lt_four_mul_case4E b c hb) T N).mp hsys
    refine ⟨octOfReal (-octRe b / 2) -
      (case4B' b + octOfReal T)⁻¹ * (case4C' b c - octOfReal N), ?_⟩
    rw [theorem_2_3_case4 b c hb]
    exact ⟨T, N, hform, rfl⟩

/-! ### Worked Examples -/

/-- Complete solution set of $x^2 + 5x + 6 = 0$ in `TauCeti.DivisionOctonionReal`: the only
solutions are the real numbers $-3$ and $-2$. -/
theorem example_1 (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + 5 * x + 6 = 0 ↔ x = -3 ∨ x = -2 := by
  have h := theorem_2_3_case1 5 6 (by norm_num) x
  have hsqrt : √((5 : ℝ) ^ 2 - 4 * 6) = 1 := by norm_num
  rw [hsqrt] at h
  have h5 : octOfReal 5 = (5 : TauCeti.DivisionOctonionReal) := rfl
  have h6 : octOfReal 6 = (6 : TauCeti.DivisionOctonionReal) := rfl
  have hm2 : octOfReal ((-5 + (1 : ℝ)) / 2) = (-2 : TauCeti.DivisionOctonionReal) := by
    norm_num
  have hm3 : octOfReal ((-5 - (1 : ℝ)) / 2) = (-3 : TauCeti.DivisionOctonionReal) := by
    norm_num
  rw [h5, h6, hm2, hm3, or_comm] at h
  exact h

/-- Complete solution set of $x^2 + 1 = 0$ in `TauCeti.DivisionOctonionReal`: the solutions form
the unit $6$-sphere of pure imaginary octonions. -/
theorem example_2 (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + 1 = 0 ↔
      ∃ α β γ δ p q r : ℝ,
        α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 + p ^ 2 + q ^ 2 + r ^ 2 = 1 ∧
        x = α • octI + β • octJ + γ • octK + δ • octL +
          p • octIL + q • octJL + r • octKL := by
  have h := theorem_2_3_case2 0 1 (by norm_num) x
  simp only [octOfReal_zero, zero_mul, add_zero, octOfReal_one, neg_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one] at h
  rw [h]
  constructor
  · rintro ⟨α, β, γ, δ, p, q, r, hsum, rfl⟩
    refine ⟨α / 2, β / 2, γ / 2, δ / 2, p / 2, q / 2, r / 2, by linarith, ?_⟩
    ext <;>
      simp [octI_def, octJ_def, octK_def, octL_def, octIL_def, octJL_def, octKL_def] <;>
      ring
  · rintro ⟨α, β, γ, δ, p, q, r, hsum, rfl⟩
    refine ⟨2 * α, 2 * β, 2 * γ, 2 * δ, 2 * p, 2 * q, 2 * r, by linarith, ?_⟩
    ext <;>
      simp [octI_def, octJ_def, octK_def, octL_def, octIL_def, octJL_def, octKL_def]

/-- The equation $x^2 + 1 = 0$ has infinitely many solutions in
`TauCeti.DivisionOctonionReal`. -/
theorem example_2_infinite :
    {x : TauCeti.DivisionOctonionReal | x ^ 2 + 1 = 0}.Infinite := by
  let f : ℝ → TauCeti.DivisionOctonionReal :=
    fun t => (1 / √(1 + t ^ 2)) • octI + (t / √(1 + t ^ 2)) • octJ
  refine Set.infinite_of_injective_forall_mem (f := f) (fun t₁ t₂ h => ?_) (fun t => ?_)
  · have h1 : √(1 + t₁ ^ 2) = √(1 + t₂ ^ 2) := by
      suffices (√(1 + t₁ ^ 2))⁻¹ = (√(1 + t₂ ^ 2))⁻¹ from inv_inj.mp this
      simpa [f, octI_def, octJ_def] using
        congrArg (fun z : TauCeti.DivisionOctonionReal => z.fst.imI) h
    have himJ : t₁ / √(1 + t₁ ^ 2) = t₂ / √(1 + t₂ ^ 2) := by
      simpa [f, octI_def, octJ_def] using
        congrArg (fun z : TauCeti.DivisionOctonionReal => z.fst.imJ) h
    rw [h1] at himJ
    exact (div_left_inj₀ (Real.sqrt_pos.mpr (by positivity)).ne').mp himJ
  · change f t ^ 2 + 1 = 0
    rw [example_2]
    refine ⟨1 / √(1 + t ^ 2), t / √(1 + t ^ 2), 0, 0, 0, 0, 0, ?_, ?_⟩
    · have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
      rw [div_pow, div_pow, one_pow, hsq]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [← add_div, div_self hpos.ne']
    · simp [f]

/-- Complete solution set of $x^2 - x + \mathbf{l} = 0$ in `TauCeti.DivisionOctonionReal`: there are
exactly two solutions $\frac{1}{2} \pm \frac{\rho}{2} \mp \frac{\mathbf{l}}{\rho}$ where
$\rho = \sqrt{\frac{1 + \sqrt{17}}{2}}$. -/
theorem example_3 (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 - x + octL = 0 ↔
      let ρ := √((1 + √17) / 2)
      x = octOfReal ((1 + ρ) / 2) - ρ⁻¹ • octL ∨
        x = octOfReal ((1 - ρ) / 2) + ρ⁻¹ • octL := by
  have hL : octIm octL ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.snd.re) h
    simp [octL_def] at h1
  have himL : octIm octL = octL := by ext <;> simp [octL_def]
  have h := theorem_2_3_case3 (-1) octL hL x
  have heq : x ^ 2 + octOfReal (-1) * x + octL = x ^ 2 - x + octL := by
    rw [octOfReal_neg, octOfReal_one, neg_mul, one_mul, ← sub_eq_add_neg]
  have hrho : case3Rho (-1) octL = √((1 + √17) / 2) := by
    rw [case3Rho_def]
    simp only [octL_fst, Quaternion.re_zero, mul_zero, sub_zero, Quaternion.imI_zero,
      Quaternion.imJ_zero, Quaternion.imK_zero, octL_snd, Quaternion.re_one, Quaternion.imI_one,
      Quaternion.imJ_one, Quaternion.imK_one]
    norm_num
  have hr1 :
      case3Root (-1) octL 1 =
        octOfReal ((1 + √((1 + √17) / 2)) / 2) - (√((1 + √17) / 2))⁻¹ • octL := by
    rw [case3Root_def, hrho, himL, neg_neg, one_mul, one_div]
  have hrm1 :
      case3Root (-1) octL (-1) =
        octOfReal ((1 - √((1 + √17) / 2)) / 2) + (√((1 + √17) / 2))⁻¹ • octL := by
    rw [case3Root_def, hrho, himL, neg_neg, neg_one_mul, ← sub_eq_add_neg, neg_div,
      neg_smul, sub_neg_eq_add, one_div]
  rw [heq, hr1, hrm1] at h
  exact h

/-- Complete solution set of $x^2 + \mathbf{l}x + \mathbf{j} = 0$ in
`TauCeti.DivisionOctonionReal`: there are exactly two solutions
$\frac{1 - \mathbf{j} - \mathbf{l} - \mathbf{jl}}{2}$ and
$\frac{-1 + \mathbf{j} - \mathbf{l} - \mathbf{jl}}{2}$. -/
theorem example_4 (x : TauCeti.DivisionOctonionReal) :
    x ^ 2 + octL * x + octJ = 0 ↔
      x = (1 / 2 : ℝ) • (1 - octJ - octL - octJL) ∨
        x = (1 / 2 : ℝ) • (-1 + octJ - octL - octJL) := by
  have hL : octIm octL ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.snd.re) h
    simp [octL_def] at h1
  have hreL : octRe octL = 0 := by simp [octL_def]
  have hb' : case4B' octL = octL := by ext <;> simp [octL_def]
  have hc' : case4C' octL octJ = octJ := by
    ext <;> simp [case4C'_def, octL_def, octJ_def]
  have hB : case4B octL octJ = 1 := by
    rw [case4B_def, normSq_oct_eq_sum_sq]
    simp [case4C'_def, octL_def, octJ_def]
  have hE : case4E octL octJ = 1 := by
    rw [case4E_def, normSq_oct_eq_sum_sq]
    simp [case4C'_def, octL_def, octJ_def]
  have hD : case4D octL octJ = 0 := by
    rw [case4D_def, octRe_def]
    simp [case4C'_def, octL_def, octJ_def]
  have h := theorem_2_3_case4 octL octJ hL x
  rw [hreL, hb', hc', hB, hE, hD] at h
  have hsys : ∀ T N : ℝ,
      realSystemFormulaSol 1 1 0 T N ↔ (T = 1 ∨ T = -1) ∧ N = 1 := by
    intro T N
    rw [realSystemFormulaSol_def]
    constructor
    · rintro (⟨_, hge, _⟩ | ⟨_, _, hT, rfl⟩ | ⟨hne, _⟩)
      · norm_num at hge
      · have hs1 : √(2 * √(1 : ℝ) - 1) = 1 := by norm_num
        have hs2 : √(1 : ℝ) = 1 := by norm_num
        rw [hs1] at hT
        exact ⟨hT, hs2⟩
      · exact absurd rfl hne
    · rintro ⟨hT, rfl⟩
      refine Or.inr (Or.inl ⟨rfl, by norm_num, ?_, by norm_num⟩)
      have hs1 : √(2 * √(1 : ℝ) - 1) = 1 := by norm_num
      rw [hs1]
      exact hT
  have hp_ne : octL + 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.snd.re) h0
    simp [octL_def] at h1
  have hm_ne : octL - 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : TauCeti.DivisionOctonionReal => z.snd.re) h0
    simp [octL_def] at h1
  have hp_ns : TauCeti.CayleyDickson.normSq (octL + 1) = 2 := by
    rw [normSq_oct_eq_sum_sq]
    simp [octL_def]
    norm_num
  have hm_ns : TauCeti.CayleyDickson.normSq (octL - 1) = 2 := by
    rw [normSq_oct_eq_sum_sq]
    simp [octL_def]
    norm_num
  have hroot1 :
      octOfReal (-(0 : ℝ) / 2) - (octL + octOfReal 1)⁻¹ * (octJ - octOfReal 1) =
        (1 / 2 : ℝ) • (1 - octJ - octL - octJL) := by
    have h1 : octL + octOfReal 1 = octL + 1 := rfl
    rw [h1, oct_inv_eq hp_ne, hp_ns]
    ext <;> simp [octOfReal_def, octL_def, octJ_def, octJL_def]
  have hroot2 :
      octOfReal (-(0 : ℝ) / 2) - (octL + octOfReal (-1))⁻¹ * (octJ - octOfReal 1) =
        (1 / 2 : ℝ) • (-1 + octJ - octL - octJL) := by
    have h1 : octL + octOfReal (-1) = octL - 1 := by
      rw [octOfReal_neg, octOfReal_one, ← sub_eq_add_neg]
    rw [h1, oct_inv_eq hm_ne, hm_ns]
    ext <;> simp [octOfReal_def, octL_def, octJ_def, octJL_def]
  rw [h]
  constructor
  · rintro ⟨T, N, hf, rfl⟩
    rcases (hsys T N).mp hf with ⟨rfl | rfl, rfl⟩
    · exact Or.inl hroot1
    · exact Or.inr hroot2
  · rintro (rfl | rfl)
    · exact ⟨1, 1, (hsys 1 1).mpr ⟨Or.inl rfl, rfl⟩, hroot1.symm⟩
    · exact ⟨-1, 1, (hsys (-1) 1).mpr ⟨Or.inr rfl, rfl⟩, hroot2.symm⟩

end Papers.arxiv_2012_15746
