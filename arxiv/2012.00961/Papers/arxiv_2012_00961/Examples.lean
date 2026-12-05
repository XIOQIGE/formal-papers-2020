module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi, Amir G. Aghdam,
   "Near-Optimal Design for Fault-Tolerant Systems with Homogeneous Components under Incomplete
   Information", arXiv:2012.00961, https://arxiv.org/abs/2012.00961. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00961.ApproxBellman

/-!
# Structured Cost Model, Numerical Examples, and Source Erratum Verification

Formalization of the structured per-step cost decomposition in Section IV,
the two numerical examples (`Example 1` with fixed inspection/repair prices and `Example 2` with
variable inspection/repair prices) certifying joint non-vacuity of Theorems 1–3, and an explicit
counterexample demonstrating the 1-based indexing shift in `final.tex` (`\label{thm:1}`, line 160).

## Main declarations

- `Papers.arxiv_2012_00961.structuredCost`: decomposed per-step cost
  $c(m, 1) = \ell(m)$, $c(m, 2) = \ell(m) + \alpha(m)$, $c(m, 3) = \ell(m) + \gamma(m)$.
- `Papers.arxiv_2012_00961.example1Cost`,
  `Papers.arxiv_2012_00961.example1_suboptimality_bound`,
  `Papers.arxiv_2012_00961.example1_eps_optimal`: Section IV Example 1 ($n = 10$, $p = 0.02$,
  $\beta = 0.95$, $k = 100$, $\ell(m) = m$, $\alpha(m) = 1$, $\gamma(m) = 60$).
- `Papers.arxiv_2012_00961.example2Cost`,
  `Papers.arxiv_2012_00961.example2_suboptimality_bound`,
  `Papers.arxiv_2012_00961.example2_eps_optimal`,
  `Papers.arxiv_2012_00961.example2_repair_cheaper_than_example1`: Section IV Example 2
  ($\alpha(m) = 0.1 + 0.09m$, $\gamma(m) = 30 + 3m$).
- `Papers.arxiv_2012_00961.errata_thm1_shift_counterexample`: genuine-domain counterexample
  for $n = 2, m_t = 1, p = 1/2, y = 2$ showing that $\mathbb{P}(m_{t+1} = 2 \mid m_t = 1) = 1/2$
  whereas the shifted index $y + 1 = 3$ lies outside $\{0, 1, 2\}$.

## Source correspondence

Corresponds to `final.tex` (`arXiv:2012.00961`, Section IV):
- Structured per-step cost decomposition (`final.tex`, lines 267–279): `structuredCost`.
- Example 1 (`final.tex`, lines 282–286): `example1Cost`, `example1_suboptimality_bound`,
  `example1_eps_optimal`.
- Example 2 (`final.tex`, lines 299–303): `example2Cost`, `example2_suboptimality_bound`,
  `example2_eps_optimal`, `example2_repair_cheaper_than_example1`.
- Theorem 1 indexing erratum (`final.tex`, line 160): `errata_thm1_shift_counterexample`.

## Formalization Notes

See `errata_thm1_shift_counterexample` and `README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2012_00961

/-! ### Structured Per-Step Cost Model (Section IV) -/

/-- Decomposed per-step cost function from Section IV:
$c(m, 1) = \ell(m)$, $c(m, 2) = \ell(m) + \alpha(m)$, and $c(m, 3) = \ell(m) + \gamma(m)$. -/
def structuredCost {n : ℕ} (ℓ α γ : Fin (n + 1) → ℝ)
    (m : Fin (n + 1)) (u : FaultAction) : ℝ :=
  match u with
  | .doNothing => ℓ m
  | .inspect => ℓ m + α m
  | .repair => ℓ m + γ m

@[simp] lemma structuredCost_doNothing {n : ℕ} (ℓ α γ : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    structuredCost ℓ α γ m .doNothing = ℓ m := by
  simp [structuredCost]

@[simp] lemma structuredCost_inspect {n : ℕ} (ℓ α γ : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    structuredCost ℓ α γ m .inspect = ℓ m + α m := by
  simp [structuredCost]

@[simp] lemma structuredCost_repair {n : ℕ} (ℓ α γ : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    structuredCost ℓ α γ m .repair = ℓ m + γ m := by
  simp [structuredCost]

lemma structuredCost_nonneg {n : ℕ} {ℓ α γ : Fin (n + 1) → ℝ}
    (hℓ : ∀ m, 0 ≤ ℓ m) (hα : ∀ m, 0 ≤ α m) (hγ : ∀ m, 0 ≤ γ m)
    (m : Fin (n + 1)) (u : FaultAction) :
    0 ≤ structuredCost ℓ α γ m u := by
  cases u with
  | doNothing => exact hℓ m
  | inspect => exact add_nonneg (hℓ m) (hα m)
  | repair => exact add_nonneg (hℓ m) (hγ m)

/-! ### Section IV, Example 1: Fixed Inspection and Repair Prices -/

/-- Per-step component failure probability $p = 0.02$ in Section IV Examples 1 and 2. -/
def exampleFailProb : ℝ≥0 := ⟨2 / 100, by norm_num⟩

lemma exampleFailProb_le_one : exampleFailProb ≤ 1 := by
  change (2 / 100 : ℝ) ≤ 1
  norm_num

/-- Reference failure probability $p = 1/2$ used in the Theorem 1 indexing counterexample. -/
def halfProb : ℝ≥0 := ⟨1 / 2, by norm_num⟩

lemma halfProb_le_one : halfProb ≤ 1 := by
  change (1 / 2 : ℝ) ≤ 1
  norm_num

/-- Per-step cost function for Section IV, Example 1 ($n = 10$, $\ell(m) = m$, $\alpha(m) = 1$,
$\gamma(m) = 60$). -/
def example1Cost (m : Fin 11) (u : FaultAction) : ℝ :=
  structuredCost (fun k ↦ (k.val : ℝ)) (fun _ ↦ 1) (fun _ ↦ 60) m u

theorem example1Cost_nonneg (m : Fin 11) (u : FaultAction) :
    0 ≤ example1Cost m u :=
  structuredCost_nonneg (fun k ↦ Nat.cast_nonneg k.val) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) m u

theorem example1Cost_le (m : Fin 11) (u : FaultAction) :
    example1Cost m u ≤ 70 := by
  have hm : (m.val : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
  cases u <;> simp only [example1Cost, structuredCost_doNothing, structuredCost_inspect,
    structuredCost_repair] <;> linarith

theorem example1Cost_abs_bound :
    ∃ cmax ≥ 0, ∀ m u, |example1Cost m u| ≤ cmax :=
  ⟨70, by norm_num, fun m u ↦
    abs_le.mpr ⟨by linarith [example1Cost_nonneg m u], example1Cost_le m u⟩⟩

lemma beta_nonneg : (0 : ℝ) ≤ 95 / 100 := by norm_num

lemma beta_lt_one : (95 / 100 : ℝ) < 1 := by norm_num

/-- Quantitative suboptimality bound for Example 1 ($n = 10, p = 0.02, \beta = 0.95, k = 100,
c_{\max} = 70$). -/
theorem example1_suboptimality_bound :
    |exactOptValue 10 exampleFailProb exampleFailProb_le_one example1Cost
        beta_nonneg beta_lt_one example1Cost_abs_bound (0, 0) -
      totalDiscountedCost 10 exampleFailProb exampleFailProb_le_one example1Cost (95 / 100)
        (CausalPolicy.ofInfoPolicy
          (proposedStrategy 10 exampleFailProb exampleFailProb_le_one example1Cost 100
            beta_nonneg beta_lt_one))| ≤
      2 * (95 / 100 : ℝ) ^ 100 * 70 / (1 - 95 / 100) :=
  proposedStrategy_suboptimality_bound 10 exampleFailProb exampleFailProb_le_one example1Cost 100
    beta_nonneg beta_lt_one example1Cost_abs_bound example1Cost_nonneg example1Cost_le

/-- Joint non-vacuity certification of Theorem 3 for Section IV, Example 1 at $k = 100$ and
$\varepsilon = 17$ (since $2 \cdot 0.95^{100} \cdot 70 / 0.05 \approx 16.58 < 17$). -/
theorem example1_eps_optimal :
    |exactOptValue 10 exampleFailProb exampleFailProb_le_one example1Cost
        beta_nonneg beta_lt_one example1Cost_abs_bound (0, 0) -
      totalDiscountedCost 10 exampleFailProb exampleFailProb_le_one example1Cost (95 / 100)
        (CausalPolicy.ofInfoPolicy
          (proposedStrategy 10 exampleFailProb exampleFailProb_le_one example1Cost 100
            beta_nonneg beta_lt_one))| ≤ 17 :=
  example1_suboptimality_bound.trans (by norm_num)

/-! ### Section IV, Example 2: Variable Inspection and Repair Prices -/

/-- Per-step cost function for Section IV, Example 2 ($n = 10$, $\ell(m) = m$,
$\alpha(m) = 0.1 + 0.09m$, $\gamma(m) = 30 + 3m$). -/
def example2Cost (m : Fin 11) (u : FaultAction) : ℝ :=
  structuredCost (fun k ↦ (k.val : ℝ))
    (fun k ↦ 1 / 10 + 9 / 100 * (k.val : ℝ))
    (fun k ↦ 30 + 3 * (k.val : ℝ)) m u

theorem example2Cost_nonneg (m : Fin 11) (u : FaultAction) :
    0 ≤ example2Cost m u :=
  structuredCost_nonneg
    (fun k ↦ Nat.cast_nonneg k.val)
    (fun k ↦ by have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg k.val; linarith)
    (fun k ↦ by have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg k.val; linarith)
    m u

theorem example2Cost_le (m : Fin 11) (u : FaultAction) :
    example2Cost m u ≤ 70 := by
  have hm : (m.val : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
  cases u <;> simp only [example2Cost, structuredCost_doNothing, structuredCost_inspect,
    structuredCost_repair] <;> linarith

theorem example2Cost_abs_bound :
    ∃ cmax ≥ 0, ∀ m u, |example2Cost m u| ≤ cmax :=
  ⟨70, by norm_num, fun m u ↦
    abs_le.mpr ⟨by linarith [example2Cost_nonneg m u], example2Cost_le m u⟩⟩

/-- Quantitative suboptimality bound for Example 2 ($n = 10, p = 0.02, \beta = 0.95, k = 100,
c_{\max} = 70$). -/
theorem example2_suboptimality_bound :
    |exactOptValue 10 exampleFailProb exampleFailProb_le_one example2Cost
        beta_nonneg beta_lt_one example2Cost_abs_bound (0, 0) -
      totalDiscountedCost 10 exampleFailProb exampleFailProb_le_one example2Cost (95 / 100)
        (CausalPolicy.ofInfoPolicy
          (proposedStrategy 10 exampleFailProb exampleFailProb_le_one example2Cost 100
            beta_nonneg beta_lt_one))| ≤
      2 * (95 / 100 : ℝ) ^ 100 * 70 / (1 - 95 / 100) :=
  proposedStrategy_suboptimality_bound 10 exampleFailProb exampleFailProb_le_one example2Cost 100
    beta_nonneg beta_lt_one example2Cost_abs_bound example2Cost_nonneg example2Cost_le

/-- Joint non-vacuity certification of Theorem 3 for Section IV, Example 2 at $k = 100$ and
$\varepsilon = 17$. -/
theorem example2_eps_optimal :
    |exactOptValue 10 exampleFailProb exampleFailProb_le_one example2Cost
        beta_nonneg beta_lt_one example2Cost_abs_bound (0, 0) -
      totalDiscountedCost 10 exampleFailProb exampleFailProb_le_one example2Cost (95 / 100)
        (CausalPolicy.ofInfoPolicy
          (proposedStrategy 10 exampleFailProb exampleFailProb_le_one example2Cost 100
            beta_nonneg beta_lt_one))| ≤ 17 :=
  example2_suboptimality_bound.trans (by norm_num)

/-- Comparison between Example 2 and Example 1 (Section IV, line 303): for every $m < 10$, the
variable repair cost $m + 30 + 3m$ in Example 2 is strictly cheaper than the fixed repair cost
$m + 60$ in Example 1 (and equal at $m = 10$). -/
theorem example2_repair_cheaper_than_example1 (m : Fin 11) :
    example2Cost m .repair ≤ example1Cost m .repair ∧
      (m.val < 10 → example2Cost m .repair < example1Cost m .repair) := by
  simp only [example2Cost, example1Cost, structuredCost_repair]
  refine ⟨?_, ?_⟩
  · have hm : (m.val : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    linarith
  · intro hlt
    have hm : (m.val : ℝ) < 10 := by exact_mod_cast hlt
    linarith

/-! ### Counterexample to 1-Based Index Shift in Theorem 1 (`final.tex`, Line 160) -/

/-- Genuine-domain counterexample (`n = 2`, $m_t = 1 \in \{1\}$, $p = 1/2$, $u_t = 1$, $y = 2$)
demonstrating that the true transition probability $\mathbb{P}(m_{t+1} = 2 \mid m_t = 1, u_t = 1)$
equals `1/2`, whereas shifting the index to $y + 1 = 3$ steps outside the state space
$\mathcal{M} = \{0, 1, 2\}$ (and clamping/truncating gives `0 ≠ 1/2`). -/
theorem errata_thm1_shift_counterexample :
    let x : Fin 2 → Bool := fun i ↦ if i.val = 0 then true else false
    faultyCount x = ⟨1, by omega⟩ ∧
      (((componentStepPMF 2 halfProb halfProb_le_one x .doNothing).map faultyCount)
        (Fin.last 2)).toReal = 1 / 2 ∧
      (Fin.last 2).val + 1 = 3 := by
  intro x
  have hfx : faultyCount x = ⟨1, by omega⟩ := by
    ext
    simp only [faultyCount_def, x]
    decide
  refine ⟨hfx, ?_, rfl⟩
  rw [componentStepPMF_map_faultyCount, hfx, phiPMF_apply]
  simp only [Fin.val_last, Nat.one_le_ofNat, ↓reduceDIte, binomialPMF_apply]
  simp [halfProb]
  rfl

end Papers.arxiv_2012_00961
