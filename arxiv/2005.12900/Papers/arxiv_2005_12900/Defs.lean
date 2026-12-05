module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuting Wei, Yuejie Chi, Yuxin Chen,
   "Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative
   Model", arXiv:2005.12900 (v8), https://arxiv.org/abs/2005.12900. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.MarkovDecisionProcess
public import PaperLib.Probability.Concentration.EmpiricalPMF

/-!
# Core Definitions for Model-Based RL with a Generative Model

Core definitions for the formalization of Li, Wei, Chi, and Chen (`arXiv:2005.12900v8`):

- Entrywise vector variance operator `varVec` (`Var_P(V)` and `Var_{P_π}(V)`), infinity norm
  `vecInfNorm`, and the Hadamard square / square-root operators.
- Higher-order auxiliary reward and value iterate sequences `iterReward` and `iterValue` (`r^(l)`
  and `V^(l)`) with logarithmic cutoff `logCutoff γ = ⌊log(e / (1 - γ))⌋₊`.
- State-action-absorbing MDPs `absKernel` and `absReward` (`M_{s,a,u}`) and the `ε`-net
  `coverNet ε γ` of `[-1 / (1 - γ), 1 / (1 - γ)]`.
- Empirical generative-model sample space `GenSample`, empirical transition kernel
  `empKernel`, optimal-gap separation event `separationEvent`, and the uniform reward
  perturbation probability space `PertSample` and `jointMeasure`.

## Source correspondence

`matrix_notation.tex`, `vhat-bound.tex`, and `analysis_planning.tex` (`arXiv:2005.12900v8`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2005_12900

open Finset Matrix MeasureTheory ProbabilityTheory ProbabilityTheory.MarkovDecisionProcess

section VarianceAndNorm

/-- Infinity norm `‖v‖_∞ = sup_{i} |v i|` on a finite real vector `v : ι → ℝ`. -/
def vecInfNorm {ι : Type*} (v : ι → ℝ) : ℝ :=
  ⨆ i : ι, |v i|

lemma vecInfNorm_nonneg {ι : Type*} (v : ι → ℝ) :
    0 ≤ vecInfNorm v :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

lemma abs_apply_le_vecInfNorm {ι : Type*} [Finite ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ vecInfNorm v :=
  le_ciSup (Finite.bddAbove_range fun j : ι ↦ |v j|) i

lemma vecInfNorm_le {ι : Type*} [Nonempty ι] {v : ι → ℝ} {c : ℝ}
    (h : ∀ i, |v i| ≤ c) :
    vecInfNorm v ≤ c :=
  ciSup_le h

lemma vecInfNorm_le_iff {ι : Type*} [Finite ι] [Nonempty ι] {v : ι → ℝ} {c : ℝ} :
    vecInfNorm v ≤ c ↔ ∀ i, |v i| ≤ c :=
  ⟨fun h i ↦ (abs_apply_le_vecInfNorm v i).trans h, fun h ↦ ciSup_le h⟩

lemma vecInfNorm_add_le {ι : Type*} [Finite ι] [Nonempty ι] (u v : ι → ℝ) :
    vecInfNorm (u + v) ≤ vecInfNorm u + vecInfNorm v :=
  ciSup_le fun i ↦ (abs_add_le (u i) (v i)).trans
    (add_le_add (abs_apply_le_vecInfNorm u i) (abs_apply_le_vecInfNorm v i))

lemma vecInfNorm_sub_le {ι : Type*} [Finite ι] [Nonempty ι] (u v : ι → ℝ) :
    vecInfNorm (u - v) ≤ vecInfNorm u + vecInfNorm v :=
  ciSup_le fun i ↦ (abs_sub (u i) (v i)).trans
    (add_le_add (abs_apply_le_vecInfNorm u i) (abs_apply_le_vecInfNorm v i))

/-- Entrywise variance `Var_P(V) = P(V ∘ V) - (P V) ∘ (P V)` for a transition matrix
`P : Matrix α S ℝ` and state vector `V : S → ℝ`. -/
def varVec {α S : Type*} [Fintype S] (P : Matrix α S ℝ) (V : S → ℝ) : α → ℝ :=
  fun i ↦ (P *ᵥ (fun s ↦ V s ^ 2)) i - ((P *ᵥ V) i) ^ 2

@[simp]
lemma varVec_apply {α S : Type*} [Fintype S] (P : Matrix α S ℝ) (V : S → ℝ) (i : α) :
    varVec P V i = (∑ s' : S, P i s' * V s' ^ 2) - (∑ s' : S, P i s' * V s') ^ 2 := by
  simp [varVec, mulVec, dotProduct]

lemma varVec_eq_pmfVar {S A : Type*} [Fintype S] (kernel : S × A → PMF S) (V : S → ℝ)
    (p : S × A) :
    varVec (kernelMatrix kernel) V p = pmfVar (kernel p) V := by
  simp only [varVec_apply, pmfVar_apply, pmfExpect_apply, kernelMatrix_apply]
  have hsum1 : ∑ s' : S, (kernel p s').toReal = 1 := sum_pmf_toReal (kernel p)
  set μ : ℝ := ∑ s' : S, (kernel p s').toReal * V s'
  have hsq : ∑ s' : S, (kernel p s').toReal * (V s' - μ) ^ 2 =
      (∑ s' : S, (kernel p s').toReal * V s' ^ 2) - μ ^ 2 := by
    calc
      ∑ s' : S, (kernel p s').toReal * (V s' - μ) ^ 2
        = ∑ s' : S, ((kernel p s').toReal * V s' ^ 2 - 2 * μ * ((kernel p s').toReal * V s') +
            μ ^ 2 * (kernel p s').toReal) := by
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              ring
      _ = (∑ s' : S, (kernel p s').toReal * V s' ^ 2) -
            2 * μ * (∑ s' : S, (kernel p s').toReal * V s') +
            μ ^ 2 * ∑ s' : S, (kernel p s').toReal := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ s' : S, (kernel p s').toReal * V s' ^ 2) - 2 * μ * μ + μ ^ 2 * 1 := by
              rw [hsum1]
      _ = (∑ s' : S, (kernel p s').toReal * V s' ^ 2) - μ ^ 2 := by ring
  exact hsq.symm

lemma varVec_nonneg {S A : Type*} [Fintype S] (kernel : S × A → PMF S) (V : S → ℝ) (p : S × A) :
    0 ≤ varVec (kernelMatrix kernel) V p := by
  rw [varVec_eq_pmfVar]
  exact pmfVar_nonneg _ _

lemma varVec_stateMatrix_eq {S A : Type*} [Fintype S] (kernel : S × A → PMF S) (π : S → A)
    (V : S → ℝ) (s : S) :
    varVec (stateMatrix kernel π) V s = varVec (kernelMatrix kernel) V (s, π s) := by
  simp [varVec_apply]

lemma varVec_stateMatrix_nonneg {S A : Type*} [Fintype S] (kernel : S × A → PMF S)
    (π : S → A) (V : S → ℝ) (s : S) :
    0 ≤ varVec (stateMatrix kernel π) V s := by
  rw [varVec_stateMatrix_eq]
  exact varVec_nonneg kernel V (s, π s)

lemma sqrt_varVec_le_vecInfNorm {S A : Type*} [Fintype S]
    (kernel : S × A → PMF S) (π : S → A) (V : S → ℝ) (s : S) :
    Real.sqrt (varVec (stateMatrix kernel π) V s) ≤ vecInfNorm V := by
  have hne : Nonempty S := ⟨s⟩
  have h1 : varVec (stateMatrix kernel π) V s ≤ (vecInfNorm V) ^ 2 := by
    rw [varVec_apply]
    have hsq : ∑ s' : S, stateMatrix kernel π s s' * V s' ^ 2 ≤ (vecInfNorm V) ^ 2 := by
      calc
        ∑ s' : S, stateMatrix kernel π s s' * V s' ^ 2
          ≤ ∑ s' : S, stateMatrix kernel π s s' * (vecInfNorm V) ^ 2 := by
              refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
              · rw [← sq_abs (V s')]
                exact sq_le_sq' (by linarith [abs_nonneg (V s'), abs_apply_le_vecInfNorm V s'])
                  (abs_apply_le_vecInfNorm V s')
              · exact ENNReal.toReal_nonneg
        _ = (∑ s' : S, (kernel (s, π s) s').toReal) * (vecInfNorm V) ^ 2 := by
              rw [← Finset.sum_mul]
              rfl
        _ = (vecInfNorm V) ^ 2 := by rw [sum_pmf_toReal, one_mul]
    linarith [sq_nonneg (∑ s' : S, stateMatrix kernel π s s' * V s')]
  exact Real.sqrt_le_iff.mpr ⟨vecInfNorm_nonneg V, h1⟩

end VarianceAndNorm

section HigherOrderIterates

/-- Logarithmic expansion depth `m = ⌊log(e / (1 - γ))⌋₊`. -/
def logCutoff (γ : ℝ) : ℕ :=
  Nat.floor (Real.log (Real.exp 1 / (1 - γ)))

lemma logCutoff_pos {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : 1 ≤ logCutoff γ := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_le : 1 - γ ≤ 1 := sub_le_self 1 hγ0
  have harg : Real.exp 1 ≤ Real.exp 1 / (1 - γ) :=
    le_div_self (Real.exp_pos 1).le h1γ_pos h1γ_le
  have hlog : (1 : ℝ) ≤ Real.log (Real.exp 1 / (1 - γ)) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 / (1 - γ)) := Real.log_le_log (Real.exp_pos 1) harg
  exact Nat.le_floor (by exact_mod_cast hlog)

/-- Recursive auxiliary reward sequence `r^(l)` for policy `π` under transition kernel `kernel`:
`r^(0) = r_π` and `r^(l+1) = √(Var_{P_π}[V^(l)])`. -/
noncomputable def iterReward {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (π : S → A) : ℕ → S → ℝ
  | 0 => policyReward r π
  | l + 1 => fun s ↦
      Real.sqrt (varVec (stateMatrix kernel π) (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
        iterReward kernel r γ π l) s)

/-- Recursive auxiliary value sequence `V^(l) = (I - γ P_π)⁻¹ r^(l)` evaluated under `kernel`. -/
noncomputable def iterValue {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (π : S → A) (l : ℕ) : S → ℝ :=
  neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ iterReward kernel r γ π l

lemma iterReward_zero {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (π : S → A) :
    iterReward kernel r γ π 0 = policyReward r π :=
  rfl

lemma iterReward_succ {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (π : S → A) (l : ℕ) (s : S) :
    iterReward kernel r γ π (l + 1) s =
      Real.sqrt (varVec (stateMatrix kernel π) (iterValue kernel r γ π l) s) :=
  rfl

lemma iterValue_zero {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (π : S → A) :
    iterValue kernel r γ π 0 = valueFn kernel r γ π :=
  rfl

lemma iterReward_nonneg {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p)
    (γ : ℝ) (π : S → A) : ∀ l : ℕ, ∀ s : S, 0 ≤ iterReward kernel r γ π l s
  | 0, s => hr (s, π s)
  | _ + 1, _ => Real.sqrt_nonneg _

lemma iterValue_nonneg {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (π : S → A) (l : ℕ) (s : S) :
    0 ≤ iterValue kernel r γ π l s :=
  neumannSeriesMatrix_mulVec_nonneg (isStochasticMatrix_stateMatrix kernel π).isSubstochastic
    hγ0 (iterReward_nonneg kernel hr γ π l) s

end HigherOrderIterates

section AbsorbingMDP

/-- State-action-absorbing transition kernel `P_{s₀,a₀}` identical to `kernel` except that
`(s₀, a₀)` transitions deterministically to `s₀`. -/
def absKernel {S A : Type*} [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (s₀ : S) (a₀ : A) : S × A → PMF S :=
  fun (s, a) ↦ if s = s₀ ∧ a = a₀ then PMF.pure s₀ else kernel (s, a)

@[simp]
lemma absKernel_self {S A : Type*} [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (s₀ : S) (a₀ : A) :
    absKernel kernel s₀ a₀ (s₀, a₀) = PMF.pure s₀ := by
  simp [absKernel]

@[simp]
lemma absKernel_ne {S A : Type*} [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) {s₀ s : S} {a₀ a : A} (hne : (s, a) ≠ (s₀, a₀)) :
    absKernel kernel s₀ a₀ (s, a) = kernel (s, a) := by
  have h : ¬(s = s₀ ∧ a = a₀) := fun ⟨hs, ha⟩ ↦ hne (Prod.ext hs ha)
  simp [absKernel, h]

/-- Reward vector `r_{s₀,a₀,u}` equal to `u` at `(s₀, a₀)` and agreeing with `r` elsewhere. -/
def absReward {S A : Type*} [DecidableEq S] [DecidableEq A]
    (r : S × A → ℝ) (s₀ : S) (a₀ : A) (u : ℝ) : S × A → ℝ :=
  fun (s, a) ↦ if s = s₀ ∧ a = a₀ then u else r (s, a)

@[simp]
lemma absReward_self {S A : Type*} [DecidableEq S] [DecidableEq A]
    (r : S × A → ℝ) (s₀ : S) (a₀ : A) (u : ℝ) :
    absReward r s₀ a₀ u (s₀, a₀) = u := by
  simp [absReward]

@[simp]
lemma absReward_ne {S A : Type*} [DecidableEq S] [DecidableEq A]
    (r : S × A → ℝ) {s₀ s : S} {a₀ a : A} (hne : (s, a) ≠ (s₀, a₀)) (u : ℝ) :
    absReward r s₀ a₀ u (s, a) = r (s, a) := by
  have h : ¬(s = s₀ ∧ a = a₀) := fun ⟨hs, ha⟩ ↦ hne (Prod.ext hs ha)
  simp [absReward, h]

/-- Uniform grid `N_ε = {-n_ε ε, …, 0, …, n_ε ε}` covering `[-1/(1-γ), 1/(1-γ)]` at mesh size
`ε > 0`, where `n_ε` is the largest nonnegative integer obeying `n_ε ε < 1 / (1 - γ)`
(`analysis_planning.tex`, eq. `eqn:net`). -/
def coverNet (ε γ : ℝ) : Finset ℝ :=
  let n : ℤ := ((Nat.ceil (1 / ((1 - γ) * ε)) - 1 : ℕ) : ℤ)
  (Finset.Icc (-n) n).image fun k : ℤ ↦ (k : ℝ) * ε

lemma coverNet_nonempty (ε γ : ℝ) : (coverNet ε γ).Nonempty := by
  refine ⟨0, Finset.mem_image.mpr ⟨0, ?_, by simp⟩⟩
  simp

lemma coverNet_card_le {ε γ : ℝ} (hε : 0 < ε) (hγ1 : γ < 1) :
    ((coverNet ε γ).card : ℝ) ≤ 2 / ((1 - γ) * ε) + 1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set c : ℕ := Nat.ceil (1 / ((1 - γ) * ε))
  have hc_pos : 1 ≤ c := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  set n : ℕ := c - 1
  have hn_lt : (n : ℝ) < 1 / ((1 - γ) * ε) := by
    have hc_lt : (c : ℝ) < 1 / ((1 - γ) * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn_eq : (n : ℝ) = (c : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hc_pos
    linarith
  have hcard : (coverNet ε γ).card ≤ 2 * n + 1 := by
    calc
      (coverNet ε γ).card
        ≤ (Finset.Icc (-(n : ℤ)) (n : ℤ)).card := Finset.card_image_le
      _ = 2 * n + 1 := by
            rw [Int.card_Icc]
            omega
  have hreal : ((coverNet ε γ).card : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    exact_mod_cast hcard
  have h2n : 2 * (n : ℝ) ≤ 2 / ((1 - γ) * ε) := by
    calc
      2 * (n : ℝ) ≤ 2 * (1 / ((1 - γ) * ε)) := by linarith
      _ = 2 / ((1 - γ) * ε) := by ring
  linarith

lemma exists_mem_coverNet_abs_sub_le {ε γ u : ℝ} (hε : 0 < ε) (hγ1 : γ < 1)
    (hu : |u| ≤ 1 / (1 - γ)) :
    ∃ u₀ ∈ coverNet ε γ, |u - u₀| ≤ ε := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set c : ℕ := Nat.ceil (1 / ((1 - γ) * ε))
  have hc_pos : 1 ≤ c := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  set n : ℕ := c - 1
  have hn_ge : 1 / ((1 - γ) * ε) ≤ (n : ℝ) + 1 := by
    have hc_ge : 1 / ((1 - γ) * ε) ≤ (c : ℝ) := Nat.le_ceil _
    have hn_eq : (n : ℝ) = (c : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hc_pos
    linarith
  set m : ℤ := Int.floor (u / ε + 1 / 2)
  have hm_sub : |u / ε - (m : ℝ)| ≤ 1 / 2 := by
    have hfl := Int.floor_le (u / ε + 1 / 2)
    have hlt := Int.lt_floor_add_one (u / ε + 1 / 2)
    rw [abs_le]
    constructor <;> linarith
  have hu_le : |u / ε| ≤ 1 / ((1 - γ) * ε) := by
    rw [abs_div, abs_of_pos hε]
    calc
      |u| / ε ≤ (1 / (1 - γ)) / ε := div_le_div_of_nonneg_right hu hε.le
      _ = 1 / ((1 - γ) * ε) := div_div 1 (1 - γ) ε
  let k : ℤ := max (-(n : ℤ)) (min (n : ℤ) m)
  have hk_mem : k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    simp only [Finset.mem_Icc, k]
    constructor
    · exact le_max_left _ _
    · exact max_le (by omega) (min_le_left _ _)
  have hk_real : |(k : ℝ) - u / ε| ≤ 1 := by
    rcases le_or_gt (m : ℝ) (n : ℝ) with hmn | hmn
    · rcases le_or_gt (-(n : ℝ)) (m : ℝ) with hnm | hnm
      · have hk_eq : k = m := by
          have hm_le : m ≤ (n : ℤ) := by exact_mod_cast hmn
          have hnm_le : -(n : ℤ) ≤ m := by exact_mod_cast hnm
          simp only [k]
          rw [min_eq_right hm_le, max_eq_right hnm_le]
        rw [hk_eq, abs_sub_comm]
        exact hm_sub.trans (by norm_num)
      · have hk_eq : k = -(n : ℤ) := by
          have hle1 : min (n : ℤ) m ≤ -(n : ℤ) :=
            (min_le_right _ _).trans (by exact_mod_cast hnm.le)
          simp only [k, max_eq_left hle1]
        rw [hk_eq]
        push_cast
        have hlo : -(1 / ((1 - γ) * ε)) ≤ u / ε := (abs_le.mp hu_le).1
        have hm_hi : u / ε - (m : ℝ) ≤ 1 / 2 := (abs_le.mp hm_sub).2
        rw [abs_le]
        constructor <;> linarith
    · have hk_eq : k = (n : ℤ) := by
        have hle1 : min (n : ℤ) m = (n : ℤ) := min_eq_left (by exact_mod_cast hmn.le)
        simp only [k, hle1]
        exact max_eq_right (by omega)
      rw [hk_eq]
      push_cast
      have hhi : u / ε ≤ 1 / ((1 - γ) * ε) := (abs_le.mp hu_le).2
      have hm_lo : -(1 / 2 : ℝ) ≤ u / ε - (m : ℝ) := (abs_le.mp hm_sub).1
      rw [abs_le]
      constructor <;> linarith
  refine ⟨(k : ℝ) * ε, Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩, ?_⟩
  calc
    |u - (k : ℝ) * ε|
      = |((k : ℝ) - u / ε) * ε| := by
          rw [abs_sub_comm]
          congr 1
          field_simp [hε.ne']
    _ = |(k : ℝ) - u / ε| * ε := by rw [abs_mul, abs_of_pos hε]
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hk_real hε.le
    _ = ε := one_mul ε

/-- Optimal-action gap separation event `B_ω`: at every state `s`, the optimal policy gap
between `optPolicy kernel r γ s` and every distinct action `a` is at least `ω`. -/
def separationEvent {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ ω : ℝ) : Prop :=
  ∀ s : S, ∀ a : A, a ≠ optPolicy kernel r γ s →
    ω ≤ optQFn kernel r γ (s, optPolicy kernel r γ s) - optQFn kernel r γ (s, a)

end AbsorbingMDP

section GenerativeModelSpace

/-- Sample space for `N` independent generative-model draws per state-action pair `(s, a)`. -/
abbrev GenSample (S A : Type*) (N : ℕ) := (S × A) → Fin N → S

/-- Canonical product probability measure `P_gen` on `GenSample S A N` drawing `s_{s,a}^i`
independently from `kernel (s, a)`. -/
def genModelMeasure {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S]
    (kernel : S × A → PMF S) (N : ℕ) :
    Measure (GenSample S A N) :=
  Measure.pi fun (p : S × A) ↦ Measure.pi fun (_ : Fin N) ↦ (kernel p).toMeasure

lemma isProbabilityMeasure_genModelMeasure {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ) :
    IsProbabilityMeasure (genModelMeasure kernel N) := by
  dsimp only [genModelMeasure]
  infer_instance

/-- Empirical transition PMF `P̂(· | s, a)` constructed from `N > 0` generative-model samples
`ω : GenSample S A N`. -/
def empKernel {S A : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (hN : 0 < N)
    (ω : GenSample S A N) : S × A → PMF S :=
  fun p ↦
    PMF.ofFintype (fun s' ↦ ENNReal.ofReal (empiricalProb (fun i (_ : Unit) ↦ ω p i) () s'))
      (by
        have hnn : ∀ s' : S, 0 ≤ empiricalProb (fun i (_ : Unit) ↦ ω p i) () s' := fun s' ↦
          empiricalProb_nonneg (fun i (_ : Unit) ↦ ω p i) () s'
        rw [← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ hnn s']
        have hsum1 : ∑ s' : S, empiricalProb (fun i (_ : Unit) ↦ ω p i) () s' = 1 := by
          have h := sum_empiricalProb_mul (fun i (_ : Unit) ↦ ω p i) () (fun _ ↦ (1 : ℝ))
          simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_fin] at h
          rw [h, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]
        rw [hsum1, ENNReal.ofReal_one])

lemma empKernel_toReal {S A : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (hN : 0 < N)
    (ω : GenSample S A N) (p : S × A) (s' : S) :
    (empKernel hN ω p s').toReal = empiricalProb (fun i (_ : Unit) ↦ ω p i) () s' := by
  simp [empKernel, PMF.ofFintype_apply]

lemma genModelMeasure_eval_law {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ)
    (p : S × A) (i : Fin N) :
    (genModelMeasure kernel N).map (fun ω : GenSample S A N ↦ ω p i) = (kernel p).toMeasure := by
  have h1 : (genModelMeasure kernel N).map (fun ω : GenSample S A N ↦ ω p) =
      Measure.pi fun (_ : Fin N) ↦ (kernel p).toMeasure :=
    (measurePreserving_eval (fun q : S × A ↦ Measure.pi fun (_ : Fin N) ↦ (kernel q).toMeasure)
      p).map_eq
  have h2 : (Measure.pi fun (_ : Fin N) ↦ (kernel p).toMeasure).map (fun f : Fin N → S ↦ f i) =
      (kernel p).toMeasure :=
    (measurePreserving_eval (fun (_ : Fin N) ↦ (kernel p).toMeasure) i).map_eq
  have hm1 : Measurable (fun ω : GenSample S A N ↦ ω p) := measurable_pi_apply p
  have hm2 : Measurable (fun f : Fin N → S ↦ f i) := measurable_pi_apply i
  calc
    (genModelMeasure kernel N).map (fun ω : GenSample S A N ↦ ω p i)
      = ((genModelMeasure kernel N).map (fun ω : GenSample S A N ↦ ω p)).map
          (fun f : Fin N → S ↦ f i) := (Measure.map_map hm2 hm1).symm
    _ = (kernel p).toMeasure := by rw [h1, h2]

lemma iIndepFun_genModelMeasure_row {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ)
    (p : S × A) :
    iIndepFun (fun (i : Fin N) (ω : GenSample S A N) ↦ ω p i) (genModelMeasure kernel N) := by
  have hprob : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have hmeas : ∀ i : Fin N,
      AEMeasurable (fun ω : GenSample S A N ↦ ω p i) (genModelMeasure kernel N) :=
    fun i ↦ ((measurable_pi_apply i).comp (measurable_pi_apply p)).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeas).mpr ?_
  have hmap : (genModelMeasure kernel N).map (fun (ω : GenSample S A N) (i : Fin N) ↦ ω p i) =
      Measure.pi (fun (_ : Fin N) ↦ (kernel p).toMeasure) := by
    have heval := (measurePreserving_eval
      (fun q : S × A ↦ Measure.pi fun (_ : Fin N) ↦ (kernel q).toMeasure) p).map_eq
    simpa [genModelMeasure] using heval
  have hpi : Measure.pi (fun _ : Fin N ↦ (kernel p).toMeasure) =
      Measure.pi (fun i : Fin N ↦ (genModelMeasure kernel N).map (fun ω ↦ ω p i)) := by
    congr 1
    funext i
    exact (genModelMeasure_eval_law kernel N p i).symm
  exact hmap.trans hpi

/-- Leave-one-row-out product measure on all state-action pairs `(s', a') ≠ p₀`. -/
def restGenMeasure {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ)
    (p₀ : S × A) : Measure ({q : S × A // q ≠ p₀} → Fin N → S) :=
  Measure.pi fun q ↦ Measure.pi fun (_ : Fin N) ↦ (kernel q.1).toMeasure

/-- Single-row probability measure on draws `Fin N → S` at state-action pair `p₀`. -/
def rowGenMeasure {S A : Type*} [MeasurableSpace S]
    (kernel : S × A → PMF S) (N : ℕ) (p₀ : S × A) : Measure (Fin N → S) :=
  Measure.pi fun (_ : Fin N) ↦ (kernel p₀).toMeasure

/-- Recombine a single-row sample `r : Fin N → S` at `p₀` with off-row samples
`rest : {q : S × A // q ≠ p₀} → Fin N → S`. -/
def recombineGenSample {S A : Type*} [DecidableEq S] [DecidableEq A] {N : ℕ}
    (p₀ : S × A) (r : Fin N → S) (rest : {q : S × A // q ≠ p₀} → Fin N → S) :
    GenSample S A N :=
  fun q ↦ if h : q = p₀ then r else rest ⟨q, h⟩

private lemma measurePreserving_pi_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : ι) :
    MeasurePreserving
      (fun (z : ({j : ι // j ≠ i₀} → α) × α) ↦ fun i ↦ if h : i = i₀ then z.2 else z.1 ⟨i, h⟩)
      ((Measure.pi fun j : {j : ι // j ≠ i₀} ↦ μ j.1).prod (μ i₀))
      (Measure.pi μ) := by
  let f : ({j : ι // j ≠ i₀} → α) × α → (ι → α) :=
    fun z i ↦ if h : i = i₀ then z.2 else z.1 ⟨i, h⟩
  have hf : Measurable f := by
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i = i₀
    · simp only [f, hi, ↓reduceDIte]
      exact measurable_snd
    · simp only [f, hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, hi⟩ : {j : ι // j ≠ i₀})).comp measurable_fst
  refine ⟨hf, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : f ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun j : {j : ι // j ≠ i₀} ↦ s j.1) ×ˢ s i₀ := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_prod, true_implies, f]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, ?_⟩
      · have hj := h j.1
        simpa [j.2] using hj
      · have hi₀ := h i₀
        simpa using hi₀
    · rintro ⟨hx, hy⟩ i
      by_cases hi : i = i₀
      · subst hi
        simpa using hy
      · simpa [hi] using hx ⟨i, hi⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  have hfin : ∏ i : ι, μ i (s i) =
      μ i₀ (s i₀) * ∏ j : {j : ι // j ≠ i₀}, μ j.1 (s j.1) :=
    Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ μ i (s i)) i₀
  rw [hfin]
  ring

lemma genModelMeasure_real_le_of_row_slice_le {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace S]
    (kernel : S × A → PMF S) (N : ℕ) (p₀ : S × A)
    {E : Set (GenSample S A N)} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ rest : {q : S × A // q ≠ p₀} → Fin N → S,
      (rowGenMeasure kernel N p₀).real {r : Fin N → S | recombineGenSample p₀ r rest ∈ E} ≤ c) :
    (genModelMeasure kernel N).real E ≤ c := by
  let μ : S × A → Measure (Fin N → S) := fun q ↦ Measure.pi fun (_ : Fin N) ↦ (kernel q).toMeasure
  have hprob : ∀ q, IsProbabilityMeasure (μ q) := fun q ↦ by
    dsimp only [μ]
    infer_instance
  let μrest : Measure ({q : S × A // q ≠ p₀} → Fin N → S) :=
    Measure.pi fun q : {q : S × A // q ≠ p₀} ↦ μ q.1
  have hprob_rest : IsProbabilityMeasure μrest := by
    dsimp only [μrest]
    infer_instance
  have hprob_row : IsProbabilityMeasure (μ p₀) := hprob p₀
  let f : ({q : S × A // q ≠ p₀} → Fin N → S) × (Fin N → S) → GenSample S A N :=
    fun z ↦ recombineGenSample p₀ z.2 z.1
  have hf_meas : Measurable f := by
    rw [measurable_pi_iff]
    intro q
    by_cases hq : q = p₀
    · simp only [f, recombineGenSample, hq, ↓reduceDIte]
      exact measurable_snd
    · simp only [f, recombineGenSample, hq, ↓reduceDIte]
      exact (measurable_pi_apply (⟨q, hq⟩ : {q : S × A // q ≠ p₀})).comp measurable_fst
  have hmap : (μrest.prod (μ p₀)).map f = genModelMeasure kernel N := by
    have hsplit := measurePreserving_pi_split μ p₀
    exact hsplit.map_eq
  rw [Measure.real_def, ← hmap, Measure.map_apply hf_meas hE, ← Measure.real_def]
  exact measureReal_prod_le_of_forall_slice_le μrest (μ p₀) (hE.preimage hf_meas) hc
    fun rest ↦ hslice rest

/-- Sample space `PertSample S A = (S × A) → ℝ` of i.i.d. uniform reward perturbations
`ζ(s, a) ~ Unif(0, ξ)`. -/
abbrev PertSample (S A : Type*) := (S × A) → ℝ

/-- Product uniform measure on `(S × A) → ℝ` with i.i.d. `Unif(0, ξ)` coordinates. -/
def perturbedRewardMeasure (S A : Type*) [Fintype S] [Fintype A] (ξ : ℝ) :
    Measure (PertSample S A) :=
  Measure.pi fun (_ : S × A) ↦ TauCeti.Probability.uniformMeasure 0 ξ

lemma isProbabilityMeasure_perturbedRewardMeasure (S A : Type*) [Fintype S] [Fintype A]
    {ξ : ℝ} (hξ : 0 < ξ) :
    IsProbabilityMeasure (perturbedRewardMeasure S A ξ) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 ξ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hξ
  dsimp only [perturbedRewardMeasure]
  infer_instance

/-- Perturbed reward vector `r_p(s, a) = r(s, a) + ζ(s, a)`. -/
def perturbedReward {S A : Type*} (r : S × A → ℝ) (ζ : PertSample S A) : S × A → ℝ :=
  fun p ↦ r p + ζ p

/-- Perturbation coordinate-splitting Fubini slice bound on `PertSample S A`: if for every
off-coordinate assignment `rest`, the 1D slice `{z | Function.update ζ p₀ z ∈ E}` has
`TauCeti.Probability.uniformMeasure 0 ξ`-probability at most `c`, then the joint event `E` has
`perturbedRewardMeasure` probability at most `c`. -/
lemma perturbedRewardMeasure_real_le_of_slice_le {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] {ξ : ℝ} (hξ : 0 < ξ) (p₀ : S × A)
    {E : Set (PertSample S A)} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ ζ : PertSample S A,
      (TauCeti.Probability.uniformMeasure 0 ξ).real {z : ℝ | Function.update ζ p₀ z ∈ E} ≤ c) :
    (perturbedRewardMeasure S A ξ).real E ≤ c := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 ξ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hξ
  let μ : S × A → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 ξ
  let μrest : Measure ({q : S × A // q ≠ p₀} → ℝ) := Measure.pi fun q ↦ μ q.1
  have hprob_rest : IsProbabilityMeasure μrest := by
    dsimp only [μrest]
    infer_instance
  let f : ({q : S × A // q ≠ p₀} → ℝ) × ℝ → PertSample S A :=
    fun z q ↦ if h : q = p₀ then z.2 else z.1 ⟨q, h⟩
  have hf_meas : Measurable f := by
    rw [measurable_pi_iff]
    intro q
    by_cases hq : q = p₀
    · simp only [f, hq, ↓reduceDIte]
      exact measurable_snd
    · simp only [f, hq, ↓reduceDIte]
      exact (measurable_pi_apply (⟨q, hq⟩ : {q : S × A // q ≠ p₀})).comp measurable_fst
  have hmap : (μrest.prod (TauCeti.Probability.uniformMeasure 0 ξ)).map f =
      perturbedRewardMeasure S A ξ :=
    (measurePreserving_pi_split μ p₀).map_eq
  rw [Measure.real_def, ← hmap, Measure.map_apply hf_meas hE, ← Measure.real_def]
  refine measureReal_prod_le_of_forall_slice_le μrest (TauCeti.Probability.uniformMeasure 0 ξ)
    (hE.preimage hf_meas) hc fun rest ↦ ?_
  let ζ₀ : PertSample S A := fun q ↦ if h : q = p₀ then 0 else rest ⟨q, h⟩
  have hslice_eq : Prod.mk rest ⁻¹' (f ⁻¹' E) = {z : ℝ | Function.update ζ₀ p₀ z ∈ E} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, f]
    have hupd : Function.update ζ₀ p₀ z = fun q ↦ if h : q = p₀ then z else rest ⟨q, h⟩ := by
      ext q
      by_cases hq : q = p₀
      · subst hq
        simp
      · simp [Function.update, hq, ζ₀]
    rw [hupd]
  rw [hslice_eq]
  exact hslice ζ₀

/-- Joint probability measure over generative-model samples `ω` and reward perturbations `ζ`. -/
def jointMeasure {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S]
    (kernel : S × A → PMF S) (N : ℕ) (ξ : ℝ) :
    Measure (GenSample S A N × PertSample S A) :=
  (genModelMeasure kernel N).prod (perturbedRewardMeasure S A ξ)

lemma isProbabilityMeasure_jointMeasure {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] (kernel : S × A → PMF S) (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    IsProbabilityMeasure (jointMeasure kernel N ξ) := by
  have h1 : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have h2 : IsProbabilityMeasure (perturbedRewardMeasure S A ξ) :=
    isProbabilityMeasure_perturbedRewardMeasure S A hξ
  dsimp only [jointMeasure]
  infer_instance

end GenerativeModelSpace

end Papers.arxiv_2005_12900
