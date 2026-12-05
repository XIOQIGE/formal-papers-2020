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

public import Papers.arxiv_2005_12900.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Model-Based Planning in Time-Inhomogeneous Finite-Horizon MDPs

Formalization under standard Lean axioms of the time-inhomogeneous finite-horizon MDP framework,
higher-order variance recursion, and minimax-optimal model-based planning guarantees from Li, Wei,
Chi, and Chen (`arXiv:2005.12900v8`), Section 2.2, Section 4 (Theorem 4), Section 7 (Lemma 9),
and Appendix C (Lemma 12):

- `fhLinearEval`, `fhValueFn`, `fhQFn`, `fhOptValueFn`, `fhOptQFn`, `fhOptPolicy`:
  backward dynamic programming policy evaluation and optimality for finite-horizon MDPs
  `M = (S, A, {P_h}_{h=1}^H, {r_h}_{h=1}^H, H)` on canonical `PMF` transition kernels, together
  with backward-DP future-only dependence
  (`fhOptPolicy_congr_gt`, `fhIterValue_fhOptPolicy_congr_gt`).
- `fhLogCutoff`, `fhIterReward`, `fhIterValue`, `fhIterValueHat`: auxiliary variance-reward
  iterates `r_h^{(l)}`, `V_h^{(l)}`, `V̂_h^{(l)}` with logarithmic depth `⌊log₂ H⌋₊`.
- `lem_Vhl_inf_norm_UB_finite` (Lemma 12): uniform magnitude bound
  `‖V_h^{(l)}‖_∞ ≤ (√(3 H))^l H` for all `1 ≤ h ≤ H` and `l ≥ 0`.
- `lemma_dependent_policy_error_finite` (Lemma 9): deterministic multi-order Bernstein evaluation
  bound `‖V̂_h^{(0)} - V_h^{(0)}‖_∞ ≤ 6 H √(3 β₁ H / N)` whenever `N ≥ 12 H β₁`.
- `FHGenSample`, `fhGenModelMeasure`, `fhEmpKernel`, and `thm_sample_compl_finite` (Theorem 4):
  minimax-optimal sample complexity `N ≥ c₀ H³ log(H |S| |A| / δ) / ε²` for finite-horizon
  model-based planning across the full accuracy range `0 < ε ≤ H`.

## Source correspondence

`models.tex:76-157`, `finite-horizon.tex:1-83` (Theorem 4), `analysis_finite.tex:1-206`
(Lemma 9), and `proof-auxiliary-finite.tex:1-254` (Lemma 12) in `arXiv:2005.12900v8`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2005_12900

open Finset Matrix MeasureTheory ProbabilityTheory ProbabilityTheory.MarkovDecisionProcess

section FiniteHorizonCarriers

/-- Backward dynamic programming linear evaluator indexed by remaining steps `rem` and current
step `i`, returning `0` once `rem = 0` or `i ≥ H`. -/
def fhLinearEvalAux {S : Type*} [Fintype S] {H : ℕ}
    (P : Fin H → Matrix S S ℝ) (g : Fin H → S → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | rem + 1, i, s =>
      if h : i < H then
        g ⟨i, h⟩ s + (P ⟨i, h⟩ *ᵥ fhLinearEvalAux P g rem (i + 1)) s
      else 0

/-- Finite-horizon backward linear evaluation `V_h = g_h + P_h V_{h+1}` with terminal condition
`V_{H+1} = 0` (encoded at `Fin.last H`). -/
def fhLinearEval {S : Type*} [Fintype S] {H : ℕ}
    (P : Fin H → Matrix S S ℝ) (g : Fin H → S → ℝ) (i : Fin (H + 1)) : S → ℝ :=
  fhLinearEvalAux P g (H - i.1) i.1

@[simp]
lemma fhLinearEval_last {S : Type*} [Fintype S] {H : ℕ}
    (P : Fin H → Matrix S S ℝ) (g : Fin H → S → ℝ) :
    fhLinearEval P g (Fin.last H) = 0 := by
  ext s
  simp [fhLinearEval, fhLinearEvalAux]

lemma fhLinearEval_castSucc {S : Type*} [Fintype S] {H : ℕ}
    (P : Fin H → Matrix S S ℝ) (g : Fin H → S → ℝ) (h : Fin H) (s : S) :
    fhLinearEval P g h.castSucc s = g h s + (P h *ᵥ fhLinearEval P g h.succ) s := by
  dsimp only [fhLinearEval]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have hsub : H - h.1 = (H - (h.1 + 1)) + 1 := by omega
  rw [hsub, fhLinearEvalAux]
  simp only [h.2, ↓reduceDIte, Fin.eta]

private lemma fin_backward_ind {H : ℕ} {P : Fin (H + 1) → Prop}
    (hlast : P (Fin.last H)) (hstep : ∀ h : Fin H, P h.succ → P h.castSucc) :
    ∀ i : Fin (H + 1), P i := by
  intro i
  induction rem : H - i.1 generalizing i with
  | zero =>
      have hi : i = Fin.last H := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi; exact hlast
  | succ k ih =>
      have hlt : i.1 < H := by omega
      let h : Fin H := ⟨i.1, hlt⟩
      have hi_eq : i = h.castSucc := Fin.ext rfl
      rw [hi_eq]
      exact hstep h (ih h.succ (by simp [h]; omega))

lemma fhLinearEval_nonneg {S : Type*} [Fintype S] {H : ℕ}
    {P : Fin H → Matrix S S ℝ} (hP : ∀ h s s', 0 ≤ P h s s')
    {g : Fin H → S → ℝ} (hg : ∀ h s, 0 ≤ g h s) (i : Fin (H + 1)) (s : S) :
    0 ≤ fhLinearEval P g i s := by
  refine fin_backward_ind (P := fun j ↦ ∀ s', 0 ≤ fhLinearEval P g j s')
    (fun s' ↦ by simp) (fun h ih s' ↦ ?_) i s
  rw [fhLinearEval_castSucc]
  exact add_nonneg (hg h s') (Finset.sum_nonneg fun s'' _ ↦ mul_nonneg (hP h s' s'') (ih s''))

lemma fhLinearEval_le_of_le {S : Type*} [Fintype S] {H : ℕ}
    {P : Fin H → Matrix S S ℝ} (hP : ∀ h, IsStochasticMatrix (P h))
    {g : Fin H → S → ℝ} {M : ℝ} (hg : ∀ h s, g h s ≤ M)
    (i : Fin (H + 1)) (s : S) :
    fhLinearEval P g i s ≤ ((H - i.1 : ℕ) : ℝ) * M := by
  refine fin_backward_ind (P := fun j ↦ ∀ s', fhLinearEval P g j s' ≤ ((H - j.1 : ℕ) : ℝ) * M)
    (fun s' ↦ by simp) (fun h ih s' ↦ ?_) i s
  rw [fhLinearEval_castSucc]
  have hsub : H - h.castSucc.1 = (H - h.succ.1) + 1 := by simp; omega
  have hstep : (P h *ᵥ fhLinearEval P g h.succ) s' ≤ ((H - h.succ.1 : ℕ) : ℝ) * M := calc
    ∑ s'' : S, P h s' s'' * fhLinearEval P g h.succ s''
      ≤ ∑ s'' : S, P h s' s'' * (((H - h.succ.1 : ℕ) : ℝ) * M) :=
          Finset.sum_le_sum fun s'' _ ↦
            mul_le_mul_of_nonneg_left (ih s'') ((hP h).nonneg s' s'')
    _ = (∑ s'' : S, P h s' s'') * (((H - h.succ.1 : ℕ) : ℝ) * M) := (Finset.sum_mul _ _ _).symm
    _ = ((H - h.succ.1 : ℕ) : ℝ) * M := by rw [(hP h).row_sum s', one_mul]
  rw [hsub]
  have hcast : (((H - h.succ.1) + 1 : ℕ) : ℝ) * M = M + ((H - h.succ.1 : ℕ) : ℝ) * M := by
    push_cast; ring
  linarith [hg h s']

/-- Finite-horizon policy value function `V_h^π` (`models.tex:88`, `analysis_finite.tex:50`). -/
def fhValueFn {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A)
    (i : Fin (H + 1)) : S → ℝ :=
  fhLinearEval (fun h ↦ stateMatrix (kernel h) (π h)) (fun h ↦ policyReward (r h) (π h)) i

@[simp]
lemma fhValueFn_last {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A) :
    fhValueFn kernel r π (Fin.last H) = 0 :=
  fhLinearEval_last _ _

lemma fhValueFn_castSucc {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A)
    (h : Fin H) (s : S) :
    fhValueFn kernel r π h.castSucc s =
      r h (s, π h s) +
        ∑ s' : S, (kernel h (s, π h s) s').toReal * fhValueFn kernel r π h.succ s' :=
  fhLinearEval_castSucc _ _ h s

/-- Finite-horizon policy Q-function `Q_h^π(s, a) = r_h(s, a) + (P_h V_{h+1}^π)(s, a)`
(`analysis_finite.tex:35`). -/
def fhQFn {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A)
    (h : Fin H) (p : S × A) : ℝ :=
  r h p + ∑ s' : S, (kernel h p s').toReal * fhValueFn kernel r π h.succ s'

lemma fhValueFn_eq_fhQFn {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A)
    (h : Fin H) (s : S) :
    fhValueFn kernel r π h.castSucc s = fhQFn kernel r π h (s, π h s) :=
  fhValueFn_castSucc kernel r π h s

/-- Auxiliary backward Bellman optimality recursion for finite-horizon MDPs. -/
def fhOptValueFnAux {S A : Type*} [Fintype S] [Finite A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | rem + 1, i, s =>
      if h : i < H then
        ⨆ a : A, r ⟨i, h⟩ (s, a) +
          ∑ s' : S, (kernel ⟨i, h⟩ (s, a) s').toReal * fhOptValueFnAux kernel r rem (i + 1) s'
      else 0

/-- Optimal finite-horizon value function `V_h^⋆` computed by backward dynamic programming. -/
def fhOptValueFn {S A : Type*} [Fintype S] [Finite A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (i : Fin (H + 1)) : S → ℝ :=
  fhOptValueFnAux kernel r (H - i.1) i.1

@[simp]
lemma fhOptValueFn_last {S A : Type*} [Fintype S] [Finite A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) :
    fhOptValueFn kernel r (Fin.last H) = 0 := by
  ext s; simp [fhOptValueFn, fhOptValueFnAux]

lemma fhOptValueFn_castSucc {S A : Type*} [Fintype S] [Finite A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (h : Fin H) (s : S) :
    fhOptValueFn kernel r h.castSucc s =
      ⨆ a : A, r h (s, a) +
        ∑ s' : S, (kernel h (s, a) s').toReal * fhOptValueFn kernel r h.succ s' := by
  dsimp only [fhOptValueFn]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have hsub : H - h.1 = (H - (h.1 + 1)) + 1 := by omega
  rw [hsub, fhOptValueFnAux]
  simp only [h.2, ↓reduceDIte, Fin.eta]

/-- Optimal finite-horizon Q-function `Q_h^⋆(s, a) = r_h(s, a) + (P_h V_{h+1}^⋆)(s, a)`. -/
def fhOptQFn {S A : Type*} [Fintype S] [Finite A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (h : Fin H) (p : S × A) : ℝ :=
  r h p + ∑ s' : S, (kernel h p s').toReal * fhOptValueFn kernel r h.succ s'

lemma fhOptValueFn_eq_iSup_fhOptQFn {S A : Type*} [Fintype S] [Finite A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (h : Fin H) (s : S) :
    fhOptValueFn kernel r h.castSucc s = ⨆ a : A, fhOptQFn kernel r h (s, a) :=
  fhOptValueFn_castSucc kernel r h s

/-- Backward dynamic programming optimal policy `π^⋆ = {π_h^⋆}_{h=1}^H`, selecting at each step `h`
and state `s` an action maximizing `Q_h^⋆(s, ·)` (`finite-horizon.tex:36-44`). -/
def fhOptPolicy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (h : Fin H) (s : S) : A :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset A) (fun a ↦ fhOptQFn kernel r h (s, a))
      Finset.univ_nonempty)

lemma fhOptPolicy_spec {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (h : Fin H) (s : S) (a : A) :
    fhOptQFn kernel r h (s, a) ≤ fhOptQFn kernel r h (s, fhOptPolicy kernel r h s) :=
  (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset A)
    (fun b ↦ fhOptQFn kernel r h (s, b)) Finset.univ_nonempty)).2 a (Finset.mem_univ a)

lemma fhOptValueFn_eq_fhOptQFn_fhOptPolicy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (h : Fin H) (s : S) :
    fhOptValueFn kernel r h.castSucc s = fhOptQFn kernel r h (s, fhOptPolicy kernel r h s) := by
  rw [fhOptValueFn_eq_iSup_fhOptQFn]
  exact le_antisymm (ciSup_le fun a ↦ fhOptPolicy_spec kernel r h s a)
    (le_ciSup (Finite.bddAbove_range fun a ↦ fhOptQFn kernel r h (s, a)) (fhOptPolicy kernel r h s))

lemma fhValueFn_fhOptPolicy_eq_fhOptValueFn {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) :
    fhValueFn kernel r (fhOptPolicy kernel r) = fhOptValueFn kernel r := by
  ext i s
  refine fin_backward_ind
    (P := fun j ↦ ∀ s', fhValueFn kernel r (fhOptPolicy kernel r) j s' = fhOptValueFn kernel r j s')
    (fun s' ↦ by simp) (fun h ih s' ↦ ?_) i s
  rw [fhValueFn_castSucc, fhOptValueFn_eq_fhOptQFn_fhOptPolicy, fhOptQFn]
  congr 1
  exact Finset.sum_congr rfl fun s'' _ ↦ by rw [ih s'']

lemma fhQFn_fhOptPolicy_eq_fhOptQFn {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) :
    fhQFn kernel r (fhOptPolicy kernel r) = fhOptQFn kernel r := by
  ext h ⟨s, a⟩
  simp [fhQFn, fhOptQFn, fhValueFn_fhOptPolicy_eq_fhOptValueFn]

lemma fhValueFn_le_fhOptValueFn {S A : Type*} [Fintype S] [Finite A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A)
    (i : Fin (H + 1)) (s : S) :
    fhValueFn kernel r π i s ≤ fhOptValueFn kernel r i s := by
  refine fin_backward_ind
    (P := fun j ↦ ∀ s', fhValueFn kernel r π j s' ≤ fhOptValueFn kernel r j s')
    (fun s' ↦ by simp) (fun h ih s' ↦ ?_) i s
  rw [fhValueFn_castSucc, fhOptValueFn_eq_iSup_fhOptQFn]
  refine le_trans ?_ (le_ciSup (Finite.bddAbove_range fun a ↦ fhOptQFn kernel r h (s', a)) (π h s'))
  dsimp only [fhOptQFn]
  exact add_le_add le_rfl (Finset.sum_le_sum fun s'' _ ↦
    mul_le_mul_of_nonneg_left (ih s'') ENNReal.toReal_nonneg)

lemma fhQFn_le_fhOptQFn {S A : Type*} [Fintype S] [Finite A] [Nonempty A] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A)
    (h : Fin H) (p : S × A) :
    fhQFn kernel r π h p ≤ fhOptQFn kernel r h p := by
  dsimp only [fhQFn, fhOptQFn]
  exact add_le_add le_rfl (Finset.sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_left (fhValueFn_le_fhOptValueFn kernel r π h.succ s')
      ENNReal.toReal_nonneg)

/-- Future-only dependence of `fhOptValueFn`: agreeing on all steps `j ≥ i` makes `V_i^⋆` equal. -/
lemma fhOptValueFn_congr_ge {S A : Type*} [Fintype S] [Finite A] [Nonempty A] {H : ℕ}
    {kernel₁ kernel₂ : Fin H → S × A → PMF S} (r : Fin H → S × A → ℝ) (i : Fin (H + 1))
    (hagree : ∀ j : Fin H, i.1 ≤ j.1 → kernel₁ j = kernel₂ j) :
    fhOptValueFn kernel₁ r i = fhOptValueFn kernel₂ r i := by
  induction rem : H - i.1 generalizing i with
  | zero =>
      have hi : i = Fin.last H := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi; simp
  | succ k ih =>
      have hlt : i.1 < H := by omega
      let h : Fin H := ⟨i.1, hlt⟩
      have hi_eq : i = h.castSucc := Fin.ext rfl
      rw [hi_eq] at hagree ⊢
      ext s
      rw [fhOptValueFn_castSucc, fhOptValueFn_castSucc]
      have hnext : fhOptValueFn kernel₁ r h.succ = fhOptValueFn kernel₂ r h.succ :=
        ih h.succ (fun j hj ↦ hagree j (by simp [h] at hj ⊢; omega)) (by simp [h]; omega)
      rw [hagree h le_rfl, hnext]

/-- Future-only dependence of backward-DP `fhOptPolicy`: agreeing on all steps `j > h` implies
`π_j^⋆` agrees at every `j > h` (`finite-horizon.tex:42-44`). -/
lemma fhOptPolicy_congr_gt {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}
    {kernel₁ kernel₂ : Fin H → S × A → PMF S} (r : Fin H → S × A → ℝ) (h : Fin H)
    (hagree : ∀ j : Fin H, h.1 < j.1 → kernel₁ j = kernel₂ j)
    {j : Fin H} (hj : h.1 < j.1) :
    fhOptPolicy kernel₁ r j = fhOptPolicy kernel₂ r j := by
  have hQ_eq : fhOptQFn kernel₁ r j = fhOptQFn kernel₂ r j := by
    ext ⟨s, a⟩
    dsimp only [fhOptQFn]
    have hV : fhOptValueFn kernel₁ r j.succ = fhOptValueFn kernel₂ r j.succ :=
      fhOptValueFn_congr_ge r j.succ fun k hk ↦ hagree k (by simp at hk; omega)
    rw [hagree j hj, hV]
  ext s
  simp only [fhOptPolicy, hQ_eq]

end FiniteHorizonCarriers

section FiniteHorizonIteratesAndLemma12

/-- Binary logarithmic expansion depth `⌊log₂ H⌋₊` (`analysis_finite.tex:94`). -/
def fhLogCutoff (H : ℕ) : ℕ :=
  Nat.floor (Real.logb 2 (H : ℝ))

lemma fhLogCutoff_pos {H : ℕ} (hH : 2 ≤ H) : 1 ≤ fhLogCutoff H := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (H : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hH)
  exact Nat.le_floor (by simpa using h1)

lemma two_pow_fhLogCutoff_le {H : ℕ} (hH : 1 ≤ H) :
    (2 : ℝ) ^ fhLogCutoff H ≤ (H : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlog_nn : 0 ≤ Real.logb 2 (H : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hH)
  have hfl : (fhLogCutoff H : ℝ) ≤ Real.logb 2 (H : ℝ) := Nat.floor_le hlog_nn
  calc
    (2 : ℝ) ^ fhLogCutoff H = (2 : ℝ) ^ (fhLogCutoff H : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ Real.logb 2 (H : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
    _ = (H : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hH_pos

lemma lt_two_pow_fhLogCutoff_succ {H : ℕ} (hH : 1 ≤ H) :
    (H : ℝ) < (2 : ℝ) ^ (fhLogCutoff H + 1) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlt : Real.logb 2 (H : ℝ) < (fhLogCutoff H : ℝ) + 1 := Nat.lt_floor_add_one _
  calc
    (H : ℝ) = (2 : ℝ) ^ Real.logb 2 (H : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hH_pos).symm
    _ < (2 : ℝ) ^ ((fhLogCutoff H : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    _ = (2 : ℝ) ^ (fhLogCutoff H + 1) := by
        rw [← Real.rpow_natCast 2]; push_cast; rfl

/-- Recursive auxiliary reward sequence `r_h^{(l)}` for finite-horizon MDPs
(`analysis_finite.tex:74-78`). -/
def fhIterReward {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A) :
    ℕ → Fin H → S → ℝ
  | 0, h => policyReward (r h) (π h)
  | l + 1, h => fun s ↦
      Real.sqrt (varVec (stateMatrix (kernel h) (π h))
        (fhLinearEval (fun j ↦ stateMatrix (kernel j) (π j))
          (fhIterReward kernel r π l) h.succ) s)

/-- Recursive auxiliary value sequence `V_h^{(l)}` under the true transition kernels
(`analysis_finite.tex:74-78`). -/
def fhIterValue {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A)
    (l : ℕ) : Fin (H + 1) → S → ℝ :=
  fhLinearEval (fun j ↦ stateMatrix (kernel j) (π j)) (fhIterReward kernel r π l)

/-- Recursive auxiliary value sequence `V̂_h^{(l)}` under the empirical transition kernels
(`analysis_finite.tex:74-78`). -/
def fhIterValueHat {S A : Type*} [Fintype S] {H : ℕ}
    (kernel kernelHat : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A)
    (l : ℕ) : Fin (H + 1) → S → ℝ :=
  fhLinearEval (fun j ↦ stateMatrix (kernelHat j) (π j)) (fhIterReward kernel r π l)

lemma fhIterValue_zero {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A) :
    fhIterValue kernel r π 0 = fhValueFn kernel r π := rfl

lemma fhIterValueHat_zero {S A : Type*} [Fintype S] {H : ℕ}
    (kernel kernelHat : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A) :
    fhIterValueHat kernel kernelHat r π 0 = fhValueFn kernelHat r π := rfl

lemma fhIterReward_succ {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ) (π : Fin H → S → A)
    (l : ℕ) (h : Fin H) (s : S) :
    fhIterReward kernel r π (l + 1) h s =
      Real.sqrt (varVec (stateMatrix (kernel h) (π h)) (fhIterValue kernel r π l h.succ) s) :=
  rfl

lemma fhIterReward_nonneg {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) {r : Fin H → S × A → ℝ} (hr : ∀ h p, 0 ≤ r h p)
    (π : Fin H → S → A) : ∀ l : ℕ, ∀ h : Fin H, ∀ s : S, 0 ≤ fhIterReward kernel r π l h s
  | 0, h, s => hr h (s, π h s)
  | _ + 1, _, _ => Real.sqrt_nonneg _

lemma fhIterValue_nonneg {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) {r : Fin H → S × A → ℝ} (hr : ∀ h p, 0 ≤ r h p)
    (π : Fin H → S → A) (l : ℕ) (i : Fin (H + 1)) (s : S) :
    0 ≤ fhIterValue kernel r π l i s :=
  fhLinearEval_nonneg
    (fun h s' s'' ↦ (isStochasticMatrix_stateMatrix (kernel h) (π h)).nonneg s' s'')
    (fhIterReward_nonneg kernel hr π l) i s

lemma fhIterValueHat_nonneg {S A : Type*} [Fintype S] {H : ℕ}
    (kernel kernelHat : Fin H → S × A → PMF S) {r : Fin H → S × A → ℝ} (hr : ∀ h p, 0 ≤ r h p)
    (π : Fin H → S → A) (l : ℕ) (i : Fin (H + 1)) (s : S) :
    0 ≤ fhIterValueHat kernel kernelHat r π l i s :=
  fhLinearEval_nonneg
    (fun h s' s'' ↦ (isStochasticMatrix_stateMatrix (kernelHat h) (π h)).nonneg s' s'')
    (fhIterReward_nonneg kernel hr π l) i s

/-- Future-only dependence of `fhIterValue` on the policy: if `π₁` and `π₂` agree on all steps
`j ≥ i`, then `V_i^{(l)}` coincides for every `l`. -/
lemma fhIterValue_congr_ge {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ)
    {π₁ π₂ : Fin H → S → A} :
    ∀ l : ℕ, ∀ i : Fin (H + 1),
      (∀ j : Fin H, i.1 ≤ j.1 → π₁ j = π₂ j) →
      fhIterValue kernel r π₁ l i = fhIterValue kernel r π₂ l i
  | 0, i, hagree => by
      induction rem : H - i.1 generalizing i with
      | zero =>
          have hi : i = Fin.last H := Fin.ext (by simp [Fin.val_last]; omega)
          subst hi; simp [fhIterValue]
      | succ k ih =>
          have hlt : i.1 < H := by omega
          let h : Fin H := ⟨i.1, hlt⟩
          have hi_eq : i = h.castSucc := Fin.ext rfl
          rw [hi_eq] at hagree ⊢
          ext s
          rw [fhIterValue, fhLinearEval_castSucc, fhIterValue, fhLinearEval_castSucc]
          have hnext := ih h.succ (fun j hj ↦ hagree j (by simp [h] at hj ⊢; omega))
            (by simp [h]; omega)
          have hrew : fhIterReward kernel r π₁ 0 h s = fhIterReward kernel r π₂ 0 h s := by
            simp [fhIterReward, policyReward_apply, hagree h le_rfl]
          rw [hrew, hagree h le_rfl, ← fhIterValue, ← fhIterValue, hnext]
  | l + 1, i, hagree => by
      induction rem : H - i.1 generalizing i with
      | zero =>
          have hi : i = Fin.last H := Fin.ext (by simp [Fin.val_last]; omega)
          subst hi; simp [fhIterValue]
      | succ k ih =>
          have hlt : i.1 < H := by omega
          let h : Fin H := ⟨i.1, hlt⟩
          have hi_eq : i = h.castSucc := Fin.ext rfl
          rw [hi_eq] at hagree ⊢
          ext s
          rw [fhIterValue, fhLinearEval_castSucc, fhIterValue, fhLinearEval_castSucc]
          have hnext := ih h.succ (fun j hj ↦ hagree j (by simp [h] at hj ⊢; omega))
            (by simp [h]; omega)
          have hprev := fhIterValue_congr_ge kernel r l h.succ
            (fun j hj ↦ hagree j (by simp [h] at hj ⊢; omega))
          have hrew : fhIterReward kernel r π₁ (l + 1) h s =
              fhIterReward kernel r π₂ (l + 1) h s := by
            rw [fhIterReward_succ, fhIterReward_succ, hagree h le_rfl, hprev]
          rw [hrew, hagree h le_rfl, ← fhIterValue, ← fhIterValue, hnext]

lemma fhIterValue_fhOptPolicy_congr_gt {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (kernel kernelHat₁ kernelHat₂ : Fin H → S × A → PMF S)
    (r : Fin H → S × A → ℝ) (h : Fin H)
    (hagree : ∀ j : Fin H, h.1 < j.1 → kernelHat₁ j = kernelHat₂ j) (l : ℕ) :
    fhIterValue kernel r (fhOptPolicy kernelHat₁ r) l h.succ =
      fhIterValue kernel r (fhOptPolicy kernelHat₂ r) l h.succ :=
  fhIterValue_congr_ge kernel r l h.succ fun j hj ↦
    fhOptPolicy_congr_gt r h hagree (by simp at hj; omega)

private lemma fh_variance_energy_le {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) {r : Fin H → S × A → ℝ} (hr : ∀ h p, 0 ≤ r h p)
    (π : Fin H → S → A) (l : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hV_le : ∀ i : Fin (H + 1), ∀ s : S, fhIterValue kernel r π l i s ≤ M) :
    let P := fun h : Fin H ↦ stateMatrix (kernel h) (π h)
    let W := fhLinearEval P (fun h ↦ varVec (P h) (fhIterValue kernel r π l h.succ))
    ∀ i : Fin (H + 1), ∀ s : S,
      W i s ≤
        2 * M * fhIterValue kernel r π l i s + M ^ 2 - (fhIterValue kernel r π l i s) ^ 2 := by
  intro P W i s
  induction rem : H - i.1 generalizing i s with
  | zero =>
      have hi : i = Fin.last H := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi
      simp only [W, fhLinearEval_last, fhIterValue, Pi.zero_apply, mul_zero, zero_add,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      exact sq_nonneg M
  | succ k ih =>
      have hlt : i.1 < H := by omega
      let h : Fin H := ⟨i.1, hlt⟩
      have hi_eq : i = h.castSucc := Fin.ext rfl
      rw [hi_eq]
      dsimp only [W]
      rw [fhLinearEval_castSucc]
      have hPh := isStochasticMatrix_stateMatrix (kernel h) (π h)
      have hrec : fhIterValue kernel r π l h.castSucc s =
          fhIterReward kernel r π l h s + (P h *ᵥ fhIterValue kernel r π l h.succ) s :=
        fhLinearEval_castSucc P (fhIterReward kernel r π l) h s
      have hvar_eq :
          varVec (P h) (fhIterValue kernel r π l h.succ) s =
            (∑ s' : S, P h s s' * (fhIterValue kernel r π l h.succ s') ^ 2) -
              ((P h *ᵥ fhIterValue kernel r π l h.succ) s) ^ 2 := by
        rw [varVec_apply]; rfl
      have hW_next :
          (P h *ᵥ W h.succ) s ≤
            2 * M * (P h *ᵥ fhIterValue kernel r π l h.succ) s + M ^ 2 -
              ∑ s' : S, P h s s' * (fhIterValue kernel r π l h.succ s') ^ 2 := calc
        (P h *ᵥ W h.succ) s
          = ∑ s' : S, P h s s' * W h.succ s' := rfl
        _ ≤ ∑ s' : S, P h s s' *
              (2 * M * fhIterValue kernel r π l h.succ s' + M ^ 2 -
                (fhIterValue kernel r π l h.succ s') ^ 2) :=
              Finset.sum_le_sum fun s' _ ↦
                mul_le_mul_of_nonneg_left (ih h.succ s' (by simp [h]; omega)) (hPh.nonneg s s')
        _ = 2 * M * (∑ s' : S, P h s s' * fhIterValue kernel r π l h.succ s') +
              (∑ s' : S, P h s s') * M ^ 2 -
              ∑ s' : S, P h s s' * (fhIterValue kernel r π l h.succ s') ^ 2 := by
              simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                Finset.sum_mul, Finset.mul_sum]
              congr 2
              refine Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = 2 * M * (P h *ᵥ fhIterValue kernel r π l h.succ) s + M ^ 2 -
              ∑ s' : S, P h s s' * (fhIterValue kernel r π l h.succ s') ^ 2 := by
              rw [hPh.row_sum s, one_mul]; rfl
      have hV_le_M : fhIterValue kernel r π l h.castSucc s ≤ M := hV_le h.castSucc s
      have hr_nn : 0 ≤ fhIterReward kernel r π l h s := fhIterReward_nonneg kernel hr π l h s
      have hsq_id :
          ((P h *ᵥ fhIterValue kernel r π l h.succ) s) ^ 2 =
            (fhIterValue kernel r π l h.castSucc s) ^ 2 -
              2 * fhIterValue kernel r π l h.castSucc s * fhIterReward kernel r π l h s +
              (fhIterReward kernel r π l h s) ^ 2 := by
        have hsub : (P h *ᵥ fhIterValue kernel r π l h.succ) s =
            fhIterValue kernel r π l h.castSucc s - fhIterReward kernel r π l h s := by linarith
        rw [hsub]; ring
      nlinarith [sq_nonneg (fhIterReward kernel r π l h s),
        mul_le_mul_of_nonneg_right hV_le_M hr_nn]

private lemma fh_iterValue_succ_sq_le {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (r : Fin H → S × A → ℝ)
    (π : Fin H → S → A) (l : ℕ) :
    let P := fun h : Fin H ↦ stateMatrix (kernel h) (π h)
    let W := fhLinearEval P (fun h ↦ varVec (P h) (fhIterValue kernel r π l h.succ))
    ∀ i : Fin (H + 1), ∀ s : S,
      (fhIterValue kernel r π (l + 1) i s) ^ 2 ≤ ((H - i.1 : ℕ) : ℝ) * W i s := by
  intro P W i s
  induction rem : H - i.1 generalizing i s with
  | zero =>
      have hi : i = Fin.last H := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi; simp [fhIterValue, W]
  | succ k ih =>
      have hlt : i.1 < H := by omega
      let h : Fin H := ⟨i.1, hlt⟩
      have hi_eq : i = h.castSucc := Fin.ext rfl
      rw [hi_eq]
      have hPh := isStochasticMatrix_stateMatrix (kernel h) (π h)
      have hV_rec : fhIterValue kernel r π (l + 1) h.castSucc s =
          fhIterReward kernel r π (l + 1) h s +
            (P h *ᵥ fhIterValue kernel r π (l + 1) h.succ) s :=
        fhLinearEval_castSucc P (fhIterReward kernel r π (l + 1)) h s
      have hW_rec : W h.castSucc s =
          varVec (P h) (fhIterValue kernel r π l h.succ) s + (P h *ᵥ W h.succ) s :=
        fhLinearEval_castSucc P _ h s
      set a : ℝ := fhIterReward kernel r π (l + 1) h s
      set b : ℝ := (P h *ᵥ fhIterValue kernel r π (l + 1) h.succ) s
      set c : ℝ := (P h *ᵥ W h.succ) s
      have ha_sq : a ^ 2 = varVec (P h) (fhIterValue kernel r π l h.succ) s := by
        dsimp only [a]
        rw [fhIterReward_succ, Real.sq_sqrt (varVec_stateMatrix_nonneg (kernel h) (π h) _ s)]
      have hb_sq_le : b ^ 2 ≤ (k : ℝ) * c := by
        have hjensen :
            b ^ 2 ≤ ∑ s' : S, P h s s' * (fhIterValue kernel r π (l + 1) h.succ s') ^ 2 := by
          have hvar := varVec_stateMatrix_nonneg (kernel h) (π h)
            (fhIterValue kernel r π (l + 1) h.succ) s
          rw [varVec_apply] at hvar
          change (∑ s' : S, P h s s' * fhIterValue kernel r π (l + 1) h.succ s') ^ 2 ≤ _
          linarith
        have hsum_le :
            ∑ s' : S, P h s s' * (fhIterValue kernel r π (l + 1) h.succ s') ^ 2 ≤
              (k : ℝ) * c := calc
          ∑ s' : S, P h s s' * (fhIterValue kernel r π (l + 1) h.succ s') ^ 2
            ≤ ∑ s' : S, P h s s' * ((k : ℝ) * W h.succ s') :=
                Finset.sum_le_sum fun s' _ ↦
                  mul_le_mul_of_nonneg_left (ih h.succ s' (by simp [h]; omega)) (hPh.nonneg s s')
          _ = (k : ℝ) * ∑ s' : S, P h s s' * W h.succ s' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s' _ ↦ by ring
          _ = (k : ℝ) * c := rfl
        exact hjensen.trans hsum_le
      rw [hV_rec, hW_rec, ← ha_sq]
      rcases eq_or_ne k 0 with rfl | hk_ne
      · have hsucc_last : h.succ = Fin.last H := Fin.ext (by simp [h]; omega)
        have hb0 : b = 0 := by
          dsimp only [b]
          rw [hsucc_last]
          simp [fhIterValue, mulVec, dotProduct]
        have hc0 : c = 0 := by
          dsimp only [c]
          rw [hsucc_last]
          simp [W, mulVec, dotProduct]
        rw [hb0, hc0]; simp
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        have hmul : (k : ℝ) * (a + b) ^ 2 ≤ (k : ℝ) * (((k : ℝ) + 1) * (a ^ 2 + c)) := by
          nlinarith [sq_nonneg ((k : ℝ) * a - b), hb_sq_le]
        exact le_of_mul_le_mul_left hmul hk_pos

/-- **Lemma 12 (`arXiv:2005.12900v8`, `proof-auxiliary-finite.tex:9-18`)**:
for normalized rewards `0 ≤ r_h ≤ 1`, the finite-horizon auxiliary value vectors `V_h^{(l)}`
satisfy `‖V_h^{(l)}‖_∞ ≤ (√(3 H))^l H` for all `h ∈ Fin (H + 1)` and all `l ≥ 0`. -/
theorem lem_Vhl_inf_norm_UB_finite {S A : Type*} [Fintype S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) {r : Fin H → S × A → ℝ}
    (hr : ∀ h p, 0 ≤ r h p ∧ r h p ≤ 1) (π : Fin H → S → A) (l : ℕ) (i : Fin (H + 1)) :
    vecInfNorm (fhIterValue kernel r π l i) ≤ (Real.sqrt (3 * (H : ℝ))) ^ l * (H : ℝ) := by
  have hpoint : ∀ l' : ℕ, ∀ j : Fin (H + 1), ∀ s : S,
      fhIterValue kernel r π l' j s ≤ (Real.sqrt (3 * (H : ℝ))) ^ l' * (H : ℝ) := by
    intro l'
    induction l' with
    | zero =>
        intro j s
        have hle := fhLinearEval_le_of_le
          (fun h ↦ isStochasticMatrix_stateMatrix (kernel h) (π h))
          (fun h s' ↦ (hr h (s', π h s')).2) j s
        have hsub_le : ((H - j.1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H j.1
        rw [pow_zero, one_mul]
        dsimp only [fhIterValue, fhIterReward, policyReward]
        exact hle.trans (by linarith)
    | succ l' ih =>
        intro j s
        set M : ℝ := (Real.sqrt (3 * (H : ℝ))) ^ l' * (H : ℝ)
        have hM_nn : 0 ≤ M := by positivity
        have hW_le := fh_variance_energy_le kernel (fun h p ↦ (hr h p).1) π l' hM_nn ih j s
        have hW_3M2 :
            fhLinearEval (fun h ↦ stateMatrix (kernel h) (π h))
              (fun h ↦ varVec (stateMatrix (kernel h) (π h)) (fhIterValue kernel r π l' h.succ))
              j s ≤ 3 * M ^ 2 := by
          have hVj : fhIterValue kernel r π l' j s ≤ M := ih j s
          nlinarith [sq_nonneg (fhIterValue kernel r π l' j s)]
        have hsq := fh_iterValue_succ_sq_le kernel r π l' j s
        have hW_nn :
            0 ≤ fhLinearEval (fun h ↦ stateMatrix (kernel h) (π h))
              (fun h ↦ varVec (stateMatrix (kernel h) (π h)) (fhIterValue kernel r π l' h.succ))
              j s :=
          fhLinearEval_nonneg
            (fun h s' s'' ↦ (isStochasticMatrix_stateMatrix (kernel h) (π h)).nonneg s' s'')
            (fun h s' ↦ varVec_stateMatrix_nonneg (kernel h) (π h) _ s') j s
        have hsub_le : ((H - j.1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H j.1
        have hsq_bound :
            (fhIterValue kernel r π (l' + 1) j s) ^ 2 ≤ (Real.sqrt (3 * (H : ℝ)) * M) ^ 2 := calc
          (fhIterValue kernel r π (l' + 1) j s) ^ 2
            ≤ ((H - j.1 : ℕ) : ℝ) *
                fhLinearEval (fun h ↦ stateMatrix (kernel h) (π h))
                  (fun h ↦ varVec (stateMatrix (kernel h) (π h)) (fhIterValue kernel r π l' h.succ))
                  j s := hsq
          _ ≤ (H : ℝ) * (3 * M ^ 2) := mul_le_mul hsub_le hW_3M2 hW_nn (by positivity)
          _ = (3 * (H : ℝ)) * M ^ 2 := by ring
          _ = (Real.sqrt (3 * (H : ℝ))) ^ 2 * M ^ 2 := by rw [Real.sq_sqrt (by positivity)]
          _ = (Real.sqrt (3 * (H : ℝ)) * M) ^ 2 := by ring
        have hV_nn : 0 ≤ fhIterValue kernel r π (l' + 1) j s :=
          fhIterValue_nonneg kernel (fun h p ↦ (hr h p).1) π (l' + 1) j s
        have hle_mul : fhIterValue kernel r π (l' + 1) j s ≤ Real.sqrt (3 * (H : ℝ)) * M := by
          nlinarith [hsq_bound, show 0 ≤ Real.sqrt (3 * (H : ℝ)) * M by positivity]
        calc
          fhIterValue kernel r π (l' + 1) j s
            ≤ Real.sqrt (3 * (H : ℝ)) * ((Real.sqrt (3 * (H : ℝ))) ^ l' * (H : ℝ)) := hle_mul
          _ = (Real.sqrt (3 * (H : ℝ))) ^ (l' + 1) * (H : ℝ) := by rw [pow_succ']; ring
  rcases isEmpty_or_nonempty S with hEmpty | hNe
  · have h0 : vecInfNorm (fhIterValue kernel r π l i) = 0 := Real.iSup_of_isEmpty _
    rw [h0]; positivity
  · refine vecInfNorm_le fun s ↦ ?_
    rw [abs_of_nonneg (fhIterValue_nonneg kernel (fun h p ↦ (hr h p).1) π l i s)]
    exact hpoint l i s

end FiniteHorizonIteratesAndLemma12

section DependentPolicyErrorFinite

private lemma fh_iterValue_diff_step {S A : Type*} [Fintype S] {H : ℕ}
    (kernel kernelHat : Fin H → S × A → PMF S) {r : Fin H → S × A → ℝ}
    (hr : ∀ h p, 0 ≤ r h p) (π : Fin H → S → A) (l : ℕ) {β₁ N M : ℝ}
    (hβ₁ : 0 < β₁) (hN : 0 < N) (hM : 0 ≤ M)
    (hM_ge : ∀ i : Fin (H + 1), vecInfNorm (fhIterValue kernel r π l i) ≤ M)
    (hbern : ∀ h : Fin H, h.1 + 1 < H → ∀ s : S,
      |((stateMatrix (kernelHat h) (π h) - stateMatrix (kernel h) (π h)) *ᵥ
        fhIterValue kernel r π l h.succ) s| ≤
        Real.sqrt (β₁ / N) * Real.sqrt (varVec (stateMatrix (kernel h) (π h))
          (fhIterValue kernel r π l h.succ) s) +
        β₁ * vecInfNorm (fhIterValue kernel r π l h.succ) / N) :
    ∀ i : Fin (H + 1), ∀ s : S,
      |fhIterValueHat kernel kernelHat r π l i s - fhIterValue kernel r π l i s| ≤
        Real.sqrt (β₁ / N) * fhIterValueHat kernel kernelHat r π (l + 1) i s +
          ((H - i.1 : ℕ) : ℝ) * (β₁ * M / N) := by
  intro i s
  induction rem : H - i.1 generalizing i s with
  | zero =>
      have hi : i = Fin.last H := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi; simp [fhIterValueHat, fhIterValue]
  | succ k ih =>
      have hlt : i.1 < H := by omega
      let h : Fin H := ⟨i.1, hlt⟩
      have hi_eq : i = h.castSucc := Fin.ext rfl
      rw [hi_eq]
      rcases eq_or_ne k 0 with rfl | hk_ne
      · have hsucc_last : h.succ = Fin.last H := Fin.ext (by simp [h]; omega)
        have hdiff0 : fhIterValueHat kernel kernelHat r π l h.castSucc s -
            fhIterValue kernel r π l h.castSucc s = 0 := by
          rw [fhIterValueHat, fhLinearEval_castSucc, fhIterValue, fhLinearEval_castSucc,
            ← fhIterValueHat, ← fhIterValue, hsucc_last]
          simp [fhIterValueHat, fhIterValue, mulVec, dotProduct]
        rw [hdiff0, abs_zero]
        have hVhat_nn := fhIterValueHat_nonneg kernel kernelHat hr π (l + 1) h.castSucc s
        positivity
      · have hlt1 : h.1 + 1 < H := by simp only [h]; omega
        have hPhHat := isStochasticMatrix_stateMatrix (kernelHat h) (π h)
        have hdecomp :
            fhIterValueHat kernel kernelHat r π l h.castSucc s -
              fhIterValue kernel r π l h.castSucc s =
              (stateMatrix (kernelHat h) (π h) *ᵥ
                (fhIterValueHat kernel kernelHat r π l h.succ -
                  fhIterValue kernel r π l h.succ)) s +
              ((stateMatrix (kernelHat h) (π h) - stateMatrix (kernel h) (π h)) *ᵥ
                fhIterValue kernel r π l h.succ) s := by
          rw [fhIterValueHat, fhLinearEval_castSucc, fhIterValue, fhLinearEval_castSucc,
            ← fhIterValueHat, ← fhIterValue, mulVec_sub, sub_mulVec, Pi.sub_apply, Pi.sub_apply]
          ring
        have h1 :
            |(stateMatrix (kernelHat h) (π h) *ᵥ
                (fhIterValueHat kernel kernelHat r π l h.succ -
                  fhIterValue kernel r π l h.succ)) s| ≤
              Real.sqrt (β₁ / N) *
                (stateMatrix (kernelHat h) (π h) *ᵥ
                  fhIterValueHat kernel kernelHat r π (l + 1) h.succ) s +
              (k : ℝ) * (β₁ * M / N) := calc
          |∑ s' : S, stateMatrix (kernelHat h) (π h) s s' *
              (fhIterValueHat kernel kernelHat r π l h.succ s' -
                fhIterValue kernel r π l h.succ s')|
            ≤ ∑ s' : S, |stateMatrix (kernelHat h) (π h) s s' *
                (fhIterValueHat kernel kernelHat r π l h.succ s' -
                  fhIterValue kernel r π l h.succ s')| := abs_sum_le_sum_abs _ _
          _ = ∑ s' : S, stateMatrix (kernelHat h) (π h) s s' *
                |fhIterValueHat kernel kernelHat r π l h.succ s' -
                  fhIterValue kernel r π l h.succ s'| := by
                refine Finset.sum_congr rfl fun s' _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (hPhHat.nonneg s s')]
          _ ≤ ∑ s' : S, stateMatrix (kernelHat h) (π h) s s' *
                (Real.sqrt (β₁ / N) * fhIterValueHat kernel kernelHat r π (l + 1) h.succ s' +
                  (k : ℝ) * (β₁ * M / N)) :=
                Finset.sum_le_sum fun s' _ ↦
                  mul_le_mul_of_nonneg_left (ih h.succ s' (by simp [h]; omega)) (hPhHat.nonneg s s')
          _ = Real.sqrt (β₁ / N) *
                (∑ s' : S, stateMatrix (kernelHat h) (π h) s s' *
                  fhIterValueHat kernel kernelHat r π (l + 1) h.succ s') +
                (∑ s' : S, stateMatrix (kernelHat h) (π h) s s') * ((k : ℝ) * (β₁ * M / N)) := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun s' _ ↦ by ring
          _ = Real.sqrt (β₁ / N) *
                (stateMatrix (kernelHat h) (π h) *ᵥ
                  fhIterValueHat kernel kernelHat r π (l + 1) h.succ) s +
                (k : ℝ) * (β₁ * M / N) := by
                rw [hPhHat.row_sum s, one_mul]; rfl
        have h2 := hbern h hlt1 s
        have hV_M : β₁ * vecInfNorm (fhIterValue kernel r π l h.succ) / N ≤ β₁ * M / N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM_ge h.succ) hβ₁.le) hN.le
        have hrec_next : fhIterValueHat kernel kernelHat r π (l + 1) h.castSucc s =
            fhIterReward kernel r π (l + 1) h s +
              (stateMatrix (kernelHat h) (π h) *ᵥ
                fhIterValueHat kernel kernelHat r π (l + 1) h.succ) s :=
          fhLinearEval_castSucc _ _ h s
        rw [hdecomp]
        have habs_add := abs_add_le
          ((stateMatrix (kernelHat h) (π h) *ᵥ
            (fhIterValueHat kernel kernelHat r π l h.succ -
              fhIterValue kernel r π l h.succ)) s)
          (((stateMatrix (kernelHat h) (π h) - stateMatrix (kernel h) (π h)) *ᵥ
            fhIterValue kernel r π l h.succ) s)
        have hrew_eq : Real.sqrt (varVec (stateMatrix (kernel h) (π h))
            (fhIterValue kernel r π l h.succ) s) = fhIterReward kernel r π (l + 1) h s := rfl
        rw [hrew_eq] at h2
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast, hrec_next, mul_add]
        linarith

private lemma fh_geom_sum_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 2 := by
  have hhalf : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc
    ∑ i ∈ Finset.range n, q ^ i
      ≤ ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hq0 hq1 i
    _ = 2 - 2 * (1 / 2 : ℝ) ^ n := hhalf n
    _ ≤ 2 := by linarith [show 0 ≤ 2 * (1 / 2 : ℝ) ^ n by positivity]

/-- **Lemma 9 (`arXiv:2005.12900v8`, `analysis_finite.tex:89-106`)**:
for a time-inhomogeneous finite-horizon MDP with normalized rewards `0 ≤ r_h ≤ 1`, horizon
`H ≥ 1`, and `N ≥ 12 H β₁` (`β₁ > 0`), if the Bernstein condition holds for all
`0 ≤ l ≤ ⌊log₂ H⌋₊` and `1 ≤ h ≤ H - 1`, then
`‖V̂_h^{(0)} - V_h^{(0)}‖_∞ ≤ 6 H √(3 β₁ H / N)` for every step `h ∈ Fin H`. -/
theorem lemma_dependent_policy_error_finite {S A : Type*} [Fintype S] {H : ℕ}
    (kernel kernelHat : Fin H → S × A → PMF S) {r : Fin H → S × A → ℝ}
    (hr : ∀ h p, 0 ≤ r h p ∧ r h p ≤ 1) (π : Fin H → S → A)
    {β₁ N : ℝ} (hβ₁ : 0 < β₁) (hN : 12 * (H : ℝ) * β₁ ≤ N)
    (hbern : ∀ l ≤ fhLogCutoff H, ∀ h : Fin H, h.1 + 1 < H → ∀ s : S,
      |((stateMatrix (kernelHat h) (π h) - stateMatrix (kernel h) (π h)) *ᵥ
        fhIterValue kernel r π l h.succ) s| ≤
        Real.sqrt (β₁ / N) * Real.sqrt (varVec (stateMatrix (kernel h) (π h))
          (fhIterValue kernel r π l h.succ) s) +
        β₁ * vecInfNorm (fhIterValue kernel r π l h.succ) / N)
    (i : Fin (H + 1)) :
    vecInfNorm (fhIterValueHat kernel kernelHat r π 0 i - fhIterValue kernel r π 0 i) ≤
      6 * (H : ℝ) * Real.sqrt (3 * β₁ * (H : ℝ) / N) := by
  rcases isEmpty_or_nonempty S with hEmpty | hNe
  · have h0 :
        vecInfNorm (fhIterValueHat kernel kernelHat r π 0 i - fhIterValue kernel r π 0 i) = 0 :=
      Real.iSup_of_isEmpty _
    rw [h0]; positivity
  by_cases hH2 : H < 2
  · have hdiff0 : fhIterValueHat kernel kernelHat r π 0 i = fhIterValue kernel r π 0 i := by
      ext s
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.2) with hiH | hi_lt
      · have hi : i = Fin.last H := Fin.ext hiH
        subst hi; simp [fhIterValueHat, fhIterValue]
      · have hH1 : H = 1 := by omega
        have hi0 : i.1 = 0 := by omega
        let h0 : Fin H := ⟨0, by omega⟩
        have hi_eq : i = h0.castSucc := Fin.ext hi0
        have hsucc_last : h0.succ = Fin.last H := Fin.ext (by simp [h0]; omega)
        rw [hi_eq, fhIterValueHat, fhLinearEval_castSucc, fhIterValue, fhLinearEval_castSucc,
          ← fhIterValueHat, ← fhIterValue, hsucc_last]
        simp [fhIterValueHat, fhIterValue, mulVec, dotProduct]
    rw [hdiff0, sub_self]
    have h0 : vecInfNorm (0 : S → ℝ) = 0 := by
      refine le_antisymm (vecInfNorm_le fun _ ↦ by simp) (vecInfNorm_nonneg _)
    rw [h0]; positivity
  push Not at hH2
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  let m : ℕ := fhLogCutoff H
  let a : ℝ := Real.sqrt (β₁ / N)
  let x : ℝ := Real.sqrt (3 * β₁ * (H : ℝ) / N)
  let M : ℕ → ℝ := fun l ↦ (Real.sqrt (3 * (H : ℝ))) ^ l * (H : ℝ)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
  have hM_nn : ∀ l, 0 ≤ M l := fun l ↦ by dsimp only [M]; positivity
  have hM_ge : ∀ l j, vecInfNorm (fhIterValue kernel r π l j) ≤ M l :=
    fun l j ↦ lem_Vhl_inf_norm_UB_finite kernel hr π l j
  have hx_le_half : x ≤ 1 / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hN_pos]
    linarith
  have ha_mul_sqrt : a * Real.sqrt (3 * (H : ℝ)) = x := by
    dsimp only [a, x]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hstep_norm : ∀ l ≤ m,
      vecInfNorm (fhIterValueHat kernel kernelHat r π l i - fhIterValue kernel r π l i) ≤
        a * vecInfNorm (fhIterValueHat kernel kernelHat r π (l + 1) i -
          fhIterValue kernel r π (l + 1) i) +
        a * M (l + 1) + (H : ℝ) * (β₁ * M l / N) := by
    intro l hl
    have hpt := fh_iterValue_diff_step kernel kernelHat (fun h p ↦ (hr h p).1) π l hβ₁ hN_pos
      (hM_nn l) (hM_ge l) (hbern l hl) i
    refine vecInfNorm_le fun s ↦ ?_
    have h1 := hpt s
    have hsub_le : ((H - i.1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H i.1
    have h2 : fhIterValueHat kernel kernelHat r π (l + 1) i s ≤
        vecInfNorm (fhIterValueHat kernel kernelHat r π (l + 1) i -
          fhIterValue kernel r π (l + 1) i) + M (l + 1) := by
      have hdiff := (abs_le.mp (abs_apply_le_vecInfNorm
        (fhIterValueHat kernel kernelHat r π (l + 1) i - fhIterValue kernel r π (l + 1) i) s)).2
      have hV := (abs_le.mp ((abs_apply_le_vecInfNorm (fhIterValue kernel r π (l + 1) i) s).trans
        (hM_ge (l + 1) i))).2
      have hsub_eq : (fhIterValueHat kernel kernelHat r π (l + 1) i -
          fhIterValue kernel r π (l + 1) i) s =
          fhIterValueHat kernel kernelHat r π (l + 1) i s -
            fhIterValue kernel r π (l + 1) i s := rfl
      rw [hsub_eq] at hdiff
      linarith
    have hmul1 : a * fhIterValueHat kernel kernelHat r π (l + 1) i s ≤
        a * vecInfNorm (fhIterValueHat kernel kernelHat r π (l + 1) i -
          fhIterValue kernel r π (l + 1) i) + a * M (l + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 ha_nn]
    have hmul2 : ((H - i.1 : ℕ) : ℝ) * (β₁ * M l / N) ≤ (H : ℝ) * (β₁ * M l / N) :=
      mul_le_mul_of_nonneg_right hsub_le (by positivity)
    rw [Pi.sub_apply]
    dsimp only [a] at hmul1 ⊢
    linarith
  have hiter_rec : ∀ k ≤ m,
      vecInfNorm (fhIterValueHat kernel kernelHat r π 0 i - fhIterValue kernel r π 0 i) ≤
        a ^ k * vecInfNorm (fhIterValueHat kernel kernelHat r π k i - fhIterValue kernel r π k i) +
        ∑ l ∈ Finset.range k, a ^ l * (a * M (l + 1) + (H : ℝ) * (β₁ * M l / N)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hk)
        have hst := hstep_norm k (Nat.le_of_succ_le hk)
        have hmul := mul_le_mul_of_nonneg_left hst (pow_nonneg ha_nn k)
        rw [Finset.sum_range_succ, pow_succ]
        linarith
  have hbase_m :
      vecInfNorm (fhIterValueHat kernel kernelHat r π m i - fhIterValue kernel r π m i) ≤
        (H : ℝ) * (a + β₁ / N) * M m := by
    have hVhat_m1 : ∀ s : S, fhIterValueHat kernel kernelHat r π (m + 1) i s ≤ (H : ℝ) * M m := by
      intro s
      have hr_le : ∀ h : Fin H, ∀ s' : S, fhIterReward kernel r π (m + 1) h s' ≤ M m :=
        fun h s' ↦ by
        rw [fhIterReward_succ]
        exact (sqrt_varVec_le_vecInfNorm (kernel h) (π h) _ s').trans (hM_ge m h.succ)
      have hle := fhLinearEval_le_of_le
        (fun h ↦ isStochasticMatrix_stateMatrix (kernelHat h) (π h)) hr_le i s
      have hsub_le : ((H - i.1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H i.1
      exact hle.trans (mul_le_mul_of_nonneg_right hsub_le (hM_nn m))
    have hpt := fh_iterValue_diff_step kernel kernelHat (fun h p ↦ (hr h p).1) π m hβ₁ hN_pos
      (hM_nn m) (hM_ge m) (hbern m le_rfl) i
    refine vecInfNorm_le fun s ↦ ?_
    have h1 := hpt s
    have hsub_le : ((H - i.1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H i.1
    have h2 : a * fhIterValueHat kernel kernelHat r π (m + 1) i s ≤ a * ((H : ℝ) * M m) :=
      mul_le_mul_of_nonneg_left (hVhat_m1 s) ha_nn
    have h3 : ((H - i.1 : ℕ) : ℝ) * (β₁ * M m / N) ≤ (H : ℝ) * (β₁ * M m / N) :=
      mul_le_mul_of_nonneg_right hsub_le (by positivity)
    rw [Pi.sub_apply]
    dsimp only [a] at h2 ⊢
    linarith [show Real.sqrt (β₁ / N) * ((H : ℝ) * M m) + (H : ℝ) * (β₁ * M m / N) =
      (H : ℝ) * (Real.sqrt (β₁ / N) + β₁ / N) * M m by ring]
  have hpow_id : ∀ l : ℕ, a ^ l * M l = (H : ℝ) * x ^ l := fun l ↦ by
    dsimp only [M]
    rw [← mul_assoc, ← mul_pow, ha_mul_sqrt, mul_comm]
  have hpow_id_succ : ∀ l : ℕ, a ^ l * (a * M (l + 1)) = (H : ℝ) * x * x ^ l := fun l ↦ by
    have h1 : a ^ l * (a * M (l + 1)) = a ^ (l + 1) * M (l + 1) := by rw [pow_succ']; ring
    rw [h1, hpow_id (l + 1), pow_succ']; ring
  have hterm_m :
      a ^ m * vecInfNorm (fhIterValueHat kernel kernelHat r π m i - fhIterValue kernel r π m i) ≤
        2 * (H : ℝ) * (a + β₁ / N) := by
    have hxm : x ^ m ≤ 2 / (H : ℝ) := by
      have h1 : x ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ hx_nn hx_le_half m
      have h2 : (1 / 2 : ℝ) ^ m ≤ 2 / (H : ℝ) := by
        rw [_root_.one_div_pow, div_le_div_iff₀ (by positivity) hH_pos, one_mul]
        have hlt := lt_two_pow_fhLogCutoff_succ (by omega : 1 ≤ H)
        have hpow_succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
        linarith
      exact h1.trans h2
    calc
      a ^ m * vecInfNorm (fhIterValueHat kernel kernelHat r π m i - fhIterValue kernel r π m i)
        ≤ a ^ m * ((H : ℝ) * (a + β₁ / N) * M m) :=
            mul_le_mul_of_nonneg_left hbase_m (pow_nonneg ha_nn m)
      _ = (H : ℝ) * (a + β₁ / N) * (a ^ m * M m) := by ring
      _ = (H : ℝ) * (a + β₁ / N) * ((H : ℝ) * x ^ m) := by rw [hpow_id m]
      _ ≤ (H : ℝ) * (a + β₁ / N) * ((H : ℝ) * (2 / (H : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxm hH_pos.le) (by positivity)
      _ = 2 * (H : ℝ) * (a + β₁ / N) := by field_simp [hH_pos.ne']
  have hsum_le :
      ∑ l ∈ Finset.range m, a ^ l * (a * M (l + 1) + (H : ℝ) * (β₁ * M l / N)) ≤
        2 * ((H : ℝ) * x + (H : ℝ) ^ 2 * (β₁ / N)) := by
    have heq :
        ∑ l ∈ Finset.range m, a ^ l * (a * M (l + 1) + (H : ℝ) * (β₁ * M l / N)) =
          ((H : ℝ) * x + (H : ℝ) ^ 2 * (β₁ / N)) * ∑ l ∈ Finset.range m, x ^ l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_add, hpow_id_succ l]
      have h2 : a ^ l * ((H : ℝ) * (β₁ * M l / N)) = (H : ℝ) * (β₁ / N) * (a ^ l * M l) := by ring
      rw [h2, hpow_id l]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (fh_geom_sum_le_two hx_nn hx_le_half m)
      (by positivity)).trans_eq (mul_comm _ _)
  have hcombine := (hiter_rec m le_rfl).trans (add_le_add hterm_m hsum_le)
  have ha_le_x : a ≤ x := by
    dsimp only [a, x]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hN_pos.le)
    nlinarith
  have hβN_eq : β₁ / N = x ^ 2 / (3 * (H : ℝ)) := by
    dsimp only [x]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hH_pos.ne', hN_pos.ne']
  have hH2βN : (H : ℝ) ^ 2 * (β₁ / N) ≤ (H : ℝ) * x / 6 := by
    rw [hβN_eq]
    have hsimp : (H : ℝ) ^ 2 * (x ^ 2 / (3 * (H : ℝ))) = (H : ℝ) * x ^ 2 / 3 := by
      field_simp [hH_pos.ne']
    rw [hsimp]
    nlinarith [mul_nonneg hH_pos.le hx_nn]
  have hHβN : (H : ℝ) * (β₁ / N) ≤ (H : ℝ) * x / 6 := by
    have h1 : (H : ℝ) * (β₁ / N) ≤ (H : ℝ) ^ 2 * (β₁ / N) := by
      have hH_sq : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hH_sq (by positivity)
    exact h1.trans hH2βN
  have h2Ha : 2 * (H : ℝ) * a ≤ 2 * (H : ℝ) * x :=
    mul_le_mul_of_nonneg_left ha_le_x (by positivity)
  have hHx_nn : 0 ≤ (H : ℝ) * x := mul_nonneg hH_pos.le hx_nn
  change vecInfNorm (fhIterValueHat kernel kernelHat r π 0 i - fhIterValue kernel r π 0 i) ≤
    6 * (H : ℝ) * x
  linarith [show 2 * (H : ℝ) * (a + β₁ / N) = 2 * (H : ℝ) * a + 2 * ((H : ℝ) * (β₁ / N)) by ring]

end DependentPolicyErrorFinite

section FiniteHorizonSampleComplexity

/-- Sample space for `N` independent generative-model draws per triple `(h, s, a)`. -/
abbrev FHGenSample (S A : Type*) (H N : ℕ) := Fin H → GenSample S A N

/-- Product probability measure over `H` independent finite-horizon layers. -/
def fhGenModelMeasure {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S] {H : ℕ}
    (kernel : Fin H → S × A → PMF S) (N : ℕ) :
    Measure (FHGenSample S A H N) :=
  Measure.pi fun h : Fin H ↦ genModelMeasure (kernel h) N

lemma isProbabilityMeasure_fhGenModelMeasure {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] {H : ℕ} (kernel : Fin H → S × A → PMF S) (N : ℕ) :
    IsProbabilityMeasure (fhGenModelMeasure kernel N) := by
  have _ : ∀ h : Fin H, IsProbabilityMeasure (genModelMeasure (kernel h) N) :=
    fun h ↦ isProbabilityMeasure_genModelMeasure (kernel h) N
  dsimp only [fhGenModelMeasure]
  infer_instance

/-- Empirical time-inhomogeneous transition kernel `{P̂_h}_{h=1}^H` (`models.tex:135`). -/
def fhEmpKernel {S A : Type*} [Fintype S] [DecidableEq S] {H N : ℕ} (hN : 0 < N)
    (ω : FHGenSample S A H N) : Fin H → S × A → PMF S :=
  fun h ↦ empKernel hN (ω h)

private def recombineFHSample {S A : Type*} {H N : ℕ} (h₀ : Fin H)
    (step : GenSample S A N) (rest : {j : Fin H // j ≠ h₀} → GenSample S A N) :
    FHGenSample S A H N :=
  fun j ↦ if hj : j = h₀ then step else rest ⟨j, hj⟩

private lemma measurePreserving_fh_split {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] {H : ℕ} (kernel : Fin H → S × A → PMF S) (N : ℕ) (h₀ : Fin H) :
    MeasurePreserving
      (fun (z : ({j : Fin H // j ≠ h₀} → GenSample S A N) × GenSample S A N) ↦
        recombineFHSample h₀ z.2 z.1)
      ((Measure.pi fun j : {j : Fin H // j ≠ h₀} ↦ genModelMeasure (kernel j.1) N).prod
        (genModelMeasure (kernel h₀) N))
      (fhGenModelMeasure kernel N) := by
  have _ : ∀ h : Fin H, IsProbabilityMeasure (genModelMeasure (kernel h) N) :=
    fun h ↦ isProbabilityMeasure_genModelMeasure (kernel h) N
  let f : ({j : Fin H // j ≠ h₀} → GenSample S A N) × GenSample S A N → FHGenSample S A H N :=
    fun z ↦ recombineFHSample h₀ z.2 z.1
  have hf : Measurable f := by
    rw [measurable_pi_iff]
    intro j
    by_cases hj : j = h₀
    · simp only [f, recombineFHSample, hj, ↓reduceDIte]
      exact measurable_snd
    · simp only [f, recombineFHSample, hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : {j : Fin H // j ≠ h₀})).comp measurable_fst
  refine ⟨hf, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : f ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun j : {j : Fin H // j ≠ h₀} ↦ s j.1) ×ˢ s h₀ := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_prod, true_implies, f,
      recombineFHSample]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, ?_⟩
      · have hj := h j.1; simpa [j.2] using hj
      · have hh := h h₀; simpa using hh
    · rintro ⟨hx, hy⟩ j
      by_cases hj : j = h₀
      · subst hj; simpa using hy
      · simpa [hj] using hx ⟨j, hj⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  have hfin : ∏ j : Fin H, genModelMeasure (kernel j) N (s j) =
      genModelMeasure (kernel h₀) N (s h₀) *
        ∏ j : {j : Fin H // j ≠ h₀}, genModelMeasure (kernel j.1) N (s j.1) :=
    Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ genModelMeasure (kernel j) N (s j)) h₀
  rw [hfin]; ring

private lemma fhGenModelMeasure_real_le_of_step_slice_le {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] {H : ℕ} (kernel : Fin H → S × A → PMF S) (N : ℕ) (h₀ : Fin H)
    {E : Set (FHGenSample S A H N)} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ rest : {j : Fin H // j ≠ h₀} → GenSample S A N,
      (genModelMeasure (kernel h₀) N).real
        {step : GenSample S A N | recombineFHSample h₀ step rest ∈ E} ≤ c) :
    (fhGenModelMeasure kernel N).real E ≤ c := by
  have _ : ∀ h : Fin H, IsProbabilityMeasure (genModelMeasure (kernel h) N) :=
    fun h ↦ isProbabilityMeasure_genModelMeasure (kernel h) N
  let μrest : Measure ({j : Fin H // j ≠ h₀} → GenSample S A N) :=
    Measure.pi fun j : {j : Fin H // j ≠ h₀} ↦ genModelMeasure (kernel j.1) N
  have _ : IsProbabilityMeasure μrest := by dsimp only [μrest]; infer_instance
  have hmp := measurePreserving_fh_split kernel N h₀
  rw [measureReal_def, ← hmp.map_eq, Measure.map_apply hmp.measurable hE, ← measureReal_def]
  exact measureReal_prod_le_of_forall_slice_le μrest (genModelMeasure (kernel h₀) N)
    (hE.preimage hmp.measurable) hc fun rest ↦ hslice rest

private lemma measureReal_biUnion_finset_le_fh {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

private lemma fh_bernstein_union_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {H N : ℕ} (hH : 2 ≤ H) (hN : 0 < N)
    (kernel : Fin H → S × A → PMF S) {r : Fin H → S × A → ℝ}
    (hr : ∀ h p, 0 ≤ r h p) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (pol : FHGenSample S A H N → Fin H → S → A)
    (hindep : ∀ (h₀ : Fin H) (ω₁ ω₂ : FHGenSample S A H N),
      (∀ j : Fin H, h₀.1 < j.1 → ω₁ j = ω₂ j) →
      ∀ l : ℕ, fhIterValue kernel r (pol ω₁) l h₀.succ =
        fhIterValue kernel r (pol ω₂) l h₀.succ) :
    let m : ℕ := fhLogCutoff H
    let K : ℝ := ((m : ℝ) + 1) * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)
    let β₁ : ℝ := 2 * Real.log (2 * K / δ)
    (fhGenModelMeasure kernel N).real
      {ω : FHGenSample S A H N |
        ¬ ∀ l ≤ m, ∀ h : Fin H, h.1 + 1 < H → ∀ s : S,
          |((stateMatrix (fhEmpKernel hN ω h) (pol ω h) - stateMatrix (kernel h) (pol ω h)) *ᵥ
            fhIterValue kernel r (pol ω) l h.succ) s| ≤
          Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (stateMatrix (kernel h) (pol ω h))
            (fhIterValue kernel r (pol ω) l h.succ) s) +
          β₁ * vecInfNorm (fhIterValue kernel r (pol ω) l h.succ) / (N : ℝ)} ≤ δ := by
  classical
  intro m K β₁
  have _ : IsProbabilityMeasure (fhGenModelMeasure kernel N) :=
    isProbabilityMeasure_fhGenModelMeasure kernel N
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hK_ge1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have h2 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have h3 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have h4 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  let t : ℝ := Real.log (2 * K / δ)
  have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hβ_eq : β₁ = 2 * t := rfl
  let Bad : ℕ × Fin H × (S × A) → Set (FHGenSample S A H N) := fun ⟨l, h₀, p⟩ ↦
    {ω : FHGenSample S A H N |
      let V := fhIterValue kernel r (pol ω) l h₀.succ
      Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix (kernel h₀)) V p) +
        β₁ * vecInfNorm V / (N : ℝ) <
      |∑ s' : S, ((empKernel hN (ω h₀) p s').toReal - (kernel h₀ p s').toReal) * V s'|}
  have hBad_le : ∀ l : ℕ, ∀ h₀ : Fin H, ∀ p : S × A,
      (fhGenModelMeasure kernel N).real (Bad (l, h₀, p)) ≤ δ / K := by
    intro l h₀ p
    refine fhGenModelMeasure_real_le_of_step_slice_le kernel N h₀ MeasurableSet.of_discrete
      (by positivity) fun rest ↦ ?_
    let s_arb : S := Classical.arbitrary S
    let ω₀ : FHGenSample S A H N := recombineFHSample h₀ (fun _ _ ↦ s_arb) rest
    let V₀ : S → ℝ := fhIterValue kernel r (pol ω₀) l h₀.succ
    have hV_const : ∀ step : GenSample S A N,
        fhIterValue kernel r (pol (recombineFHSample h₀ step rest)) l h₀.succ = V₀ := by
      intro step
      refine hindep h₀ _ ω₀ (fun j hj ↦ ?_) l
      have hne : j ≠ h₀ := fun heq ↦ by subst heq; omega
      simp [ω₀, recombineFHSample, hne]
    have hslice_sub :
        {step : GenSample S A N | recombineFHSample h₀ step rest ∈ Bad (l, h₀, p)} ⊆
          {step : GenSample S A N |
            Real.sqrt (2 * pmfVar (kernel h₀ p) V₀ * t / (N : ℝ)) +
              vecInfNorm V₀ * t / (N : ℝ) <
            |∑ s' : S, (empiricalProb (fun (i : Fin N) (w : GenSample S A N) ↦ w p i) step s' -
              (kernel h₀ p s').toReal) * V₀ s'|} := by
      intro step hstep
      simp only [Set.mem_ofPred_eq, Bad, hV_const step] at hstep ⊢
      have hemp : ∀ s' : S,
          (empKernel hN (recombineFHSample h₀ step rest h₀) p s').toReal =
            empiricalProb (fun (i : Fin N) (w : GenSample S A N) ↦ w p i) step s' := fun s' ↦ by
        simp [recombineFHSample, empKernel_toReal, empiricalProb_apply]
      simp_rw [hemp] at hstep
      have hsqrt : Real.sqrt (2 * pmfVar (kernel h₀ p) V₀ * t / (N : ℝ)) =
          Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix (kernel h₀)) V₀ p) := by
        rw [← varVec_eq_pmfVar (kernel h₀) V₀ p, hβ_eq]
        have hrew : 2 * varVec (kernelMatrix (kernel h₀)) V₀ p * t / (N : ℝ) =
            (2 * t / (N : ℝ)) * varVec (kernelMatrix (kernel h₀)) V₀ p := by ring
        rw [hrew, Real.sqrt_mul (by positivity)]
      have hlin : vecInfNorm V₀ * t / (N : ℝ) ≤ β₁ * vecInfNorm V₀ / (N : ℝ) := by
        rw [hβ_eq, div_le_div_iff_of_pos_right hN_real]
        nlinarith [vecInfNorm_nonneg V₀, ht_nn]
      linarith
    have _ : IsProbabilityMeasure (genModelMeasure (kernel h₀) N) :=
      isProbabilityMeasure_genModelMeasure (kernel h₀) N
    have hbern := measureReal_abs_empiricalExpect_sub_gt_le_of_nonneg
      (α := S) hN (kernel h₀ p) (iIndepFun_genModelMeasure_row (kernel h₀) N p)
      (fun i ↦ (measurable_pi_apply i).comp (measurable_pi_apply p))
      (fun i ↦ genModelMeasure_eval_law (kernel h₀) N p i)
      (vecInfNorm_nonneg V₀)
      (fun s' ↦ fhIterValue_nonneg kernel hr (pol ω₀) l h₀.succ s')
      (fun s' ↦ (le_abs_self (V₀ s')).trans (abs_apply_le_vecInfNorm V₀ s'))
      ht_nn
    have hexp : 2 * Real.exp (-t) = δ / K := by
      rw [show -t = -Real.log (2 * K / δ) from rfl, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hK_pos.ne', hδ.ne']
    exact (measureReal_mono hslice_sub (measure_ne_top _ _)).trans (hbern.trans_eq hexp)
  let idx : Finset (ℕ × Fin H × (S × A)) :=
    Finset.range (m + 1) ×ˢ ((Finset.univ : Finset (Fin H)) ×ˢ (Finset.univ : Finset (S × A)))
  have hsub :
      {ω : FHGenSample S A H N |
        ¬ ∀ l ≤ m, ∀ h : Fin H, h.1 + 1 < H → ∀ s : S,
          |((stateMatrix (fhEmpKernel hN ω h) (pol ω h) - stateMatrix (kernel h) (pol ω h)) *ᵥ
            fhIterValue kernel r (pol ω) l h.succ) s| ≤
          Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (stateMatrix (kernel h) (pol ω h))
            (fhIterValue kernel r (pol ω) l h.succ) s) +
          β₁ * vecInfNorm (fhIterValue kernel r (pol ω) l h.succ) / (N : ℝ)} ⊆
      ⋃ x ∈ idx, Bad x := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
    rcases hω with ⟨l, hl, h₀, _, s, hlt⟩
    refine Set.mem_iUnion₂.mpr ⟨(l, h₀, (s, pol ω h₀ s)), ?_, ?_⟩
    · simp only [idx, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      exact Nat.lt_succ_of_le hl
    · simp only [Bad, Set.mem_ofPred_eq]
      have hrow :
          ((stateMatrix (fhEmpKernel hN ω h₀) (pol ω h₀) - stateMatrix (kernel h₀) (pol ω h₀)) *ᵥ
            fhIterValue kernel r (pol ω) l h₀.succ) s =
            ∑ s' : S, ((empKernel hN (ω h₀) (s, pol ω h₀ s) s').toReal -
              (kernel h₀ (s, pol ω h₀ s) s').toReal) *
              fhIterValue kernel r (pol ω) l h₀.succ s' := by
        simp only [mulVec, dotProduct, Matrix.sub_apply, stateMatrix_apply, fhEmpKernel, sub_mul]
      rw [hrow, varVec_stateMatrix_eq] at hlt
      exact hlt
  have hcard : (idx.card : ℝ) = K := by
    simp only [idx, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, K]
    push_cast; ring
  calc
    (fhGenModelMeasure kernel N).real _
      ≤ (fhGenModelMeasure kernel N).real (⋃ x ∈ idx, Bad x) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ idx, (fhGenModelMeasure kernel N).real (Bad x) :=
          measureReal_biUnion_finset_le_fh idx Bad
    _ ≤ ∑ _x ∈ idx, (δ / K) := Finset.sum_le_sum fun ⟨l, h₀, p⟩ _ ↦ hBad_le l h₀ p
    _ = K * (δ / K) := by simp [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = δ := by field_simp [hK_pos.ne']

/-- **Theorem 4 (`arXiv:2005.12900v8`, `finite-horizon.tex:62-82`)**:
there exists a universal constant `c₀ > 0` (`c₀ = 2592`) such that for any time-inhomogeneous
finite-horizon MDP `(S, A, {P_h}_{h=1}^H, {r_h}_{h=1}^H, H)` with `H ≥ 1` and normalized rewards
`0 ≤ r_h ≤ 1`, any `δ > 0`, any `0 < ε ≤ H`, and sample size `N > 0` obeying
`N ≥ c₀ H³ log(H |S| |A| / δ) / ε²`, the backward-DP empirical optimal policy `π̂^⋆` satisfies
`V_h^{π̂^⋆}(s) ≥ V_h^⋆(s) - ε` and `Q_h^{π̂^⋆}(s, a) ≥ Q_h^⋆(s, a) - ε` simultaneously for all
`(h, s, a) ∈ Fin H × S × A` with probability at least `1 - δ`. -/
theorem thm_sample_compl_finite.{u, v} :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
        {H : ℕ}, 0 < H →
        ∀ (kernel : Fin H → S × A → PMF S) {r : Fin H → S × A → ℝ},
        (∀ h p, 0 ≤ r h p ∧ r h p ≤ 1) →
        ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε ≤ (H : ℝ) →
        ∀ {N : ℕ} (hN_pos : 0 < N),
          c₀ * (H : ℝ) ^ 3 * Real.log ((H : ℝ) * (Fintype.card S : ℝ) *
            (Fintype.card A : ℝ) / δ) / ε ^ 2 ≤ (N : ℝ) →
          1 - δ ≤ (fhGenModelMeasure kernel N).real
            {ω : FHGenSample S A H N |
              let πhat := fhOptPolicy (fhEmpKernel hN_pos ω) r
              (∀ h : Fin H, ∀ s : S,
                fhOptValueFn kernel r h.castSucc s - ε ≤
                  fhValueFn kernel r πhat h.castSucc s) ∧
              (∀ h : Fin H, ∀ s : S, ∀ a : A,
                fhOptQFn kernel r h (s, a) - ε ≤ fhQFn kernel r πhat h (s, a))} := by
  refine ⟨2592, by norm_num, ?_⟩
  intro S A _ _ _ _ _ _ _ H hH kernel r hr δ ε hδ0 hε0 hεH N hN_pos hN
  have _ : IsProbabilityMeasure (fhGenModelMeasure kernel N) :=
    isProbabilityMeasure_fhGenModelMeasure kernel N
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  push Not at hδ1
  by_cases hH2 : H < 2
  · have hH1 : H = 1 := by omega
    have huniv : {ω : FHGenSample S A H N |
        let πhat := fhOptPolicy (fhEmpKernel hN_pos ω) r
        (∀ h : Fin H, ∀ s : S,
          fhOptValueFn kernel r h.castSucc s - ε ≤ fhValueFn kernel r πhat h.castSucc s) ∧
        (∀ h : Fin H, ∀ s : S, ∀ a : A,
          fhOptQFn kernel r h (s, a) - ε ≤ fhQFn kernel r πhat h (s, a))} = Set.univ := by
      ext ω
      simp only [Set.mem_univ, iff_true]
      have hV_eq : ∀ (k₁ k₂ : Fin H → S × A → PMF S) (h : Fin H) (s : S),
          fhValueFn k₁ r (fhOptPolicy k₂ r) h.castSucc s = fhOptValueFn kernel r h.castSucc s := by
        intro k₁ k₂ h s
        have hsucc : h.succ = Fin.last H := Fin.ext (by simp [Fin.val_last]; omega)
        have hQ_indep : ∀ k : Fin H → S × A → PMF S, fhOptQFn k r h = r h := fun k ↦ by
          ext p; simp [fhOptQFn, hsucc]
        have hpol_eq : fhOptPolicy k₂ r h = fhOptPolicy kernel r h := by
          ext s'; simp [fhOptPolicy, hQ_indep]
        rw [fhValueFn_castSucc, fhOptValueFn_eq_fhOptQFn_fhOptPolicy, fhOptQFn, hsucc, hpol_eq]
        simp
      refine ⟨fun h s ↦ by rw [hV_eq _ _ h s]; linarith, fun h s a ↦ ?_⟩
      have hsucc : h.succ = Fin.last H := Fin.ext (by simp [Fin.val_last]; omega)
      simp only [fhQFn, fhOptQFn, hsucc, fhValueFn_last, fhOptValueFn_last, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
      linarith
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]; linarith
  push Not at hH2
  by_cases hS_sub : Subsingleton S
  · have huniv : {ω : FHGenSample S A H N |
        let πhat := fhOptPolicy (fhEmpKernel hN_pos ω) r
        (∀ h : Fin H, ∀ s : S,
          fhOptValueFn kernel r h.castSucc s - ε ≤ fhValueFn kernel r πhat h.castSucc s) ∧
        (∀ h : Fin H, ∀ s : S, ∀ a : A,
          fhOptQFn kernel r h (s, a) - ε ≤ fhQFn kernel r πhat h (s, a))} = Set.univ := by
      ext ω
      simp only [Set.mem_univ, Set.mem_ofPred_eq, iff_true]
      have hk_eq : fhEmpKernel hN_pos ω = kernel := by
        ext h p s'
        have h1 : ∀ (q : PMF S), q s' = 1 := fun q ↦ by
          have hs := PMF.tsum_coe q
          rw [tsum_fintype, Finset.sum_eq_single s'
            (fun w _ hws ↦ absurd (Subsingleton.elim w s') hws)
            (fun hs' ↦ absurd (Finset.mem_univ s') hs')] at hs
          exact hs
        rw [h1, h1]
      rw [hk_eq, fhValueFn_fhOptPolicy_eq_fhOptValueFn, fhQFn_fhOptPolicy_eq_fhOptQFn]
      exact ⟨fun h s ↦ by linarith, fun h s a ↦ by linarith⟩
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]; linarith
  have hS_ge2 : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt
      (Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hS_sub))
  have hA_ge1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hH_ge2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let m : ℕ := fhLogCutoff H
  have hm1 : 1 ≤ m := fhLogCutoff_pos hH2
  have hm_add_le_H : (m : ℝ) + 1 ≤ (H : ℝ) := by
    have hnat : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hreal : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hnat
    exact hreal.trans (two_pow_fhLogCutoff_le (by omega))
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'_le1 : δ' ≤ 1 := by dsimp only [δ']; linarith
  let K : ℝ := ((m : ℝ) + 1) * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)
  let β₁ : ℝ := 2 * Real.log (2 * K / δ')
  let X : ℝ := (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / δ
  let L₀ : ℝ := Real.log X
  have hX_ge4 : 4 ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ hδ0]
    have hHS : 4 ≤ (H : ℝ) * (Fintype.card S : ℝ) := by nlinarith
    have hprod : 4 ≤ (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by nlinarith
    nlinarith
  have hL₀_pos : 0 < L₀ := Real.log_pos (by linarith)
  have hβ₁_pos : 0 < β₁ := by
    have hK_ge1 : 1 ≤ K := by
      dsimp only [K]
      have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have hHS : (4 : ℝ) ≤ (H : ℝ) * (Fintype.card S : ℝ) := by nlinarith
      have h3 : (1 : ℝ) ≤ ((m : ℝ) + 1) * ((H : ℝ) * (Fintype.card S : ℝ)) := by nlinarith
      nlinarith [show ((m : ℝ) + 1) * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) =
        (((m : ℝ) + 1) * ((H : ℝ) * (Fintype.card S : ℝ))) * (Fintype.card A : ℝ) by ring]
    have harg : 1 < 2 * K / δ' := (one_lt_div hδ'_pos).mpr (by linarith)
    exact mul_pos two_pos (Real.log_pos harg)
  have hβ₁_le_6L₀ : β₁ ≤ 6 * L₀ := by
    have hH_le_X : (H : ℝ) ≤ X := by
      dsimp only [X]
      rw [le_div_iff₀ hδ0]
      have hSA : (1 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by nlinarith
      nlinarith [show (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) =
        (H : ℝ) * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) by ring]
    have harg_le : 2 * K / δ' ≤ X ^ 3 := calc
      2 * K / δ'
        = 4 * ((m : ℝ) + 1) * X := by dsimp only [K, δ', X]; field_simp [hδ0.ne']; ring
      _ ≤ 4 * (H : ℝ) * X := by gcongr
      _ ≤ X * X * X := by gcongr
      _ = X ^ 3 := by ring
    have hlog := (Real.log_le_log (by dsimp only [K, δ']; positivity) harg_le).trans_eq
      (Real.log_pow X 3)
    dsimp only [β₁, L₀]; norm_num at hlog; linarith
  have hN_ge_12Hβ : 12 * (H : ℝ) * β₁ ≤ (N : ℝ) := by
    have hH_le_H3 : (H : ℝ) ≤ (H : ℝ) ^ 3 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have hsq : ε ^ 2 ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ hε0.le hεH 2
      nlinarith
    calc
      12 * (H : ℝ) * β₁ ≤ 12 * (H : ℝ) * (6 * L₀) := by gcongr
      _ = 72 * L₀ * (H : ℝ) := by ring
      _ ≤ 72 * L₀ * ((H : ℝ) ^ 3 / ε ^ 2) := mul_le_mul_of_nonneg_left hH_le_H3 (by positivity)
      _ ≤ 2592 * (H : ℝ) ^ 3 * L₀ / ε ^ 2 := by
            have hfrac : 72 * L₀ * ((H : ℝ) ^ 3 / ε ^ 2) = 72 * (H : ℝ) ^ 3 * L₀ / ε ^ 2 := by ring
            rw [hfrac]
            exact div_le_div_of_nonneg_right (by nlinarith [pow_pos hH_pos 3]) (sq_nonneg ε)
      _ ≤ (N : ℝ) := hN
  have h6_le_half : 6 * (H : ℝ) * Real.sqrt (3 * β₁ * (H : ℝ) / (N : ℝ)) ≤ ε / 2 := by
    have hsq : Real.sqrt (3 * β₁ * (H : ℝ) / (N : ℝ)) ≤ ε / (12 * (H : ℝ)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hN_real]
      have hN_mul : 2592 * (H : ℝ) ^ 3 * L₀ ≤ (N : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε0)).mp hN
      have h1 : 3 * β₁ * (H : ℝ) ≤ 18 * (H : ℝ) * L₀ := by nlinarith
      have h2 : 18 * (H : ℝ) * L₀ = (2592 * (H : ℝ) ^ 3 * L₀) / (144 * (H : ℝ) ^ 2) := by
        field_simp [hH_pos.ne']; ring
      have h3 : (ε / (12 * (H : ℝ))) ^ 2 * (N : ℝ) = ((N : ℝ) * ε ^ 2) / (144 * (H : ℝ) ^ 2) := by
        field_simp [hH_pos.ne']; ring
      rw [h3]
      exact h1.trans (h2.trans_le (div_le_div_of_nonneg_right hN_mul (by positivity)))
    calc
      6 * (H : ℝ) * Real.sqrt (3 * β₁ * (H : ℝ) / (N : ℝ))
        ≤ 6 * (H : ℝ) * (ε / (12 * (H : ℝ))) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ε / 2 := by field_simp [hH_pos.ne']; ring
  let πstar : Fin H → S → A := fhOptPolicy kernel r
  let Bad_star : Set (FHGenSample S A H N) :=
    {ω : FHGenSample S A H N |
      ¬ ∀ l ≤ m, ∀ h : Fin H, h.1 + 1 < H → ∀ s : S,
        |((stateMatrix (fhEmpKernel hN_pos ω h) (πstar h) - stateMatrix (kernel h) (πstar h)) *ᵥ
          fhIterValue kernel r πstar l h.succ) s| ≤
        Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (stateMatrix (kernel h) (πstar h))
          (fhIterValue kernel r πstar l h.succ) s) +
        β₁ * vecInfNorm (fhIterValue kernel r πstar l h.succ) / (N : ℝ)}
  have hBad_star_le : (fhGenModelMeasure kernel N).real Bad_star ≤ δ' :=
    fh_bernstein_union_le hH2 hN_pos kernel (fun h p ↦ (hr h p).1) hδ'_pos hδ'_le1
      (fun _ ↦ πstar) (fun _ _ _ _ _ ↦ rfl)
  let Bad_hat : Set (FHGenSample S A H N) :=
    {ω : FHGenSample S A H N |
      let πhat := fhOptPolicy (fhEmpKernel hN_pos ω) r
      ¬ ∀ l ≤ m, ∀ h : Fin H, h.1 + 1 < H → ∀ s : S,
        |((stateMatrix (fhEmpKernel hN_pos ω h) (πhat h) - stateMatrix (kernel h) (πhat h)) *ᵥ
          fhIterValue kernel r πhat l h.succ) s| ≤
        Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (stateMatrix (kernel h) (πhat h))
          (fhIterValue kernel r πhat l h.succ) s) +
        β₁ * vecInfNorm (fhIterValue kernel r πhat l h.succ) / (N : ℝ)}
  have hBad_hat_le : (fhGenModelMeasure kernel N).real Bad_hat ≤ δ' :=
    fh_bernstein_union_le hH2 hN_pos kernel (fun h p ↦ (hr h p).1) hδ'_pos hδ'_le1
      (fun ω ↦ fhOptPolicy (fhEmpKernel hN_pos ω) r)
      (fun h₀ ω₁ ω₂ hagree l ↦ fhIterValue_fhOptPolicy_congr_gt kernel
        (fhEmpKernel hN_pos ω₁) (fhEmpKernel hN_pos ω₂) r h₀
        (fun j hj ↦ by simp [fhEmpKernel, hagree j hj]) l)
  let Good : Set (FHGenSample S A H N) := (Bad_star ∪ Bad_hat)ᶜ
  have hGood_ge : 1 - δ ≤ (fhGenModelMeasure kernel N).real Good := by
    have hunion : (fhGenModelMeasure kernel N).real (Bad_star ∪ Bad_hat) ≤ δ := calc
      (fhGenModelMeasure kernel N).real (Bad_star ∪ Bad_hat)
        ≤ (fhGenModelMeasure kernel N).real Bad_star +
            (fhGenModelMeasure kernel N).real Bad_hat := measureReal_union_le _ _
      _ ≤ δ' + δ' := add_le_add hBad_star_le hBad_hat_le
      _ = δ := by dsimp only [δ']; ring
    have hcompl : (fhGenModelMeasure kernel N).real Good =
        1 - (fhGenModelMeasure kernel N).real (Bad_star ∪ Bad_hat) := by
      rw [measureReal_compl MeasurableSet.of_discrete]; simp [measureReal_def]
    linarith
  refine hGood_ge.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  simp only [Good, Set.mem_compl_iff, Set.mem_union, not_or] at hω
  rcases hω with ⟨hstar_ok, hhat_ok⟩
  simp only [Bad_star, Bad_hat, Set.mem_ofPred_eq, not_not] at hstar_ok hhat_ok
  let πhat := fhOptPolicy (fhEmpKernel hN_pos ω) r
  have hval_all : ∀ i : Fin (H + 1), ∀ s : S,
      fhOptValueFn kernel r i s - fhValueFn kernel r πhat i s ≤ ε := by
    intro i s
    have h1 := (lemma_dependent_policy_error_finite kernel (fhEmpKernel hN_pos ω) hr πstar hβ₁_pos
      hN_ge_12Hβ hstar_ok i).trans h6_le_half
    have h2 := (lemma_dependent_policy_error_finite kernel (fhEmpKernel hN_pos ω) hr πhat hβ₁_pos
      hN_ge_12Hβ hhat_ok i).trans h6_le_half
    have hopt_true : fhOptValueFn kernel r i s = fhValueFn kernel r πstar i s :=
      congr_fun (congr_fun (fhValueFn_fhOptPolicy_eq_fhOptValueFn kernel r).symm i) s
    have hopt_hat : fhValueFn (fhEmpKernel hN_pos ω) r πstar i s ≤
        fhValueFn (fhEmpKernel hN_pos ω) r πhat i s :=
      (fhValueFn_le_fhOptValueFn (fhEmpKernel hN_pos ω) r πstar i s).trans_eq
        (congr_fun (congr_fun (fhValueFn_fhOptPolicy_eq_fhOptValueFn
          (fhEmpKernel hN_pos ω) r).symm i) s)
    have he1 : fhValueFn kernel r πstar i s - fhValueFn (fhEmpKernel hN_pos ω) r πstar i s ≤
        ε / 2 := by
      have habs := (abs_apply_le_vecInfNorm
        (fhValueFn (fhEmpKernel hN_pos ω) r πstar i - fhValueFn kernel r πstar i) s).trans h1
      have hneg := (abs_le.mp habs).1
      have hsub : (fhValueFn (fhEmpKernel hN_pos ω) r πstar i - fhValueFn kernel r πstar i) s =
          fhValueFn (fhEmpKernel hN_pos ω) r πstar i s - fhValueFn kernel r πstar i s := rfl
      rw [hsub] at hneg; linarith
    have he2 : fhValueFn (fhEmpKernel hN_pos ω) r πhat i s - fhValueFn kernel r πhat i s ≤
        ε / 2 := by
      have habs := (abs_apply_le_vecInfNorm
        (fhValueFn (fhEmpKernel hN_pos ω) r πhat i - fhValueFn kernel r πhat i) s).trans h2
      have hpos := (abs_le.mp habs).2
      have hsub : (fhValueFn (fhEmpKernel hN_pos ω) r πhat i - fhValueFn kernel r πhat i) s =
          fhValueFn (fhEmpKernel hN_pos ω) r πhat i s - fhValueFn kernel r πhat i s := rfl
      rw [hsub] at hpos; linarith
    rw [hopt_true]; linarith
  refine ⟨fun h s ↦ by linarith [hval_all h.castSucc s], fun h s a ↦ ?_⟩
  have hq_diff : fhOptQFn kernel r h (s, a) - fhQFn kernel r πhat h (s, a) =
      ∑ s' : S, (kernel h (s, a) s').toReal *
        (fhOptValueFn kernel r h.succ s' - fhValueFn kernel r πhat h.succ s') := by
    simp only [fhOptQFn, fhQFn]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hsum_le :
      ∑ s' : S, (kernel h (s, a) s').toReal *
          (fhOptValueFn kernel r h.succ s' - fhValueFn kernel r πhat h.succ s') ≤ ε := calc
    _ ≤ ∑ s' : S, (kernel h (s, a) s').toReal * ε :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (hval_all h.succ s') ENNReal.toReal_nonneg
    _ = (∑ s' : S, (kernel h (s, a) s').toReal) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [sum_pmf_toReal, one_mul]
  linarith

end FiniteHorizonSampleComplexity

end Papers.arxiv_2005_12900

end
