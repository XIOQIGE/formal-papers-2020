module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (2021 revision), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2011_10022.EulerRegularization

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Discrete KKT Costate Recursion and Initial-State Sensitivity

Backward Euler discrete Karush-Kuhn-Tucker (KKT) costate multiplier recursion, discrete Lagrangian
stationarity characterization, and initial-state Fréchet sensitivity for forward Euler rollouts on
real normed spaces (`arXiv:2011.10022`, Section 5) under standard Lean axioms.

## Main declarations

* `eulerDiscreteCostate`, `eulerDiscreteLagrangian`, `eulerDiscreteLagrangian_eulerRollout`.
* `hasFDerivAt_eulerDiscreteLagrangian_update_last`,
  `hasFDerivAt_eulerDiscreteLagrangian_update_castSucc`,
  `hasFDerivAt_eulerDiscreteLagrangian_update_zero_iff`,
  `fderiv_eulerDiscreteLagrangian_update_eq_zero_iff`.
* `hasFDerivAt_eulerRollout_terminalCost`, `fderiv_eulerRollout_terminalCost`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`), Section 5 (discrete KKT
  multiplier recursion and initial costate estimate, lines 1469–1481).
-/

public section

namespace Papers.arxiv_2011_10022

/-! ### 4. Discrete KKT Costate Recursion and Initial-State Sensitivity -/
-- Corresponds to the discrete KKT adjoint recursion and initial costate estimate in
-- `paper.tex` lines 1469–1481.

section DiscreteKKTCostate

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasFDerivAt_clm_const_sub (l : E →L[ℝ] ℝ) (c z₀ : E) :
    HasFDerivAt (fun z ↦ l (c - z)) (-l) z₀ := by
  have hlin : HasFDerivAt (fun z ↦ c - z) (-ContinuousLinearMap.id ℝ E) z₀ := by
    simpa using (hasFDerivAt_const c z₀).fun_sub (hasFDerivAt_id z₀)
  have hcomp := l.hasFDerivAt.comp z₀ hlin
  rwa [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hcomp

/-- Backward Euler discrete costate sequence `p : Fin (n + 1) → (E →L[ℝ] ℝ)` on `N = n + 1` mesh
steps, satisfying `p_n = fderiv ℝ C x_{n+1}` and
`p_j = p_{j+1} ∘ (id + h • fderiv ℝ (f · u_{j+1}) x_{j+1})` for `j : Fin n`. -/
noncomputable def eulerDiscreteCostate {n : ℕ} (C : E → ℝ) (h : ℝ) (f : E → U → E)
    (x : Fin (n + 2) → E) (u : Fin (n + 1) → U) : Fin (n + 1) → (E →L[ℝ] ℝ) :=
  Fin.reverseInduction (fderiv ℝ C (x (Fin.last (n + 1)))) fun j p_succ ↦
    p_succ.comp (ContinuousLinearMap.id ℝ E +
      h • fderiv ℝ (fun z ↦ f z (u j.succ)) (x j.succ.castSucc))

lemma eulerDiscreteCostate_def {n : ℕ} (C : E → ℝ) (h : ℝ) (f : E → U → E)
    (x : Fin (n + 2) → E) (u : Fin (n + 1) → U) :
    eulerDiscreteCostate C h f x u = Fin.reverseInduction (fderiv ℝ C (x (Fin.last (n + 1))))
      fun j p_succ ↦ p_succ.comp (ContinuousLinearMap.id ℝ E +
        h • fderiv ℝ (fun z ↦ f z (u j.succ)) (x j.succ.castSucc)) := by rfl

@[simp, grind =]
lemma eulerDiscreteCostate_last {n : ℕ} (C : E → ℝ) (h : ℝ) (f : E → U → E)
    (x : Fin (n + 2) → E) (u : Fin (n + 1) → U) :
    eulerDiscreteCostate C h f x u (Fin.last n) = fderiv ℝ C (x (Fin.last (n + 1))) := by
  dsimp only [eulerDiscreteCostate]; exact Fin.reverseInduction_last

@[simp, grind =]
lemma eulerDiscreteCostate_castSucc {n : ℕ} (C : E → ℝ) (h : ℝ) (f : E → U → E)
    (x : Fin (n + 2) → E) (u : Fin (n + 1) → U) (j : Fin n) :
    eulerDiscreteCostate C h f x u j.castSucc = (eulerDiscreteCostate C h f x u j.succ).comp
      (ContinuousLinearMap.id ℝ E +
        h • fderiv ℝ (fun z ↦ f z (u j.succ)) (x j.succ.castSucc)) := by
  dsimp only [eulerDiscreteCostate]; exact Fin.reverseInduction_castSucc j

/-- Discrete Lagrangian pairing the Euler step defect `x_j + h • f(x_j, u_j) - x_{j+1}` with
covector multiplier `p_j : E →L[ℝ] ℝ` across `N = n + 1` mesh steps, plus `C(x_{n+1}) + regTerm`. -/
def eulerDiscreteLagrangian {n : ℕ} (C : E → ℝ) (h : ℝ) (f : E → U → E) (u : Fin (n + 1) → U)
    (regTerm : ℝ) (x : Fin (n + 2) → E) (p : Fin (n + 1) → (E →L[ℝ] ℝ)) : ℝ :=
  C (x (Fin.last (n + 1))) + regTerm +
    ∑ j : Fin (n + 1), p j (x j.castSucc + h • f (x j.castSucc) (u j) - x j.succ)

lemma eulerDiscreteLagrangian_def {n : ℕ} (C : E → ℝ) (h : ℝ) (f : E → U → E) (u : Fin (n + 1) → U)
    (regTerm : ℝ) :
    eulerDiscreteLagrangian C h f u regTerm = fun x p ↦ C (x (Fin.last (n + 1))) + regTerm +
      ∑ j : Fin (n + 1), p j (x j.castSucc + h • f (x j.castSucc) (u j) - x j.succ) := by rfl

@[simp, grind =]
lemma eulerDiscreteLagrangian_apply {n : ℕ} (C : E → ℝ) (h : ℝ) (f : E → U → E)
    (u : Fin (n + 1) → U) (regTerm : ℝ) (x : Fin (n + 2) → E) (p : Fin (n + 1) → (E →L[ℝ] ℝ)) :
    eulerDiscreteLagrangian C h f u regTerm x p = C (x (Fin.last (n + 1))) + regTerm +
      ∑ j : Fin (n + 1), p j (x j.castSucc + h • f (x j.castSucc) (u j) - x j.succ) := by rfl

/-- Along any feasible forward Euler rollout `eulerRollout x₀ h f u`, all defect terms vanish and
`eulerDiscreteLagrangian` reduces to `C(x_{n+1}) + regTerm`. -/
theorem eulerDiscreteLagrangian_eulerRollout {n : ℕ} (C : E → ℝ) (x₀ : E) (h : ℝ)
    (f : E → U → E) (u : Fin (n + 1) → U) (regTerm : ℝ) (p : Fin (n + 1) → (E →L[ℝ] ℝ)) :
    eulerDiscreteLagrangian C h f u regTerm (eulerRollout x₀ h f u) p =
      C (eulerRollout x₀ h f u (Fin.last (n + 1))) + regTerm := by simp

/-- Partial Fréchet derivative of `eulerDiscreteLagrangian` with respect to the
terminal state `x ((Fin.last n).succ)` (`= x_{n+1}`). -/
theorem hasFDerivAt_eulerDiscreteLagrangian_update_last {n : ℕ} {C : E → ℝ} (h : ℝ)
    (f : E → U → E) (u : Fin (n + 1) → U) (regTerm : ℝ) (x : Fin (n + 2) → E)
    (p : Fin (n + 1) → (E →L[ℝ] ℝ)) (hC : DifferentiableAt ℝ C (x (Fin.last (n + 1)))) :
    HasFDerivAt (fun z ↦ eulerDiscreteLagrangian C h f u regTerm
      (Function.update x (Fin.last n).succ z) p)
      (fderiv ℝ C (x (Fin.last (n + 1))) - p (Fin.last n)) (x (Fin.last n).succ) := by
  have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
  rw [hlast_eq]
  have hterm : HasFDerivAt
      (fun z ↦ C ((Function.update x (Fin.last (n + 1)) z : Fin (n + 2) → E)
        (Fin.last (n + 1))) + regTerm)
      (fderiv ℝ C (x (Fin.last (n + 1)))) (x (Fin.last (n + 1))) := by
    simp only [Function.update_self]; exact hC.hasFDerivAt.add_const regTerm
  let g : Fin (n + 1) → E → ℝ := fun j z ↦
    p j ((Function.update x (Fin.last (n + 1)) z : Fin (n + 2) → E) j.castSucc +
      h • f ((Function.update x (Fin.last (n + 1)) z : Fin (n + 2) → E) j.castSucc) (u j) -
        (Function.update x (Fin.last (n + 1)) z : Fin (n + 2) → E) j.succ)
  let dg : Fin (n + 1) → (E →L[ℝ] ℝ) := fun j ↦ if j = Fin.last n then -p (Fin.last n) else 0
  have hsum : HasFDerivAt (fun z ↦ ∑ j : Fin (n + 1), g j z)
      (∑ j : Fin (n + 1), dg j) (x (Fin.last (n + 1))) := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hcs_ne : j.castSucc ≠ Fin.last (n + 1) := ne_of_lt (Fin.castSucc_lt_last j)
    by_cases hj : j = Fin.last n
    · subst hj
      simp only [g, dg, ↓reduceIte, hlast_eq, Function.update_of_ne hcs_ne, Function.update_self]
      exact hasFDerivAt_clm_const_sub (p (Fin.last n)) _ _
    · have hs_ne : j.succ ≠ Fin.last (n + 1) := by
        rw [← hlast_eq]; exact fun h_eq ↦ hj (Fin.succ_injective _ h_eq)
      simp only [g, dg, hj, ↓reduceIte, Function.update_of_ne hcs_ne, Function.update_of_ne hs_ne]
      exact hasFDerivAt_const _ _
  have hsum_eq : (∑ j : Fin (n + 1), dg j) = -p (Fin.last n) := by simp [dg]
  rw [hsum_eq] at hsum
  have htot := hterm.fun_add hsum; rwa [← sub_eq_add_neg] at htot

/-- Partial Fréchet derivative of `eulerDiscreteLagrangian` with respect to an
interior state `x (r.castSucc).succ` (`= x_{r+1}`) for `r : Fin n`. -/
theorem hasFDerivAt_eulerDiscreteLagrangian_update_castSucc {n : ℕ} (C : E → ℝ) (h : ℝ)
    {f : E → U → E} (u : Fin (n + 1) → U) (regTerm : ℝ) (x : Fin (n + 2) → E)
    (p : Fin (n + 1) → (E →L[ℝ] ℝ)) (r : Fin n)
    (hf : DifferentiableAt ℝ (fun z ↦ f z (u r.succ)) (x r.succ.castSucc)) :
    HasFDerivAt
      (fun z ↦ eulerDiscreteLagrangian C h f u regTerm
        (Function.update x r.castSucc.succ z) p)
      ((p r.succ).comp
          (ContinuousLinearMap.id ℝ E +
            h • fderiv ℝ (fun z ↦ f z (u r.succ)) (x r.succ.castSucc)) -
        p r.castSucc)
      (x r.castSucc.succ) := by
  have hidx : r.castSucc.succ = r.succ.castSucc := by ext; simp
  have hne_last : r.succ.castSucc ≠ Fin.last (n + 1) := ne_of_lt (Fin.castSucc_lt_last r.succ)
  rw [hidx]
  have hterm : HasFDerivAt
      (fun z ↦ C ((Function.update x r.succ.castSucc z : Fin (n + 2) → E)
        (Fin.last (n + 1))) + regTerm)
      (0 : E →L[ℝ] ℝ) (x r.succ.castSucc) := by
    simp only [Function.update_of_ne hne_last.symm]; exact hasFDerivAt_const _ _
  let g : Fin (n + 1) → E → ℝ := fun j z ↦
    p j ((Function.update x r.succ.castSucc z : Fin (n + 2) → E) j.castSucc +
      h • f ((Function.update x r.succ.castSucc z : Fin (n + 2) → E) j.castSucc) (u j) -
        (Function.update x r.succ.castSucc z : Fin (n + 2) → E) j.succ)
  let A : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E + h • fderiv ℝ (fun z ↦ f z (u r.succ)) (x r.succ.castSucc)
  let dg : Fin (n + 1) → (E →L[ℝ] ℝ) := fun j ↦
    if j = r.succ then (p r.succ).comp A else if j = r.castSucc then -p r.castSucc else 0
  have hrc_ne : r.castSucc ≠ r.succ := fun heq ↦ by have hv := congrArg Fin.val heq; simp at hv
  have hsum : HasFDerivAt (fun z ↦ ∑ j : Fin (n + 1), g j z)
      (∑ j : Fin (n + 1), dg j) (x r.succ.castSucc) := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    by_cases hj1 : j = r.succ
    · subst hj1
      have hs_ne : r.succ.succ ≠ r.succ.castSucc := fun heq ↦ by
        have hv := congrArg Fin.val heq; simp at hv
      simp only [g, dg, ↓reduceIte, Function.update_self, Function.update_of_ne hs_ne]
      exact (p r.succ).hasFDerivAt.comp (x r.succ.castSucc)
        (((hasFDerivAt_id (x r.succ.castSucc)).fun_add
          (hf.hasFDerivAt.fun_const_smul h)).sub_const (x r.succ.succ))
    · by_cases hj2 : j = r.castSucc
      · subst hj2
        have hcs_ne : r.castSucc.castSucc ≠ r.succ.castSucc :=
          fun heq ↦ hrc_ne (Fin.castSucc_injective _ heq)
        simp only [g, dg, hrc_ne, ↓reduceIte, Function.update_of_ne hcs_ne, hidx,
          Function.update_self]
        exact hasFDerivAt_clm_const_sub (p r.castSucc) _ _
      · have hcs_ne : j.castSucc ≠ r.succ.castSucc :=
          fun heq ↦ hj1 (Fin.castSucc_injective _ heq)
        have hs_ne : j.succ ≠ r.succ.castSucc := by
          rw [← hidx]; exact fun heq ↦ hj2 (Fin.succ_injective _ heq)
        simp only [g, dg, hj1, hj2, ↓reduceIte, Function.update_of_ne hcs_ne,
          Function.update_of_ne hs_ne]
        exact hasFDerivAt_const _ _
  have hsum_eq : (∑ j : Fin (n + 1), dg j) = (p r.succ).comp A - p r.castSucc := by
    rw [Fintype.sum_eq_add r.succ r.castSucc hrc_ne.symm fun j hj ↦ by simp [dg, hj.1, hj.2]]
    simp [dg, hrc_ne, sub_eq_add_neg]
  rw [hsum_eq] at hsum
  have htot := hterm.fun_add hsum
  rwa [zero_add] at htot

/-- **Discrete KKT Adjoint Characterization (`HasFDerivAt` form)**: the partial Fréchet
derivatives of `eulerDiscreteLagrangian` with respect to `x k.succ` vanish for all
`k : Fin (n + 1)` iff `p = eulerDiscreteCostate C h f x u`. -/
theorem hasFDerivAt_eulerDiscreteLagrangian_update_zero_iff {n : ℕ} {C : E → ℝ} (h : ℝ)
    {f : E → U → E} (u : Fin (n + 1) → U) (regTerm : ℝ) (x : Fin (n + 2) → E)
    (p : Fin (n + 1) → (E →L[ℝ] ℝ)) (hC : DifferentiableAt ℝ C (x (Fin.last (n + 1))))
    (hf : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ f z (u j.succ)) (x j.succ.castSucc)) :
    (∀ k : Fin (n + 1), HasFDerivAt (fun z ↦ eulerDiscreteLagrangian C h f u regTerm
        (Function.update x k.succ z : Fin (n + 2) → E) p) (0 : E →L[ℝ] ℝ) (x k.succ)) ↔
      p = eulerDiscreteCostate C h f x u := by
  constructor
  · intro hzero; funext k; refine Fin.reverseInduction ?_ ?_ k
    · have heq := (hasFDerivAt_eulerDiscreteLagrangian_update_last h f u regTerm x p hC).unique
        (hzero (Fin.last n))
      rw [eulerDiscreteCostate_last]; exact (sub_eq_zero.mp heq).symm
    · intro r ih
      have heq := (hasFDerivAt_eulerDiscreteLagrangian_update_castSucc C h u regTerm x p r
        (hf r)).unique (hzero r.castSucc)
      rw [eulerDiscreteCostate_castSucc, ← ih]; exact (sub_eq_zero.mp heq).symm
  · rintro rfl k; refine Fin.lastCases ?_ ?_ k
    · have h1 := hasFDerivAt_eulerDiscreteLagrangian_update_last h f u regTerm x
        (eulerDiscreteCostate C h f x u) hC
      rwa [eulerDiscreteCostate_last, sub_self] at h1
    · intro r
      have h1 := hasFDerivAt_eulerDiscreteLagrangian_update_castSucc C h u regTerm x
        (eulerDiscreteCostate C h f x u) r (hf r)
      rwa [eulerDiscreteCostate_castSucc, sub_self] at h1

/-- **Discrete KKT Adjoint Characterization (`fderiv` form)**: `fderiv ℝ` of
`z ↦ eulerDiscreteLagrangian C h f u regTerm (Function.update x k.succ z) p` at `x k.succ`
vanishes for all `k : Fin (n + 1)` iff `p = eulerDiscreteCostate C h f x u`. -/
theorem fderiv_eulerDiscreteLagrangian_update_eq_zero_iff {n : ℕ} {C : E → ℝ} (h : ℝ)
    {f : E → U → E} (u : Fin (n + 1) → U) (regTerm : ℝ) (x : Fin (n + 2) → E)
    (p : Fin (n + 1) → (E →L[ℝ] ℝ)) (hC : DifferentiableAt ℝ C (x (Fin.last (n + 1))))
    (hf : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ f z (u j.succ)) (x j.succ.castSucc)) :
    (∀ k : Fin (n + 1), fderiv ℝ (fun z ↦ eulerDiscreteLagrangian C h f u regTerm
        (Function.update x k.succ z : Fin (n + 2) → E) p) (x k.succ) = 0) ↔
      p = eulerDiscreteCostate C h f x u := by
  rw [← hasFDerivAt_eulerDiscreteLagrangian_update_zero_iff h u regTerm x p hC hf]
  refine forall_congr' fun k ↦ ?_
  have hdiff : DifferentiableAt ℝ (fun z ↦ eulerDiscreteLagrangian C h f u regTerm
      (Function.update x k.succ z : Fin (n + 2) → E) p) (x k.succ) :=
    Fin.lastCases
      (hasFDerivAt_eulerDiscreteLagrangian_update_last h f u regTerm x p hC).differentiableAt
      (fun r ↦ (hasFDerivAt_eulerDiscreteLagrangian_update_castSucc C h u regTerm x p r
        (hf r)).differentiableAt) k
  exact ⟨fun hf0 ↦ hf0 ▸ hdiff.hasFDerivAt, HasFDerivAt.fderiv⟩

/-- **Discrete Initial-State Sensitivity**: along the forward Euler trajectory
`x = eulerRollout x₀ h f u`, the terminal cost `z₀ ↦ C (eulerRollout z₀ h f u (Fin.last (n + 1)))`
has Fréchet derivative `(p 0) ∘ (id + h • fderiv ℝ (f · (u 0)) x₀)` at `x₀`, where
`p = eulerDiscreteCostate C h f x u`. -/
theorem hasFDerivAt_eulerRollout_terminalCost {n : ℕ} {C : E → ℝ} (x₀ : E) (h : ℝ)
    {f : E → U → E} (u : Fin (n + 1) → U)
    (hC : DifferentiableAt ℝ C (eulerRollout x₀ h f u (Fin.last (n + 1))))
    (hf : ∀ j : Fin (n + 1),
      DifferentiableAt ℝ (fun z ↦ f z (u j)) (eulerRollout x₀ h f u j.castSucc)) :
    HasFDerivAt (fun z₀ ↦ C (eulerRollout z₀ h f u (Fin.last (n + 1))))
      ((eulerDiscreteCostate C h f (eulerRollout x₀ h f u) u 0).comp
        (ContinuousLinearMap.id ℝ E + h • fderiv ℝ (fun z ↦ f z (u 0)) x₀)) x₀ := by
  let x := eulerRollout x₀ h f u
  let A : Fin (n + 1) → (E →L[ℝ] E) := fun j ↦
    ContinuousLinearMap.id ℝ E + h • fderiv ℝ (fun z ↦ f z (u j)) (x j.castSucc)
  let D : Fin (n + 2) → (E →L[ℝ] E) :=
    Fin.induction (ContinuousLinearMap.id ℝ E) fun j Dj ↦ (A j).comp Dj
  have hD : ∀ k : Fin (n + 2), HasFDerivAt (fun z₀ ↦ eulerRollout z₀ h f u k) (D k) x₀ := by
    refine Fin.induction (hasFDerivAt_id x₀) fun j ih ↦ ?_
    have hD_succ : D j.succ = (A j).comp (D j.castSucc) := by simp [D]
    rw [hD_succ]
    exact ((hasFDerivAt_id (x j.castSucc)).fun_add
      ((hf j).hasFDerivAt.fun_const_smul h)).comp x₀ ih
  let p := eulerDiscreteCostate C h f x u
  have hinv : ∀ j : Fin (n + 1), (p j).comp (D j.succ) = (p 0).comp (D (0 : Fin (n + 1)).succ) := by
    refine Fin.induction rfl fun r ih ↦ ?_
    have hidx : r.succ.castSucc = r.castSucc.succ := by ext; simp
    have hDsucc : D r.succ.succ = (A r.succ).comp (D r.castSucc.succ) := by
      change (A r.succ).comp (D r.succ.castSucc) = _; rw [hidx]
    have hpcast : p r.castSucc = (p r.succ).comp (A r.succ) :=
      eulerDiscreteCostate_castSucc C h f x u r
    rw [← ih, hpcast, hDsucc, ContinuousLinearMap.comp_assoc]
  have hD0 : D (0 : Fin (n + 1)).succ =
      ContinuousLinearMap.id ℝ E + h • fderiv ℝ (fun z ↦ f z (u 0)) x₀ := by
    change (A 0).comp (D (0 : Fin (n + 1)).castSucc) = _
    have h0 : D (0 : Fin (n + 1)).castSucc = ContinuousLinearMap.id ℝ E := rfl
    rw [h0, ContinuousLinearMap.comp_id]; rfl
  have hlast := hinv (Fin.last n)
  rw [Fin.succ_last, hD0, show p (Fin.last n) = fderiv ℝ C (x (Fin.last (n + 1))) from
    eulerDiscreteCostate_last C h f x u] at hlast
  rw [← hlast]
  exact hC.hasFDerivAt.comp x₀ (hD (Fin.last (n + 1)))

/-- Explicit `fderiv ℝ` formula for the terminal cost `z₀ ↦ C (eulerRollout z₀ h f u (Fin.last _))`
at the initial state `x₀`. -/
theorem fderiv_eulerRollout_terminalCost {n : ℕ} {C : E → ℝ} (x₀ : E) (h : ℝ)
    {f : E → U → E} (u : Fin (n + 1) → U)
    (hC : DifferentiableAt ℝ C (eulerRollout x₀ h f u (Fin.last (n + 1))))
    (hf : ∀ j : Fin (n + 1),
      DifferentiableAt ℝ (fun z ↦ f z (u j)) (eulerRollout x₀ h f u j.castSucc)) :
    fderiv ℝ (fun z₀ ↦ C (eulerRollout z₀ h f u (Fin.last (n + 1)))) x₀ =
      (eulerDiscreteCostate C h f (eulerRollout x₀ h f u) u 0).comp
        (ContinuousLinearMap.id ℝ E + h • fderiv ℝ (fun z ↦ f z (u 0)) x₀) :=
  (hasFDerivAt_eulerRollout_terminalCost x₀ h u hC hf).fderiv

/-- Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` (`n = 1`, `N = 2`
steps) for the discrete KKT costate characterization and initial-state sensitivity. -/
theorem witness_eulerDiscreteCostate_and_sensitivity :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let c_vec : E₂ := WithLp.toLp 2 ![1, 2]
    let C : E₂ → ℝ := fun z ↦ inner ℝ c_vec z
    let f : E₂ → ℝ → E₂ := fun z u ↦ u • z
    let u : Fin 2 → ℝ := ![1, 2]
    let x₀ : E₂ := WithLp.toLp 2 ![1, 0]
    let x := eulerRollout x₀ 1 f u
    let p := eulerDiscreteCostate C 1 f x u
    (p ≠ 0 ∧
      (∀ k : Fin 2,
        HasFDerivAt
          (fun z ↦ eulerDiscreteLagrangian C 1 f u 0
            (Function.update x k.succ z : Fin 3 → E₂) p)
          (0 : E₂ →L[ℝ] ℝ) (x k.succ)) ∧
      HasFDerivAt (fun z₀ ↦ C (eulerRollout z₀ 1 f u (Fin.last 2)))
        ((p 0).comp (ContinuousLinearMap.id ℝ E₂ + (1 : ℝ) • fderiv ℝ (fun z ↦ f z (u 0)) x₀))
        x₀) ∧
      ¬ (∀ k : Fin 2,
        fderiv ℝ
          (fun z ↦ eulerDiscreteLagrangian C 1 f u 0
            (Function.update x k.succ z : Fin 3 → E₂) 0)
          (x k.succ) = 0) := by
  intro E₂ c_vec C f u x₀ x p
  have hC_lin : C = (innerSL ℝ c_vec : E₂ →L[ℝ] ℝ) := rfl
  have hC_diff : DifferentiableAt ℝ C (x (Fin.last 2)) := by
    rw [hC_lin]; exact (innerSL ℝ c_vec).differentiableAt
  have hf_diff : ∀ j : Fin 2, DifferentiableAt ℝ (fun z ↦ f z (u j)) (x j.castSucc) := fun j ↦
    differentiableAt_fun_id.fun_const_smul (u j)
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hlast := congrFun hp0 (Fin.last 1)
    simp only [p, eulerDiscreteCostate_last, hC_lin, ContinuousLinearMap.fderiv,
      Pi.zero_apply] at hlast
    have heval := DFunLike.congr_fun hlast c_vec
    simp only [innerSL_apply_apply, zero_apply, inner_self_eq_zero] at heval
    have hc0 := congrFun (congrArg WithLp.ofLp heval) 0
    norm_num [c_vec] at hc0
  refine ⟨⟨hp_ne,
    (hasFDerivAt_eulerDiscreteLagrangian_update_zero_iff 1 u 0 x p hC_diff
      (fun j ↦ hf_diff j.succ)).mpr rfl,
    hasFDerivAt_eulerRollout_terminalCost x₀ 1 u hC_diff hf_diff⟩, ?_⟩
  rw [fderiv_eulerDiscreteLagrangian_update_eq_zero_iff 1 u 0 x 0 hC_diff
    (fun j ↦ hf_diff j.succ)]
  exact hp_ne.symm

end DiscreteKKTCostate


end Papers.arxiv_2011_10022
