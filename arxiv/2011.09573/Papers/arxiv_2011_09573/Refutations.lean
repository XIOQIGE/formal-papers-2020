module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hanson, Maxim Raginsky, Eduardo
   Sontag, "Learning Recurrent Neural Net Models of Nonlinear Systems", arXiv:2011.09573 (v4),
   https://arxiv.org/abs/2011.09573. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09573.ERM
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formal Refutations and Separation Lemmas for `arXiv:2011.09573v4`

This module provides public, zero-`sorry`, standard-Lean-axioms disproofs of live claims in
`RNN_PAC_arxiv_corr.tex` (`arXiv:2011.09573v4`), together with mathematical separation/necessity
lemmas explaining the corrections introduced in `v4`:
1. Proof claim `‖F_{Σ,ξ}‖_Lip ≤ |c| |b| e^{‖A‖ T}` omitting $T$
   (`RNN_PAC_arxiv_corr.tex:451`): `refute_rnn_lip_without_T`.
2. ERM loss range bound (`RNN_PAC_arxiv_corr.tex:489-497`): `refute_erm_loss_range_bound`.
3. Theorem 3.1 (`thm:riskbound`, `RNN_PAC_arxiv_corr.tex:223-231`): `refute_thm_riskbound`.
4. Theorem 3.2 (`thm:main`, `RNN_PAC_arxiv_corr.tex:241-254`): `refute_thm_main`.
5. Separation and sharpness lemmas: `jet_ne_bernstein_separation` (showing
   $J^k_0 \mathsf{F}_{\Sigma,\xi} B_{k-1} u \neq B_k \mathsf{F}_{\Sigma,\xi} B_{k-1} u$,
   relevant to `RNN_PAC_arxiv_corr.tex:458-464,491,560`) and
   `sharpness_grid_discretization_bound_needs_jet_error` (necessity/sharpness of the
   $2\|J^k_0 \mathsf{F}_{\Sigma,\xi} B_{k-1} u - \mathsf{F}_{\Sigma,\xi} B_{k-1} u\|_\infty$
   term in `sound_grid_discretization_bound`, `RNN_PAC_arxiv_corr.tex:552,562,568`).
-/

public section

namespace Papers.arxiv_2011_09573

open Set MeasureTheory Filter Topology Finset

/-! ### Helper Lemmas for Explicit Analytic Counterexamples -/

private lemma vec1_norm (a : ℝ) : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ a)‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma continuous_tanh_real' : Continuous Real.tanh := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma linear_bernstein_eq {T : ℝ} (hT : 0 < T) (α : ℝ) :
    let u : C(Icc (0 : ℝ) T, ℝ) := ⟨fun t ↦ α * t.1, by fun_prop⟩
    SMap hT 2 u = ![0, α] := by
  intro u
  have hB : bernsteinPolyFun hT 1 u = fun t ↦ α * t := by
    funext t
    rw [bernsteinPolyFun_def, Fin.sum_univ_two]
    simp only [u, ContinuousMap.coe_mk, Fin.val_zero, Fin.val_one, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self,
      bernsteinNode_val_of_pos hT one_ne_zero]
    field_simp [hT.ne']
    ring
  ext ℓ
  fin_cases ℓ
  · simp [SMap_apply, hB]
  · rw [SMap_apply]; simp only [iteratedDeriv_one, hB]
    exact (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul α :
      HasDerivAt (fun t : ℝ ↦ α * t) α 0).deriv

private lemma tanh_ge_half_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < (Real.exp x + Real.exp (-x)) / 2 := by positivity
  rw [le_div_iff₀ hpos]
  have h1 : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * x) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    linarith
  have hmul : 0 < Real.exp x := Real.exp_pos x
  have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hsq : Real.exp x * Real.exp x = Real.exp (2 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkey : (1 - x / 2) * Real.exp (2 * x) ≥ 1 + x / 2 := by
    have hpoly : (1 - x / 2) * (1 + 2 * x + 2 * x ^ 2) ≥ 1 + x / 2 := by
      have : (1 - x / 2) * (1 + 2 * x + 2 * x ^ 2) - (1 + x / 2) =
          x + x ^ 2 * (1 - x) := by ring
      nlinarith [sq_nonneg x]
    have hcoeff : 0 ≤ 1 - x / 2 := by linarith
    nlinarith
  have hkey' : (x / 2) * (Real.exp x + Real.exp (-x)) ≤ Real.exp x - Real.exp (-x) := by
    have hmul2 : (x / 2) * (Real.exp x + Real.exp (-x)) * Real.exp x ≤
        (Real.exp x - Real.exp (-x)) * Real.exp x := by
      have hl : (x / 2) * (Real.exp x + Real.exp (-x)) * Real.exp x =
          (x / 2) * Real.exp (2 * x) + x / 2 := by
        calc
          (x / 2) * (Real.exp x + Real.exp (-x)) * Real.exp x
              = (x / 2) * (Real.exp x * Real.exp x) +
                (x / 2) * (Real.exp x * Real.exp (-x)) := by ring
          _ = (x / 2) * Real.exp (2 * x) + x / 2 := by rw [hsq, hprod, mul_one]
      have hr : (Real.exp x - Real.exp (-x)) * Real.exp x = Real.exp (2 * x) - 1 := by
        calc
          (Real.exp x - Real.exp (-x)) * Real.exp x
              = Real.exp x * Real.exp x - Real.exp x * Real.exp (-x) := by ring
          _ = Real.exp (2 * x) - 1 := by rw [hsq, hprod]
      rw [hl, hr]; linarith
    exact le_of_mul_le_mul_right hmul2 hmul
  linarith

private lemma integral_sin_sq_period {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m) :
    ∫ τ in (0 : ℝ)..T, Real.sin ((m : ℝ) * Real.pi * τ / T) ^ 2 = T / 2 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℝ := (m : ℝ) * Real.pi / T
  have hc : c ≠ 0 := by positivity
  have hrew : ∀ τ : ℝ, Real.sin ((m : ℝ) * Real.pi * τ / T) ^ 2 =
      (1 - Real.cos (2 * c * τ)) / 2 := by
    intro τ
    have harg : (m : ℝ) * Real.pi * τ / T = c * τ := by simp [c]; ring
    rw [harg, show 2 * c * τ = 2 * (c * τ) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (c * τ)]
  simp_rw [hrew]
  let G : ℝ → ℝ := fun τ ↦ τ / 2 - Real.sin (2 * c * τ) / (4 * c)
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) T, HasDerivAt G ((1 - Real.cos (2 * c * τ)) / 2) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) τ := by
      simpa using (hasDerivAt_id τ).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * c * s) (2 * c) τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 * c)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * c * s) / (4 * c))
        (Real.cos (2 * c * τ) * (2 * c) / (4 * c)) τ :=
      ((Real.hasDerivAt_sin (2 * c * τ)).comp τ h2).div_const (4 * c)
    convert h1.sub h3 using 1
    field_simp [hc]
    ring
  have hint : IntervalIntegrable (fun τ ↦ (1 - Real.cos (2 * c * τ)) / 2) volume 0 T :=
    (by fun_prop : Continuous fun τ ↦ (1 - Real.cos (2 * c * τ)) / 2).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsinT : Real.sin (2 * c * T) = 0 := by
    have harg : 2 * c * T = ((2 * m : ℕ) : ℝ) * Real.pi := by
      simp only [c, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hT.ne']
    rw [harg, Real.sin_nat_mul_pi]
  simp [G, hsinT]

private lemma singleton_assumption21 {T : ℝ} (u₀ : C(Icc (0 : ℝ) T, ℝ)) :
    Assumption21 ({u₀} : Set C(Icc (0 : ℝ) T, ℝ)) ‖u₀‖ (Metric.modulusOfContinuity u₀) := by
  rw [assumption21_def]
  have hself := hasModulusOfContinuity_self u₀
  rw [hasModulusOfContinuity_def] at hself
  refine ⟨Set.singleton_nonempty u₀, ?_, ?_, hself.1, ?_⟩
  · simp
  · simp
  · intro u hu δ _
    rw [Set.mem_singleton_iff.mp hu]

private lemma zero_assumption22 {T : ℝ} (U : Set C(Icc (0 : ℝ) T, ℝ)) :
    Assumption22 (fun _ : C(Icc (0 : ℝ) T, ℝ) ↦ (0 : C(Icc (0 : ℝ) T, ℝ))) U (fun _ ↦ 0) := by
  rw [assumption22_def, isModulusOfContinuity_def]
  refine ⟨⟨fun _ _ _ _ _ ↦ le_rfl, rfl, tendsto_const_nhds⟩, ?_⟩
  intro _ _ δ _
  simp

private lemma zero_assumption23 {T : ℝ} {R : ℝ} (hR : 0 ≤ R) :
    Assumption23 (fun _ : C(Icc (0 : ℝ) T, ℝ) ↦ (0 : C(Icc (0 : ℝ) T, ℝ))) R 0 := by
  have himg : (fun _ : C(Icc (0 : ℝ) T, ℝ) ↦ ‖(0 : C(Icc (0 : ℝ) T, ℝ))‖) ''
      {u : C(Icc (0 : ℝ) T, ℝ) | ‖u‖ ≤ R} = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, norm_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, by simpa using hR, rfl⟩
  rw [assumption23_def, himg]
  exact ⟨bddAbove_singleton, by simp⟩

/-! ### Section 1: Separation Lemmas and Refutations of Intermediate Claims -/

/-- **Separation between Taylor $k$-jets and degree-$k$ Bernstein polynomials** (explaining why
`arXiv:2011.09573v4`, `RNN_PAC_arxiv_corr.tex:436,458-464`, adds the correction term $T_3 =
\|B_k \mathsf{F}_{\Sigma,\xi} B_{k-1} u - J^k_0 \mathsf{F}_{\Sigma,\xi} B_{k-1} u\|_\infty$ and
why `RNN_PAC_arxiv_corr.tex:491,560` cannot identify $J^k_0$ with $B_k$):
for $T = 1$, $n = 1$, $k = 2$, $\Sigma = (0, 1, 1)$, $\xi = 0$, and $u(t) = t$, we have
$(\mathsf{S}^*_{k+1} \circ Y_{k,\Sigma,\xi} \circ \mathsf{S}_k) u \neq
(\mathsf{S}^*_{k+1} \circ \mathsf{S}_{k+1} \circ \mathsf{F}_{\Sigma,\xi} \circ
\mathsf{S}^*_k \circ \mathsf{S}_k) u$.
Specifically, at $t = 1$ the Taylor jet evaluates to $1 / 2$, whereas the Bernstein polynomial
evaluates to $\log(\cosh 1) < 1 / 2$. -/
theorem jet_ne_bernstein_separation :
    let hT : (0 : ℝ) < 1 := zero_lt_one
    ∃ (p : RNNParams 1) (u : C(Icc (0 : ℝ) 1, ℝ)),
      SStarMap 1 3 (jetMap 2 p (SMap hT 2 u)) ≠
        SStarMap 1 3 (SMap hT 3 (rnnIOMap hT p (SStarMap 1 2 (SMap hT 2 u)))) := by
  intro hT
  let p : RNNParams 1 := ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0⟩
  let u : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ t.1, by fun_prop⟩
  refine ⟨p, u, ?_⟩
  intro heq
  have h1 := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1, zero_le_one, le_rfl⟩) heq
  have hSu : SMap hT 2 u = ![0, 1] := by
    simpa [u] using linear_bernstein_eq hT 1
  have hjet := jetMap_n1_A_zero_linear (p := p) rfl rfl 1 1 1 rfl rfl
  have hlhs : SStarMap 1 3 (jetMap 2 p (SMap hT 2 u)) ⟨1, zero_le_one, le_rfl⟩ = 1 / 2 := by
    rw [hSu, SStarMap_apply, SStarPolyFun_def, Fin.sum_univ_three, hjet.1, hjet.2.1, hjet.2.2]
    norm_num [Nat.factorial]
  have hS2u : SStarMap 1 2 (SMap hT 2 u) = u := by
    ext t
    rw [hSu, SStarMap_apply, SStarPolyFun_def, Fin.sum_univ_two]
    simp [u, Nat.factorial]
  have hrhs_eq : SStarMap 1 3 (SMap hT 3 (rnnIOMap hT p (SStarMap 1 2 (SMap hT 2 u))))
      ⟨1, zero_le_one, le_rfl⟩ = rnnIOMap hT p u ⟨1, zero_le_one, le_rfl⟩ := by
    rw [hS2u, SStarMap_comp_SMap_eq_bernsteinOp hT (by omega : 1 ≤ 3), bernsteinOp_apply]
    norm_num
    rw [bernsteinPolyFun_def, Fin.sum_univ_three]
    have hnode : bernsteinNode hT 2 (2 : Fin 3) = ⟨1, zero_le_one, le_rfl⟩ := by
      ext; rw [bernsteinNode_val_of_pos hT (by omega : (2 : ℕ) ≠ 0)]; norm_num
    simp [hnode]
  have hrhs_int : rnnIOMap hT p u ⟨1, zero_le_one, le_rfl⟩ = ∫ τ in (0 : ℝ)..1, Real.tanh τ := by
    rw [rnnIOMap_apply_of_A_zero hT rfl]
    simp only [p, inner_zero_right, zero_add]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hτ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [u, projIcc_of_mem zero_le_one hτ']
  have hlogcosh : ∫ τ in (0 : ℝ)..1, Real.tanh τ = Real.log (Real.cosh 1) := by
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh s)) (Real.tanh τ) τ := by
      intro τ _
      have hcosh_d : HasDerivAt Real.cosh (Real.sinh τ) τ := by
        have hEq : Real.cosh = fun s ↦ (Real.exp s + Real.exp (-s)) / 2 := funext Real.cosh_eq
        rw [hEq]
        have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
          simpa [Function.comp_def, mul_neg_one] using
            (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
        convert ((Real.hasDerivAt_exp τ).add hneg).div_const 2 using 1
        rw [Real.sinh_eq]; ring
      convert hcosh_d.log (Real.cosh_pos τ).ne' using 1
      rw [Real.tanh_eq_sinh_div_cosh]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_tanh_real'.intervalIntegrable 0 1)]
    simp
  have hlt : Real.log (Real.cosh 1) < 1 / 2 := by
    rw [Real.log_lt_iff_lt_exp (Real.cosh_pos 1), Real.cosh_eq]
    have he1 : Real.exp 1 > 2.718 := by linarith [Real.exp_one_gt_d9]
    have he2 : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
    have hinv : Real.exp (-1) < 0.37 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hcosh : (Real.exp 1 + Real.exp (-1)) / 2 < 1.55 := by linarith
    have hexp_half : (1.55 : ℝ) < Real.exp (1 / 2) := by
      have hsq : (1.55 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  rw [hlhs, hrhs_eq, hrhs_int, hlogcosh] at h1
  linarith

/-- **Refutation of the ERM loss range bound** (`RNN_PAC_arxiv_corr.tex:489-497`,
`arXiv:2011.09573v4`): even at $T = 1$, $n = 1$, $k = 2$, $M = 10$, with $\mathcal{U} =
\{t \mapsto 10 t\}$ and $\mathsf{F} \equiv 0$ ($\gamma_{\mathsf{F}}(10) = 0$), the RNN
$(\Sigma, \xi) = ((0, 10, 10), 0) \in \mathcal{F}(10)$ satisfies
$g_{\Sigma,\xi}(\mathsf{S}_2 u, \mathsf{S}_3(\mathsf{F} u)) = 500 > 110 = M(M + \sqrt{n} T) +
\gamma_{\mathsf{F}}(R)$. -/
theorem refute_erm_loss_range_bound :
    let hT : (0 : ℝ) < 1 := zero_lt_one
    let M : ℝ := 10
    ∃ (U : Set C(Icc (0 : ℝ) 1, ℝ)) (R : ℝ) (ωU : ℝ → ℝ)
      (F : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)) (ωY : ℝ → ℝ) (γ : ℝ)
      (p : RNNParams 1) (u : C(Icc (0 : ℝ) 1, ℝ)),
      Assumption21 U R ωU ∧ Assumption22 F U ωY ∧ Assumption23 F R γ ∧
        p ∈ rnnModelClass 1 M ∧ u ∈ U ∧
        M * (M + Real.sqrt 1 * 1) + γ <
          ermLoss hT (by omega : 1 ≤ 2) p (SMap hT 2 u) (SMap hT 3 (F u)) := by
  intro hT M
  let u : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ 10 * t.1, by fun_prop⟩
  let p : RNNParams 1 := ⟨0, WithLp.toLp 2 (fun _ ↦ (10 : ℝ)),
    WithLp.toLp 2 (fun _ ↦ (10 : ℝ)), 0⟩
  let F : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun _ ↦ 0
  have hp : p ∈ rnnModelClass 1 M := by
    simp [mem_rnnModelClass_iff, p, M, vec1_norm]
  have hSu : SMap hT 2 u = ![0, 10] := by
    simpa [u] using linear_bernstein_eq hT 10
  have hjet := jetMap_n1_A_zero_linear (p := p) rfl rfl 10 10 10 rfl rfl
  have hS0 : SMap hT 3 (0 : C(Icc (0 : ℝ) 1, ℝ)) = 0 := by
    ext ℓ; rw [SMap_apply]
    have hB0 : bernsteinPolyFun hT 2 (0 : C(Icc (0 : ℝ) 1, ℝ)) = 0 := by
      funext t; simp [bernsteinPolyFun_def]
    rw [hB0]; exact iteratedDeriv_const_zero
  have hge500 : 500 ≤ ermLoss hT (by omega : 1 ≤ 2) p (SMap hT 2 u) (SMap hT 3 (F u)) := by
    rw [ermLoss_def]
    have hle := Finset.le_sup' (f := fun j : Fin 2 ↦
      |SStarMap 1 3 (jetMap 2 p (SMap hT 2 u)) (ermGrid hT (by omega) j) -
        SStarMap 1 3 (SMap hT 3 (F u)) (ermGrid hT (by omega) j)|) (Finset.mem_univ (1 : Fin 2))
    refine le_trans ?_ hle
    have hval1 : SStarMap 1 3 (jetMap 2 p (SMap hT 2 u)) (ermGrid hT (by omega) (1 : Fin 2)) =
        500 := by
      rw [hSu, SStarMap_apply, SStarPolyFun_def, Fin.sum_univ_three, hjet.1, hjet.2.1, hjet.2.2]
      norm_num [Nat.factorial, ermGrid_val]
    have hval2 : SStarMap 1 3 (SMap hT 3 (F u)) (ermGrid hT (by omega) (1 : Fin 2)) = 0 := by
      change SStarMap 1 3 (SMap hT 3 0) _ = 0
      rw [hS0, SStarMap_apply, SStarPolyFun_def]; simp
    rw [hval1, hval2]; norm_num
  refine ⟨{u}, ‖u‖, Metric.modulusOfContinuity u, F, fun _ ↦ 0, 0, p, u,
    singleton_assumption21 u, zero_assumption22 {u}, zero_assumption23 (norm_nonneg u),
    hp, Set.mem_singleton u, ?_⟩
  norm_num [M]
  linarith

/-- **Sharpness / necessity theorem for `sound_grid_discretization_bound`** (showing why the
$2\|J^k_0 \mathsf{F}_{\Sigma,\xi} B_{k-1} u - \mathsf{F}_{\Sigma,\xi} B_{k-1} u\|_\infty$
remainder term in `arXiv:2011.09573v4`, `RNN_PAC_arxiv_corr.tex:552,557-563,568`, is essential):
without the $k$-jet remainder term, even at $T = 1$, $n = 1$, $k = 2$, $M = 1$, with
$\mathcal{U} = \{t \mapsto 32 t\}$, $\mathsf{F} \equiv 10$ ($\omega_{\mathcal{Y}} \equiv 0$),
and $(\Sigma, \xi) = ((0, 1, 1), 0) \in \mathcal{F}(1)$, the left-hand sup norm is at least
$10$ (attained at $t = 0$), whereas the grid maximum on $\{1/2, 1\}$ is $6$ and the remainder
term $(2/k)\sqrt{n} M T e^{MT} + 2\omega_{\mathcal{Y}}(T/k) = e < 3$. -/
theorem sharpness_grid_discretization_bound_needs_jet_error :
    let hT : (0 : ℝ) < 1 := zero_lt_one
    let M : ℝ := 1
    ∃ (U : Set C(Icc (0 : ℝ) 1, ℝ)) (R : ℝ) (ωU : ℝ → ℝ)
      (F : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)) (ωY : ℝ → ℝ) (γ : ℝ)
      (p : RNNParams 1) (u : C(Icc (0 : ℝ) 1, ℝ)),
      Assumption21 U R ωU ∧ Assumption22 F U ωY ∧ Assumption23 F R γ ∧
        p ∈ rnnModelClass 1 M ∧ u ∈ U ∧
        ermLoss hT (by omega : 1 ≤ 2) p (SMap hT 2 u) (SMap hT 3 (F u)) +
            (2 / (2 : ℝ)) * Real.sqrt 1 * M * 1 * Real.exp (M * 1) + 2 * ωY (1 / 2) <
          ‖SStarMap 1 3 (jetMap 2 p (SMap hT 2 u)) - SStarMap 1 3 (SMap hT 3 (F u))‖ := by
  intro hT M
  let u : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ 32 * t.1, by fun_prop⟩
  let p : RNNParams 1 := ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0⟩
  let c10 : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 10
  let F : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun _ ↦ c10
  have hp : p ∈ rnnModelClass 1 M := by
    simp [mem_rnnModelClass_iff, p, M, vec1_norm]
  have hSu : SMap hT 2 u = ![0, 32] := by
    simpa [u] using linear_bernstein_eq hT 32
  have hjet := jetMap_n1_A_zero_linear (p := p) rfl rfl 1 1 32 rfl rfl
  have hjet_eval : ∀ t : Icc (0 : ℝ) 1,
      SStarMap 1 3 (jetMap 2 p (SMap hT 2 u)) t = 16 * (t.1) ^ 2 := by
    intro t
    rw [hSu, SStarMap_apply, SStarPolyFun_def, Fin.sum_univ_three, hjet.1, hjet.2.1, hjet.2.2]
    simp [Nat.factorial]
    ring
  have hF_eval : ∀ t : Icc (0 : ℝ) 1, SStarMap 1 3 (SMap hT 3 (F u)) t = 10 := by
    intro t
    change SStarMap 1 3 (SMap hT 3 c10) t = 10
    rw [SStarMap_comp_SMap_eq_bernsteinOp hT (by omega : 1 ≤ 3), bernsteinOp_const]
    rfl
  have herm_le : ermLoss hT (by omega : 1 ≤ 2) p (SMap hT 2 u) (SMap hT 3 (F u)) ≤ 6 := by
    rw [ermLoss_def]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [hjet_eval, hF_eval]
    fin_cases j <;> simp [ermGrid_val] <;> norm_num
  have hnorm_ge : (10 : ℝ) ≤
      ‖SStarMap 1 3 (jetMap 2 p (SMap hT 2 u)) - SStarMap 1 3 (SMap hT 3 (F u))‖ := by
    have hpt := ContinuousMap.norm_coe_le_norm
      (SStarMap 1 3 (jetMap 2 p (SMap hT 2 u)) - SStarMap 1 3 (SMap hT 3 (F u)))
      ⟨0, le_rfl, zero_le_one⟩
    simp only [ContinuousMap.sub_apply, hjet_eval, hF_eval, Real.norm_eq_abs] at hpt
    norm_num at hpt
    exact hpt
  have h22 : Assumption22 F {u} (fun _ ↦ 0) := by
    rw [assumption22_def, isModulusOfContinuity_def]
    refine ⟨⟨fun _ _ _ _ _ ↦ le_rfl, rfl, tendsto_const_nhds⟩, ?_⟩
    intro _ _ δ _
    exact (Metric.modulusOfContinuity_const (X := Icc (0 : ℝ) 1) (10 : ℝ) δ).le
  have h23 : Assumption23 F ‖u‖ ‖c10‖ := by
    have himg : (fun _ : C(Icc (0 : ℝ) 1, ℝ) ↦ ‖c10‖) ''
        {v : C(Icc (0 : ℝ) 1, ℝ) | ‖v‖ ≤ ‖u‖} = {‖c10‖} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨u, le_rfl, rfl⟩
    rw [assumption23_def]; change BddAbove ((fun _ ↦ ‖c10‖) '' _) ∧ _
    rw [himg]; exact ⟨bddAbove_singleton, by simp⟩
  refine ⟨{u}, ‖u‖, Metric.modulusOfContinuity u, F, fun _ ↦ 0, ‖c10‖, p, u,
    singleton_assumption21 u, h22, h23, hp, Set.mem_singleton u, ?_⟩
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  simp only [M, Real.sqrt_one, mul_one, one_mul, div_self (by norm_num : (2 : ℝ) ≠ 0), mul_zero,
    add_zero]
  linarith

/-- **Refutation of the RNN Lipschitz bound without factor $T$** (`RNN_PAC_arxiv_corr.tex:451`,
`arXiv:2011.09573v4`): the proof of Theorem 3.1 asserts
$\|\mathsf{F}_{\Sigma,\xi}\|_{\mathrm{Lip}} \le |c|\,|b|\,e^{\|A\| T}$ from Lemma 4.3, omitting
the factor of $T$. On $T = 3$, $n = 1$, $\Sigma = (0, 1, 1)$, $\xi = 0$, $u_1 = 0$, and
$u_2 \equiv 1$, we have $\|u_2 - u_1\|_\infty = 1$ whereas
$\|\mathsf{F}_{\Sigma,\xi} u_2 - \mathsf{F}_{\Sigma,\xi} u_1\|_\infty \ge 3 \tanh 1 \ge 3/2 > 1$. -/
theorem refute_rnn_lip_without_T :
    ¬ (∀ (T : ℝ) (hT : 0 < T) (n : ℕ) (p : RNNParams n),
        lipNorm (rnnIOMap hT p) ≤ ‖p.c‖ * ‖p.b‖ * Real.exp (spectralNorm p.A * T)) := by
  intro hall
  let T : ℝ := 3
  have hT : 0 < T := by norm_num [T]
  let p : RNNParams 1 := ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0⟩
  let u₁ : C(Icc (0 : ℝ) T, ℝ) := 0
  let u₂ : C(Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ 1
  have hu_norm : ‖u₂ - u₁‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
      simp [u₁, u₂]
    · have hpt := ContinuousMap.norm_coe_le_norm (u₂ - u₁) ⟨0, le_rfl, hT.le⟩
      simpa [u₁, u₂] using hpt
  have hval1 : rnnIOMap hT p u₁ ⟨T, hT.le, le_rfl⟩ = 0 := by
    rw [rnnIOMap_apply_of_A_zero hT rfl]
    have htanh0 : tanhVec (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by ext i; simp [tanhVec_apply]
    simp [u₁, p, htanh0]
  have hval2 : rnnIOMap hT p u₂ ⟨T, hT.le, le_rfl⟩ = 3 * Real.tanh 1 := by
    rw [rnnIOMap_apply_of_A_zero hT rfl]
    have hinner : ∀ τ : ℝ,
        inner ℝ p.c (tanhVec (u₂ (projIcc 0 T hT.le τ) • p.b)) = Real.tanh 1 := by
      intro τ
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp [u₂, p]
    simp_rw [hinner]
    simp only [p, inner_zero_right, zero_add, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, T]
  have htanh_lb : (1 / 2 : ℝ) ≤ Real.tanh 1 := tanh_ge_half_on_Icc zero_le_one le_rfl
  have hdiff_lb : (3 / 2 : ℝ) ≤ ‖rnnIOMap hT p u₂ - rnnIOMap hT p u₁‖ := by
    have hpt := ContinuousMap.norm_coe_le_norm
      (rnnIOMap hT p u₂ - rnnIOMap hT p u₁) ⟨T, hT.le, le_rfl⟩
    rw [ContinuousMap.sub_apply, hval1, hval2, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at hpt
    linarith
  have hlip_le := (rnnIOMap_lip_exp hT p).1.norm_sub_le u₂ u₁
  rw [hu_norm, mul_one] at hlip_le
  have hspec := hall T hT 1 p
  have hc1 : ‖p.c‖ = 1 := by simp [p, vec1_norm]
  have hA0 : spectralNorm p.A = 0 := by simp [p]
  rw [hc1, hA0, zero_mul, Real.exp_zero, mul_one, mul_one] at hspec
  linarith

/-! ### Section 2: Public Disproofs of Theorem 3.1 and Theorem 3.2 -/

private noncomputable def sinSqInput (T R : ℝ) (k : ℕ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ R * Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t.1 / T) ^ 2, by fun_prop⟩

private lemma sinSqInput_bernstein_zero {T R : ℝ} (hT : 0 < T) {k : ℕ} (hk : 2 ≤ k) :
    bernsteinPolyFun hT (k - 1) (sinSqInput T R k) = 0 := by
  funext t
  rw [bernsteinPolyFun_def, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hkm1 : k - 1 ≠ 0 := by omega
  have hval : sinSqInput T R k (bernsteinNode hT (k - 1) i) = 0 := by
    simp only [sinSqInput, ContinuousMap.coe_mk, bernsteinNode_val_of_pos hT hkm1]
    have hkm1' : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkm1
    have harg : ((k - 1 : ℕ) : ℝ) * Real.pi * ((i : ℝ) * T / ((k - 1 : ℕ) : ℝ)) / T =
        (i : ℝ) * Real.pi := by
      field_simp [hT.ne', hkm1']
    rw [harg, Real.sin_nat_mul_pi]; norm_num
  rw [hval]; ring

private lemma sinSqInput_SMap_zero {T R : ℝ} (hT : 0 < T) {k : ℕ} (hk : 2 ≤ k) :
    SMap hT k (sinSqInput T R k) = 0 := by
  ext ℓ
  rw [SMap_apply, Pi.zero_apply, sinSqInput_bernstein_zero hT hk]
  exact iteratedDeriv_const_zero

private lemma sinSqInput_modulus_le {T R : ℝ} (hR : 0 ≤ R) (k : ℕ) (δ : ℝ) :
    Metric.modulusOfContinuity (sinSqInput T R k) δ ≤ R := by
  have hbdd : Bornology.IsBounded
      ((fun x : Icc (0 : ℝ) T ↦ sinSqInput T R k x) '' Set.univ) := by
    rw [Set.image_univ]; exact (isCompact_range (sinSqInput T R k).continuous).isBounded
  rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuityOn_le_iff hbdd hR]
  intro t₁ _ t₂ _ _
  simp only [sinSqInput, ContinuousMap.coe_mk, Real.norm_eq_abs]
  have hs1 : 0 ≤ Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t₁.1 / T) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t₂.1 / T) ^ 2 := sq_nonneg _
  have hb1 : Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t₁.1 / T) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_le_one (((k - 1 : ℕ) : ℝ) * Real.pi * t₁.1 / T)]
  have hb2 : Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t₂.1 / T) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_le_one (((k - 1 : ℕ) : ℝ) * Real.pi * t₂.1 / T)]
  rw [abs_le]
  constructor <;> nlinarith

private lemma sinSqInput_rnn_lower_bound {T R m₀ : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hm₀ : 0 ≤ m₀)
    (hmR : m₀ * R ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    let p : RNNParams 1 := ⟨0, WithLp.toLp 2 (fun _ ↦ m₀), WithLp.toLp 2 (fun _ ↦ m₀), 0⟩
    m₀ ^ 2 * R * T / 4 ≤ ‖rnnIOMap hT p (sinSqInput T R k)‖ := by
  intro p
  have hpt : |rnnIOMap hT p (sinSqInput T R k) ⟨T, hT.le, le_rfl⟩| ≤
      ‖rnnIOMap hT p (sinSqInput T R k)‖ :=
    ContinuousMap.norm_coe_le_norm (rnnIOMap hT p (sinSqInput T R k)) ⟨T, hT.le, le_rfl⟩
  refine le_trans ?_ ((le_abs_self _).trans hpt)
  rw [rnnIOMap_apply_of_A_zero hT rfl]
  simp only [p, inner_zero_right, zero_add]
  have hterm : ∀ τ ∈ Icc (0 : ℝ) T,
      m₀ ^ 2 * R / 2 * Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * τ / T) ^ 2 ≤
        inner ℝ p.c (tanhVec (sinSqInput T R k (projIcc 0 T hT.le τ) • p.b)) := by
    intro τ hτ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp only [star_trivial, p, tanhVec_apply, PiLp.smul_apply, smul_eq_mul,
      projIcc_of_mem hT.le hτ, sinSqInput, ContinuousMap.coe_mk]
    have hs0 : 0 ≤ Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * τ / T) ^ 2 := sq_nonneg _
    have hs1 : Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * τ / T) ^ 2 ≤ 1 :=
      Real.sin_sq_le_one _
    have harg0 : 0 ≤ R * Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * τ / T) ^ 2 * m₀ := by
      positivity
    have harg1 : R * Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * τ / T) ^ 2 * m₀ ≤ 1 := by
      calc
        R * Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * τ / T) ^ 2 * m₀
            ≤ R * 1 * m₀ := by gcongr
        _ = m₀ * R := by ring
        _ ≤ 1 := hmR
    have ht := tanh_ge_half_on_Icc harg0 harg1
    nlinarith
  have hint1 : IntervalIntegrable
      (fun τ ↦ m₀ ^ 2 * R / 2 * Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * τ / T) ^ 2)
      volume 0 T := (by fun_prop : Continuous _).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable
      (fun τ ↦ inner ℝ p.c (tanhVec (sinSqInput T R k (projIcc 0 T hT.le τ) • p.b)))
      volume 0 T := by
    have hcont : Continuous
        (fun τ ↦ inner ℝ p.c (tanhVec (sinSqInput T R k (projIcc 0 T hT.le τ) • p.b))) := by
      have hfn : (fun τ ↦ inner ℝ p.c (tanhVec (sinSqInput T R k (projIcc 0 T hT.le τ) • p.b))) =
          fun τ ↦ Real.tanh (sinSqInput T R k (projIcc 0 T hT.le τ) * m₀) * m₀ := by
        funext τ
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
        simp [p, tanhVec_apply]
      rw [hfn]
      exact (continuous_tanh_real'.comp
        (((sinSqInput T R k).continuous.comp continuous_projIcc).mul continuous_const)).mul
        continuous_const
    exact hcont.intervalIntegrable 0 T
  have hmono := intervalIntegral.integral_mono_on hT.le hint1 hint2 hterm
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_period hT (by omega : 1 ≤ k - 1)]
    at hmono
  linarith

/-- **Formal Disproof of Theorem 3.1 (`thm:riskbound`, `RNN_PAC_arxiv_corr.tex:223-231`,
`arXiv:2011.09573v4`)**.
Under all standing and local hypotheses (Assumptions 2.1, 2.2, and 2.3, Borel probability
measure $\mu$ supported on $\mathcal{U}$, $T > 0$, $n \ge 1$, $k \ge 2$), the claimed risk
bound fails on $T = 20$, $n = 1$, $k = 10000$,
$\mathcal{U} = \{t \mapsto \sin^2(9999\pi t / 20)\}$, $\mu = \delta_{u_0}$, $\mathsf{F} \equiv 0$,
and $(\Sigma, \xi) = ((0, 1, 1), 0)$, where the left-hand side is $\ge 5$ while the right-hand
side is $\le 2 + 0.8 + 0 + 0 = 2.8$. -/
theorem refute_thm_riskbound :
    ¬ (∀ (T : ℝ) (hT : 0 < T) (n : ℕ) (_ : 1 ≤ n) (k : ℕ) (_ : 2 ≤ k)
        [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)] [BorelSpace C(Icc (0 : ℝ) T, ℝ)]
        (U : Set C(Icc (0 : ℝ) T, ℝ)) (R : ℝ) (ωU : ℝ → ℝ)
        (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ)) (ωY : ℝ → ℝ) (γ : ℝ)
        (μ : Measure C(Icc (0 : ℝ) T, ℝ)) [IsProbabilityMeasure μ],
        μ Uᶜ = 0 → Assumption21 U R ωU → Assumption22 F U ωY → Assumption23 F R γ →
        ∀ (p : RNNParams n),
          supRisk F (rnnIOMap hT p) μ ≤
            2 * ωY (T / Real.sqrt k) +
              2 * ‖p.c‖ * ‖p.b‖ * Real.exp (spectralNorm p.A * T) * ωU (2 * T / Real.sqrt k) +
              4 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) +
              ∫ u, ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
                rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ ∂μ +
              ∫ u, ‖SStarMap T (k + 1) (jetMap k p (SMap hT k u)) -
                SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ ∂μ) := by
  intro hall
  let T : ℝ := 20
  have hT : 0 < T := by norm_num [T]
  let _ : MeasurableSpace C(Icc (0 : ℝ) T, ℝ) := borel _
  have _ : BorelSpace C(Icc (0 : ℝ) T, ℝ) := ⟨rfl⟩
  let u₀ : C(Icc (0 : ℝ) T, ℝ) := sinSqInput T 1 10000
  let F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ) := fun _ ↦ 0
  let μ : Measure C(Icc (0 : ℝ) T, ℝ) := Measure.dirac u₀
  let p : RNNParams 1 := ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0⟩
  have hsupp : μ ({u₀} : Set C(Icc (0 : ℝ) T, ℝ))ᶜ = 0 := by
    simp [μ, Measure.dirac_apply' _ (isClosed_singleton.measurableSet.compl)]
  have hspec := hall T hT 1 le_rfl 10000 (by omega) {u₀} ‖u₀‖ (Metric.modulusOfContinuity u₀)
    F (fun _ ↦ 0) 0 μ hsupp (singleton_assumption21 u₀) (zero_assumption22 {u₀})
    (zero_assumption23 (norm_nonneg u₀)) p
  have hlhs : 5 ≤ supRisk F (rnnIOMap hT p) μ := by
    rw [supRisk_def, integral_dirac]
    simp only [F, sub_zero]
    have hlb := sinSqInput_rnn_lower_bound (T := T) (R := 1) (m₀ := 1) hT zero_le_one
      zero_le_one (by norm_num) (k := 10000) (by omega)
    norm_num [T] at hlb
    exact hlb
  have hterm4 : ∫ u, ‖jetPolyIcc hT 10000 (rnnIOMap hT p (bernsteinOp hT (10000 - 1) u)) -
      rnnIOMap hT p (bernsteinOp hT (10000 - 1) u)‖ ∂μ = 0 := by
    rw [integral_dirac]
    have hB0 : bernsteinOp hT (10000 - 1) u₀ = 0 := by
      ext t
      rw [bernsteinOp_apply, sinSqInput_bernstein_zero hT (by omega), ContinuousMap.zero_apply,
        Pi.zero_apply]
    have hrnn0 : rnnIOMap hT p 0 = 0 := by
      ext t
      rw [rnnIOMap_apply_of_A_zero hT rfl]
      have htanh0 : tanhVec (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by ext i; simp [tanhVec_apply]
      simp [p, htanh0]
    rw [hB0, hrnn0, jetPolyIcc_zero hT 10000, sub_self, norm_zero]
  have hterm5 : ∫ u, ‖SStarMap T (10000 + 1) (jetMap 10000 p (SMap hT 10000 u)) -
      SStarMap T (10000 + 1) (SMap hT (10000 + 1) (F u))‖ ∂μ = 0 := by
    rw [integral_dirac]
    have hSu : SMap hT 10000 u₀ = 0 := sinSqInput_SMap_zero hT (by omega)
    have hjet0 : jetMap 10000 p 0 = 0 := jetMap_zero_of_A_zero_xi_zero 10000 rfl rfl
    have hS0 : SMap hT 10001 (0 : C(Icc (0 : ℝ) T, ℝ)) = 0 := by
      ext ℓ; rw [SMap_apply]
      have hB0 : bernsteinPolyFun hT 10000 (0 : C(Icc (0 : ℝ) T, ℝ)) = 0 := by
        funext t; simp [bernsteinPolyFun_def]
      rw [hB0]; exact iteratedDeriv_const_zero
    have hstar0 : SStarMap T 10001 (0 : Fin 10001 → ℝ) = 0 := by
      ext t; simp [SStarMap_apply, SStarPolyFun_def]
    simp [F, hSu, hjet0, hS0, hstar0]
  have hmod_le : Metric.modulusOfContinuity u₀ (2 * T / Real.sqrt (10000 : ℕ)) ≤ 1 :=
    sinSqInput_modulus_le zero_le_one 10000 _
  have hsqrt10000 : Real.sqrt (10000 : ℝ) = 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_div : Real.sqrt ((1 : ℝ) / (10000 : ℕ)) = 1 / 100 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; norm_num [hsqrt10000]
  have hc1 : ‖p.c‖ = 1 := by simp [p, vec1_norm]
  have hA0 : spectralNorm p.A = 0 := by simp [p]
  simp only [Nat.cast_one] at hspec
  rw [hterm4, hterm5, hc1, hA0, hsqrt_div] at hspec
  simp only [T, zero_mul, Real.exp_zero, mul_one, mul_zero, zero_add, add_zero] at hspec
  linarith

private lemma log_div_le_sqrt_inv {N : ℕ} (hN : 1 ≤ N) :
    Real.log N / (N : ℝ) ≤ 2 / Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hlog : Real.log N ≤ 2 * Real.sqrt N := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hNpos)
    have h2 : Real.log N = 2 * Real.log (Real.sqrt N) := by
      rw [Real.log_sqrt hNpos.le]; ring
    linarith
  rw [div_le_div_iff₀ hNpos (Real.sqrt_pos.mpr hNpos)]
  calc
    Real.log N * Real.sqrt N ≤ (2 * Real.sqrt N) * Real.sqrt N :=
      mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt N * Real.sqrt N) := by ring
    _ = 2 * N := by rw [hsq]

/-- **Formal Disproof of Theorem 3.2 (`thm:main`, `RNN_PAC_arxiv_corr.tex:241-254`,
`arXiv:2011.09573v4`)**.
For every candidate absolute constant $c > 0$, there exist $T = 200$, $n = 1$, $M = 1/80000$,
$k = 40000$, $\mathcal{U} = \{u_0\}$ with $u_0(t) = 80000 \sin^2(39999\pi t / 200)$, $R = \|u_0\|$,
$\omega_{\mathcal{U}} = \omega_{u_0}$, $\mathsf{F} \equiv 0$, $\omega_{\mathcal{Y}} \equiv 0$,
$\gamma = 0$, Borel probability measure $\mu = \delta_{u_0}$ supported on $\mathcal{U}$ satisfying
Assumptions 2.1–2.3, $\delta = 1/2$, $N \ge k(6 n^6 + 10 n^3 \log_2 k)$, and an exact ERM
minimizer $p_0 = (0, M, M, 0) \in \mathcal{F}(M)$ such that $\mathcal{L}(\hat{\mathsf{F}}) \ge
1/1600$ while the `v4` upper bound of `eq:ERMrisk` is strictly less than $1/1600$, so the bound
holds with probability $0 < 1 - \delta$. -/
theorem refute_thm_main :
    ¬ (∃ c : ℝ, 0 < c ∧
      ∀ (T : ℝ) (hT : 0 < T) (n : ℕ) (_ : 1 ≤ n) (M : ℝ) (_ : 0 < M) (k : ℕ) (hk : 2 ≤ k)
        [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)] [BorelSpace C(Icc (0 : ℝ) T, ℝ)]
        (U : Set C(Icc (0 : ℝ) T, ℝ)) (R : ℝ) (ωU : ℝ → ℝ)
        (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ)) (ωY : ℝ → ℝ) (γ : ℝ)
        (μ : Measure C(Icc (0 : ℝ) T, ℝ)) [IsProbabilityMeasure μ],
        μ Uᶜ = 0 → Assumption21 U R ωU → Assumption22 F U ωY → Assumption23 F R γ →
        ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∀ (N : ℕ), (N : ℝ) ≥ (k : ℝ) * (6 * (n : ℝ) ^ 6 + 10 * (n : ℝ) ^ 3 * Real.logb 2 k) →
        ∀ (hatParam : (Fin N → C(Icc (0 : ℝ) T, ℝ)) → RNNParams n),
          (∀ sample, (∀ i, sample i ∈ U) →
            IsERMMinimizer hT (by omega : 1 ≤ k) F sample M (hatParam sample)) →
          ((Measure.pi fun _ : Fin N ↦ μ)
            {sample | supRisk F (rnnIOMap hT (hatParam sample)) μ ≤
              4 * ωY (T / Real.sqrt k) +
                2 * M ^ 2 * Real.exp (M * T) * ωU (2 * T / Real.sqrt k) +
                6 * M * T * Real.exp (M * T) * Real.sqrt ((n : ℝ) / k) +
                2 * sSup ((fun p : RNNParams n ↦
                  ∫ u, ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
                    rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ ∂μ) '' rnnModelClass n M) +
                ermMinRisk n hT (by omega : 1 ≤ k) F μ M +
                c * (M * (M + Real.sqrt n * T) + γ) *
                  Real.sqrt (((k : ℝ) * ((n : ℝ) ^ 6 + (n : ℝ) ^ 3 * Real.logb 2 k) *
                    Real.log N + Real.log (1 / δ)) / N)}).toReal ≥ 1 - δ) := by
  rintro ⟨c, hc_pos, hall⟩
  let T : ℝ := 200
  have hT : 0 < T := by norm_num [T]
  let M : ℝ := 1 / 80000
  have hM : 0 < M := by norm_num [M]
  let k : ℕ := 40000
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let _ : MeasurableSpace C(Icc (0 : ℝ) T, ℝ) := borel _
  have _ : BorelSpace C(Icc (0 : ℝ) T, ℝ) := ⟨rfl⟩
  let u₀ : C(Icc (0 : ℝ) T, ℝ) := sinSqInput T 80000 k
  let F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ) := fun _ ↦ 0
  let μ : Measure C(Icc (0 : ℝ) T, ℝ) := Measure.dirac u₀
  let p₀ : RNNParams 1 := ⟨0, WithLp.toLp 2 (fun _ ↦ M), WithLp.toLp 2 (fun _ ↦ M), 0⟩
  have hp₀_mem : p₀ ∈ rnnModelClass 1 M := by
    simp [mem_rnnModelClass_iff, p₀, M, vec1_norm]
  have hsupp : μ ({u₀} : Set C(Icc (0 : ℝ) T, ℝ))ᶜ = 0 := by
    simp [μ, Measure.dirac_apply' _ (isClosed_singleton.measurableSet.compl)]
  have hS0 : SMap hT (k + 1) (0 : C(Icc (0 : ℝ) T, ℝ)) = 0 := by
    ext ℓ; rw [SMap_apply, Nat.add_sub_cancel]
    have hB0 : bernsteinPolyFun hT k (0 : C(Icc (0 : ℝ) T, ℝ)) = 0 := by
      funext t; simp [bernsteinPolyFun_def]
    rw [hB0]; exact iteratedDeriv_const_zero
  have hloss0 : ermLoss hT hk1 p₀ (SMap hT k u₀) (SMap hT (k + 1) (F u₀)) = 0 := by
    have hSu : SMap hT k u₀ = 0 := sinSqInput_SMap_zero hT hk2
    have hjet0 : jetMap k p₀ 0 = 0 := jetMap_zero_of_A_zero_xi_zero k rfl rfl
    have hstar0 : SStarMap T (k + 1) (0 : Fin (k + 1) → ℝ) = 0 := by
      ext t; simp [SStarMap_apply, SStarPolyFun_def]
    rw [ermLoss_def]
    have hfn : (fun j : Fin k ↦
        |SStarMap T (k + 1) (jetMap k p₀ (SMap hT k u₀)) (ermGrid hT hk1 j) -
          SStarMap T (k + 1) (SMap hT (k + 1) (F u₀)) (ermGrid hT hk1 j)|) = fun _ ↦ 0 := by
      funext j; simp [F, hSu, hjet0, hS0, hstar0]
    rw [hfn]; simp
  have hmin_zero : ermMinRisk 1 hT hk1 F μ M = 0 := by
    rw [ermMinRisk_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨p₀, hp₀_mem, ?_⟩
      · rintro _ ⟨p, _, rfl⟩
        dsimp only
        rw [ermExpectedRisk_def, integral_dirac]
        exact ermLoss_nonneg hT hk1 p _ _
      · dsimp only
        rw [ermExpectedRisk_def, integral_dirac]; exact hloss0
    · refine le_csInf ⟨_, ⟨p₀, hp₀_mem, rfl⟩⟩ ?_
      rintro _ ⟨p, _, rfl⟩
      dsimp only
      rw [ermExpectedRisk_def, integral_dirac]
      exact ermLoss_nonneg hT hk1 p _ _
  have hsSup_le : sSup ((fun p : RNNParams 1 ↦
      ∫ u, ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
        rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ ∂μ) '' rnnModelClass 1 M) ≤
      1 / 100000 := by
    refine csSup_le ⟨_, ⟨p₀, hp₀_mem, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    rw [integral_dirac]
    have hB0 : bernsteinOp hT (k - 1) u₀ = 0 := by
      ext t
      rw [bernsteinOp_apply, sinSqInput_bernstein_zero hT hk2, ContinuousMap.zero_apply,
        Pi.zero_apply]
    rw [hB0]
    have hrem := jetPolyIcc_rnnIOMap_zero_sub_le hT hM hp k
    have hpow : (200 * M * T) ^ k ≤ (1 : ℝ) :=
      pow_le_one₀ (by norm_num [M, T]) (by norm_num [M, T])
    have hden : (0 : ℝ) < ((k : ℝ) + 1) ^ 3 := by positivity
    calc
      ‖jetPolyIcc hT k (rnnIOMap hT p 0) - rnnIOMap hT p 0‖
          ≤ M * T * (200 * M * T) ^ k / ((k : ℝ) + 1) ^ 3 := hrem
      _ ≤ M * T * 1 / ((k : ℝ) + 1) ^ 3 := by gcongr
      _ ≤ 1 / 100000 := by norm_num [M, T, k]
  let A_const : ℝ := (k : ℝ) * ((1 : ℝ) ^ 6 + (1 : ℝ) ^ 3 * Real.logb 2 k)
  have hlogb_nn : 0 ≤ Real.logb 2 (k : ℝ) := Real.logb_nonneg one_lt_two (by norm_num [k])
  have hA_pos : 0 < A_const := by simp only [A_const]; positivity
  let B_val : ℝ := M * (M + Real.sqrt 1 * T) + 0
  have hB_pos : 0 < B_val := by norm_num [B_val, M, T]
  let K_req : ℝ := max ((k : ℝ) * (6 * (1 : ℝ) ^ 6 + 10 * (1 : ℝ) ^ 3 * Real.logb 2 k))
    ((10000 * c * B_val) ^ 4 * (2 * A_const + Real.log 2) ^ 2 + 2)
  obtain ⟨N, hN_ge⟩ := exists_nat_gt K_req
  have hN_sample : (N : ℝ) ≥ (k : ℝ) * (6 * (1 : ℝ) ^ 6 + 10 * (1 : ℝ) ^ 3 * Real.logb 2 k) :=
    le_trans (le_max_left _ _) hN_ge.le
  have hN_big : (10000 * c * B_val) ^ 4 * (2 * A_const + Real.log 2) ^ 2 + 2 < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hN_ge
  have hN1 : 1 ≤ N := by
    by_contra hlt; push Not at hlt
    have hN0 : (N : ℝ) = 0 := by exact_mod_cast Nat.lt_one_iff.mp hlt
    have hpos : (0 : ℝ) < (10000 * c * B_val) ^ 4 * (2 * A_const + Real.log 2) ^ 2 + 2 := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    linarith
  have hERM : ∀ sample : Fin N → C(Icc (0 : ℝ) T, ℝ),
      (∀ i, sample i ∈ ({u₀} : Set C(Icc (0 : ℝ) T, ℝ))) →
      IsERMMinimizer hT hk1 F sample M p₀ := by
    intro sample hmem
    rw [isERMMinimizer_def]
    refine ⟨hp₀_mem, fun p _ ↦ ?_⟩
    rw [ermEmpiricalRisk_def, ermEmpiricalRisk_def]
    have h0 : ∑ i : Fin N,
        ermLoss hT hk1 p₀ (SMap hT k (sample i)) (SMap hT (k + 1) (F (sample i))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Set.mem_singleton_iff.mp (hmem i)]; exact hloss0
    rw [h0, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ermLoss_nonneg hT hk1 p _ _)
  have hspec := hall T hT 1 le_rfl M hM k hk2 {u₀} ‖u₀‖ (Metric.modulusOfContinuity u₀)
    F (fun _ ↦ 0) 0 μ hsupp (singleton_assumption21 u₀) (zero_assumption22 {u₀})
    (zero_assumption23 (norm_nonneg u₀)) (1 / 2) (by norm_num) (by norm_num)
    N (by simpa using hN_sample) (fun _ ↦ p₀) hERM
  have hlhs : (1 / 1600 : ℝ) ≤ supRisk F (rnnIOMap hT p₀) μ := by
    rw [supRisk_def, integral_dirac]
    simp only [F, sub_zero]
    have hlb := sinSqInput_rnn_lower_bound (T := T) (R := 80000) (m₀ := M) hT (by norm_num)
      hM.le (by norm_num [M]) hk2
    norm_num [T, M] at hlb
    exact hlb
  have hest_lt : c * B_val * Real.sqrt ((A_const * Real.log N + Real.log (1 / (1 / 2 : ℝ))) / N) <
      1 / 10000 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hfrac : (A_const * Real.log N + Real.log 2) / (N : ℝ) ≤
        (2 * A_const + Real.log 2) / Real.sqrt N := by
      have h1 : A_const * (Real.log N / (N : ℝ)) ≤ A_const * (2 / Real.sqrt N) :=
        mul_le_mul_of_nonneg_left (log_div_le_sqrt_inv hN1) hA_pos.le
      have h2 : Real.log 2 / (N : ℝ) ≤ Real.log 2 / Real.sqrt N := by
        refine div_le_div_of_nonneg_left hlog2_pos.le (Real.sqrt_pos.mpr hNpos) ?_
        have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
        calc Real.sqrt N ≤ Real.sqrt N * Real.sqrt N :=
              le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr h1N)
          _ = N := Real.mul_self_sqrt hNpos.le
      have : (A_const * Real.log N + Real.log 2) / (N : ℝ) =
          A_const * (Real.log N / (N : ℝ)) + Real.log 2 / (N : ℝ) := by ring
      have : (2 * A_const + Real.log 2) / Real.sqrt N =
          A_const * (2 / Real.sqrt N) + Real.log 2 / Real.sqrt N := by ring
      linarith
    have hsqrtN_big : (10000 * c * B_val) ^ 2 * (2 * A_const + Real.log 2) < Real.sqrt N := by
      have hl : 0 ≤ (10000 * c * B_val) ^ 2 * (2 * A_const + Real.log 2) := by positivity
      rw [← Real.sqrt_sq hl]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      calc
        ((10000 * c * B_val) ^ 2 * (2 * A_const + Real.log 2)) ^ 2
            = (10000 * c * B_val) ^ 4 * (2 * A_const + Real.log 2) ^ 2 := by ring
        _ < (N : ℝ) := by linarith
    have hdiv_lt : (2 * A_const + Real.log 2) / Real.sqrt N < 1 / (10000 * c * B_val) ^ 2 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hNpos) (by positivity)]
      linarith
    have hsqrt_lt : Real.sqrt ((A_const * Real.log N + Real.log (1 / (1 / 2 : ℝ))) / N) <
        1 / (10000 * c * B_val) := by
      rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
      calc
        Real.sqrt ((A_const * Real.log N + Real.log 2) / N)
            ≤ Real.sqrt ((2 * A_const + Real.log 2) / Real.sqrt N) := Real.sqrt_le_sqrt hfrac
        _ < Real.sqrt (1 / (10000 * c * B_val) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) hdiv_lt
        _ = 1 / (10000 * c * B_val) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt (mul_pos hc_pos hB_pos)
    have hsimp : c * B_val * (1 / (10000 * c * B_val)) = 1 / 10000 := by
      field_simp [hc_pos.ne', hB_pos.ne']
    linarith
  have hrhs_lt : 4 * (0 : ℝ) +
      2 * M ^ 2 * Real.exp (M * T) * Metric.modulusOfContinuity u₀ (2 * T / Real.sqrt k) +
      6 * M * T * Real.exp (M * T) * Real.sqrt ((1 : ℝ) / k) +
      2 * sSup ((fun p : RNNParams 1 ↦
        ∫ u, ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
          rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ ∂μ) '' rnnModelClass 1 M) +
      ermMinRisk 1 hT hk1 F μ M +
      c * (M * (M + Real.sqrt 1 * T) + 0) *
        Real.sqrt (((k : ℝ) * ((1 : ℝ) ^ 6 + (1 : ℝ) ^ 3 * Real.logb 2 k) *
          Real.log N + Real.log (1 / (1 / 2 : ℝ))) / N) < 1 / 1600 := by
    have hmod_le : Metric.modulusOfContinuity u₀ (2 * T / Real.sqrt k) ≤ 80000 :=
      sinSqInput_modulus_le (by norm_num) k _
    have hexp : Real.exp (M * T) < 3 := by
      have hle : Real.exp (M * T) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num [M, T])
      linarith [Real.exp_one_lt_d9]
    have hsqrtk : Real.sqrt ((1 : ℝ) / k) = 1 / 200 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        show (k : ℝ) = 200 ^ 2 by norm_num [k], Real.sqrt_sq (by norm_num)]
    have hterm2 : 2 * M ^ 2 * Real.exp (M * T) *
        Metric.modulusOfContinuity u₀ (2 * T / Real.sqrt k) ≤ 6 / 80000 := by
      have hm0 : 0 ≤ Metric.modulusOfContinuity u₀ (2 * T / Real.sqrt k) :=
        Metric.modulusOfContinuity_nonneg _ _
      calc
        2 * M ^ 2 * Real.exp (M * T) * Metric.modulusOfContinuity u₀ (2 * T / Real.sqrt k)
            ≤ 2 * M ^ 2 * 3 * 80000 := by gcongr
        _ = 6 / 80000 := by norm_num [M]
    have hterm3 : 6 * M * T * Real.exp (M * T) * Real.sqrt ((1 : ℝ) / k) ≤ 18 / 80000 := by
      rw [hsqrtk]
      calc
        6 * M * T * Real.exp (M * T) * (1 / 200 : ℝ)
            ≤ 6 * M * T * 3 * (1 / 200 : ℝ) := by gcongr
        _ = 18 / 80000 := by norm_num [M, T]
    have hterm4 : 2 * sSup ((fun p : RNNParams 1 ↦
        ∫ u, ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
          rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ ∂μ) '' rnnModelClass 1 M) ≤
        2 / 100000 := by
      linarith
    rw [hmin_zero]
    change _ + _ + _ + _ + 0 + c * B_val *
      Real.sqrt ((A_const * Real.log N + Real.log (1 / (1 / 2 : ℝ))) / N) < 1 / 1600
    linarith
  simp only [Nat.cast_one] at hspec
  have hempty :
      {sample : Fin N → C(Icc (0 : ℝ) T, ℝ) |
        supRisk F (rnnIOMap hT p₀) μ ≤
          4 * (0 : ℝ) +
            2 * M ^ 2 * Real.exp (M * T) * Metric.modulusOfContinuity u₀ (2 * T / Real.sqrt k) +
            6 * M * T * Real.exp (M * T) * Real.sqrt ((1 : ℝ) / k) +
            2 * sSup ((fun p : RNNParams 1 ↦
              ∫ u, ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
                rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ ∂μ) '' rnnModelClass 1 M) +
            ermMinRisk 1 hT hk1 F μ M +
            c * (M * (M + Real.sqrt 1 * T) + 0) *
              Real.sqrt (((k : ℝ) * ((1 : ℝ) ^ 6 + (1 : ℝ) ^ 3 * Real.logb 2 k) *
                Real.log N + Real.log (1 / (1 / 2 : ℝ))) / N)} = ∅ := by
    ext sample
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hrhs_lt hlhs
  rw [hempty, measure_empty, ENNReal.toReal_zero] at hspec
  norm_num at hspec

end Papers.arxiv_2011_09573

end
