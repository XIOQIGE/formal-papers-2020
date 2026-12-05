module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13105.VectorNormLocalSecond

/-!
# Global and Fixed-Space Vector-Norm Error Bounds for Time-Dependent Trotter Schemes

Formalization of the fixed-space local theorem and the global vector-norm error bounds of
Section 5.2 ( and
) of Dong An, Di Fang, and Lin Lin, *Time-dependent unbounded
Hamiltonian simulation with vector norm scaling* (`arXiv:2012.13105v1`).

Telescoping the uniform local vector-norm bounds (`VectorNormLocalSecond`) along the exact
trajectory via time-shift invariance yields both uniform and fixed-space global vector-norm error
bounds in the standard Hilbert norm and in `rescaledNorm` on `EuclideanSpace ℂ ι`.

## Main declarations

- **Fixed-space local vector-norm error bounds**:
  `trotter_vector_norm_error_bound_local`.
- **Uniform and fixed-space global vector-norm error bounds**:
  `vector_norm_global_error_uniform`, `rescaledNorm_global_error_uniform`,
  `trotter_vector_norm_error_bound_global`, `trotter_rescaledNorm_error_bound_global`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 5.2:
  -  (`main.tex:813-833`):
    `trotter_vector_norm_error_bound_local` (plus uniform theorems re-exported from
    `VectorNormLocalFirst` and `VectorNormLocalSecond`).
  -  (`main.tex:839-875`):
    `vector_norm_global_error_uniform`, `rescaledNorm_global_error_uniform`,
    `trotter_vector_norm_error_bound_global`, `trotter_rescaledNorm_error_bound_global`.

## Formalization Notes

None.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Private Shift, Telescoping, and Control-Bound Helpers -/

section GlobalHelpers

private lemma deriv_comp_const_add_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (a τ : ℝ) : deriv (fun u ↦ f (a + u)) τ = deriv f (a + τ) := by
  have h1 : HasDerivAt f (deriv f (a + τ)) (a + τ) :=
    (hf.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ ↦ a + u) 1 τ := by
    simpa using (hasDerivAt_id τ).const_add a
  change deriv (f ∘ fun u ↦ a + u) τ = deriv f (a + τ)
  simpa only [mul_one] using (h1.comp τ h2).deriv

private lemma iteratedDeriv_two_comp_const_add {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (a τ : ℝ) : iteratedDeriv 2 (fun u ↦ f (a + u)) τ = iteratedDeriv 2 f (a + τ) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by decide)
  have hdf1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  have hfn : deriv (fun u ↦ f (a + u)) = fun u ↦ deriv f (a + u) :=
    funext fun u ↦ deriv_comp_const_add_of_contDiff_one hf1 a u
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hfn]
  exact deriv_comp_const_add_of_contDiff_one hdf1 a τ

private lemma foldl_exactPropagator_eq {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (H₁ H₂ : B) (L : ℕ) (T : ℝ) (l : ℕ) :
    (List.range l).foldl
        (fun acc j ↦ exactPropagator f₁ f₂ H₁ H₂ (((j + 1 : ℕ) : ℝ) * T / (L : ℝ))
          ((j : ℝ) * T / (L : ℝ)) * acc) 1 =
      exactPropagator f₁ f₂ H₁ H₂ ((l : ℝ) * T / (L : ℝ)) 0 := by
  induction l with
  | zero => simp [exactPropagator_self hf₁ hf₂ H₁ H₂]
  | succ l ih =>
      rw [discretePropagator_prefix_succ, ih,
        exactPropagator_comp hf₁ hf₂ H₁ H₂ _ ((l : ℝ) * T / (L : ℝ)) 0]

private lemma norm_discretePropagator_apply_sub_exact_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) {H₁ H₂ : E →L[ℂ] E} {stepOp : ℝ → ℝ → E →L[ℂ] E}
    (hU : ∀ t₂ t₁, stepOp t₂ t₁ ∈ unitary (E →L[ℂ] E)) {T : ℝ} {L : ℕ} (hL : 0 < L) {η : ℝ}
    (ψ₀ : E)
    (hstep : ∀ l < L,
      let a := (l : ℝ) * T / (L : ℝ)
      let h := T / (L : ℝ)
      ‖(stepOp (a + h) a - exactPropagator f₁ f₂ H₁ H₂ (a + h) a)
        (exactPropagator f₁ f₂ H₁ H₂ a 0 ψ₀)‖ ≤ η) :
    ‖discretePropagator stepOp L T ψ₀ - exactPropagator f₁ f₂ H₁ H₂ T 0 ψ₀‖ ≤ (L : ℝ) * η := by
  rw [← discretePropagator_exactPropagator hf₁ hf₂ H₁ H₂ hL.ne' T]
  calc ‖discretePropagator stepOp L T ψ₀ -
          discretePropagator (exactPropagator f₁ f₂ H₁ H₂) L T ψ₀‖
      ≤ ∑ l ∈ Finset.range L,
          ‖(stepOp (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) -
            exactPropagator f₁ f₂ H₁ H₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ))
              ((l : ℝ) * T / (L : ℝ)))
            ((List.range l).foldl
              (fun acc j ↦ exactPropagator f₁ f₂ H₁ H₂ (((j + 1 : ℕ) : ℝ) * T / (L : ℝ))
                ((j : ℝ) * T / (L : ℝ)) * acc) 1 ψ₀)‖ :=
        norm_discretePropagator_apply_sub_le (fun l _ ↦ hU _ _) ψ₀
    _ ≤ ∑ _l ∈ Finset.range L, η := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [foldl_exactPropagator_eq hf₁ hf₂ H₁ H₂ L T l]
        have ha : ((l + 1 : ℕ) : ℝ) * T / (L : ℝ) = (l : ℝ) * T / (L : ℝ) + T / (L : ℝ) := by
          push_cast; ring
        simpa only [ha] using hstep l (Finset.mem_range.mp hl)
    _ = (L : ℝ) * η := by simp

private lemma mul_supNormIcc_le {g : ℝ → ℝ} {T s : ℝ} (hs : 0 ≤ s)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    s * supNormIcc g T ≤ supNormIcc (fun t ↦ s * g t) T := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [zero_mul]; exact supNormIcc_nonneg _ _
  · rw [← le_div_iff₀' hs_pos]
    refine supNormIcc_le_of_forall (div_nonneg (supNormIcc_nonneg _ _) hs_pos.le) fun t ht ↦ ?_
    rw [le_div_iff₀' hs_pos]
    have hcont : ContinuousOn (fun τ ↦ s * g τ) (Set.Icc 0 T) := continuousOn_const.mul hg
    have habs := abs_le_supNormIcc hcont ht
    simpa only [abs_mul, abs_of_pos hs_pos] using habs

private lemma contDiff_two_supNormIcc_bounds {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) {T : ℝ} :
    (∀ t ∈ Set.Icc 0 T, |f₁ t| + |f₂ t| ≤ supNormIcc f₁ T + supNormIcc f₂ T) ∧
    (∀ t ∈ Set.Icc 0 T,
      |deriv f₁ t| ≤ max (supNormIcc (deriv f₁) T) (supNormIcc (deriv f₂) T) ∧
      |deriv f₂ t| ≤ max (supNormIcc (deriv f₁) T) (supNormIcc (deriv f₂) T)) ∧
    (∀ t ∈ Set.Icc 0 T,
      |iteratedDeriv 2 f₁ t| ≤
        max (supNormIcc (iteratedDeriv 2 f₁) T) (supNormIcc (iteratedDeriv 2 f₂) T) ∧
      |iteratedDeriv 2 f₂ t| ≤
        max (supNormIcc (iteratedDeriv 2 f₁) T) (supNormIcc (iteratedDeriv 2 f₂) T)) := by
  have hdf1_c := (hf₁.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
  have hdf2_c := (hf₂.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
  have hddf1_c := hf₁.continuous_iteratedDeriv (m := 2) le_rfl
  have hddf2_c := hf₂.continuous_iteratedDeriv (m := 2) le_rfl
  refine ⟨fun t ht ↦ add_le_add (abs_le_supNormIcc hf₁.continuous.continuousOn ht)
      (abs_le_supNormIcc hf₂.continuous.continuousOn ht),
    fun t ht ↦ ⟨(abs_le_supNormIcc hdf1_c.continuousOn ht).trans (le_max_left _ _),
      (abs_le_supNormIcc hdf2_c.continuousOn ht).trans (le_max_right _ _)⟩,
    fun t ht ↦ ⟨(abs_le_supNormIcc hddf1_c.continuousOn ht).trans (le_max_left _ _),
      (abs_le_supNormIcc hddf2_c.continuousOn ht).trans (le_max_right _ _)⟩⟩

private lemma fixed_space_uniform_params {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (H₂ : E →L[ℂ] E) (C₁ C₂ : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (T : ℝ) :
    0 ≤ supNormIcc f₁ T + supNormIcc f₂ T ∧
    0 ≤ max (supNormIcc (deriv f₁) T) (supNormIcc (deriv f₂) T) ∧
    0 ≤ max (supNormIcc (iteratedDeriv 2 f₁) T) (supNormIcc (iteratedDeriv 2 f₂) T) ∧
    0 ≤ max C₁ 0 ∧ 0 ≤ max C₂ 0 ∧ 0 ≤ ‖H₂‖ ∧
    (∀ t ∈ Set.Icc 0 T, |f₁ t| + |f₂ t| ≤ supNormIcc f₁ T + supNormIcc f₂ T) ∧
    (∀ t ∈ Set.Icc 0 T,
      |deriv f₁ t| ≤ max (supNormIcc (deriv f₁) T) (supNormIcc (deriv f₂) T) ∧
      |deriv f₂ t| ≤ max (supNormIcc (deriv f₁) T) (supNormIcc (deriv f₂) T)) ∧
    (∀ t ∈ Set.Icc 0 T,
      |iteratedDeriv 2 f₁ t| ≤
        max (supNormIcc (iteratedDeriv 2 f₁) T) (supNormIcc (iteratedDeriv 2 f₂) T) ∧
      |iteratedDeriv 2 f₂ t| ≤
        max (supNormIcc (iteratedDeriv 2 f₁) T) (supNormIcc (iteratedDeriv 2 f₂) T)) := by
  obtain ⟨hb0, hb1, hb2⟩ := contDiff_two_supNormIcc_bounds hf₁ hf₂ (T := T)
  exact ⟨add_nonneg (supNormIcc_nonneg _ _) (supNormIcc_nonneg _ _),
    le_trans (supNormIcc_nonneg _ _) (le_max_left _ _),
    le_trans (supNormIcc_nonneg _ _) (le_max_left _ _),
    le_max_right _ _, le_max_right _ _, norm_nonneg H₂, hb0, hb1, hb2⟩

end GlobalHelpers

/-! ### Fixed-Space Local and Global Vector-Norm Error Bounds -/

section GlobalBounds

/-- **Local vector-norm error bounds**:
on a fixed complex Hilbert space `E` with self-adjoint `H₂`, constants `C₁, C₂ : ℝ`, `C²` controls
`f₁, f₂`, and horizon `T : ℝ`, there exists `C > 0` independent of `H₁, D₁, h, v` such that all
four local vector-norm error bounds hold whenever `0 ≤ h ≤ T` and
`h * (‖f₁‖_∞ + ‖f₂‖_∞) * (C₁ + ‖H₂‖) ≤ 1 / 2`. -/
theorem trotter_vector_norm_error_bound_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₂ : E →L[ℂ] E} (hH₂ : IsSelfAdjoint H₂)
    (C₁ C₂ : ℝ) {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (T : ℝ) :
    ∃ C > 0,
      ∀ {H₁ D₁ : E →L[ℂ] E}, HasCommutatorBound H₁ H₂ D₁ C₁ C₂ →
        ∀ {h : ℝ}, 0 ≤ h → h ≤ T →
          h * (supNormIcc f₁ T + supNormIcc f₂ T) * (C₁ + ‖H₂‖) ≤ 1 / 2 →
          ∀ v : E,
            ‖stdTrotter1 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
              C * h ^ 2 * (‖H₁ v‖ + ‖v‖) ∧
            ‖genTrotter1 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
              C * h ^ 2 * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖) ∧
            ‖stdTrotter2 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
              C * h ^ 3 * (‖H₁ v‖ + ‖v‖) ∧
            ‖genTrotter2 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
              C * h ^ 3 * (‖H₁ v‖ + ‖v‖) := by
  obtain ⟨h0, h1, h2, hC1, hC2, hH, hb0, hb1, hb2⟩ :=
    fixed_space_uniform_params H₂ C₁ C₂ hf₁ hf₂ T
  obtain ⟨C, hC_pos, hC⟩ := vector_norm_local_error_uniform _ _ _ _ _ _ h0 h1 h2 hC1 hC2 hH
  refine ⟨C, hC_pos, fun {H₁ D₁} hcomm {h} hh hhT hh_small v ↦ ?_⟩
  have hC₁_eq : max C₁ 0 = C₁ := max_eq_left hcomm.hC₁_nonneg
  have hC₂_eq : max C₂ 0 = C₂ := max_eq_left hcomm.hC₂_nonneg
  exact hC (by rwa [hC₁_eq, hC₂_eq]) hH₂ le_rfl hf₁ hf₂ hh (by rwa [hC₁_eq])
    (fun t ht ↦ hb0 t ⟨ht.1, ht.2.trans hhT⟩)
    (fun t ht ↦ hb1 t ⟨ht.1, ht.2.trans hhT⟩)
    (fun t ht ↦ hb2 t ⟨ht.1, ht.2.trans hhT⟩) v

/-- **Master uniform global vector-norm error bounds**:
for nonnegative scalar bounds `(M₀, M₁, M₂)` and commutator/potential bounds `(C₁, C₂, B₂)`, there
exists a single constant `C > 0` independent of the Hilbert space `E`, the operators `H₁, H₂, D₁`,
the `C²` controls `f₁, f₂`, the evolution time `T ≥ 0`, the step count `L > 0`, and the initial
state `ψ₀`, such that all four global vector-norm error bounds hold simultaneously along the exact
trajectory `ψ t = exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀`. -/
theorem vector_norm_global_error_uniform.{u} (M₀ M₁ M₂ C₁ C₂ B₂ : ℝ) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB₂ : 0 ≤ B₂) :
    ∃ C > 0,
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {H₁ H₂ D₁ : E →L[ℂ] E},
        HasCommutatorBound H₁ H₂ D₁ C₁ C₂ → IsSelfAdjoint H₂ → ‖H₂‖ ≤ B₂ →
        ∀ {f₁ f₂ : ℝ → ℝ}, ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ →
          ∀ {T : ℝ}, 0 ≤ T → ∀ {L : ℕ}, 0 < L →
            (T / (L : ℝ)) * M₀ * (C₁ + B₂) ≤ 1 / 2 →
            (∀ t ∈ Set.Icc 0 T, |f₁ t| + |f₂ t| ≤ M₀) →
            (∀ t ∈ Set.Icc 0 T, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁) →
            (∀ t ∈ Set.Icc 0 T, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂) →
            ∀ ψ₀ : E,
              let ψ : ℝ → E := fun t ↦ exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀
              ‖discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T‖ ≤
                C * (T ^ 2 / (L : ℝ)) *
                  (supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T + ‖ψ₀‖) ∧
              ‖discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T‖ ≤
                C * (T ^ 2 / (L : ℝ)) *
                  (supNormIcc (fun t ↦ Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖)) T + ‖ψ₀‖) ∧
              ‖discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T‖ ≤
                C * (T ^ 3 / (L : ℝ) ^ 2) *
                  (supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T + ‖ψ₀‖) ∧
              ‖discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T‖ ≤
                C * (T ^ 3 / (L : ℝ) ^ 2) *
                  (supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T + ‖ψ₀‖) := by
  obtain ⟨C, hC_pos, hloc⟩ :=
    vector_norm_local_error_uniform.{u} M₀ M₁ M₂ C₁ C₂ B₂ hM₀ hM₁ hM₂ hC₁ hC₂ hB₂
  refine ⟨C, hC_pos, fun {E} _ _ _ {H₁ H₂ D₁} hcomm hH₂ hH₂_le {f₁ f₂} hf₁ hf₂ {T} hT {L} hL
    hh_small hf₀ hf₁' hf₂'' ψ₀ ↦ ?_⟩
  intro ψ
  set h := T / (L : ℝ)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
  have hh : 0 ≤ h := div_nonneg hT hL_pos.le
  have hf1_c := hf₁.continuous
  have hf2_c := hf₂.continuous
  have hH₁_sa := hcomm.isSelfAdjoint_left
  have hψ_cont : Continuous ψ :=
    (continuous_exactPropagator_left hf1_c hf2_c H₁ H₂ 0).clm_apply continuous_const
  have hH1ψ_cont : Continuous fun t ↦ ‖H₁ (ψ t)‖ := (H₁.continuous.comp hψ_cont).norm
  have hsqrt_cont : Continuous fun t ↦ Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖) :=
    Real.continuous_sqrt.comp (continuous_const.mul hH1ψ_cont)
  have hstep_all : ∀ l < L,
      let a := (l : ℝ) * T / (L : ℝ)
      ‖(stdTrotter1 f₁ f₂ H₁ H₂ (a + h) a - exactPropagator f₁ f₂ H₁ H₂ (a + h) a) (ψ a)‖ ≤
        C * h ^ 2 * (supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T + ‖ψ₀‖) ∧
      ‖(genTrotter1 f₁ f₂ H₁ H₂ (a + h) a - exactPropagator f₁ f₂ H₁ H₂ (a + h) a) (ψ a)‖ ≤
        C * h ^ 2 * (supNormIcc (fun t ↦ Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖)) T + ‖ψ₀‖) ∧
      ‖(stdTrotter2 f₁ f₂ H₁ H₂ (a + h) a - exactPropagator f₁ f₂ H₁ H₂ (a + h) a) (ψ a)‖ ≤
        C * h ^ 3 * (supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T + ‖ψ₀‖) ∧
      ‖(genTrotter2 f₁ f₂ H₁ H₂ (a + h) a - exactPropagator f₁ f₂ H₁ H₂ (a + h) a) (ψ a)‖ ≤
        C * h ^ 3 * (supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T + ‖ψ₀‖) := by
    intro l hl
    set a := (l : ℝ) * T / (L : ℝ)
    have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg (Nat.cast_nonneg l) hT) hL_pos.le
    have ha_h_le : a + h ≤ T := by
      have hsucc : ((l + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hl
      have heq : a + h = ((l + 1 : ℕ) : ℝ) * T / (L : ℝ) := by dsimp [a, h]; push_cast; ring
      rw [heq, div_le_iff₀ hL_pos]
      linarith [mul_le_mul_of_nonneg_right hsucc hT]
    have ha_mem : a ∈ Set.Icc 0 T := ⟨ha_nn, by linarith⟩
    have hshift : ∀ τ ∈ Set.Icc 0 h, a + τ ∈ Set.Icc 0 T := fun τ hτ ↦
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hf1_1 : ContDiff ℝ 1 f₁ := hf₁.of_le (by decide)
    have hf2_1 : ContDiff ℝ 1 f₂ := hf₂.of_le (by decide)
    have hs₁ : ContDiff ℝ 2 (fun τ ↦ f₁ (a + τ)) := hf₁.comp (contDiff_const.add contDiff_id)
    have hs₂ : ContDiff ℝ 2 (fun τ ↦ f₂ (a + τ)) := hf₂.comp (contDiff_const.add contDiff_id)
    have h4 := hloc hcomm hH₂ hH₂_le hs₁ hs₂ hh hh_small
      (fun τ hτ ↦ hf₀ (a + τ) (hshift τ hτ))
      (fun τ hτ ↦ by
        rw [deriv_comp_const_add_of_contDiff_one hf1_1,
          deriv_comp_const_add_of_contDiff_one hf2_1]
        exact hf₁' (a + τ) (hshift τ hτ))
      (fun τ hτ ↦ by
        rw [iteratedDeriv_two_comp_const_add hf₁, iteratedDeriv_two_comp_const_add hf₂]
        exact hf₂'' (a + τ) (hshift τ hτ))
      (ψ a)
    have hnorm_a : ‖ψ a‖ = ‖ψ₀‖ := norm_exactPropagator_apply hf1_c hf2_c hH₁_sa hH₂ a 0 ψ₀
    have hH1_le : ‖H₁ (ψ a)‖ ≤ supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T := by
      simpa only [abs_of_nonneg (norm_nonneg _)] using
        abs_le_supNormIcc hH1ψ_cont.continuousOn ha_mem
    have hsqrt_le : Real.sqrt (‖ψ a‖ * ‖H₁ (ψ a)‖) ≤
        supNormIcc (fun t ↦ Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖)) T := by
      rw [hnorm_a]
      simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using
        abs_le_supNormIcc hsqrt_cont.continuousOn ha_mem
    rw [stdTrotter1_shift, genTrotter1_shift, stdTrotter2_shift, genTrotter2_shift,
      exactPropagator_shift hf1_c hf2_c H₁ H₂ a hh] at h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact h4.1.trans (mul_le_mul_of_nonneg_left (by linarith [hnorm_a]) (by positivity))
    · exact h4.2.1.trans (mul_le_mul_of_nonneg_left (by linarith [hnorm_a]) (by positivity))
    · exact h4.2.2.1.trans (mul_le_mul_of_nonneg_left (by linarith [hnorm_a]) (by positivity))
    · exact h4.2.2.2.trans (mul_le_mul_of_nonneg_left (by linarith [hnorm_a]) (by positivity))
  have h1_scale : ∀ R : ℝ, (L : ℝ) * (C * h ^ 2 * R) = C * (T ^ 2 / (L : ℝ)) * R := fun R ↦ by
    dsimp [h]; field_simp
  have h2_scale : ∀ R : ℝ, (L : ℝ) * (C * h ^ 3 * R) = C * (T ^ 3 / (L : ℝ) ^ 2) * R := fun R ↦ by
    dsimp [h]; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1_scale]
    exact norm_discretePropagator_apply_sub_exact_le hf1_c hf2_c
      (fun t₂ t₁ ↦ stdTrotter1_mem_unitary f₁ f₂ hH₁_sa hH₂ t₂ t₁) hL ψ₀
      fun l hl ↦ (hstep_all l hl).1
  · rw [← h1_scale]
    exact norm_discretePropagator_apply_sub_exact_le hf1_c hf2_c
      (fun t₂ t₁ ↦ genTrotter1_mem_unitary f₁ f₂ hH₁_sa hH₂ t₂ t₁) hL ψ₀
      fun l hl ↦ (hstep_all l hl).2.1
  · rw [← h2_scale]
    exact norm_discretePropagator_apply_sub_exact_le hf1_c hf2_c
      (fun t₂ t₁ ↦ stdTrotter2_mem_unitary f₁ f₂ hH₁_sa hH₂ t₂ t₁) hL ψ₀
      fun l hl ↦ (hstep_all l hl).2.2.1
  · rw [← h2_scale]
    exact norm_discretePropagator_apply_sub_exact_le hf1_c hf2_c
      (fun t₂ t₁ ↦ genTrotter2_mem_unitary f₁ f₂ hH₁_sa hH₂ t₂ t₁) hL ψ₀
      fun l hl ↦ (hstep_all l hl).2.2.2

/-- **Master uniform global rescaled-norm error bounds ( in
`rescaledNorm`)**: counterpart of `vector_norm_global_error_uniform` on `EuclideanSpace ℂ ι`
measured in `rescaledNorm`, with preconstant `C > 0` independent of `ι`, `H₁, H₂, D₁`, `f₁, f₂`,
`T`, `L`, and `ψ₀`. -/
theorem rescaledNorm_global_error_uniform.{u} (M₀ M₁ M₂ C₁ C₂ B₂ : ℝ) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB₂ : 0 ≤ B₂) :
    ∃ C > 0,
      ∀ {ι : Type u} [Fintype ι]
        {H₁ H₂ D₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι},
        HasCommutatorBound H₁ H₂ D₁ C₁ C₂ → IsSelfAdjoint H₂ → ‖H₂‖ ≤ B₂ →
        ∀ {f₁ f₂ : ℝ → ℝ}, ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ →
          ∀ {T : ℝ}, 0 ≤ T → ∀ {L : ℕ}, 0 < L →
            (T / (L : ℝ)) * M₀ * (C₁ + B₂) ≤ 1 / 2 →
            (∀ t ∈ Set.Icc 0 T, |f₁ t| + |f₂ t| ≤ M₀) →
            (∀ t ∈ Set.Icc 0 T, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁) →
            (∀ t ∈ Set.Icc 0 T, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂) →
            ∀ ψ₀ : EuclideanSpace ℂ ι,
              let ψ : ℝ → EuclideanSpace ℂ ι := fun t ↦ exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀
              rescaledNorm (discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T) ≤
                C * (T ^ 2 / (L : ℝ)) *
                  (supNormIcc (fun t ↦ rescaledNorm (H₁ (ψ t))) T + rescaledNorm ψ₀) ∧
              rescaledNorm (discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T) ≤
                C * (T ^ 2 / (L : ℝ)) *
                  (supNormIcc
                    (fun t ↦ Real.sqrt (rescaledNorm ψ₀ * rescaledNorm (H₁ (ψ t)))) T +
                    rescaledNorm ψ₀) ∧
              rescaledNorm (discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T) ≤
                C * (T ^ 3 / (L : ℝ) ^ 2) *
                  (supNormIcc (fun t ↦ rescaledNorm (H₁ (ψ t))) T + rescaledNorm ψ₀) ∧
              rescaledNorm (discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T) ≤
                C * (T ^ 3 / (L : ℝ) ^ 2) *
                  (supNormIcc (fun t ↦ rescaledNorm (H₁ (ψ t))) T + rescaledNorm ψ₀) := by
  obtain ⟨C, hC_pos, hglob⟩ :=
    vector_norm_global_error_uniform.{u} M₀ M₁ M₂ C₁ C₂ B₂ hM₀ hM₁ hM₂ hC₁ hC₂ hB₂
  refine ⟨C, hC_pos, fun {ι} _ {H₁ H₂ D₁} hcomm hH₂ hH₂_le {f₁ f₂} hf₁ hf₂ {T} hT {L} hL
    hh_small hf₀ hf₁' hf₂'' ψ₀ ↦ ?_⟩
  intro ψ
  obtain ⟨hs1, hg1, hs2, hg2⟩ :=
    hglob hcomm hH₂ hH₂_le hf₁ hf₂ hT hL hh_small hf₀ hf₁' hf₂'' ψ₀
  set s : ℝ := (Real.sqrt (Fintype.card ι))⁻¹
  have hs_nn : 0 ≤ s := by positivity
  have hψ_cont : Continuous ψ :=
    (continuous_exactPropagator_left hf₁.continuous hf₂.continuous H₁ H₂ 0).clm_apply
      continuous_const
  have hH1ψ_cont : Continuous fun t ↦ ‖H₁ (ψ t)‖ := (H₁.continuous.comp hψ_cont).norm
  have hsqrt_cont : Continuous fun t ↦ Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖) :=
    Real.continuous_sqrt.comp (continuous_const.mul hH1ψ_cont)
  have hsup1 : s * supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T ≤
      supNormIcc (fun t ↦ rescaledNorm (H₁ (ψ t))) T := by
    simpa only [rescaledNorm_apply] using mul_supNormIcc_le hs_nn hH1ψ_cont.continuousOn
  have hsup_sqrt : s * supNormIcc (fun t ↦ Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖)) T ≤
      supNormIcc (fun t ↦ Real.sqrt (rescaledNorm ψ₀ * rescaledNorm (H₁ (ψ t)))) T := by
    have hscale : (fun t ↦ s * Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖)) =
        fun t ↦ Real.sqrt (rescaledNorm ψ₀ * rescaledNorm (H₁ (ψ t))) := by
      ext t
      rw [rescaledNorm_apply, rescaledNorm_apply]
      calc s * Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖)
          = Real.sqrt (s ^ 2) * Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖) := by rw [Real.sqrt_sq hs_nn]
        _ = Real.sqrt (s ^ 2 * (‖ψ₀‖ * ‖H₁ (ψ t)‖)) := (Real.sqrt_mul (sq_nonneg s) _).symm
        _ = Real.sqrt ((s * ‖ψ₀‖) * (s * ‖H₁ (ψ t)‖)) := by ring_nf
    rw [← hscale]
    exact mul_supNormIcc_le hs_nn hsqrt_cont.continuousOn
  have hscale_step : ∀ {α : ℝ} {x : EuclideanSpace ℂ ι} {A B : ℝ},
      0 ≤ α → ‖x‖ ≤ α * (A + ‖ψ₀‖) → s * A ≤ B →
      rescaledNorm x ≤ α * (B + rescaledNorm ψ₀) := fun {α x A B} hα hx hAB ↦ by
    rw [rescaledNorm_apply]
    calc s * ‖x‖ ≤ s * (α * (A + ‖ψ₀‖)) := mul_le_mul_of_nonneg_left hx hs_nn
      _ = α * (s * A + rescaledNorm ψ₀) := by rw [rescaledNorm_apply]; ring
      _ ≤ α * (B + rescaledNorm ψ₀) := mul_le_mul_of_nonneg_left (add_le_add hAB le_rfl) hα
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  refine ⟨hscale_step (by positivity) hs1 hsup1, hscale_step (by positivity) hg1 hsup_sqrt,
    hscale_step (by positivity) hs2 hsup1, hscale_step (by positivity) hg2 hsup1⟩

/-- **Global vector-norm error bounds**:
on a fixed complex Hilbert space `E` with self-adjoint `H₂`, constants `C₁, C₂ : ℝ`, `C²` controls
`f₁, f₂`, and evolution time `T ≥ 0`, there exists `C > 0` independent of `H₁, D₁, L, ψ₀` such
that all four global vector-norm error bounds hold whenever `0 < L` and
`(T / L) * (‖f₁‖_∞ + ‖f₂‖_∞) * (C₁ + ‖H₂‖) ≤ 1 / 2`. -/
theorem trotter_vector_norm_error_bound_global {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₂ : E →L[ℂ] E} (hH₂ : IsSelfAdjoint H₂)
    (C₁ C₂ : ℝ) {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0,
      ∀ {H₁ D₁ : E →L[ℂ] E}, HasCommutatorBound H₁ H₂ D₁ C₁ C₂ →
        ∀ {L : ℕ}, 0 < L →
          (T / (L : ℝ)) * (supNormIcc f₁ T + supNormIcc f₂ T) * (C₁ + ‖H₂‖) ≤ 1 / 2 →
          ∀ ψ₀ : E,
            let ψ : ℝ → E := fun t ↦ exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀
            ‖discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T‖ ≤
              C * (T ^ 2 / (L : ℝ)) *
                (supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T + ‖ψ₀‖) ∧
            ‖discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T‖ ≤
              C * (T ^ 2 / (L : ℝ)) *
                (supNormIcc (fun t ↦ Real.sqrt (‖ψ₀‖ * ‖H₁ (ψ t)‖)) T + ‖ψ₀‖) ∧
            ‖discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T‖ ≤
              C * (T ^ 3 / (L : ℝ) ^ 2) *
                (supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T + ‖ψ₀‖) ∧
            ‖discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T‖ ≤
              C * (T ^ 3 / (L : ℝ) ^ 2) *
                (supNormIcc (fun t ↦ ‖H₁ (ψ t)‖) T + ‖ψ₀‖) := by
  obtain ⟨h0, h1, h2, hC1, hC2, hH, hb0, hb1, hb2⟩ :=
    fixed_space_uniform_params H₂ C₁ C₂ hf₁ hf₂ T
  obtain ⟨C, hC_pos, hC⟩ := vector_norm_global_error_uniform _ _ _ _ _ _ h0 h1 h2 hC1 hC2 hH
  refine ⟨C, hC_pos, fun {H₁ D₁} hcomm {L} hL hh_small ψ₀ ↦ ?_⟩
  have hC₁_eq : max C₁ 0 = C₁ := max_eq_left hcomm.hC₁_nonneg
  have hC₂_eq : max C₂ 0 = C₂ := max_eq_left hcomm.hC₂_nonneg
  exact hC (by rwa [hC₁_eq, hC₂_eq]) hH₂ le_rfl hf₁ hf₂ hT hL (by rwa [hC₁_eq]) hb0 hb1 hb2 ψ₀

/-- **Global rescaled-norm error bounds ( in `rescaledNorm`)**:
on `EuclideanSpace ℂ ι` (`[Fintype ι]`) with self-adjoint `H₂`, constants `C₁, C₂ : ℝ`, `C²`
controls `f₁, f₂`, and evolution time `T ≥ 0`, there exists `C > 0` independent of `H₁, D₁, L, ψ₀`
such that all four global rescaled-norm error bounds hold whenever `0 < L` and
`(T / L) * (‖f₁‖_∞ + ‖f₂‖_∞) * (C₁ + ‖H₂‖) ≤ 1 / 2`. -/
theorem trotter_rescaledNorm_error_bound_global {ι : Type*} [Fintype ι]
    {H₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH₂ : IsSelfAdjoint H₂)
    (C₁ C₂ : ℝ) {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0,
      ∀ {H₁ D₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι},
        HasCommutatorBound H₁ H₂ D₁ C₁ C₂ →
        ∀ {L : ℕ}, 0 < L →
          (T / (L : ℝ)) * (supNormIcc f₁ T + supNormIcc f₂ T) * (C₁ + ‖H₂‖) ≤ 1 / 2 →
          ∀ ψ₀ : EuclideanSpace ℂ ι,
            let ψ : ℝ → EuclideanSpace ℂ ι := fun t ↦ exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀
            rescaledNorm (discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T) ≤
              C * (T ^ 2 / (L : ℝ)) *
                (supNormIcc (fun t ↦ rescaledNorm (H₁ (ψ t))) T + rescaledNorm ψ₀) ∧
            rescaledNorm (discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T) ≤
              C * (T ^ 2 / (L : ℝ)) *
                (supNormIcc
                  (fun t ↦ Real.sqrt (rescaledNorm ψ₀ * rescaledNorm (H₁ (ψ t)))) T +
                  rescaledNorm ψ₀) ∧
            rescaledNorm (discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T) ≤
              C * (T ^ 3 / (L : ℝ) ^ 2) *
                (supNormIcc (fun t ↦ rescaledNorm (H₁ (ψ t))) T + rescaledNorm ψ₀) ∧
            rescaledNorm (discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψ T) ≤
              C * (T ^ 3 / (L : ℝ) ^ 2) *
                (supNormIcc (fun t ↦ rescaledNorm (H₁ (ψ t))) T + rescaledNorm ψ₀) := by
  obtain ⟨h0, h1, h2, hC1, hC2, hH, hb0, hb1, hb2⟩ :=
    fixed_space_uniform_params H₂ C₁ C₂ hf₁ hf₂ T
  obtain ⟨C, hC_pos, hC⟩ := rescaledNorm_global_error_uniform _ _ _ _ _ _ h0 h1 h2 hC1 hC2 hH
  refine ⟨C, hC_pos, fun {H₁ D₁} hcomm {L} hL hh_small ψ₀ ↦ ?_⟩
  have hC₁_eq : max C₁ 0 = C₁ := max_eq_left hcomm.hC₁_nonneg
  have hC₂_eq : max C₂ 0 = C₂ := max_eq_left hcomm.hC₂_nonneg
  exact hC (by rwa [hC₁_eq, hC₂_eq]) hH₂ le_rfl hf₁ hf₂ hT hL (by rwa [hC₁_eq]) hb0 hb1 hb2 ψ₀

end GlobalBounds

end Papers.arxiv_2012_13105
