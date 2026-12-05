module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.CircleSpectralTriple
public import Papers.arxiv_2005_08544.OperatorSystemSpectralTriple

/-!
# Fejér–Riesz Operator Systems Converge to the Circle

This module formalizes Section 3.2 (`L492-580`) of Walter D. van Suijlekom, *Gromov--Hausdorff
convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`):

- **Fejér–Riesz operator system** `C^*(ℤ)_{(n)}` (eq. (4)): `fejerRieszContinuousSubmodule`,
  `fejerRieszOpSys`, positivity via pointwise nonnegativity of the associated trigonometric
  polynomial (`nonneg_fejerRieszOpSys_iff_trigPoly`), finite-dimensionality
  (`finiteDimensional_fejerRieszOpSys`), spectral triple `fejerRieszSpectralTriple`, and weak-`*`
  agreement (`fejerRieszSpectralTriple_agreesWithWeakStar`).
- **Maps `K_n` and `L_n`**: `fejerRieszMapK` (`f ↦ F_n * f`) and `fejerRieszMapL` (canonical
  embedding `C^*(ℤ)_{(n)} ↪ C(S¹)`), with positivity, unitality, and `C¹`-contractivity.
- **Lemma 14**: `norm_sub_fejerRiesz_L_K_le`.
- **Lemma 15**: `norm_sub_fejerRiesz_K_L_le` (following the paper's convolution proof
  `f = g * h` with `‖g‖₁ ≤ ‖g‖₂ ≤ √(2n - 1)`) and `tendsto_fejerRiesz_errorSeq`.
- **Proposition 16**: `isC1ApproximateOrderIsoWith_fejerRiesz` and
  Gromov–Hausdorff convergence `tendsto_ghDist_fejerRiesz_circle`.

## Source correspondence

- `OpSystGHconvV6.tex`, Section 3.2 (`L492-580`, `arXiv:2005.08544`):
  - Equation (4) (`L496-515`): `fejerRieszContinuousSubmodule`, `fejerRieszOpSys`,
    `fejerRieszSpectralTriple`, `fejerRieszSpectralTriple_agreesWithWeakStar`.
  - Maps `K_n`, `L_n` (`L519-529`): `fejerRieszMapK`, `fejerRieszMapL`,
    `isC1Contractive_fejerRieszMapK`, `isC1Contractive_fejerRieszMapL`.
  - Lemma 14 (, `L530-540`): `norm_sub_fejerRiesz_L_K_le`.
  - Lemma 15 (`L543-560`): `norm_sub_fejerRiesz_K_L_le`, `tendsto_fejerRiesz_errorSeq`.
  - Proposition 16 (, `L562-566`): `isC1ApproximateOrderIsoWith_fejerRiesz`,
    `tendsto_ghDist_fejerRiesz_circle`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2005_08544

noncomputable section

private abbrev circleHaarFR : Measure CircleSpace :=
  AddCircle.haarAddCircle (T := 2 * Real.pi)

private lemma mem_Icc_iff_natAbs_lt (n : ℕ) (k : ℤ) :
    k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1) ↔ k.natAbs < n := by
  rw [Finset.mem_Icc]
  zify
  cases abs_cases k <;> omega

private lemma fourier_conj (k : ℤ) (x : CircleSpace) :
    conj (fourier (T := 2 * Real.pi) k x) = fourier (T := 2 * Real.pi) (-k) x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    Int.cast_neg]
  ring

private lemma fourierCoeff_add_continuous (f g : C(CircleSpace, ℂ)) (k : ℤ) :
    fourierCoeff (⇑(f + g)) k = fourierCoeff f k + fourierCoeff g k := by
  have hf : Integrable f circleHaarFR :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : Integrable g circleHaarFR :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact congr_fun (fourierCoeff.add hf hg) k

private lemma fourierCoeff_smul_continuous (c : ℂ) (f : C(CircleSpace, ℂ)) (k : ℤ) :
    fourierCoeff (⇑(c • f)) k = c * fourierCoeff f k := by
  change fourierCoeff (fun x ↦ c * f x) k = _
  exact fourierCoeff.const_mul (f := ⇑f) c k

private lemma fourierCoeff_sub_continuous (f g : C(CircleSpace, ℂ)) (k : ℤ) :
    fourierCoeff (⇑(f - g)) k = fourierCoeff f k - fourierCoeff g k := by
  rw [sub_eq_add_neg, fourierCoeff_add_continuous,
    show -g = (-1 : ℂ) • g by simp, fourierCoeff_smul_continuous, neg_one_mul, ← sub_eq_add_neg]

private lemma fourierCoeff_finset_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (m : ι → ℤ) (k : ℤ) :
    fourierCoeff (⇑(∑ i ∈ s, c i • fourier (T := 2 * Real.pi) (m i))) k =
      ∑ i ∈ s, c i * (if k = m i then (1 : ℂ) else 0) := by
  have hfn : (⇑(∑ i ∈ s, c i • fourier (T := 2 * Real.pi) (m i)) : CircleSpace → ℂ) =
      ∑ i ∈ s, fun x : CircleSpace ↦ c i * fourier (T := 2 * Real.pi) (m i) x := by
    ext x; simp [ContinuousMap.sum_apply, smul_eq_mul]
  have hint : ∀ i ∈ s,
      Integrable (fun x : CircleSpace ↦ c i * fourier (T := 2 * Real.pi) (m i) x) circleHaarFR :=
    fun _ _ ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [hfn, congr_fun (fourierCoeff.sum s _ hint) k, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]

/-! ### 1. Fejér–Riesz Submodule `C^*(ℤ)_{(n)}` inside `C(S¹)` -/

section ContinuousSubmodule

/-- The Fejér–Riesz subspace `C^*(ℤ)_{(n)} ⊆ C(S¹)` spanned by Fourier modes `e^{ikx}` with
`|k| < n` (Section 3.2, eq. (4)). -/
def fejerRieszContinuousSubmodule (n : ℕ) : Submodule ℂ C(CircleSpace, ℂ) :=
  Submodule.span ℂ
    ((fourier (T := 2 * Real.pi)) '' (Finset.Icc (-(n : ℤ) + 1) (n - 1) : Set ℤ))

theorem fourier_mem_fejerRieszContinuousSubmodule {n : ℕ} {k : ℤ} (hk : k.natAbs < n) :
    fourier (T := 2 * Real.pi) k ∈ fejerRieszContinuousSubmodule n :=
  Submodule.subset_span ⟨k, Finset.mem_coe.mpr ((mem_Icc_iff_natAbs_lt n k).mpr hk), rfl⟩

/-- Equation (4): `f ∈ C^*(ℤ)_{(n)}` iff all Fourier coefficients with `|k| ≥ n` vanish. -/
theorem mem_fejerRieszContinuousSubmodule_iff {n : ℕ} (f : C(CircleSpace, ℂ)) :
    f ∈ fejerRieszContinuousSubmodule n ↔ ∀ k : ℤ, n ≤ k.natAbs → fourierCoeff f k = 0 := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨m, hm, rfl⟩ k hk
      have hmn : m.natAbs < n := (mem_Icc_iff_natAbs_lt n m).mp (Finset.mem_coe.mp hm)
      have hkm : k ≠ m := fun h ↦ by subst h; omega
      rw [fourierCoeff_fourier, Pi.single_eq_of_ne hkm]
    · intro k _; simp [fourierCoeff]
    · intro u v _ _ hu hv k hk
      rw [fourierCoeff_add_continuous, hu k hk, hv k hk, add_zero]
    · intro c u _ hu k hk
      rw [fourierCoeff_smul_continuous, hu k hk, mul_zero]
  · intro hzero
    let g : C(CircleSpace, ℂ) :=
      ∑ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1), fourierCoeff f m • fourier (T := 2 * Real.pi) m
    have hg_mem : g ∈ fejerRieszContinuousSubmodule n :=
      Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _
        (fourier_mem_fejerRieszContinuousSubmodule ((mem_Icc_iff_natAbs_lt n m).mp hm))
    have hfg : f = g := by
      rw [← sub_eq_zero]
      refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun k ↦ ?_
      rw [fourierCoeff_sub_continuous, fourierCoeff_finset_sum]
      by_cases hk : k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1)
      · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (fun h ↦ absurd hk h)]
        simp
      · have hge : n ≤ k.natAbs := by
          have := mt (mem_Icc_iff_natAbs_lt n k).mpr hk
          omega
        rw [hzero k hge, Finset.sum_eq_zero fun m hm ↦ by
          have hkm : k ≠ m := fun h ↦ hk (h ▸ hm)
          simp [hkm], sub_self]
    rwa [hfg]

/-- Exact finite Fourier expansion of every element `f ∈ fejerRieszContinuousSubmodule n`. -/
theorem eq_sum_fourierCoeff_of_mem_fejerRiesz {n : ℕ} {f : C(CircleSpace, ℂ)}
    (hf : f ∈ fejerRieszContinuousSubmodule n) :
    f = ∑ k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
      fourierCoeff f k • fourier (T := 2 * Real.pi) k := by
  have hzero := (mem_fejerRieszContinuousSubmodule_iff f).mp hf
  rw [← sub_eq_zero]
  refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun k ↦ ?_
  rw [fourierCoeff_sub_continuous, fourierCoeff_finset_sum]
  by_cases hk : k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1)
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (fun h ↦ absurd hk h)]
    simp
  · have hge : n ≤ k.natAbs := by
      have := mt (mem_Icc_iff_natAbs_lt n k).mpr hk
      omega
    rw [hzero k hge, Finset.sum_eq_zero fun m hm ↦ by
      have hkm : k ≠ m := fun h ↦ hk (h ▸ hm)
      simp [hkm], sub_self]

/-- Adjoint formula on Fourier coefficients: `(a^*)_k = \overline{a_{-k}}`. -/
theorem fourierCoeff_star (f : C(CircleSpace, ℂ)) (k : ℤ) :
    fourierCoeff (⇑(star f)) k = conj (fourierCoeff f (-k)) := by
  change ∫ x : CircleSpace, fourier (T := 2 * Real.pi) (-k) x • star (f x) ∂circleHaarFR =
    conj (∫ x : CircleSpace, fourier (T := 2 * Real.pi) (- -k) x • f x ∂circleHaarFR)
  rw [← integral_conj, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, map_mul, fourier_conj]
  rfl

theorem star_mem_fejerRieszContinuousSubmodule {n : ℕ} {f : C(CircleSpace, ℂ)}
    (hf : f ∈ fejerRieszContinuousSubmodule n) :
    star f ∈ fejerRieszContinuousSubmodule n := by
  rw [mem_fejerRieszContinuousSubmodule_iff] at hf ⊢
  intro k hk
  rw [fourierCoeff_star, hf (-k) (by simpa using hk), map_zero]

theorem one_mem_fejerRieszContinuousSubmodule {n : ℕ} (hn : 0 < n) :
    (1 : C(CircleSpace, ℂ)) ∈ fejerRieszContinuousSubmodule n := by
  have h1 : (1 : C(CircleSpace, ℂ)) = fourier (T := 2 * Real.pi) 0 := by
    ext x; simp
  rw [h1]
  exact fourier_mem_fejerRieszContinuousSubmodule (by simpa using hn)

theorem fejerRieszContinuousSubmodule_le_circleSmoothSubmodule (n : ℕ) :
    fejerRieszContinuousSubmodule n ≤ circleSmoothSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, _, rfl⟩
  exact fourier_mem_circleSmoothSubmodule k

theorem finiteDimensional_fejerRieszContinuousSubmodule (n : ℕ) :
    FiniteDimensional ℂ (fejerRieszContinuousSubmodule n) :=
  FiniteDimensional.span_of_finite ℂ
    ((Finset.finite_toSet (Finset.Icc (-(n : ℤ) + 1) (n - 1))).image _)

theorem circleFejerConv_mem_fejerRieszContinuousSubmodule (n : ℕ) (f : C(CircleSpace, ℂ)) :
    circleFejerConv n f ∈ fejerRieszContinuousSubmodule n := by
  rw [mem_fejerRieszContinuousSubmodule_iff]
  intro k hk
  rw [fourierCoeff_circleFejerConv, fourierCoeff_circleFejerKernel]
  have hlt : ¬ k.natAbs < n := not_lt.mpr hk
  simp [hlt]

end ContinuousSubmodule

/-! ### 2. Fejér–Riesz Operator System and Spectral Triple -/

section OperatorSystemAndTriple

/-- The Fejér–Riesz operator system `C^*(ℤ)_{(n)} ⊆ B(L²(S¹))` as an operator subsystem of
multiplication operators (Section 3.2, eq. (4)). -/
def fejerRieszOpSys (n : ℕ) (hn : 0 < n) : OperatorSubsystem (CircleH →L[ℂ] CircleH) where
  carrier := (fejerRieszContinuousSubmodule n).map circleOpMul.toLinearMap
  one_mem' := ⟨1, one_mem_fejerRieszContinuousSubmodule hn, map_one circleOpMul⟩
  star_mem' {T} hT := by
    obtain ⟨f, hf, rfl⟩ := hT
    exact ⟨star f, star_mem_fejerRieszContinuousSubmodule hf, map_star circleOpMul f⟩

theorem mem_fejerRieszOpSys_iff {n : ℕ} (hn : 0 < n) (T : CircleH →L[ℂ] CircleH) :
    T ∈ fejerRieszOpSys n hn ↔
      ∃ f ∈ fejerRieszContinuousSubmodule n, circleOpMul f = T :=
  Iff.rfl

/-- Canonical linear embedding `L_n : C^*(ℤ)_{(n)} → C(S¹)` sending a finite Fourier sequence
`(a_k)` to `x ↦ ∑_k a_k e^{ikx}`. -/
def fejerRieszMapL (n : ℕ) (hn : 0 < n) : fejerRieszOpSys n hn →ₗ[ℂ] circleOpSys where
  toFun a :=
    ⟨(a : CircleH →L[ℂ] CircleH), by
      obtain ⟨f, _, hf⟩ := (mem_fejerRieszOpSys_iff hn _).mp a.2
      exact (mem_circleOpSys_iff _).mpr ⟨f, hf⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Underlying continuous trigonometric polynomial of an element of `fejerRieszOpSys n hn`. -/
def continuousOfFejerRieszOp (n : ℕ) (hn : 0 < n) :
    fejerRieszOpSys n hn →ₗ[ℂ] C(CircleSpace, ℂ) :=
  continuousOfCircleOp.comp (fejerRieszMapL n hn)

@[simp] theorem coe_fejerRieszMapL {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    ((fejerRieszMapL n hn a : circleOpSys) : CircleH →L[ℂ] CircleH) =
      (a : CircleH →L[ℂ] CircleH) := by
  rfl

theorem norm_fejerRieszMapL {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    ‖fejerRieszMapL n hn a‖ = ‖a‖ := by
  rw [← OperatorSubsystem.norm_coe, coe_fejerRieszMapL, OperatorSubsystem.norm_coe]

@[simp] theorem fejerRieszMapL_one {n : ℕ} (hn : 0 < n) :
    fejerRieszMapL n hn 1 = 1 :=
  Subtype.ext <| by rw [coe_fejerRieszMapL, OperatorSubsystem.coe_one, OperatorSubsystem.coe_one]

@[simp] theorem fejerRieszMapL_star {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    fejerRieszMapL n hn (star a) = star (fejerRieszMapL n hn a) :=
  Subtype.ext <| by rw [coe_fejerRieszMapL, OperatorSubsystem.coe_star,
    OperatorSubsystem.coe_star, coe_fejerRieszMapL]

@[simp] theorem circleOpOfContinuous_continuousOfFejerRieszOp {n : ℕ} (hn : 0 < n)
    (a : fejerRieszOpSys n hn) :
    circleOpOfContinuous (continuousOfFejerRieszOp n hn a) = fejerRieszMapL n hn a :=
  circleOpOfContinuous_continuousOfCircleOp (fejerRieszMapL n hn a)

@[simp] theorem circleOpMul_continuousOfFejerRieszOp {n : ℕ} (hn : 0 < n)
    (a : fejerRieszOpSys n hn) :
    circleOpMul (continuousOfFejerRieszOp n hn a) = (a : CircleH →L[ℂ] CircleH) := by
  have h := congrArg (fun x : circleOpSys ↦ (x : CircleH →L[ℂ] CircleH))
    (circleOpOfContinuous_continuousOfFejerRieszOp hn a)
  simpa only [coe_circleOpOfContinuous, coe_fejerRieszMapL] using h

theorem continuousOfFejerRieszOp_mem {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    continuousOfFejerRieszOp n hn a ∈ fejerRieszContinuousSubmodule n := by
  obtain ⟨f, hf, hfeq⟩ := (mem_fejerRieszOpSys_iff hn _).mp a.2
  have heq : continuousOfFejerRieszOp n hn a = f :=
    circleOpMul_injective ((circleOpMul_continuousOfFejerRieszOp hn a).trans hfeq.symm)
  rwa [heq]

@[simp] theorem norm_continuousOfFejerRieszOp {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    ‖continuousOfFejerRieszOp n hn a‖ = ‖a‖ := by
  change ‖continuousOfCircleOp (fejerRieszMapL n hn a)‖ = ‖a‖
  rw [norm_continuousOfCircleOp, norm_fejerRieszMapL]

@[simp] theorem continuousOfFejerRieszOp_one {n : ℕ} (hn : 0 < n) :
    continuousOfFejerRieszOp n hn 1 = 1 := by
  change continuousOfCircleOp (fejerRieszMapL n hn 1) = 1
  rw [fejerRieszMapL_one, continuousOfCircleOp_one]

@[simp] theorem continuousOfFejerRieszOp_star {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    continuousOfFejerRieszOp n hn (star a) = star (continuousOfFejerRieszOp n hn a) := by
  change continuousOfCircleOp (fejerRieszMapL n hn (star a)) = _
  rw [fejerRieszMapL_star, continuousOfCircleOp_star]; rfl

theorem continuousOfFejerRieszOp_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (continuousOfFejerRieszOp n hn) := fun a b hab ↦
  Subtype.ext <| by
    rw [← circleOpMul_continuousOfFejerRieszOp hn a, ← circleOpMul_continuousOfFejerRieszOp hn b,
      hab]

theorem fejerRieszMapL_mem_circleSmoothSubspace {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    fejerRieszMapL n hn a ∈ circleSmoothSubspace :=
  (mem_circleSmoothSubspace_iff _).mpr
    (fejerRieszContinuousSubmodule_le_circleSmoothSubmodule n (continuousOfFejerRieszOp_mem hn a))

/-- Positivity in `fejerRieszOpSys n hn` is equivalent to pointwise nonnegativity of the
associated continuous function on `S¹`. -/
theorem nonneg_fejerRieszOpSys_iff {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    0 ≤ a ↔ ∀ x : CircleSpace, 0 ≤ continuousOfFejerRieszOp n hn a x := by
  rw [OperatorSubsystem.nonneg_iff_coe_nonneg, ← circleOpMul_continuousOfFejerRieszOp hn a,
    nonneg_circleOpMul_iff]

/-- An element `a ∈ C^*(ℤ)_{(n)}` is positive iff the trigonometric polynomial
`∑_{|k| < n} a_k e^{ikx}` is pointwise nonnegative on `S¹`. -/
theorem nonneg_fejerRieszOpSys_iff_trigPoly {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    0 ≤ a ↔ ∀ x : CircleSpace,
      0 ≤ ∑ k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
        fourierCoeff (continuousOfFejerRieszOp n hn a) k *
          fourier (T := 2 * Real.pi) k x := by
  rw [nonneg_fejerRieszOpSys_iff hn a]
  have hexp := eq_sum_fourierCoeff_of_mem_fejerRiesz (continuousOfFejerRieszOp_mem hn a)
  constructor <;> intro h x
  · have hx := h x
    conv_rhs at hx => rw [hexp]
    simpa [ContinuousMap.sum_apply, smul_eq_mul] using hx
  · conv_rhs => rw [hexp]
    simpa [ContinuousMap.sum_apply, smul_eq_mul] using h x

theorem finiteDimensional_fejerRieszOpSys (n : ℕ) (hn : 0 < n) :
    FiniteDimensional ℂ (fejerRieszOpSys n hn) := by
  have : FiniteDimensional ℂ (fejerRieszContinuousSubmodule n) :=
    finiteDimensional_fejerRieszContinuousSubmodule n
  let φ : fejerRieszOpSys n hn →ₗ[ℂ] fejerRieszContinuousSubmodule n :=
    { toFun := fun a ↦ ⟨continuousOfFejerRieszOp n hn a, continuousOfFejerRieszOp_mem hn a⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
      map_smul' := fun c a ↦ Subtype.ext (map_smul _ c a) }
  exact Module.Finite.of_injective φ fun a b h ↦
    continuousOfFejerRieszOp_injective hn (congrArg Subtype.val h)

theorem isOperatorLipschitz_fejerRieszOpSys {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    circleDirac.IsOperatorLipschitz (a : CircleH →L[ℂ] CircleH) := by
  rw [← circleOpMul_continuousOfFejerRieszOp hn a]
  exact isOperatorLipschitz_circleOpMul
    (fejerRieszContinuousSubmodule_le_circleSmoothSubmodule n (continuousOfFejerRieszOp_mem hn a))

/-- The Fejér–Riesz operator system spectral triple `(C^*(ℤ)_{(n)}, L²(S¹), -i d/dx)`. -/
@[expose] def fejerRieszSpectralTriple (n : ℕ) (hn : 0 < n) :
    OperatorSystemSpectralTriple CircleH where
  opSys := fejerRieszOpSys n hn
  denseSubspace := ⊤
  dense_denseSubspace := by simp [Dense]
  dirac := circleDirac
  isSelfAdjoint_dirac := isSelfAdjoint_circleDirac
  hasCompactResolvent_dirac := hasCompactResolvent_circleDirac
  isOperatorLipschitz_mem x := isOperatorLipschitz_fejerRieszOpSys hn x.1

theorem commutatorCLM_fejerRieszSpectralTriple {n : ℕ} (hn : 0 < n)
    (a : (fejerRieszSpectralTriple n hn).denseSubspace) :
    (fejerRieszSpectralTriple n hn).commutatorCLM a =
      circleOpMul ((-Complex.I) • circleDeriv (continuousOfFejerRieszOp n hn a.1)) := by
  have hsmooth : continuousOfFejerRieszOp n hn a.1 ∈ circleSmoothSubmodule :=
    fejerRieszContinuousSubmodule_le_circleSmoothSubmodule n (continuousOfFejerRieszOp_mem hn a.1)
  refine DFunLike.coe_injective (Continuous.ext_on isSelfAdjoint_circleDirac.dense_domain
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) fun ψ hψ ↦ ?_)
  have h1 := OperatorSystemSpectralTriple.commutatorCLM_apply_coe
    (fejerRieszSpectralTriple n hn) a ⟨ψ, hψ⟩
  have h2 := LinearPMap.commutatorCLM_apply_coe circleDirac isSelfAdjoint_circleDirac.dense_domain
    (isOperatorLipschitz_circleOpMul hsmooth) ⟨ψ, hψ⟩
  rw [← commutatorCLM_circleDirac hsmooth, h2]
  simpa only [fejerRieszSpectralTriple, ← circleOpMul_continuousOfFejerRieszOp hn a.1] using h1

@[simp] theorem lipSeminorm_fejerRieszSpectralTriple {n : ℕ} (hn : 0 < n)
    (a : fejerRieszOpSys n hn) :
    (fejerRieszSpectralTriple n hn).lipSeminorm a =
      ‖circleDeriv (continuousOfFejerRieszOp n hn a)‖ := by
  have hmem : a ∈ (fejerRieszSpectralTriple n hn).denseSubspace := Submodule.mem_top
  rw [(fejerRieszSpectralTriple n hn).lipSeminorm_of_mem hmem,
    commutatorCLM_fejerRieszSpectralTriple hn ⟨a, hmem⟩, norm_circleOpMul, norm_smul, norm_neg,
    Complex.norm_I, one_mul]

/-- Connes's distance on `S(C^*(ℤ)_{(n)})` agrees with the weak-`*` topology. -/
theorem fejerRieszSpectralTriple_agreesWithWeakStar {n : ℕ} (hn : 0 < n) :
    (fejerRieszSpectralTriple n hn).AgreesWithWeakStar := by
  have : FiniteDimensional ℂ (fejerRieszSpectralTriple n hn).opSys :=
    finiteDimensional_fejerRieszOpSys n hn
  refine (fejerRieszSpectralTriple n hn).agreesWithWeakStar_of_finiteDimensional fun x hx ↦ ?_
  rw [commutatorCLM_fejerRieszSpectralTriple hn x] at hx
  have hmul : (-Complex.I) • circleDeriv (continuousOfFejerRieszOp n hn x.1) = 0 :=
    circleOpMul_injective (hx.trans (map_zero circleOpMul).symm)
  have hder : circleDeriv (continuousOfFejerRieszOp n hn x.1) = 0 := by
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    exact (smul_eq_zero.mp hmul).resolve_left hI
  set f : C(CircleSpace, ℂ) := continuousOfFejerRieszOp n hn x.1
  have hsmooth : f ∈ circleSmoothSubmodule :=
    fejerRieszContinuousSubmodule_le_circleSmoothSubmodule n (continuousOfFejerRieszOp_mem hn x.1)
  have hf_const : f = fourierCoeff f 0 • (1 : C(CircleSpace, ℂ)) := by
    rw [← sub_eq_zero]
    refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun k ↦ ?_
    have h1 : (1 : C(CircleSpace, ℂ)) = fourier (T := 2 * Real.pi) 0 := by ext t; simp
    rw [fourierCoeff_sub_continuous, fourierCoeff_smul_continuous, h1, fourierCoeff_fourier]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hfk : fourierCoeff f k = 0 := by
        have hc := fourierCoeff_circleDeriv hsmooth k
        rw [hder] at hc
        have hz : fourierCoeff (0 : C(CircleSpace, ℂ)) k = 0 := by simp [fourierCoeff]
        rw [hz] at hc
        have hki : (k : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
        exact (mul_eq_zero.mp hc.symm).resolve_left hki
      rw [hfk, Pi.single_eq_of_ne hk, mul_zero, sub_self]
  refine Submodule.mem_span_singleton.mpr ⟨fourierCoeff f 0, ?_⟩
  let x₀ : fejerRieszOpSys n hn := x.1
  change fourierCoeff f 0 • (1 : fejerRieszOpSys n hn) = x₀
  apply continuousOfFejerRieszOp_injective hn
  rw [LinearMap.map_smul, continuousOfFejerRieszOp_one]
  exact hf_const.symm

end OperatorSystemAndTriple

/-! ### 3. Maps `K_n` and `L_n` and `C¹`-Contractivity -/

section MapsKL

/-- The Fejér convolution map `K_n : C(S¹) → C^*(ℤ)_{(n)}`, `f ↦ F_n * f`. -/
def fejerRieszMapK (n : ℕ) (hn : 0 < n) : circleOpSys →ₗ[ℂ] fejerRieszOpSys n hn where
  toFun x :=
    ⟨circleOpMul (circleFejerConv n (continuousOfCircleOp x)),
      (mem_fejerRieszOpSys_iff hn _).mpr
        ⟨circleFejerConv n (continuousOfCircleOp x),
          circleFejerConv_mem_fejerRieszContinuousSubmodule n _, rfl⟩⟩
  map_add' x y := Subtype.ext <| by
    change circleOpMul (circleFejerConv n (continuousOfCircleOp (x + y))) =
      circleOpMul (circleFejerConv n (continuousOfCircleOp x)) +
        circleOpMul (circleFejerConv n (continuousOfCircleOp y))
    rw [map_add, circleFejerConv_add, map_add]
  map_smul' c x := Subtype.ext <| by
    change circleOpMul (circleFejerConv n (continuousOfCircleOp ((c • x : circleOpSys)))) =
      c • circleOpMul (circleFejerConv n (continuousOfCircleOp x))
    rw [LinearMap.map_smul, circleFejerConv_smul, map_smul]

@[simp] theorem continuousOfFejerRieszOp_fejerRieszMapK {n : ℕ} (hn : 0 < n) (x : circleOpSys) :
    continuousOfFejerRieszOp n hn (fejerRieszMapK n hn x) =
      circleFejerConv n (continuousOfCircleOp x) :=
  circleOpMul_injective (circleOpMul_continuousOfFejerRieszOp hn (fejerRieszMapK n hn x))

@[simp] theorem fejerRieszMapL_fejerRieszMapK {n : ℕ} (hn : 0 < n) (x : circleOpSys) :
    fejerRieszMapL n hn (fejerRieszMapK n hn x) =
      circleOpOfContinuous (circleFejerConv n (continuousOfCircleOp x)) := by
  rw [← circleOpOfContinuous_continuousOfFejerRieszOp hn,
    continuousOfFejerRieszOp_fejerRieszMapK]

theorem isPositive_fejerRieszMapK {n : ℕ} (hn : 0 < n) :
    OperatorSubsystem.IsPositive (fejerRieszMapK n hn) := by
  intro x hx
  have hx' : 0 ≤ x := OperatorSubsystem.nonneg_iff_coe_nonneg.mpr hx
  have hf : ∀ t : CircleSpace, 0 ≤ continuousOfCircleOp x t :=
    (nonneg_iff_continuousOfCircleOp_nonneg x).mp hx'
  rw [← OperatorSubsystem.nonneg_iff_coe_nonneg, nonneg_fejerRieszOpSys_iff hn,
    continuousOfFejerRieszOp_fejerRieszMapK]
  exact circleFejerConv_nonneg n hf

theorem isUnital_fejerRieszMapK {n : ℕ} (hn : 0 < n) :
    OperatorSubsystem.IsUnital (fejerRieszMapK n hn) := by
  apply continuousOfFejerRieszOp_injective hn
  rw [continuousOfFejerRieszOp_fejerRieszMapK, continuousOfCircleOp_one,
    circleFejerConv_one hn, continuousOfFejerRieszOp_one]

theorem isC1Contractive_fejerRieszMapK {n : ℕ} (hn : 0 < n) :
    IsC1Contractive circleSpectralTriple (fejerRieszSpectralTriple n hn) (fejerRieszMapK n hn) where
  norm_le x := by
    let y : circleOpSys := x
    change ‖fejerRieszMapK n hn y‖ ≤ ‖y‖
    rw [← norm_continuousOfFejerRieszOp hn, continuousOfFejerRieszOp_fejerRieszMapK,
      ← norm_continuousOfCircleOp]
    exact norm_circleFejerConv_le n (continuousOfCircleOp y)
  mem_denseSubspace _ := by
    change _ ∈ (⊤ : Submodule ℂ (fejerRieszOpSys n hn))
    exact Submodule.mem_top
  lipSeminorm_le x := by
    let y : circleOpSys := x.1
    have hf : continuousOfCircleOp y ∈ circleSmoothSubmodule :=
      (mem_circleSmoothSubspace_iff y).mp x.2
    change (fejerRieszSpectralTriple n hn).lipSeminorm (fejerRieszMapK n hn y) ≤
      circleSpectralTriple.lipSeminorm y
    rw [lipSeminorm_fejerRieszSpectralTriple hn, continuousOfFejerRieszOp_fejerRieszMapK]
    have hx : circleSpectralTriple.lipSeminorm y =
        ‖circleDeriv (continuousOfCircleOp y)‖ := by
      conv_lhs => rw [← circleOpOfContinuous_continuousOfCircleOp y]
      exact lipSeminorm_circleSpectralTriple (continuousOfCircleOp y) hf
    rw [hx]
    exact norm_circleDeriv_circleFejerConv_le n hf

theorem isPositive_fejerRieszMapL {n : ℕ} (hn : 0 < n) :
    OperatorSubsystem.IsPositive (fejerRieszMapL n hn) := fun _ ha ↦ ha

theorem isUnital_fejerRieszMapL {n : ℕ} (hn : 0 < n) :
    OperatorSubsystem.IsUnital (fejerRieszMapL n hn) :=
  fejerRieszMapL_one hn

theorem isC1Contractive_fejerRieszMapL {n : ℕ} (hn : 0 < n) :
    IsC1Contractive (fejerRieszSpectralTriple n hn) circleSpectralTriple (fejerRieszMapL n hn) where
  norm_le a := (norm_fejerRieszMapL hn a).le
  mem_denseSubspace a := fejerRieszMapL_mem_circleSmoothSubspace hn a.1
  lipSeminorm_le a := by
    let b : fejerRieszOpSys n hn := a.1
    have hf : continuousOfFejerRieszOp n hn b ∈ circleSmoothSubmodule :=
      fejerRieszContinuousSubmodule_le_circleSmoothSubmodule n
        (continuousOfFejerRieszOp_mem hn b)
    change circleSpectralTriple.lipSeminorm (fejerRieszMapL n hn b) ≤
      (fejerRieszSpectralTriple n hn).lipSeminorm b
    rw [lipSeminorm_fejerRieszSpectralTriple hn,
      ← circleOpOfContinuous_continuousOfFejerRieszOp hn b,
      lipSeminorm_circleSpectralTriple _ hf]

end MapsKL

/-! ### 4. Lemma 14 and Lemma 15 -/

section ApproximationEstimates

/-- **Lemma 14**: for all `x ∈ C^∞(S¹)`, `‖L_n(K_n(x)) - x‖ ≤ γ_n ‖[D, x]‖` with
`γ_n = circleFejerFirstMoment n → 0`. -/
theorem norm_sub_fejerRiesz_L_K_le {n : ℕ} (hn : 0 < n) (x : circleSmoothSubspace) :
    ‖fejerRieszMapL n hn (fejerRieszMapK n hn x.1) - x.1‖ ≤
      circleFejerFirstMoment n * circleSpectralTriple.lipSeminorm x.1 := by
  set f : C(CircleSpace, ℂ) := continuousOfCircleOp x.1
  have hf : f ∈ circleSmoothSubmodule := (mem_circleSmoothSubspace_iff x.1).mp x.2
  have hsub : fejerRieszMapL n hn (fejerRieszMapK n hn x.1) - x.1 =
      circleOpOfContinuous (circleFejerConv n f - f) := by
    rw [map_sub, fejerRieszMapL_fejerRieszMapK, circleOpOfContinuous_continuousOfCircleOp]
  rw [hsub, norm_circleOpOfContinuous, norm_sub_rev]
  have hfejer := norm_sub_circleFejerConv_le hn f hf
  rwa [show circleOpOfContinuous f = x.1 from circleOpOfContinuous_continuousOfCircleOp x.1] at
    hfejer

private def fejerRieszSgn (k : ℤ) : ℂ :=
  if 0 < k then 1 else if k < 0 then -1 else 0

private lemma fejerRieszSgn_mul_int (k : ℤ) :
    fejerRieszSgn k * (k : ℂ) = (k.natAbs : ℂ) := by
  unfold fejerRieszSgn
  split_ifs with hpos hneg
  · rw [one_mul]
    have h : ((k.natAbs : ℤ) : ℂ) = (k : ℂ) := congrArg Int.cast (Int.natAbs_of_nonneg hpos.le)
    simpa using h.symm
  · rw [neg_one_mul]
    have h : ((k.natAbs : ℤ) : ℂ) = ((-k : ℤ) : ℂ) :=
      congrArg Int.cast (Int.ofNat_natAbs_of_nonpos hneg.le)
    simpa using h.symm
  · have hk : k = 0 := by omega
    subst hk; simp

private lemma norm_fejerRieszSgn_sq_le_one (k : ℤ) : ‖fejerRieszSgn k‖ ^ 2 ≤ 1 := by
  unfold fejerRieszSgn
  split_ifs <;> norm_num

private def fejerRieszSignPoly (n : ℕ) : C(CircleSpace, ℂ) :=
  ∑ k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1), fejerRieszSgn k • fourier (T := 2 * Real.pi) k

private lemma integral_norm_sq_fejerRieszSignPoly_le {n : ℕ} (hn : 0 < n) :
    ∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ ^ 2 ∂circleHaarFR ≤ 2 * (n : ℝ) - 1 := by
  set I : Finset ℤ := Finset.Icc (-(n : ℤ) + 1) (n - 1)
  have hpoint (y : CircleSpace) :
      ((‖fejerRieszSignPoly n y‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ I, ∑ m ∈ I, (conj (fejerRieszSgn k) * fejerRieszSgn m) *
          (fourier (T := 2 * Real.pi) (-k) y * fourier (T := 2 * Real.pi) m y) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    simp only [fejerRieszSignPoly, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      map_sum, map_mul, fourier_conj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hC : ((∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ ^ 2 ∂circleHaarFR : ℝ) : ℂ) =
      ((∑ k ∈ I, ‖fejerRieszSgn k‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ ^ 2 ∂circleHaarFR : ℝ) : ℂ) =
        ∫ y : CircleSpace, ((‖fejerRieszSignPoly n y‖ ^ 2 : ℝ) : ℂ) ∂circleHaarFR from
      integral_ofReal.symm]
    simp_rw [hpoint]
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun m _ ↦
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
    have hterm (m : ℤ) :
        ∫ y : CircleSpace, (conj (fejerRieszSgn k) * fejerRieszSgn m) *
            (fourier (T := 2 * Real.pi) (-k) y * fourier (T := 2 * Real.pi) m y) ∂circleHaarFR =
          (conj (fejerRieszSgn k) * fejerRieszSgn m) *
            Pi.single (M := fun _ : ℤ ↦ ℂ) m (1 : ℂ) k := by
      rw [integral_const_mul]
      congr 1
      simpa [fourierCoeff, smul_eq_mul] using
        congrFun (fourierCoeff_fourier (T := 2 * Real.pi) m) k
    simp_rw [hterm]
    rw [Finset.sum_eq_single k
      (fun m _ hmk ↦ by rw [Pi.single_eq_of_ne (Ne.symm hmk), mul_zero])
      (fun h ↦ absurd hk h), Pi.single_eq_same, mul_one, Complex.conj_mul']
  have hparseval : ∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ ^ 2 ∂circleHaarFR =
      ∑ k ∈ I, ‖fejerRieszSgn k‖ ^ 2 := Complex.ofReal_injective hC
  rw [hparseval]
  have hcard : (I.card : ℝ) = 2 * (n : ℝ) - 1 := by
    have hc : I.card = 2 * n - 1 := by
      simp only [I, Int.card_Icc]
      omega
    rw [hc]
    have h1 : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  calc ∑ k ∈ I, ‖fejerRieszSgn k‖ ^ 2
      ≤ ∑ _k ∈ I, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ norm_fejerRieszSgn_sq_le_one k
    _ = (I.card : ℝ) := by simp
    _ = 2 * (n : ℝ) - 1 := hcard

private lemma integral_norm_fejerRieszSignPoly_le {n : ℕ} (hn : 0 < n) :
    ∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ ∂circleHaarFR ≤ Real.sqrt (2 * (n : ℝ) - 1) := by
  set M : ℝ := ∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ ∂circleHaarFR
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hint1 : Integrable (fun y : CircleSpace ↦ ‖fejerRieszSignPoly n y‖) circleHaarFR :=
    (fejerRieszSignPoly n).continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun y : CircleSpace ↦ ‖fejerRieszSignPoly n y‖ ^ 2) circleHaarFR :=
    ((fejerRieszSignPoly n).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint12 : Integrable
      (fun y : CircleSpace ↦ ‖fejerRieszSignPoly n y‖ ^ 2 - (2 * M) * ‖fejerRieszSignPoly n y‖)
      circleHaarFR :=
    hint2.sub (hint1.const_mul (2 * M))
  have hvar : 0 ≤ ∫ y : CircleSpace, (‖fejerRieszSignPoly n y‖ - M) ^ 2 ∂circleHaarFR :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand :
      ∫ y : CircleSpace, (‖fejerRieszSignPoly n y‖ - M) ^ 2 ∂circleHaarFR =
        (∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ ^ 2 ∂circleHaarFR) - M ^ 2 := by
    have hfn : (fun y : CircleSpace ↦ (‖fejerRieszSignPoly n y‖ - M) ^ 2) =
        fun y ↦ (‖fejerRieszSignPoly n y‖ ^ 2 - (2 * M) * ‖fejerRieszSignPoly n y‖) + M ^ 2 := by
      ext y; ring
    rw [hfn, integral_add hint12 (integrable_const _),
      integral_sub hint2 (hint1.const_mul (2 * M)), integral_const_mul, integral_const]
    have hprob : circleHaarFR.real Set.univ = 1 := by
      simp [Measure.real, MeasureTheory.IsProbabilityMeasure.measure_univ]
    rw [hprob, one_smul]
    change (∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ ^ 2 ∂circleHaarFR) -
        2 * M * M + M ^ 2 = _
    ring
  have hsq : M ^ 2 ≤ 2 * (n : ℝ) - 1 := by
    linarith [integral_norm_sq_fejerRieszSignPoly_le hn]
  exact Real.le_sqrt_of_sq_le hsq

private lemma sub_circleFejerConv_eq_conv_signPoly {n : ℕ} (hn : 0 < n) {p : C(CircleSpace, ℂ)}
    (hp : p ∈ fejerRieszContinuousSubmodule n) (x : CircleSpace) :
    p x - circleFejerConv n p x =
      ∫ y : CircleSpace, fejerRieszSignPoly n y *
        (((n : ℂ)⁻¹ * (-Complex.I)) • circleDeriv p) (x - y) ∂circleHaarFR := by
  set I : Finset ℤ := Finset.Icc (-(n : ℤ) + 1) (n - 1)
  set h : C(CircleSpace, ℂ) := ((n : ℂ)⁻¹ * (-Complex.I)) • circleDeriv p
  have hsmooth : p ∈ circleSmoothSubmodule :=
    fejerRieszContinuousSubmodule_le_circleSmoothSubmodule n hp
  have hfc_h (k : ℤ) : fourierCoeff h k = (n : ℂ)⁻¹ * (k : ℂ) * fourierCoeff p k := by
    rw [fourierCoeff_smul_continuous, fourierCoeff_circleDeriv hsmooth k]
    calc (n : ℂ)⁻¹ * (-Complex.I) * ((k : ℂ) * Complex.I * fourierCoeff p k)
        = (n : ℂ)⁻¹ * (-(Complex.I * Complex.I)) * ((k : ℂ) * fourierCoeff p k) := by ring
      _ = (n : ℂ)⁻¹ * (k : ℂ) * fourierCoeff p k := by simp [Complex.I_mul_I, mul_assoc]
  have hrhs :
      ∫ y : CircleSpace, fejerRieszSignPoly n y * h (x - y) ∂circleHaarFR =
        ∑ k ∈ I, ((k.natAbs : ℂ) / (n : ℂ)) * fourierCoeff p k *
          fourier (T := 2 * Real.pi) k x := by
    have hfun : (fun y : CircleSpace ↦ fejerRieszSignPoly n y * h (x - y)) =
        fun y ↦ ∑ k ∈ I, fejerRieszSgn k * (fourier (T := 2 * Real.pi) k y * h (x - y)) := by
      ext y
      simp only [fejerRieszSignPoly, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, Finset.sum_mul, mul_assoc, I]
    rw [hfun, MeasureTheory.integral_finsetSum _ fun k _ ↦
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    have hconv : ∫ y : CircleSpace, fourier (T := 2 * Real.pi) k y * h (x - y) ∂circleHaarFR =
        fourierCoeff h k * fourier (T := 2 * Real.pi) k x := by
      rw [← integral_sub_left_eq_self
        (fun z : CircleSpace ↦ fourier (T := 2 * Real.pi) k z * h (x - z)) circleHaarFR x]
      have hfour (z : CircleSpace) :
          fourier (T := 2 * Real.pi) k (x - z) * h (x - (x - z)) =
            fourier (T := 2 * Real.pi) k x * (fourier (T := 2 * Real.pi) (-k) z * h z) := by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
        rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, sub_sub_cancel, fourier_coe_apply,
          fourier_coe_apply, fourier_coe_apply]
        push_cast
        rw [show 2 * Real.pi * Complex.I * k * (t - s) / (2 * Real.pi) =
            2 * Real.pi * Complex.I * k * t / (2 * Real.pi) +
              2 * Real.pi * Complex.I * (-k) * s / (2 * Real.pi) by ring, Complex.exp_add]
        ring
      simp_rw [hfour, integral_const_mul, mul_comm (fourier (T := 2 * Real.pi) k x)]
      rfl
    rw [hconv, hfc_h k]
    calc fejerRieszSgn k * ((n : ℂ)⁻¹ * (k : ℂ) * fourierCoeff p k *
            fourier (T := 2 * Real.pi) k x)
        = (fejerRieszSgn k * (k : ℂ)) * (n : ℂ)⁻¹ * fourierCoeff p k *
            fourier (T := 2 * Real.pi) k x := by ring
      _ = ((k.natAbs : ℂ) / (n : ℂ)) * fourierCoeff p k *
            fourier (T := 2 * Real.pi) k x := by rw [fejerRieszSgn_mul_int, div_eq_mul_inv]
  have hp_eq := congrArg (fun q : C(CircleSpace, ℂ) ↦ q x)
    (eq_sum_fourierCoeff_of_mem_fejerRiesz hp)
  rw [hrhs, circleFejerConv_eq_sum_fourierCoeff hn p x, hp_eq]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- **Lemma 15**: for all `a ∈ C^*(ℤ)_{(n)}` (`n > 0`),
`‖K_n(L_n(a)) - a‖ ≤ (√(2n - 1) / n) * ‖[D, a]‖`. -/
theorem norm_sub_fejerRiesz_K_L_le {n : ℕ} (hn : 0 < n) (a : fejerRieszOpSys n hn) :
    ‖fejerRieszMapK n hn (fejerRieszMapL n hn a) - a‖ ≤
      (Real.sqrt (2 * (n : ℝ) - 1) / (n : ℝ)) * (fejerRieszSpectralTriple n hn).lipSeminorm a := by
  set p : C(CircleSpace, ℂ) := continuousOfFejerRieszOp n hn a
  have hp : p ∈ fejerRieszContinuousSubmodule n := continuousOfFejerRieszOp_mem hn a
  set h : C(CircleSpace, ℂ) := ((n : ℂ)⁻¹ * (-Complex.I)) • circleDeriv p
  have hnorm_h : ‖h‖ = (n : ℝ)⁻¹ * ‖circleDeriv p‖ := by
    simp only [h, norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_neg, Complex.norm_I,
      mul_one]
  have hnorm_eq :
      ‖fejerRieszMapK n hn (fejerRieszMapL n hn a) - a‖ = ‖p - circleFejerConv n p‖ := by
    rw [← norm_continuousOfFejerRieszOp hn, map_sub, continuousOfFejerRieszOp_fejerRieszMapK,
      norm_sub_rev]
    rfl
  rw [hnorm_eq, lipSeminorm_fejerRieszSpectralTriple hn]
  refine (ContinuousMap.norm_le _
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _))).mpr
    fun x ↦ ?_
  rw [ContinuousMap.sub_apply, sub_circleFejerConv_eq_conv_signPoly hn hp x]
  calc ‖∫ y : CircleSpace, fejerRieszSignPoly n y * h (x - y) ∂circleHaarFR‖
      ≤ ∫ y : CircleSpace, ‖fejerRieszSignPoly n y * h (x - y)‖ ∂circleHaarFR :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ * ‖h‖ ∂circleHaarFR := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((fejerRieszSignPoly n).continuous.norm.mul
            continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
          (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _) (norm_nonneg _)
    _ = (∫ y : CircleSpace, ‖fejerRieszSignPoly n y‖ ∂circleHaarFR) * ‖h‖ :=
        integral_mul_const _ _
    _ ≤ Real.sqrt (2 * (n : ℝ) - 1) * ((n : ℝ)⁻¹ * ‖circleDeriv p‖) := by
        rw [hnorm_h]
        exact mul_le_mul_of_nonneg_right (integral_norm_fejerRieszSignPoly_le hn) (by positivity)
    _ = (Real.sqrt (2 * (n : ℝ) - 1) / (n : ℝ)) * ‖circleDeriv p‖ := by
        rw [div_eq_mul_inv, mul_assoc]

/-- The Lemma 15 error sequence `γ'_n = √(2n - 1) / n` converges to `0` as `n → ∞`. -/
theorem tendsto_fejerRiesz_errorSeq :
    Tendsto (fun n : ℕ ↦ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n : ℕ ↦ Real.sqrt 2 * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹)
    (fun n ↦ div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ ?_) ?_
  · let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    calc Real.sqrt (2 * m - 1) / m
        ≤ Real.sqrt (2 * m) / m := by
          gcongr; linarith
      _ = Real.sqrt 2 * (Real.sqrt m)⁻¹ := by
          have hsq : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), eq_mul_inv_iff_mul_eq₀ hsq,
            div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt hm_pos.le,
            mul_div_cancel_right₀ _ hm_pos.ne']
  · have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (tendsto_inv_atTop_zero.comp hsqrt).const_mul (Real.sqrt 2)

end ApproximationEstimates

/-! ### 5. Proposition 16: Gromov–Hausdorff Convergence of State Spaces -/

section GHConvergence

private lemma nontrivial_circleH : Nontrivial CircleH := by
  refine ⟨⟨fourierBasis (T := 2 * Real.pi) 0, 0, fun h ↦ ?_⟩⟩
  have h1 : ‖fourierBasis (T := 2 * Real.pi) 0‖ = 1 :=
    (fourierBasis (T := 2 * Real.pi)).orthonormal.1 0
  rw [h, norm_zero] at h1
  norm_num at h1

scoped instance instNontrivialCircleH : Nontrivial CircleH := nontrivial_circleH

/-- Explicit-rate `C¹`-approximate order isomorphism `(K_{n+1}, L_{n+1})` between the
Fejér–Riesz spectral triples `(C^*(ℤ)_{(n+1)}, L²(S¹), D)` and `(C^∞(S¹), L²(S¹), D)`. -/
theorem isC1ApproximateOrderIsoWith_fejerRiesz :
    IsC1ApproximateOrderIsoWith
      (fun n ↦ fejerRieszSpectralTriple (n + 1) (Nat.succ_pos n))
      circleSpectralTriple
      (fun n ↦ fejerRieszMapK (n + 1) (Nat.succ_pos n))
      (fun n ↦ fejerRieszMapL (n + 1) (Nat.succ_pos n))
      (fun n ↦ circleFejerFirstMoment (n + 1))
      (fun n ↦ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) where
  isPositive_R n := isPositive_fejerRieszMapK (Nat.succ_pos n)
  isUnital_R n := isUnital_fejerRieszMapK (Nat.succ_pos n)
  isPositive_S n := isPositive_fejerRieszMapL (Nat.succ_pos n)
  isUnital_S n := isUnital_fejerRieszMapL (Nat.succ_pos n)
  nonneg_gamma n := circleFejerFirstMoment_nonneg (n + 1)
  nonneg_gamma' _ := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  tendsto_gamma := tendsto_circleFejerFirstMoment.comp (tendsto_add_atTop_nat 1)
  tendsto_gamma' := tendsto_fejerRiesz_errorSeq
  approx_target n a := norm_sub_fejerRiesz_L_K_le (Nat.succ_pos n) a
  approx_source n h := norm_sub_fejerRiesz_K_L_le (Nat.succ_pos n) h.1
  c1Contractive_R n := isC1Contractive_fejerRieszMapK (Nat.succ_pos n)
  c1Contractive_S n := isC1Contractive_fejerRieszMapL (Nat.succ_pos n)

/-- **Proposition 16**: the sequence of state spaces `{(S(C^*(ℤ)_{(n+1)}), d_{n+1})}_n`
converges to `(S(C(S¹)), d)` in Gromov–Hausdorff distance. -/
theorem tendsto_ghDist_fejerRiesz_circle :
    Tendsto
      (fun n ↦ ghDistStateSpaces
        (fejerRieszSpectralTriple (n + 1) (Nat.succ_pos n))
        circleSpectralTriple
        (fejerRieszSpectralTriple_agreesWithWeakStar (Nat.succ_pos n))
        circleSpectralTriple_agreesWithWeakStar)
      atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n ↦ ghDistStateSpaces_nonneg
      (fejerRieszSpectralTriple (n + 1) (Nat.succ_pos n))
      circleSpectralTriple
      (fejerRieszSpectralTriple_agreesWithWeakStar (Nat.succ_pos n))
      circleSpectralTriple_agreesWithWeakStar)
    (ghDist_stateSpace_le
      (fun n ↦ fejerRieszSpectralTriple_agreesWithWeakStar (Nat.succ_pos n))
      circleSpectralTriple_agreesWithWeakStar
      isC1ApproximateOrderIsoWith_fejerRiesz)
    ?_
  simpa using isC1ApproximateOrderIsoWith_fejerRiesz.tendsto_gamma.add
    isC1ApproximateOrderIsoWith_fejerRiesz.tendsto_gamma'

end GHConvergence

end

end Papers.arxiv_2005_08544
