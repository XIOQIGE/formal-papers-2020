module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Duse, "A generalized Montel theorem
   for a class of first order elliptic equations with measurable coefficients",
   arXiv:2011.12185, https://arxiv.org/abs/2011.12185v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.SmoothDiffOp
public import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import PaperLib.Analysis.LocallyConvex.WeakHypoelliptic
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Separation.Regular

/-!
# Montel Compactness and Weak Hypoellipticity

This module formalizes the introductory results of Erik Duse's paper on generalized Montel
theorems for elliptic systems, proved completely under standard Lean axioms:

1. **Classical Montel selection theorem and errata counterexamples**:
   repaired statements of Montel's theorem on complex domains (requiring local boundedness of the
   family, and sequential closure under locally uniform convergence when the limit is required to
   remain in the family), together with explicit counterexamples on the open unit disk when either
   hypothesis is omitted.
2. **Weak hypoellipticity and smooth kernel**:
   characterization of the smooth solution kernel `MeasureTheory.hypoellipticKernel P` and weak
   hypoellipticity `MeasureTheory.IsWeaklyHypoelliptic P`, plus restriction of smooth differential
   operators to open subdomains.
3. **Bär's interior estimate and sequential compactness**:
   interior $C^k$-by-$L^1$ estimates (on compact subsets and relatively compact open subdomains)
   and sequential $C^\infty$-compactness of locally $L^1$-bounded families in the kernel of a
   weakly hypoelliptic operator.
4. **Non-vacuity witnesses**:
   non-degenerate concrete instances verifying all hypotheses of the repaired Montel theorem and
   Bär's sequential compactness theorem.
-/

public section

open Filter Metric Set TopologicalSpace Topology
open scoped ContDiff Topology

namespace Papers.arxiv_2011_12185

/-! ### Classical Montel selection theorem and counterexamples -/

section ClassicalMontel

/-- **Montel's selection theorem (open-set sequence form)**: any locally bounded sequence of
holomorphic functions on an open set `Ω ⊆ ℂ` admits a subsequence converging locally uniformly on
`Ω` (and uniformly on every compact subset `K ⊆ Ω`) to a holomorphic function on `Ω`. -/
theorem montel_repaired_of_isOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℕ → ℂ → ℂ}
    (hf : ∀ j, DifferentiableOn ℂ (f j) Ω) (hb : TauCeti.IsLocallyBoundedOn f Ω) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop Ω ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
  obtain ⟨φ, g, hφ, hg, hconv⟩ := TauCeti.montel hΩ hf hb
  exact ⟨φ, g, hφ, hg, hconv, (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hconv⟩

/-- **Montel's selection theorem (domain sequence form)**: for any domain `Ω ⊆ ℂ` (open,
preconnected, and nonempty), every locally bounded sequence of holomorphic functions on `Ω` admits
a subsequence converging locally uniformly on `Ω` and uniformly on every compact subset `K ⊆ Ω`
to a holomorphic function on `Ω`. -/
theorem montel_repaired {Ω : Set ℂ} (hΩ : IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty)
    {f : ℕ → ℂ → ℂ} (hf : ∀ j, DifferentiableOn ℂ (f j) Ω)
    (hb : TauCeti.IsLocallyBoundedOn f Ω) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop Ω ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K :=
  montel_repaired_of_isOpen hΩ.1 hf hb

/-- **Montel's selection theorem (family form)**: for any domain `Ω ⊆ ℂ` and locally bounded
family `ℱ` of holomorphic functions on `Ω`, every sequence in `ℱ` admits a subsequence converging
locally uniformly on `Ω` and uniformly on every compact subset `K ⊆ Ω` to a holomorphic function
on `Ω`. -/
theorem montel_family_repaired {Ω : Set ℂ} (hΩ : IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty)
    {ℱ : Set (ℂ → ℂ)} (hℱ_hol : ∀ h ∈ ℱ, DifferentiableOn ℂ h Ω)
    (hℱ_bd : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ h ∈ ℱ, ∀ z ∈ K, ‖h z‖ ≤ C)
    {f : ℕ → ℂ → ℂ} (hf_mem : ∀ j, f j ∈ ℱ) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop Ω ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
  have hb : TauCeti.IsLocallyBoundedOn f Ω :=
    TauCeti.isLocallyBoundedOn_def.mpr fun K hKΩ hK ↦
      let ⟨C, hC⟩ := hℱ_bd K hKΩ hK
      ⟨C, fun j z hz ↦ hC (f j) (hf_mem j) z hz⟩
  exact montel_repaired hΩ (fun j ↦ hℱ_hol (f j) (hf_mem j)) hb

/-- **Montel's selection theorem (sequentially closed family form)**: if a locally bounded family
`ℱ` of holomorphic functions on a domain `Ω ⊆ ℂ` is sequentially closed under locally uniform
convergence on `Ω`, then every sequence in `ℱ` has a subsequence converging locally uniformly on
`Ω` (and uniformly on compact subsets) to a holomorphic function `g ∈ ℱ`. -/
theorem montel_family_closed_repaired {Ω : Set ℂ}
    (hΩ : IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty) {ℱ : Set (ℂ → ℂ)}
    (hℱ_hol : ∀ h ∈ ℱ, DifferentiableOn ℂ h Ω)
    (hℱ_bd : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ h ∈ ℱ, ∀ z ∈ K, ‖h z‖ ≤ C)
    (hℱ_closed : ∀ (u : ℕ → ℂ → ℂ) (g : ℂ → ℂ), (∀ j, u j ∈ ℱ) →
      DifferentiableOn ℂ g Ω → TendstoLocallyUniformlyOn u g atTop Ω → g ∈ ℱ)
    {f : ℕ → ℂ → ℂ} (hf_mem : ∀ j, f j ∈ ℱ) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ g ∈ ℱ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop Ω ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
  obtain ⟨φ, g, hφ, hg, hloc, hcomp⟩ := montel_family_repaired hΩ hℱ_hol hℱ_bd hf_mem
  exact ⟨φ, g, hφ, hℱ_closed (fun k ↦ f (φ k)) g (fun k ↦ hf_mem (φ k)) hg hloc,
    hg, hloc, hcomp⟩

/-- **Counterexample for missing uniform local boundedness**: on the open unit disk
`Ω = Metric.ball (0 : ℂ) 1` (a domain in `ℂ`), each constant function `F n z = n` is holomorphic
and bounded on `Ω`, yet no subsequence of `F` converges pointwise at `0` or locally uniformly on
`Ω`. -/
theorem counterexample_thm1_unbounded_family :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let F : ℕ → ℂ → ℂ := fun n _ ↦ (n : ℂ)
    (IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty) ∧
      (∀ n, DifferentiableOn ℂ (F n) Ω) ∧
      (∀ n, ∃ C : ℝ, ∀ z ∈ Ω, ‖F n z‖ ≤ C) ∧
      (∀ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ →
        ¬ Tendsto (fun k ↦ F (φ k) 0) atTop (𝓝 (g 0))) ∧
      (∀ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ →
        ¬ TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) g atTop Ω) := by
  intro Ω F
  have hpt : ∀ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ →
      ¬ Tendsto (fun k ↦ F (φ k) 0) atTop (𝓝 (g 0)) := by
    intro φ g hφ htend
    have hnorm : Tendsto (fun k ↦ ‖F (φ k) 0‖) atTop (𝓝 ‖g 0‖) :=
      (continuous_norm.tendsto (g 0)).comp htend
    simp only [F, Complex.norm_natCast] at hnorm
    have hatTop : Tendsto (fun k ↦ ((φ k : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    exact not_tendsto_atTop_of_tendsto_nhds hnorm hatTop
  refine ⟨⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected,
      ⟨0, Metric.mem_ball_self one_pos⟩⟩,
    fun _ ↦ differentiableOn_const _, fun n ↦ ⟨n, fun _ _ ↦ by simp [F]⟩, hpt, ?_⟩
  intro φ g hφ hloc
  exact hpt φ g hφ (hloc.tendsto_at (Metric.mem_ball_self one_pos))

/-- **Counterexample for missing closedness of the family**: on the open unit disk
`Ω = Metric.ball (0 : ℂ) 1`, the family `ℱ = Set.range (fun n _ ↦ ((n : ℂ) + 1)⁻¹)` consists
of holomorphic functions uniformly bounded by `1` on `Ω`, yet no subsequence of
`F n _ = ((n : ℂ) + 1)⁻¹` converges locally uniformly on `Ω` (or even pointwise at `0`) to any
function in `ℱ`. -/
theorem counterexample_thm1_limit_not_in_family :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let F : ℕ → ℂ → ℂ := fun n _ ↦ ((n : ℂ) + 1)⁻¹
    let ℱ : Set (ℂ → ℂ) := Set.range F
    (IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty) ∧
      (∀ f ∈ ℱ, DifferentiableOn ℂ f Ω) ∧
      (∀ f ∈ ℱ, ∀ z ∈ Ω, ‖f z‖ ≤ 1) ∧
      (∀ n, F n ∈ ℱ) ∧
      (∀ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ → g ∈ ℱ →
        ¬ Tendsto (fun k ↦ F (φ k) 0) atTop (𝓝 (g 0))) ∧
      (∀ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ → g ∈ ℱ →
        ¬ TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) g atTop Ω) := by
  intro Ω F ℱ
  have hpt : ∀ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ → g ∈ ℱ →
      ¬ Tendsto (fun k ↦ F (φ k) 0) atTop (𝓝 (g 0)) := by
    rintro φ _ hφ ⟨m, rfl⟩ htend
    have hzero : Tendsto (fun k ↦ F (φ k) 0) atTop (𝓝 0) := by
      have hreal : Tendsto (fun k ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp
          hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
      rw [Metric.tendsto_atTop] at hreal ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hreal ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hnorm : ‖((φ k : ℂ) + 1)‖ = (φ k : ℝ) + 1 := by
        rw [show ((φ k : ℂ) + 1) = (((φ k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hk' := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk'
      simpa [F, dist_zero_right, norm_inv, hnorm] using hk'
    have heq : (0 : ℂ) = ((m : ℂ) + 1)⁻¹ := tendsto_nhds_unique hzero htend
    have hne : ((m : ℂ) + 1) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    exact inv_ne_zero hne heq.symm
  refine ⟨⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected,
      ⟨0, Metric.mem_ball_self one_pos⟩⟩,
    by rintro f ⟨n, rfl⟩; exact differentiableOn_const _,
    by rintro f ⟨n, rfl⟩ z _
       have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
       have hnorm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
         rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
           Complex.norm_real, Real.norm_of_nonneg (by positivity)]
       simpa [F, hnorm] using inv_le_one_of_one_le₀ h1,
    Set.mem_range_self, hpt, ?_⟩
  intro φ g hφ hg hloc
  exact hpt φ g hφ hg (hloc.tendsto_at (Metric.mem_ball_self one_pos))

end ClassicalMontel

/-! ### Weak hypoellipticity and the smooth solution kernel -/

section WeakHypoellipticityDef

variable {n : ℕ} {Ω U : Opens (EuclideanSpace ℝ (Fin n))} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Set-level characterization of the smooth classical solution kernel
`MeasureTheory.hypoellipticKernel P = { u ∈ C^∞(Ω, E) | ∀ x ∈ Ω, P u x = 0 }`. -/
theorem smoothKernel_eq_hypoellipticKernel (P : MeasureTheory.SmoothLinearDiffOp Ω E F) :
    (MeasureTheory.hypoellipticKernel P :
        Set { u : EuclideanSpace ℝ (Fin n) → E // ContDiffOn ℝ ∞ u Ω }) =
      { u | ∀ x ∈ Ω, P.apply u.1 x = 0 } := by
  ext u
  simp [MeasureTheory.mem_hypoellipticKernel_iff]

/-- Every element of `MeasureTheory.hypoellipticKernel P` is a weak solution of `P u = 0`. -/
theorem mem_hypoellipticKernel_isWeakSolution {P : MeasureTheory.SmoothLinearDiffOp Ω E F}
    {u : { u : EuclideanSpace ℝ (Fin n) → E // ContDiffOn ℝ ∞ u Ω }}
    (hu : u ∈ MeasureTheory.hypoellipticKernel P) :
    MeasureTheory.IsWeakSolution P u.1 :=
  MeasureTheory.ContDiffOn.isWeakSolution_of_apply_eq_zero u.2
    (MeasureTheory.mem_hypoellipticKernel_iff.mp hu)

/-- Characterization of weak hypoellipticity (`MeasureTheory.IsWeaklyHypoelliptic P`): every
weak solution of `P u = 0` on `Ω` agrees almost everywhere on `Ω` with a smooth function. -/
theorem isWeaklyHypoelliptic_iff_def (P : MeasureTheory.SmoothLinearDiffOp Ω E F) :
    MeasureTheory.IsWeaklyHypoelliptic P ↔
      ∀ u : EuclideanSpace ℝ (Fin n) → E, MeasureTheory.IsWeakSolution P u →
        ∃ v : EuclideanSpace ℝ (Fin n) → E,
          ContDiffOn ℝ ∞ v Ω ∧ u =ᵐ[MeasureTheory.volume.restrict Ω] v :=
  MeasureTheory.isWeaklyHypoelliptic_iff

/-- Restriction of a smooth-coefficient linear differential operator `P` on `Ω` to an open
subset `U ⊆ Ω`. -/
noncomputable def SmoothLinearDiffOp.restrict (P : MeasureTheory.SmoothLinearDiffOp Ω E F)
    (hU : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω) :
    MeasureTheory.SmoothLinearDiffOp U E F where
  order := P.order
  coeff := P.coeff
  smooth_coeff α := (P.smooth_coeff α).mono hU

/-- Pointwise evaluation of a restricted smooth linear differential operator agrees with
`P.apply`. -/
@[simp, grind =]
theorem SmoothLinearDiffOp.restrict_apply (P : MeasureTheory.SmoothLinearDiffOp Ω E F)
    (hU : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (u : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    (SmoothLinearDiffOp.restrict P hU).apply u x = P.apply u x := by
  simp only [MeasureTheory.SmoothLinearDiffOp.apply_def]
  rfl

/-- Restriction of a smooth classical solution in `MeasureTheory.hypoellipticKernel P` to an
open subset `U ⊆ Ω`. -/
def hypoellipticKernelRestrict {P : MeasureTheory.SmoothLinearDiffOp Ω E F}
    (hU : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (u : MeasureTheory.hypoellipticKernel P) :
    MeasureTheory.hypoellipticKernel (SmoothLinearDiffOp.restrict P hU) :=
  ⟨⟨u.1.1, u.1.2.mono hU⟩, fun x hx ↦ by
    rw [SmoothLinearDiffOp.restrict_apply]
    exact (MeasureTheory.mem_hypoellipticKernel_iff.mp u.2) x (hU hx)⟩

end WeakHypoellipticityDef

/-! ### Bär's interior estimate and sequential compactness -/

section BarResults

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Bär's interior $C^k$-by-$L^1$ estimate (compact subset form)**: for a weakly hypoelliptic
operator `P` on `Ω`, any compact subset `K ⊆ Ω` and order `k : ℕ` admit a compact `L ⊆ Ω` with
`K ⊆ L` and `C > 0` such that `‖iteratedFDeriv ℝ j u.1.1 x‖ ≤ C * ∫ y in L, ‖u.1.1 y‖` for all
`u : hypoellipticKernel P`, `j ≤ k`, and `x ∈ K`. -/
theorem bar_interior_ck_estimate {P : MeasureTheory.SmoothLinearDiffOp Ω E F}
    (hP : MeasureTheory.IsWeaklyHypoelliptic P)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (k : ℕ) :
    ∃ L, IsCompact L ∧ L ⊆ Ω ∧ K ⊆ L ∧ ∃ C > 0, ∀ u : MeasureTheory.hypoellipticKernel P,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j u.1.1 x‖ ≤ C * ∫ y in L, ‖u.1.1 y‖ :=
  hP.exists_c_k_bound_of_isCompact hK hKΩ k

/-- **Bär's interior $C^k$-by-$L^1$ estimate (existence of relatively compact open set)**: for a
weakly hypoelliptic operator `P` on `Ω`, any compact `K ⊆ Ω` and `k : ℕ` admit an open
`U ⋐ Ω` containing `K` and `C > 0` bounding `C^k(K)` norms by `L¹(U)` norms on
`MeasureTheory.hypoellipticKernel P`. -/
theorem bar_interior_ck_estimate_exists_open {P : MeasureTheory.SmoothLinearDiffOp Ω E F}
    (hP : MeasureTheory.IsWeaklyHypoelliptic P)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (k : ℕ) :
    ∃ U : Opens (EuclideanSpace ℝ (Fin n)),
      K ⊆ U ∧ IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) ∧
      closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω ∧
      ∃ C > 0, ∀ u : MeasureTheory.hypoellipticKernel P,
        ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j u.1.1 x‖ ≤ C * ∫ y in U, ‖u.1.1 y‖ := by
  obtain ⟨L, hL_cpt, hLΩ, hKL, C, hC, hbd⟩ := bar_interior_ck_estimate hP hK hKΩ k
  obtain ⟨V, hV_open, hLV, hV_sub, hV_cpt⟩ :=
    exists_open_between_and_isCompact_closure hL_cpt Ω.isOpen hLΩ
  refine ⟨⟨V, hV_open⟩, hKL.trans hLV, hV_cpt, hV_sub, C, hC, fun u j hj x hxK ↦ ?_⟩
  have hu_int_cl : MeasureTheory.IntegrableOn (fun y ↦ ‖u.1.1 y‖) (closure V)
      MeasureTheory.volume :=
    ((u.1.2.continuousOn.mono hV_sub).norm).integrableOn_compact hV_cpt
  have hmono : ∫ y in L, ‖u.1.1 y‖ ≤ ∫ y in V, ‖u.1.1 y‖ :=
    MeasureTheory.setIntegral_mono_set (hu_int_cl.mono_set subset_closure)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ hLV h)
  exact (hbd u j hj x hxK).trans (mul_le_mul_of_nonneg_left hmono hC.le)

/-- **Bär's interior $C^k$-by-$L^1$ estimate (given relatively compact open `U ⋐ Ω`)**: when
`U ⋐ Ω` contains `K` and the restricted operator `SmoothLinearDiffOp.restrict P hU` is weakly
hypoelliptic on `U`, there exists `C > 0` such that
`‖iteratedFDeriv ℝ j u.1.1 x‖ ≤ C * ∫ y in U, ‖u.1.1 y‖` for all `u : hypoellipticKernel P`,
`j ≤ k`, and `x ∈ K`. -/
theorem bar_interior_ck_estimate_of_relCompact {U : Opens (EuclideanSpace ℝ (Fin n))}
    {P : MeasureTheory.SmoothLinearDiffOp Ω E F}
    (hU_cpt : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hU_sub : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hPU : MeasureTheory.IsWeaklyHypoelliptic
      (SmoothLinearDiffOp.restrict P (subset_closure.trans hU_sub)))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    ∃ C > 0, ∀ u : MeasureTheory.hypoellipticKernel P,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j u.1.1 x‖ ≤ C * ∫ y in U, ‖u.1.1 y‖ := by
  let hUΩ : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω := subset_closure.trans hU_sub
  obtain ⟨L, _, hLU, _, C, hC, hbd⟩ := hPU.exists_c_k_bound_of_isCompact hK hKU k
  refine ⟨C, hC, fun u j hj x hxK ↦ ?_⟩
  have hu_int_cl : MeasureTheory.IntegrableOn (fun y ↦ ‖u.1.1 y‖)
      (closure (U : Set (EuclideanSpace ℝ (Fin n)))) MeasureTheory.volume :=
    ((u.1.2.continuousOn.mono hU_sub).norm).integrableOn_compact hU_cpt
  have hmono : ∫ y in L, ‖u.1.1 y‖ ≤ ∫ y in U, ‖u.1.1 y‖ :=
    MeasureTheory.setIntegral_mono_set (hu_int_cl.mono_set subset_closure)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ hLU h)
  exact (hbd (hypoellipticKernelRestrict hUΩ u) j hj x hxK).trans
    (mul_le_mul_of_nonneg_left hmono hC.le)

/-- **Bär's sequential compactness theorem for smooth solutions**: for a weakly hypoelliptic
operator `P` on `Ω` (in particular on any domain `Ω ⊆ ℝⁿ`), every sequence in
`MeasureTheory.hypoellipticKernel P` that is bounded in `L¹` on every compact subset `L ⊆ Ω`
admits a strictly increasing subsequence converging uniformly with all derivatives on every
compact subset `K ⊆ Ω` to some `uLim : hypoellipticKernel P`. -/
theorem thm2_bar_weak_hypoellipticity {P : MeasureTheory.SmoothLinearDiffOp Ω E F}
    (hP : MeasureTheory.IsWeaklyHypoelliptic P)
    (u : ℕ → MeasureTheory.hypoellipticKernel P)
    (hL1 : ∀ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L → L ⊆ Ω →
      ∃ M : ℝ, ∀ j : ℕ, ∫ x in L, ‖(u j).1.1 x‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (uLim : MeasureTheory.hypoellipticKernel P), StrictMono φ ∧
      ∀ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun j x ↦ iteratedFDeriv ℝ k (u (φ j)).1.1 x)
          (iteratedFDeriv ℝ k uLim.1.1) atTop K :=
  hP.exists_subseq_tendsto_contDiff u hL1

/-- **Bär's sequential compactness theorem (relatively compact open `L¹`-boundedness form)**:
if `u : ℕ → hypoellipticKernel P` is bounded in `L¹(U)` on every open `U ⋐ Ω`, then `u` admits
a strictly increasing subsequence converging uniformly with all derivatives on every compact
subset `K ⊆ Ω` to some `uLim : hypoellipticKernel P`. -/
theorem thm2_bar_weak_hypoellipticity_of_relCompact {P : MeasureTheory.SmoothLinearDiffOp Ω E F}
    (hP : MeasureTheory.IsWeaklyHypoelliptic P)
    (u : ℕ → MeasureTheory.hypoellipticKernel P)
    (hL1 : ∀ U : Opens (EuclideanSpace ℝ (Fin n)),
      IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) →
      closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω →
      ∃ M : ℝ, ∀ j : ℕ, ∫ x in U, ‖(u j).1.1 x‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (uLim : MeasureTheory.hypoellipticKernel P), StrictMono φ ∧
      ∀ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun j x ↦ iteratedFDeriv ℝ k (u (φ j)).1.1 x)
          (iteratedFDeriv ℝ k uLim.1.1) atTop K := by
  refine thm2_bar_weak_hypoellipticity hP u fun L hL hLΩ ↦ ?_
  obtain ⟨V, hV_open, hLV, hV_sub, hV_cpt⟩ :=
    exists_open_between_and_isCompact_closure hL Ω.isOpen hLΩ
  obtain ⟨M, hM⟩ := hL1 ⟨V, hV_open⟩ hV_cpt hV_sub
  refine ⟨M, fun j ↦ ?_⟩
  have hu_int_cl : MeasureTheory.IntegrableOn (fun x ↦ ‖(u j).1.1 x‖) (closure V)
      MeasureTheory.volume :=
    (((u j).1.2.continuousOn.mono hV_sub).norm).integrableOn_compact hV_cpt
  have hmono : ∫ x in L, ‖(u j).1.1 x‖ ≤ ∫ x in V, ‖(u j).1.1 x‖ :=
    MeasureTheory.setIntegral_mono_set (hu_int_cl.mono_set subset_closure)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ hLV h)
  exact hmono.trans (hM j)

end BarResults

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- **Non-vacuity witness for the repaired Montel theorem**: on the open unit disk
`Ω = Metric.ball (0 : ℂ) 1`, the non-constant sequence `f j z = ((j : ℂ) + 1)⁻¹ • z` satisfies
every hypothesis of `montel_repaired` and lies in the sequentially closed uniformly bounded
holomorphic family `ℱ = { h | DifferentiableOn ℂ h Ω ∧ ∀ z ∈ Ω, ‖h z‖ ≤ 1 }`. -/
theorem witness_thm1_montel :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let f : ℕ → ℂ → ℂ := fun j z ↦ ((j : ℂ) + 1)⁻¹ • z
    let ℱ : Set (ℂ → ℂ) := { h | DifferentiableOn ℂ h Ω ∧ ∀ z ∈ Ω, ‖h z‖ ≤ 1 }
    (IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty) ∧
      (∀ j, DifferentiableOn ℂ (f j) Ω) ∧
      TauCeti.IsLocallyBoundedOn f Ω ∧
      ((0 : ℂ) ∈ Ω ∧ (1 / 2 : ℂ) ∈ Ω ∧ f 0 0 ≠ f 0 (1 / 2 : ℂ)) ∧
      (∀ j, f j ∈ ℱ) ∧
      (∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ g ∈ ℱ ∧ DifferentiableOn ℂ g Ω ∧
        TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop Ω ∧
        ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K) := by
  intro Ω f ℱ
  have hΩ : IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty :=
    ⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected,
      ⟨0, Metric.mem_ball_self one_pos⟩⟩
  have hf_hol : ∀ j, DifferentiableOn ℂ (f j) Ω :=
    fun j ↦ (differentiableOn_id.const_smul ((j : ℂ) + 1)⁻¹)
  have hf_bd : ∀ j, ∀ z ∈ Ω, ‖f j z‖ ≤ 1 := fun j z hz ↦ by
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have hnorm : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
      rw [show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hinv : ‖((j : ℂ) + 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv, hnorm]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hmul : ‖f j z‖ = ‖((j : ℂ) + 1)⁻¹‖ * ‖z‖ := by
      simp [f, smul_eq_mul]
    rw [hmul]
    nlinarith [norm_nonneg z, norm_nonneg (((j : ℂ) + 1)⁻¹)]
  have hℱ_closed : ∀ (u : ℕ → ℂ → ℂ) (g : ℂ → ℂ), (∀ j, u j ∈ ℱ) →
      DifferentiableOn ℂ g Ω → TendstoLocallyUniformlyOn u g atTop Ω → g ∈ ℱ := by
    intro u g hu hg hloc
    refine ⟨hg, fun z hz ↦ ?_⟩
    have hlim : Tendsto (fun j ↦ ‖u j z‖) atTop (𝓝 ‖g z‖) :=
      (continuous_norm.tendsto (g z)).comp (hloc.tendsto_at hz)
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun j ↦ (hu j).2 z hz)
  refine ⟨hΩ, hf_hol, TauCeti.isLocallyBoundedOn_of_forall_norm_le hf_bd,
    ⟨Metric.mem_ball_self one_pos, by simp [Ω]; norm_num, by simp [f]⟩,
    fun j ↦ ⟨hf_hol j, hf_bd j⟩,
    montel_family_closed_repaired (ℱ := ℱ) hΩ (fun _ h ↦ h.1)
      (fun K hKΩ _ ↦ ⟨1, fun h hh z hz ↦ hh.2 z (hKΩ hz)⟩) hℱ_closed
      fun j ↦ ⟨hf_hol j, hf_bd j⟩⟩

/-- **Non-vacuity witness for Bär's sequential compactness theorem**: on the open unit interval
`Ω = {x ∈ ℝ¹ | 0 < x 0 ∧ x 0 < 1}` with the weakly hypoelliptic derivative operator
`MeasureTheory.SmoothLinearDiffOp.deriv1D Ω ℝ`, the sequence `u j x = 1 / ((j : ℝ) + 1)` of
distinct non-zero solutions satisfies every hypothesis of `thm2_bar_weak_hypoellipticity`. -/
theorem witness_thm2_bar :
    let ΩSet : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
    let hΩ_open : IsOpen ΩSet :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ΩSet, hΩ_open⟩
    let P := MeasureTheory.SmoothLinearDiffOp.deriv1D Ω ℝ
    let u : ℕ → MeasureTheory.hypoellipticKernel P := fun j ↦
      ⟨⟨fun _ ↦ 1 / ((j : ℝ) + 1), contDiffOn_const⟩, fun x _ ↦ by
        simp [P, MeasureTheory.SmoothLinearDiffOp.deriv1D_apply]⟩
    (IsOpen (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty) ∧
      MeasureTheory.IsWeaklyHypoelliptic P ∧
      (∀ L : Set (EuclideanSpace ℝ (Fin 1)), IsCompact L → L ⊆ Ω →
        ∃ M : ℝ, ∀ j : ℕ, ∫ x in L, ‖(u j).1.1 x‖ ≤ M) ∧
      (∃ x₀ ∈ Ω, (u 0).1.1 x₀ ≠ (u 1).1.1 x₀ ∧ (u 0).1.1 x₀ ≠ 0) ∧
      (∃ (φ : ℕ → ℕ) (uLim : MeasureTheory.hypoellipticKernel P), StrictMono φ ∧
        ∀ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin 1))), IsCompact K → K ⊆ Ω →
          TendstoUniformlyOn (fun j x ↦ iteratedFDeriv ℝ k (u (φ j)).1.1 x)
            (iteratedFDeriv ℝ k uLim.1.1) atTop K) := by
  intro ΩSet hΩ_open Ω P u
  have hconv : Convex ℝ ΩSet := by
    intro x hx y hy a b ha hb hab
    have hx0 : 0 < a * x 0 + b * y 0 := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy.1
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx.1) (mul_nonneg hb hy.1.le)
    have hx1 : a * x 0 + b * y 0 < 1 := by
      have : a * x 0 + b * y 0 < a * 1 + b * 1 := by
        rcases ha.eq_or_lt with rfl | ha'
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hy.2
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha')
            (mul_le_mul_of_nonneg_left hy.2.le hb)
      linarith
    exact ⟨hx0, hx1⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
  have hx₀ : x₀ ∈ Ω := by
    change 0 < x₀ 0 ∧ x₀ 0 < 1
    norm_num [x₀]
  have hP : MeasureTheory.IsWeaklyHypoelliptic P :=
    MeasureTheory.isWeaklyHypoelliptic_deriv1D Ω ℝ
  have hL1 : ∀ L : Set (EuclideanSpace ℝ (Fin 1)), IsCompact L → L ⊆ Ω →
      ∃ M : ℝ, ∀ j : ℕ, ∫ x in L, ‖(u j).1.1 x‖ ≤ M := fun L hL _ ↦ by
    refine ⟨MeasureTheory.volume.real L, fun j ↦ ?_⟩
    have hbd : ∀ x : EuclideanSpace ℝ (Fin 1), ‖(u j).1.1 x‖ ≤ 1 := fun _ ↦ by
      have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
      simpa [u, one_div, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)] using
        inv_le_one_of_one_le₀ h1
    have hint : MeasureTheory.IntegrableOn (fun x ↦ ‖(u j).1.1 x‖) L MeasureTheory.volume :=
      (continuousOn_const (c := ‖(1 : ℝ) / ((j : ℝ) + 1)‖)).integrableOn_compact hL
    calc
      ∫ x in L, ‖(u j).1.1 x‖
          ≤ ∫ _ in L, (1 : ℝ) :=
        MeasureTheory.setIntegral_mono_on hint
          (MeasureTheory.integrableOn_const hL.measure_lt_top.ne) hL.isClosed.measurableSet
          fun x _ ↦ hbd x
      _ = MeasureTheory.volume.real L := by simp
  refine ⟨⟨hΩ_open, hconv.isPreconnected, ⟨x₀, hx₀⟩⟩, hP, hL1,
    ⟨x₀, hx₀, by norm_num [u], by norm_num [u]⟩,
    thm2_bar_weak_hypoellipticity hP u hL1⟩

end Witnesses

end Papers.arxiv_2011_12185

end
