module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. McCarthy, "The Ergodic Theorem for
   Random Walks on Finite Quantum Groups", arXiv:2004.01234 (v2),
   https://arxiv.org/abs/2004.01234, DOI: https://doi.org/10.1080/00927872.2021.1908551.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.GroupFunction
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.IdempotentState

/-!
# Preliminaries on Random Walks, Densities, and Stochastic Operators on Finite Quantum Groups

This module formalizes the foundational definitions, equations, and theorems of Section 1
(Subsections 1.1--1.4) and Section 2 (Subsection 2.1) of J. P. McCarthy, *"The Ergodic Theorem for
Random Walks on Finite Quantum Groups"*, `arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021,
3850--3871), under standard Lean axioms.

Every finite quantum group is represented by its canonical algebra of functions: a
finite-dimensional unital complex $C^*$-Hopf algebra `A` (`[CStarHopfAlgebra A] [PartialOrder A]
[StarOrderedRing A] [FiniteDimensional ℂ A]`), with state space $M_p(G) = \mathrm{stateSpace}\ A$,
unique faithful tracial Haar state $\pi = \int_G$ (`CStarHopfAlgebra.haarState A`), central Haar
projection $\eta$ (`CStarHopfAlgebra.haarProjection A`), counit state $\varepsilon$
(`CStarHopfAlgebra.counitState A`), state convolution $\mu \star \nu$ (`WeakDual.conv`), Riesz
density $f_\varphi$ (`WeakDual.rieszDensity`), Van Daele density convolution $f \ostar g$
(`CStarHopfAlgebra.densityConv`), and stochastic operator $T_\nu = (\nu \otimes I) \circ \Delta$
(`CStarHopfAlgebra.markovSlice`). Supporting results retained as extensions beyond the concise
`arXiv:2004.01234v2` exposition include Van Daele's convolution theorem, the $L^1$ total-variation
identity, and monotonicity of the total-variation and quantum separation distances.

## Main declarations

- `Papers.arxiv_2004_01234.counit_eq_zero_or_one_of_isStarProjection`,
  `Papers.arxiv_2004_01234.mul_haarProjection_eq_zero_or_self`: projection-Haar dichotomy.
- `Papers.arxiv_2004_01234.stateSupportProj`,
  `Papers.arxiv_2004_01234.isLeast_stateSupportProj`,
  `Papers.arxiv_2004_01234.stateSupportProj_counitState`: support projection $p_\nu$ of a state,
  its least-projection characterization, and $p_\varepsilon = \eta$.
- `Papers.arxiv_2004_01234.IsErgodicWalk`, `Papers.arxiv_2004_01234.distanceToRandom`,
  `Papers.arxiv_2004_01234.vanDaele_convolution_theorem`,
  `Papers.arxiv_2004_01234.projDist_eq_half_l1Norm_rieszDensity_sub`,
  `Papers.arxiv_2004_01234.distanceToRandom_succ_le`,
  `Papers.arxiv_2004_01234.antitone_distanceToRandom`: random walk ergodicity, Van Daele's
  convolution theorem, total-variation $L^1$ identity, and monotonicity of distance to random.
- `Papers.arxiv_2004_01234.stochasticOperator`, `Papers.arxiv_2004_01234.transposeAction`,
  `Papers.arxiv_2004_01234.stochasticOperator_properties`,
  `Papers.arxiv_2004_01234.rieszDensity_groupFunctionAlgebra_apply`,
  `Papers.arxiv_2004_01234.norm_rieszDensity_sub_haarState_groupFunctionAlgebra`,
  `Papers.arxiv_2004_01234.quantumSeparationDistance`,
  `Papers.arxiv_2004_01234.quantumSeparationDistance_groupFunctionAlgebra`,
  `Papers.arxiv_2004_01234.quantumSeparationDistance_succ_le`,
  `Papers.arxiv_2004_01234.antitone_quantumSeparationDistance`,
  `Papers.arxiv_2004_01234.stochasticOperatorCP`: stochastic operator properties, classical
  max-norm / separation formulas on `GroupFunctionAlgebra G`, monotonicity of quantum separation
  distance, and complete positivity of $T_\nu$.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`):
  - §1.1 Definition 1.1 (`main.tex:133-135`), Eq. (2) (`main.tex:153`), and Haar projection
    dichotomy (`main.tex:154-156`): `CStarHopfAlgebra`, `counit_eq_zero_or_one_of_isStarProjection`,
    `mul_haarProjection_eq_zero_or_self`.
  - §1.2 Definition 1.2 (`main.tex:165-167`), Eqs. (3)--(7) (`main.tex:169-201`), and §1.2.1
    (`main.tex:192-202`): `counitState_conv_eq`, `haarState_conv_invariance`,
    `haarState_slice_invariance`, `stateSupportProj`, `stateSupportProj_sandwich`,
    `isLeast_stateSupportProj`, `stateSupportProj_counitState`.
  - §1.3 Definitions 1.3--1.4 (`main.tex:204-212`): `IsErgodicWalk`, `isErgodicWalk_iff`,
    `isErgodicWalk_iff_tendsto_convPow`.
  - §1.4 (`main.tex:214-236`) and supporting density/distance extensions:
    `vanDaele_convolution_theorem`, `projDist_eq_half_l1Norm_rieszDensity_sub`, `distanceToRandom`,
    `distanceToRandom_succ_le`, `antitone_distanceToRandom`.
  - §2.1 Proposition 2.1 (`main.tex:271-280`) and supporting separation-distance extensions:
    `stochasticOperator`, `transposeAction`, `transposeAction_eq_conv`,
    `stochasticOperator_pow_eq_convPow`, `transposeAction_counitState_pow`,
    `stochasticOperator_unital_and_positive`, `mapsTo_transposeAction_stateSpace`,
    `haarState_comp_stochasticOperator`, `stochasticOperator_eq_densityConv_antipode`,
    `norm_stochasticOperator`, `stochasticOperator_properties`,
    `rieszDensity_groupFunctionAlgebra_apply`, `rieszDensity_groupFunctionAlgebra`,
    `norm_rieszDensity_sub_haarState_groupFunctionAlgebra`, `quantumSeparationDistance`,
    `quantumSeparationDistance_groupFunctionAlgebra`, `quantumSeparationDistance_succ_le`,
    `antitone_quantumSeparationDistance`, `stochasticOperatorCP`.
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder TensorProduct

/-! ### Section 1.1: Finite Quantum Groups and Projections -/

section Preliminaries

variable {A : Type*} [CStarHopfAlgebra A]

/-- For every $*$-projection $p$ in a complex $C^*$-Hopf algebra, the counit $\varepsilon(p)$ is
either $0$ or $1$. -/
theorem counit_eq_zero_or_one_of_isStarProjection {p : A} (hp : IsStarProjection p) :
    Coalgebra.counit (R := ℂ) p = 0 ∨ Coalgebra.counit (R := ℂ) p = 1 := by
  have hidem : Coalgebra.counit (R := ℂ) p * Coalgebra.counit (R := ℂ) p =
      Coalgebra.counit (R := ℂ) p := by
    rw [← Bialgebra.counit_mul (R := ℂ), hp.isIdempotentElem.eq]
  have hsub : Coalgebra.counit (R := ℂ) p * (Coalgebra.counit (R := ℂ) p - 1) = 0 := by
    linear_combination hidem
  rcases mul_eq_zero.mp hsub with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Multiplying any $*$-projection $p$ by the central Haar projection $\eta$ yields either $0$ or
$\eta$ itself, according as $\varepsilon(p) = 0$ or $\varepsilon(p) = 1$. -/
theorem mul_haarProjection_eq_zero_or_self [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] {p : A} (hp : IsStarProjection p) :
    p * CStarHopfAlgebra.haarProjection A = 0 ∨
      p * CStarHopfAlgebra.haarProjection A = CStarHopfAlgebra.haarProjection A := by
  rw [CStarHopfAlgebra.mul_haarProjection]
  rcases counit_eq_zero_or_one_of_isStarProjection hp with h0 | h1
  · exact Or.inl (by simp [h0])
  · exact Or.inr (by simp [h1])

end Preliminaries

/-! ### Section 1.2: States, Convolution, Haar Invariance, and Support Projections -/

section StatesAndSupports

variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The counit state $\varepsilon$ is the two-sided identity for convolution on $M_p(G)$. -/
theorem counitState_conv_eq (μ : WeakDual ℂ A) :
    (CStarHopfAlgebra.counitState A).conv μ = μ ∧
      μ.conv (CStarHopfAlgebra.counitState A) = μ :=
  ⟨WeakDual.counitState_conv μ, WeakDual.conv_counitState μ⟩

/-- Two-sided convolution invariance of the Haar state $\pi = \int_G$ against any state
$\mu \in M_p(G)$. -/
theorem haarState_conv_invariance {μ : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) :
    (CStarHopfAlgebra.haarState A).conv μ = CStarHopfAlgebra.haarState A ∧
      μ.conv (CStarHopfAlgebra.haarState A) = CStarHopfAlgebra.haarState A :=
  ⟨CStarHopfAlgebra.haarState_conv_of_mem_stateSpace hμ,
    CStarHopfAlgebra.conv_haarState_of_mem_stateSpace hμ⟩

/-- Two-sided slice invariance $(\mathrm{id}_A \otimes \pi)\Delta(f) = \pi(f) 1_A =
(\pi \otimes \mathrm{id}_A)\Delta(f)$ of the Haar state $\pi = \int_G$. -/
theorem haarState_slice_invariance (f : A) :
    TensorProduct.rid ℂ A
        ((WeakDual.toStrongDual (CStarHopfAlgebra.haarState A) : A →ₗ[ℂ] ℂ).lTensor A
          (Coalgebra.comul (R := ℂ) f)) =
      CStarHopfAlgebra.haarState A f • (1 : A) ∧
    CStarHopfAlgebra.markovSlice (CStarHopfAlgebra.haarState A) f =
      CStarHopfAlgebra.haarState A f • (1 : A) :=
  ⟨LinearMap.isLeftInvariantIntegral_iff.mp CStarHopfAlgebra.isLeftInvariantIntegral_haarState f,
    CStarHopfAlgebra.markovSlice_haarState f⟩

/-- The support projection $p_\nu \in 2^G$ of a state $\nu \in M_p(G)$. -/
def stateSupportProj {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) : A :=
  ν.supportProjection (WeakDual.isPositive_of_mem_stateSpace hν)

theorem stateSupportProj_def {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    stateSupportProj hν = ν.supportProjection (WeakDual.isPositive_of_mem_stateSpace hν) := by
  rfl

@[simp]
theorem isStarProjection_stateSupportProj {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    IsStarProjection (stateSupportProj hν) :=
  WeakDual.isStarProjection_supportProjection ν (WeakDual.isPositive_of_mem_stateSpace hν)

@[simp, grind =]
theorem apply_stateSupportProj {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    ν (stateSupportProj hν) = 1 :=
  WeakDual.apply_supportProjection_eq_one hν

/-- Support-projection absorption identities $\nu(f) = \nu(p_\nu f) = \nu(f p_\nu) =
\nu(p_\nu f p_\nu)$ for a state $\nu \in M_p(G)$. -/
theorem stateSupportProj_sandwich {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (f : A) :
    ν (stateSupportProj hν * f) = ν f ∧
      ν (f * stateSupportProj hν) = ν f ∧
      ν (stateSupportProj hν * f * stateSupportProj hν) = ν f := by
  have hpos := WeakDual.isPositive_of_mem_stateSpace hν
  exact ⟨WeakDual.apply_supportProjection_mul ν hpos f,
    WeakDual.apply_mul_supportProjection ν hpos f,
    WeakDual.apply_supportProjection_mul_supportProjection ν hpos f⟩

theorem apply_eq_one_iff_stateSupportProj_le {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    {q : A} (hq : IsStarProjection q) :
    ν q = 1 ↔ stateSupportProj hν ≤ q :=
  WeakDual.apply_eq_one_iff_supportProjection_le hν hq

/-- Minimality characterization of the support projection: $p_\nu$ is the least $*$-projection $q$
satisfying $\nu(q) = 1$. -/
theorem isLeast_stateSupportProj {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    IsLeast {q : A | IsStarProjection q ∧ ν q = 1} (stateSupportProj hν) :=
  ⟨⟨isStarProjection_stateSupportProj hν, apply_stateSupportProj hν⟩,
    fun _ hq ↦ (apply_eq_one_iff_stateSupportProj_le hν hq.1).mp hq.2⟩

/-- The support projection of the counit state $\varepsilon$ equals the Haar projection $\eta$. -/
@[simp, grind =]
theorem stateSupportProj_counitState :
    stateSupportProj (CStarHopfAlgebra.counitState_mem_stateSpace (A := A)) =
      CStarHopfAlgebra.haarProjection A :=
  CStarHopfAlgebra.supportProjection_counitState _

@[simp, grind =]
theorem stateSupportProj_haarState :
    stateSupportProj (CStarHopfAlgebra.haarState_mem_stateSpace (A := A)) = 1 :=
  CStarHopfAlgebra.supportProjection_haarState

end StatesAndSupports

/-! ### Section 1.3 & Section 1.4: Random Walks, Ergodicity, and Distance to Random -/

section RandomWalks

variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- A random walk driven by $\nu \in M_p(G)$ is *ergodic* if the sequence of convolution powers
$(\nu^{\star k})_{k \ge 1}$ converges to the Haar state $\pi = \int_G$. -/
def IsErgodicWalk (ν : WeakDual ℂ A) : Prop :=
  Tendsto (fun k : ℕ ↦ ν.convPow (k + 1)) atTop (𝓝 (CStarHopfAlgebra.haarState A))

theorem isErgodicWalk_def (ν : WeakDual ℂ A) :
    IsErgodicWalk ν =
      Tendsto (fun k : ℕ ↦ ν.convPow (k + 1)) atTop (𝓝 (CStarHopfAlgebra.haarState A)) := by
  rfl

@[simp, grind =]
theorem isErgodicWalk_iff {ν : WeakDual ℂ A} :
    IsErgodicWalk ν ↔
      Tendsto (fun k : ℕ ↦ ν.convPow (k + 1)) atTop (𝓝 (CStarHopfAlgebra.haarState A)) :=
  Iff.rfl

/-- Equivalence between convergence of $(\nu^{\star k})_{k \ge 1}$ and convergence of
$(\nu^{\star k})_{k \in \mathbb{N}}$ to the Haar state. -/
theorem isErgodicWalk_iff_tendsto_convPow {ν : WeakDual ℂ A} :
    IsErgodicWalk ν ↔
      Tendsto (fun k : ℕ ↦ ν.convPow k) atTop (𝓝 (CStarHopfAlgebra.haarState A)) :=
  tendsto_add_atTop_iff_nat 1

/-- Van Daele's Convolution Theorem: for any linear functionals $\varphi_1, \varphi_2$ on $F(G)$,
the Riesz density of their convolution $\varphi_1 \star \varphi_2$ equals the density convolution
$f_{\varphi_1} \ostar f_{\varphi_2}$. -/
theorem vanDaele_convolution_theorem (φ₁ φ₂ : WeakDual ℂ A) :
    (φ₁.conv φ₂).rieszDensity =
      CStarHopfAlgebra.densityConv φ₁.rieszDensity φ₂.rieszDensity :=
  WeakDual.rieszDensity_conv φ₁ φ₂

/-- Total-variation $L^1$ identity: for any states $\nu, \mu \in M_p(G)$, the projection-supremum
total variation distance $\sup_{p \in 2^G} |\nu(p) - \mu(p)|$ equals
$\frac{1}{2}\|f_\nu - f_\mu\|_1$. -/
theorem projDist_eq_half_l1Norm_rieszDensity_sub {ν μ : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hμ : μ ∈ TauCeti.stateSpace A) :
    ν.projDist μ = (1 / 2 : ℝ) * CStarHopfAlgebra.l1Norm (ν.rieszDensity - μ.rieszDensity) :=
  WeakDual.projDist_eq_half_l1Norm_rieszDensity_sub_of_mem_stateSpace hν hμ

/-- The total-variation distance to random $\|\nu^{\star k} - \pi\| =
\sup_{p \in 2^G} |\nu^{\star k}(p) - \pi(p)|$ at step $k$. -/
def distanceToRandom (ν : WeakDual ℂ A) (k : ℕ) : ℝ :=
  (ν.convPow k).projDist (CStarHopfAlgebra.haarState A)

theorem distanceToRandom_def (ν : WeakDual ℂ A) :
    distanceToRandom ν = fun k : ℕ ↦ (ν.convPow k).projDist (CStarHopfAlgebra.haarState A) := by
  rfl

@[simp, grind =]
theorem distanceToRandom_apply (ν : WeakDual ℂ A) (k : ℕ) :
    distanceToRandom ν k = (ν.convPow k).projDist (CStarHopfAlgebra.haarState A) := by
  rfl

/-- Stepwise monotonicity of the distance to random: $\|\nu^{\star (k+1)} - \pi\| \le
\|\nu^{\star k} - \pi\|$ for every state $\nu \in M_p(G)$ and $k \in \mathbb{N}$. -/
theorem distanceToRandom_succ_le {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (k : ℕ) :
    distanceToRandom ν (k + 1) ≤ distanceToRandom ν k := by
  have hk : ν.convPow k ∈ TauCeti.stateSpace A := ν.convPow_mem_stateSpace hν k
  have hk1 : ν.convPow (k + 1) ∈ TauCeti.stateSpace A := ν.convPow_mem_stateSpace hν (k + 1)
  have hhaar : CStarHopfAlgebra.haarState A ∈ TauCeti.stateSpace A :=
    CStarHopfAlgebra.haarState_mem_stateSpace
  have hconv_one :
      CStarHopfAlgebra.densityConv ν.rieszDensity (1 : A) = 1 := by
    calc CStarHopfAlgebra.densityConv ν.rieszDensity (1 : A)
        = CStarHopfAlgebra.densityConv ν.rieszDensity (CStarHopfAlgebra.haarState A).rieszDensity :=
            by rw [WeakDual.rieszDensity_haarState]
      _ = (ν.conv (CStarHopfAlgebra.haarState A)).rieszDensity :=
            (vanDaele_convolution_theorem ν (CStarHopfAlgebra.haarState A)).symm
      _ = (CStarHopfAlgebra.haarState A).rieszDensity :=
            by rw [(haarState_conv_invariance hν).2]
      _ = 1 := WeakDual.rieszDensity_haarState
  have hsub :
      (ν.convPow (k + 1)).rieszDensity - (CStarHopfAlgebra.haarState A).rieszDensity =
        CStarHopfAlgebra.densityConv ν.rieszDensity
          ((ν.convPow k).rieszDensity - (CStarHopfAlgebra.haarState A).rieszDensity) := by
    rw [WeakDual.convPow_succ, vanDaele_convolution_theorem, CStarHopfAlgebra.densityConv_sub,
      WeakDual.rieszDensity_haarState, hconv_one]
  have hsa :
      IsSelfAdjoint ((ν.convPow k).rieszDensity - (CStarHopfAlgebra.haarState A).rieszDensity) :=
    (WeakDual.rieszDensity_nonneg_of_mem_stateSpace hk).isSelfAdjoint.sub
      (WeakDual.rieszDensity_nonneg_of_mem_stateSpace hhaar).isSelfAdjoint
  rw [distanceToRandom_apply, distanceToRandom_apply,
    projDist_eq_half_l1Norm_rieszDensity_sub hk1 hhaar,
    projDist_eq_half_l1Norm_rieszDensity_sub hk hhaar, hsub]
  linarith [CStarHopfAlgebra.l1Norm_densityConv_le_of_isSelfAdjoint hν hsa]

/-- The distance to random $k \mapsto \|\nu^{\star k} - \pi\|$ is decreasing (`Antitone`) in $k$. -/
theorem antitone_distanceToRandom {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    Antitone (distanceToRandom ν) :=
  antitone_nat_of_succ_le (distanceToRandom_succ_le hν)

end RandomWalks

/-! ### Section 2.1: Stochastic Operators and Quantum Separation Distance -/

section StochasticOperators

variable {A : Type*} [CStarHopfAlgebra A]

/-- The stochastic operator $T_\nu = (\nu \otimes I_{F(G)}) \circ \Delta : F(G) \to F(G)$ associated
with a linear functional $\nu$ on $F(G)$. -/
def stochasticOperator (ν : WeakDual ℂ A) : A →ₗ[ℂ] A :=
  CStarHopfAlgebra.markovSlice ν

theorem stochasticOperator_def :
    (stochasticOperator : WeakDual ℂ A → A →ₗ[ℂ] A) = CStarHopfAlgebra.markovSlice := by
  rfl

@[simp, grind =]
theorem stochasticOperator_eq_markovSlice (ν : WeakDual ℂ A) :
    stochasticOperator ν = CStarHopfAlgebra.markovSlice ν := by
  rfl

/-- Right transpose action $(\varphi T_\nu)(f) = \varphi(T_\nu(f))$ of the stochastic operator
$T_\nu$ on a linear functional $\varphi \in F(\widehat{G})$ in finite dimension. -/
def transposeAction [FiniteDimensional ℂ A] (φ ν : WeakDual ℂ A) : WeakDual ℂ A :=
  StrongDual.toWeakDual
    (((WeakDual.toStrongDual φ : A →ₗ[ℂ] ℂ).comp (stochasticOperator ν)).toContinuousLinearMap)

theorem transposeAction_def [FiniteDimensional ℂ A] (φ ν : WeakDual ℂ A) :
    transposeAction φ ν = StrongDual.toWeakDual
      (((WeakDual.toStrongDual φ : A →ₗ[ℂ] ℂ).comp (stochasticOperator ν)).toContinuousLinearMap) :=
  by rfl

@[simp, grind =]
theorem transposeAction_apply [FiniteDimensional ℂ A] (φ ν : WeakDual ℂ A) (f : A) :
    transposeAction φ ν f = φ (stochasticOperator ν f) := by
  rfl

/-- Property (i) of $T_\nu$: $\mu T_\nu = \nu \star \mu$ for all $\mu, \nu$. -/
theorem transposeAction_eq_conv [FiniteDimensional ℂ A] (μ ν : WeakDual ℂ A) :
    transposeAction μ ν = ν.conv μ := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  simp [WeakDual.conv_apply_eq_markovSlice]

/-- Property (ii) of $T_\nu$: $T_\nu^k = T_{\nu^{\star k}}$ for all $k \in \mathbb{N}$. -/
theorem stochasticOperator_pow_eq_convPow [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] (ν : WeakDual ℂ A) (k : ℕ) :
    (stochasticOperator ν) ^ k = stochasticOperator (ν.convPow k) := by
  simpa using (CStarHopfAlgebra.markovSlice_convPow ν k).symm

/-- Property (iii) of $T_\nu$: $\varepsilon T_\nu^k = \nu^{\star k}$ for all $k \in \mathbb{N}$. -/
theorem transposeAction_counitState_pow [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] (ν : WeakDual ℂ A) (k : ℕ) :
    StrongDual.toWeakDual
        (((WeakDual.toStrongDual (CStarHopfAlgebra.counitState A) : A →ₗ[ℂ] ℂ).comp
          ((stochasticOperator ν) ^ k)).toContinuousLinearMap) =
      ν.convPow k := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  change CStarHopfAlgebra.counitState A (((stochasticOperator ν) ^ k) f) = ν.convPow k f
  rw [stochasticOperator_pow_eq_convPow, stochasticOperator_eq_markovSlice,
    CStarHopfAlgebra.counitState_apply, CStarHopfAlgebra.counit_markovSlice]

/-- Property (iv) of $T_\nu$: for every state $\nu \in M_p(G)$, $T_\nu$ is unital and positive. -/
theorem stochasticOperator_unital_and_positive [PartialOrder A] [StarOrderedRing A]
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    stochasticOperator ν 1 = 1 ∧ ∀ a : A, 0 ≤ a → 0 ≤ stochasticOperator ν a :=
  ⟨CStarHopfAlgebra.markovSlice_one_of_mem_stateSpace hν, fun _ ha ↦
    CStarHopfAlgebra.markovSlice_map_nonneg (WeakDual.isPositive_of_mem_stateSpace hν) ha⟩

/-- Property (v) of $T_\nu$: the state space $M_p(G)$ is invariant under the transpose action of
$T_\nu$. -/
theorem mapsTo_transposeAction_stateSpace [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    Set.MapsTo (fun μ : WeakDual ℂ A ↦ transposeAction μ ν)
      (TauCeti.stateSpace A) (TauCeti.stateSpace A) := by
  intro μ hμ
  dsimp only
  rw [transposeAction_eq_conv]
  exact WeakDual.conv_mem_stateSpace hν hμ

/-- Property (vi) of $T_\nu$: $\int_G \circ T_\nu = \int_G$ for every state $\nu \in M_p(G)$. -/
theorem haarState_comp_stochasticOperator [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    transposeAction (CStarHopfAlgebra.haarState A) ν = CStarHopfAlgebra.haarState A := by
  rw [transposeAction_eq_conv]
  exact CStarHopfAlgebra.conv_haarState_of_mem_stateSpace hν

/-- Property (vii) of $T_\nu$: $T_\nu(g) = S(f_\nu) \ostar g$ for all $g \in F(G)$. -/
theorem stochasticOperator_eq_densityConv_antipode [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] (ν : WeakDual ℂ A) (g : A) :
    stochasticOperator ν g =
      CStarHopfAlgebra.densityConv (HopfAlgebra.antipode ℂ ν.rieszDensity) g :=
  CStarHopfAlgebra.markovSlice_eq_densityConv_antipode_rieszDensity ν g

/-- Property (viii) of $T_\nu$: the operator norm $\|T_\nu\|$ equals $1$ for every state
$\nu \in M_p(G)$. -/
theorem norm_stochasticOperator [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    ‖(stochasticOperator ν).toContinuousLinearMap‖ = 1 :=
  CStarHopfAlgebra.norm_toContinuousLinearMap_markovSlice hν

/-- Bundled eight-part statement of the fundamental properties (i)--(viii) of the stochastic
operator $T_\nu$ for states $\mu, \nu \in M_p(G)$. -/
theorem stochasticOperator_properties [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    {μ ν : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) (hν : ν ∈ TauCeti.stateSpace A) :
    transposeAction μ ν = ν.conv μ ∧
      (∀ k : ℕ, (stochasticOperator ν) ^ k = stochasticOperator (ν.convPow k)) ∧
      (∀ k : ℕ, ∀ f : A, CStarHopfAlgebra.counitState A (((stochasticOperator ν) ^ k) f) =
        ν.convPow k f) ∧
      (stochasticOperator ν 1 = 1 ∧ ∀ a : A, 0 ≤ a → 0 ≤ stochasticOperator ν a) ∧
      transposeAction μ ν ∈ TauCeti.stateSpace A ∧
      (∀ f : A, CStarHopfAlgebra.haarState A (stochasticOperator ν f) =
        CStarHopfAlgebra.haarState A f) ∧
      (∀ g : A, stochasticOperator ν g =
        CStarHopfAlgebra.densityConv (HopfAlgebra.antipode ℂ ν.rieszDensity) g) ∧
      ‖(stochasticOperator ν).toContinuousLinearMap‖ = 1 := by
  refine ⟨transposeAction_eq_conv μ ν, stochasticOperator_pow_eq_convPow ν, ?_,
    stochasticOperator_unital_and_positive hν, mapsTo_transposeAction_stateSpace hν hμ,
    fun f ↦ CStarHopfAlgebra.haarState_markovSlice hν f,
    stochasticOperator_eq_densityConv_antipode ν, norm_stochasticOperator hν⟩
  intro k f
  exact DFunLike.congr_fun (transposeAction_counitState_pow ν k) f

/-- The quantum separation distance $s(k) = \|\nu^{\star k} - \pi\|_{\mathrm{QSD}} =
\|f_{\nu^{\star k}} - \mathds{1}_G\|_\infty$ at step $k$. -/
def quantumSeparationDistance [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    (ν : WeakDual ℂ A) (k : ℕ) : ℝ :=
  ‖(ν.convPow k).rieszDensity - 1‖

theorem quantumSeparationDistance_def [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] (ν : WeakDual ℂ A) :
    quantumSeparationDistance ν = fun k : ℕ ↦ ‖(ν.convPow k).rieszDensity - 1‖ := by
  rfl

@[simp, grind =]
theorem quantumSeparationDistance_apply [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] (ν : WeakDual ℂ A) (k : ℕ) :
    quantumSeparationDistance ν k = ‖(ν.convPow k).rieszDensity - 1‖ := by
  rfl

/-- Stepwise monotonicity of the quantum separation distance: $s(k + 1) \le s(k)$ for every state
$\nu \in M_p(G)$ and $k \in \mathbb{N}$. -/
theorem quantumSeparationDistance_succ_le [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (k : ℕ) :
    quantumSeparationDistance ν (k + 1) ≤ quantumSeparationDistance ν k := by
  let νS : WeakDual ℂ A := ν.antipodePullback
  have hνS : νS ∈ TauCeti.stateSpace A := WeakDual.antipodePullback_mem_stateSpace hν
  have hT_apply (g : A) :
      stochasticOperator νS g = CStarHopfAlgebra.densityConv ν.rieszDensity g := by
    rw [stochasticOperator_eq_densityConv_antipode, WeakDual.rieszDensity_antipodePullback,
      CStarHopfAlgebra.antipode_antipode]
  have hstep :
      (ν.convPow (k + 1)).rieszDensity - 1 =
        stochasticOperator νS ((ν.convPow k).rieszDensity - 1) := by
    rw [map_sub, (stochasticOperator_unital_and_positive hνS).1, hT_apply,
      WeakDual.convPow_succ, vanDaele_convolution_theorem]
  rw [quantumSeparationDistance_apply, quantumSeparationDistance_apply, hstep]
  calc ‖stochasticOperator νS ((ν.convPow k).rieszDensity - 1)‖
      = ‖(stochasticOperator νS).toContinuousLinearMap ((ν.convPow k).rieszDensity - 1)‖ := rfl
    _ ≤ ‖(stochasticOperator νS).toContinuousLinearMap‖ * ‖(ν.convPow k).rieszDensity - 1‖ :=
        (stochasticOperator νS).toContinuousLinearMap.le_opNorm _
    _ = ‖(ν.convPow k).rieszDensity - 1‖ := by rw [norm_stochasticOperator hνS, one_mul]

/-- The quantum separation distance $k \mapsto \|\nu^{\star k} - \pi\|_{\mathrm{QSD}}$ is
decreasing (`Antitone`) in $k$. -/
theorem antitone_quantumSeparationDistance [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    Antitone (quantumSeparationDistance ν) :=
  antitone_nat_of_succ_le (quantumSeparationDistance_succ_le hν)

/-- Complete positivity of the stochastic operator $T_\nu$: for every state $\nu \in M_p(G)$,
$T_\nu$ upgrades to a completely positive map `A →CP A` (and is therefore a unital Schwarz map). -/
def stochasticOperatorCP [PartialOrder A] [StarOrderedRing A] {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) : A →CP A :=
  CStarHopfAlgebra.markovSliceCP ν hν

theorem stochasticOperatorCP_def [PartialOrder A] [StarOrderedRing A] {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    stochasticOperatorCP hν = CStarHopfAlgebra.markovSliceCP ν hν := by
  rfl

@[simp, grind =]
theorem stochasticOperatorCP_toLinearMap [PartialOrder A] [StarOrderedRing A] {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    (stochasticOperatorCP hν).toLinearMap = stochasticOperator ν := by
  rfl

@[simp, grind =]
theorem stochasticOperatorCP_apply [PartialOrder A] [StarOrderedRing A] {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (a : A) :
    stochasticOperatorCP hν a = stochasticOperator ν a := by
  rfl

/-- For every state $\nu \in M_p(G)$, the stochastic operator $T_\nu$ is a unital Schwarz map. -/
theorem isSchwarzMap_stochasticOperator [PartialOrder A] [StarOrderedRing A] {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    (stochasticOperator ν).IsSchwarzMap :=
  CStarHopfAlgebra.isSchwarzMap_markovSlice hν

end StochasticOperators

section ClassicalSeparation

variable {G : Type*} [Group G] [Fintype G]

/-- On the commutative function algebra `GroupFunctionAlgebra G`, the Riesz density of a
functional $\varphi \in F(\widehat{G})$ evaluates pointwise as
$f_\varphi(s) = |G|\varphi(\delta_s)$. -/
@[simp, grind =]
theorem rieszDensity_groupFunctionAlgebra_apply
    (φ : WeakDual ℂ (GroupFunctionAlgebra G)) (s : G) :
    φ.rieszDensity s = (Fintype.card G : ℂ) * φ (GroupFunctionAlgebra.delta s) := by
  classical
  have hmul : GroupFunctionAlgebra.delta s * φ.rieszDensity =
      φ.rieszDensity s • GroupFunctionAlgebra.delta s := by
    ext g
    by_cases hg : g = s
    · subst hg; simp [GroupFunctionAlgebra.delta_self]
    · simp [GroupFunctionAlgebra.delta_of_ne hg]
  have hhaar : CStarHopfAlgebra.haarState (GroupFunctionAlgebra G)
        (GroupFunctionAlgebra.delta s * φ.rieszDensity) =
      (Fintype.card G : ℂ)⁻¹ * φ.rieszDensity s := by
    rw [hmul, map_smul, CStarHopfAlgebra.haarState_groupFunctionAlgebra_apply, smul_eq_mul]
    have hsum : ∑ g : G, GroupFunctionAlgebra.delta s g = 1 := by
      rw [Finset.sum_eq_single s]
      · exact GroupFunctionAlgebra.delta_self s
      · intro g _ hgs; exact GroupFunctionAlgebra.delta_of_ne hgs
      · intro hs; exact False.elim (hs (Finset.mem_univ s))
    rw [hsum, mul_one, mul_comm]
  rw [CStarHopfAlgebra.haarState_mul_rieszDensity] at hhaar
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc φ.rieszDensity s
      = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ * φ.rieszDensity s) := by
          rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    _ = (Fintype.card G : ℂ) * φ (GroupFunctionAlgebra.delta s) := by rw [hhaar]

/-- Basis expansion $f_\varphi = \sum_{s \in G} |G|\varphi(\delta_s)\,\delta_s$ on
`GroupFunctionAlgebra G`. -/
theorem rieszDensity_groupFunctionAlgebra (φ : WeakDual ℂ (GroupFunctionAlgebra G)) :
    φ.rieszDensity = ∑ s : G, ((Fintype.card G : ℂ) * φ (GroupFunctionAlgebra.delta s)) •
      GroupFunctionAlgebra.delta s := by
  calc φ.rieszDensity
      = ∑ s : G, φ.rieszDensity s • GroupFunctionAlgebra.delta s :=
          (GroupFunctionAlgebra.sum_smul_delta φ.rieszDensity).symm
    _ = ∑ s : G, ((Fintype.card G : ℂ) * φ (GroupFunctionAlgebra.delta s)) •
          GroupFunctionAlgebra.delta s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [rieszDensity_groupFunctionAlgebra_apply]

private lemma norm_groupFunctionAlgebra_eq_iSup (f : GroupFunctionAlgebra G) :
    ‖f‖ = ⨆ t : G, ‖f t‖ := by
  rw [GroupFunctionAlgebra.norm_def, Pi.norm_def]
  have hle (t : G) : ‖f t‖ ≤ ((Finset.univ.sup fun b : G ↦ ‖f b‖₊ : NNReal) : ℝ) := by
    exact_mod_cast (Finset.le_sup (f := fun b : G ↦ ‖f b‖₊) (Finset.mem_univ t))
  refine le_antisymm ?_ (ciSup_le hle)
  change ((Finset.univ.sup fun b : G ↦ ‖f b‖₊ : NNReal) : ℝ) ≤ ⨆ t : G, ‖f t‖
  have hsup : ((Finset.univ.sup fun b : G ↦ ‖f b‖₊ : NNReal) : ℝ) ≤
      (⨆ t : G, ‖f t‖) := by
    have hnn : (Finset.univ.sup fun b : G ↦ ‖f b‖₊) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun b : G ↦ ‖f b‖₊) :=
      Finset.sup_le fun b hb ↦ Finset.le_sup' (fun b : G ↦ ‖f b‖₊) hb
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := G))
      (fun b : G ↦ ‖f b‖₊)
    have hle_t₀ : ((Finset.univ.sup fun b : G ↦ ‖f b‖₊ : NNReal) : ℝ) ≤ ‖f t₀‖ := by
      exact_mod_cast hnn.trans ht₀.le
    exact hle_t₀.trans (le_ciSup (f := fun t : G ↦ ‖f t‖) (Finite.bddAbove_range _) t₀)
  exact hsup

/-- Classical max-norm separation formula on `GroupFunctionAlgebra G`:
$\|\nu - \pi\|_{\max} = \|f_\nu - 1\|_\infty = |G|\sup_{t \in G} |\nu(\delta_t) - |G|^{-1}|$. -/
theorem norm_rieszDensity_sub_haarState_groupFunctionAlgebra
    (ν : WeakDual ℂ (GroupFunctionAlgebra G)) :
    ‖ν.rieszDensity - (CStarHopfAlgebra.haarState (GroupFunctionAlgebra G)).rieszDensity‖ =
      (Fintype.card G : ℝ) * ⨆ t : G, ‖ν (GroupFunctionAlgebra.delta t) -
        (Fintype.card G : ℂ)⁻¹‖ := by
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [WeakDual.rieszDensity_haarState, norm_groupFunctionAlgebra_eq_iSup]
  have hterm (t : G) :
      ‖(ν.rieszDensity - (1 : GroupFunctionAlgebra G)) t‖ =
        (Fintype.card G : ℝ) * ‖ν (GroupFunctionAlgebra.delta t) - (Fintype.card G : ℂ)⁻¹‖ := by
    rw [GroupFunctionAlgebra.sub_apply, GroupFunctionAlgebra.one_apply,
      rieszDensity_groupFunctionAlgebra_apply]
    have hdiff : (Fintype.card G : ℂ) * ν (GroupFunctionAlgebra.delta t) - 1 =
        (Fintype.card G : ℂ) * (ν (GroupFunctionAlgebra.delta t) - (Fintype.card G : ℂ)⁻¹) := by
      rw [mul_sub, mul_inv_cancel₀ hcard_ne]
    rw [hdiff, norm_mul, Complex.norm_natCast]
  simp_rw [hterm]
  exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg _) _).symm

/-- Classical specialization of the quantum separation distance on `GroupFunctionAlgebra G`:
$s(k) = |G|\sup_{t \in G} |\nu^{\star k}(\delta_t) - |G|^{-1}|$ (and as a finite maximum over
`Finset.univ`). -/
theorem quantumSeparationDistance_groupFunctionAlgebra
    (ν : WeakDual ℂ (GroupFunctionAlgebra G)) (k : ℕ) :
    quantumSeparationDistance ν k =
      (Fintype.card G : ℝ) * ⨆ t : G, ‖ν.convPow k (GroupFunctionAlgebra.delta t) -
        (Fintype.card G : ℂ)⁻¹‖ ∧
    quantumSeparationDistance ν k =
      (Fintype.card G : ℝ) * Finset.univ.sup' Finset.univ_nonempty
        (fun t : G ↦ ‖ν.convPow k (GroupFunctionAlgebra.delta t) - (Fintype.card G : ℂ)⁻¹‖) := by
  have h1 : quantumSeparationDistance ν k =
      (Fintype.card G : ℝ) * ⨆ t : G, ‖ν.convPow k (GroupFunctionAlgebra.delta t) -
        (Fintype.card G : ℂ)⁻¹‖ := by
    rw [quantumSeparationDistance_apply, ← WeakDual.rieszDensity_haarState
        (A := GroupFunctionAlgebra G)]
    exact norm_rieszDensity_sub_haarState_groupFunctionAlgebra (ν.convPow k)
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  exact (Finset.sup'_univ_eq_ciSup _).symm

end ClassicalSeparation

end Papers.arxiv_2004_01234
