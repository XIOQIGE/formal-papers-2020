module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, Lamberto Rondoni,
   "Necessary and sufficient conditions for time reversal symmetry in presence of magnetic
   fields", arXiv:2008.05193 (v1), https://arxiv.org/abs/2008.05193, DOI:
   https://doi.org/10.3390/sym12081336. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05193.MagneticFieldConditions

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card

/-!
# Constant Magnetic Field Symmetries and Inter-Particle Force Potentials

This module formalizes Section 2.5 of Carbone and Rondoni (`arXiv:2008.05193v1`), classifying
the $8$ generalized time-reversal symmetries for a uniform magnetic field along the $z$-axis and
analyzing central pair potentials, the Coulomb ring-shaped (Hartmann) potential,
momentum-dependent potentials, and the Polarisable Ion Model (PIM).

## Main declarations

* `Papers.arxiv_2008_05193.constFieldZ`, `Papers.arxiv_2008_05193.constFieldZ_tri_iff`,
  `Papers.arxiv_2008_05193.card_constFieldZ_symmetries`:
  uniform magnetic field $\boldsymbol{B} = (0, 0, B_0)$ ($B_0 \neq 0$) admits exactly $8$
  generalized time-reversal symmetries ($4$ diagonal with $s_1 = -s_2$ and $4$ non-diagonal
  $xy$-swaps).
* `Papers.arxiv_2008_05193.centralPairPotential`,
  `Papers.arxiv_2008_05193.centralPairPotential_tri`:
  central inter-particle potentials (Eq. (2.53)) are invariant under all $20$ operations.
* `Papers.arxiv_2008_05193.hartmannPotential`,
  `Papers.arxiv_2008_05193.hartmannPotential_diag_tri`,
  `Papers.arxiv_2008_05193.hartmannPotential_swapXY_tri`:
  Coulomb ring-shaped (Hartmann) potential (Eqs. (2.54)–(2.56)) preserves all $8$ diagonal and
  all $4$ $xy$-swap operations, adding no further restrictions beyond $\boldsymbol{B} = (0,0,B_0)$.
* `Papers.arxiv_2008_05193.fermiMomentumPotential`,
  `Papers.arxiv_2008_05193.fermiMomentumPotential_tri`:
  momentum-dependent classical fermion-like potential (Eq. (2.57)) is invariant under all $20$
  operations.
* `Papers.arxiv_2008_05193.pimPotential`, `Papers.arxiv_2008_05193.pimChargePotential_tri`,
  `Papers.arxiv_2008_05193.pimDispersionPotential_tri`,
  `Papers.arxiv_2008_05193.pimRepulsionPotential_tri`,
  `Papers.arxiv_2008_05193.pimPotential_tri_of_equivariant_dipoles`:
  Polarisable Ion Model potential decomposition (Eqs. (2.58)–(2.62)), unconditional invariance of
  its charge, dispersion, and repulsion components, and four-term invariance under orthogonal
  equivariance of the recursively defined induced dipoles.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2008.05193v1`), Section 2.5:
* Uniform magnetic field $\boldsymbol{B} = (0, 0, B_0)$: `constFieldZ`,
  `constFieldZ_diag_iff`, `constFieldZ_swapXY`, `constFieldZ_swapYZ_false`,
  `constFieldZ_swapXZ_false`, `constFieldZ_tri_iff`, `card_constFieldZ_symmetries`.
* Example 2.1, Eq. (2.53): `pairDist`, `centralPairPotential`, `centralPairPotential_tri`.
* Example 2.2, Eqs. (2.54)–(2.56): `hartmannSingle`, `hartmannPotential`,
  `cylindricalRadiusSq_diag_eq`, `cylindricalRadiusSq_swapXY_eq`, `hartmannPotential_diag_tri`,
  `hartmannPotential_swapXY_tri`.
* Example 2.3, Eq. (2.57): `fermiMomentumSingle`, `fermiMomentumPotential`,
  `fermiMomentumPotential_tri`.
* Example 2.4, Eqs. (2.58)–(2.62): `pimChargePotential`, `pimDispersionPotential`,
  `pimRepulsionPotential`, `pimPolarizationPotential`, `pimPotential`,
  `pimChargePotential_tri`, `pimDispersionPotential_tri`, `pimRepulsionPotential_tri`,
  `pimPotential_tri_of_equivariant_dipoles`.
-/

public section

namespace Papers.arxiv_2008_05193

open MeasureTheory

/-- Uniform magnetic field $\boldsymbol{B}(x, y, z) = (0, 0, B_0)$ along the $z$-axis
(`template.tex:548`). -/
def constFieldZ (B₀ : ℝ) (_ : Euclid3) : Euclid3 :=
  WithLp.toLp 2 ![0, 0, B₀]

@[simp] lemma constFieldZ_apply (B₀ : ℝ) (x : Euclid3) :
    constFieldZ B₀ x = WithLp.toLp 2 ![0, 0, B₀] := by
  simp [constFieldZ]

/-- For $\boldsymbol{B} = (0, 0, B_0)$ with $B_0 \neq 0$, a diagonal operation
$\mathrm{diag}(s_1, s_2, s_3)$ preserves TRI if and only if $s_1 \neq s_2$ ($4$ of the $8$
diagonal operations). -/
theorem constFieldZ_diag_iff {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (s₁ s₂ s₃ : Bool) :
    (∀ x : Euclid3, (TimeReversalOp.diag s₁ s₂ s₃).pseudoVecAct (constFieldZ B₀) x =
      -constFieldZ B₀ x) ↔ s₁ ≠ s₂ := by
  simp_rw [diag_magnetic_tri_iff]
  simp only [constFieldZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    mul_zero, true_and]
  constructor
  · intro hall
    have h0 := hall 0
    cases s₁ <;> cases s₂
    · simp at h0; exfalso; exact hB₀ (by linarith)
    · simp
    · simp
    · simp at h0; exfalso; exact hB₀ (by linarith)
  · intro hne _
    cases s₁ <;> cases s₂ <;> simp at hne ⊢

/-- For $\boldsymbol{B} = (0, 0, B_0)$, all $4$ non-diagonal $xy$-swap operations
$\mathcal{M}_{xy}(s_P, s_3)$ preserve TRI. -/
theorem constFieldZ_swapXY (B₀ : ℝ) (sP s₃ : Bool) (x : Euclid3) :
    (TimeReversalOp.swapXY sP s₃).pseudoVecAct (constFieldZ B₀) x = -constFieldZ B₀ x := by
  rw [swapXY_magnetic_tri_iff]
  simp [constFieldZ_apply]

/-- For $\boldsymbol{B} = (0, 0, B_0)$ with $B_0 \neq 0$, none of the $4$ non-diagonal $yz$-swap
operations preserve TRI. -/
theorem constFieldZ_swapYZ_false {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (s₁ sP : Bool) :
    ¬ (∀ x : Euclid3, (TimeReversalOp.swapYZ s₁ sP).pseudoVecAct (constFieldZ B₀) x =
      -constFieldZ B₀ x) := by
  intro hall
  have h0 := (swapYZ_magnetic_tri_iff s₁ sP (constFieldZ B₀) 0).mp (hall 0)
  simp only [constFieldZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    mul_zero, true_and] at h0
  rcases h0 with ⟨h1, h2⟩
  cases s₁ <;> cases sP <;> simp at h1 <;> exact hB₀ (by linarith)

/-- For $\boldsymbol{B} = (0, 0, B_0)$ with $B_0 \neq 0$, none of the $4$ non-diagonal $xz$-swap
operations preserve TRI. -/
theorem constFieldZ_swapXZ_false {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (sP s₂ : Bool) :
    ¬ (∀ x : Euclid3, (TimeReversalOp.swapXZ sP s₂).pseudoVecAct (constFieldZ B₀) x =
      -constFieldZ B₀ x) := by
  intro hall
  have h0 := (swapXZ_magnetic_tri_iff sP s₂ (constFieldZ B₀) 0).mp (hall 0)
  simp only [constFieldZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    mul_zero] at h0
  rcases h0 with ⟨h1, h2⟩
  cases sP <;> cases s₂ <;> simp at h2 <;> exact hB₀ (by linarith)

/-- Complete characterization of TRI symmetries for $\boldsymbol{B} = (0, 0, B_0)$ ($B_0 \neq 0$):
an operation $\mathcal{M}$ satisfies $\mathcal{M}' \boldsymbol{B} = -\boldsymbol{B}$ iff it is
either $\mathrm{diag}(s_1, s_2, s_3)$ with $s_1 \neq s_2$ or $\mathcal{M}_{xy}(s_P, s_3)$. -/
theorem constFieldZ_tri_iff {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (op : TimeReversalOp) :
    (∀ x : Euclid3, op.pseudoVecAct (constFieldZ B₀) x = -constFieldZ B₀ x) ↔
      (∃ s₁ s₂ s₃ : Bool, op = TimeReversalOp.diag s₁ s₂ s₃ ∧ s₁ ≠ s₂) ∨
        (∃ sP s₃ : Bool, op = TimeReversalOp.swapXY sP s₃) := by
  cases op with
  | diag s₁ s₂ s₃ =>
    rw [constFieldZ_diag_iff hB₀]
    cases s₁ <;> cases s₂ <;> simp
  | swapXY sP s₃ =>
    simp only [constFieldZ_swapXY, implies_true, true_iff]
    exact Or.inr ⟨sP, s₃, rfl⟩
  | swapYZ s₁ sP =>
    simp only [constFieldZ_swapYZ_false hB₀, false_iff]
    simp
  | swapXZ sP s₂ =>
    simp only [constFieldZ_swapXZ_false hB₀, false_iff]
    simp

/-- For $\boldsymbol{B} = (0, 0, B_0)$ with $B_0 \neq 0$, exactly $8$ of the $20$ generalized
time-reversal operations preserve TRI (`template.tex:549`). -/
theorem card_constFieldZ_symmetries {B₀ : ℝ} (hB₀ : B₀ ≠ 0) :
    (@Finset.filter TimeReversalOp
      (fun op : TimeReversalOp ↦
        ∀ x : Euclid3, op.pseudoVecAct (constFieldZ B₀) x = -constFieldZ B₀ x)
      (Classical.decPred _) Finset.univ).card = 8 := by
  let f : (Bool × Bool) ⊕ (Bool × Bool) → TimeReversalOp
    | .inl (s₁, s₃) => .diag s₁ (!s₁) s₃
    | .inr (sP, s₃) => .swapXY sP s₃
  have hcard :
      (Finset.univ : Finset ((Bool × Bool) ⊕ (Bool × Bool))).card =
      (@Finset.filter TimeReversalOp
        (fun op : TimeReversalOp ↦
          ∀ x : Euclid3, op.pseudoVecAct (constFieldZ B₀) x = -constFieldZ B₀ x)
        (Classical.decPred _) Finset.univ).card := by
    refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
    · intro x _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [constFieldZ_tri_iff hB₀]
      rcases x with ⟨s₁, s₃⟩ | ⟨sP, s₃⟩
      · exact Or.inl ⟨s₁, !s₁, s₃, rfl, by cases s₁ <;> simp⟩
      · exact Or.inr ⟨sP, s₃, rfl⟩
    · intro x₁ _ x₂ _ h
      rcases x₁ with ⟨s₁, s₃⟩ | ⟨sP, s₃⟩ <;> rcases x₂ with ⟨t₁, t₃⟩ | ⟨tP, t₃⟩ <;>
        simp only [f, TimeReversalOp.diag.injEq, TimeReversalOp.swapXY.injEq, reduceCtorEq,
          Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h ⊢
      · exact ⟨h.1, h.2.2⟩
      · exact h
    · intro op hop
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hop
      rcases (constFieldZ_tri_iff hB₀ op).mp hop with
        ⟨s₁, s₂, s₃, rfl, hne⟩ | ⟨sP, s₃, rfl⟩
      · have hs₂ : s₂ = !s₁ := by cases s₁ <;> cases s₂ <;> simp at hne ⊢
        subst hs₂
        exact ⟨.inl (s₁, s₃), Finset.mem_univ _, rfl⟩
      · exact ⟨.inr (sP, s₃), Finset.mem_univ _, rfl⟩
  rw [← hcard]
  simp

/-- Inter-particle Euclidean distance $r_{ij} = \lVert \boldsymbol{x}_i - \boldsymbol{x}_j \rVert$
(Eq. (2.53)). -/
noncomputable def pairDist {N : ℕ} (X : Fin N → Euclid3) (i j : Fin N) : ℝ :=
  ‖X i - X j‖

lemma pairDist_eq_sqrt {N : ℕ} (X : Fin N → Euclid3) (i j : Fin N) :
    pairDist X i j =
      Real.sqrt ((X i 0 - X j 0) ^ 2 + (X i 1 - X j 1) ^ 2 + (X i 2 - X j 2) ^ 2) := by
  rw [pairDist, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, add_assoc]

/-- Orthogonal time-reversal spatial transformations preserve every inter-particle distance
$r_{ij}$ (`template.tex:560`). -/
theorem pairDist_matMul_eq {N : ℕ} (op : TimeReversalOp) (X : Fin N → Euclid3) (i j : Fin N) :
    pairDist (fun k ↦ matMulEuclid3 op.matrix (X k)) i j = pairDist X i j := by
  simp only [pairDist, ← matMulEuclid3_sub]
  exact op.norm_matMul (X i - X j)

/-- Central pair potential $U(\boldsymbol{X}, \boldsymbol{P}, \boldsymbol{C}) =
\sum_{i < j} f_{ij}(\boldsymbol{C})\,u(r_{ij})$ (Eq. (2.53)). -/
noncomputable def centralPairPotential {N : ℕ} {Param : Type*}
    (f : Fin N → Fin N → Param → ℝ) (u : ℝ → ℝ) (Γ : PhaseSpace N) (C : Param) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, f i j C * u (pairDist (fun k ↦ (Γ k).1) i j)

/-- Example 2.1 (Eq. (2.53)): every central pair potential is invariant under all $20$
generalized time-reversal operations. -/
theorem centralPairPotential_tri {N : ℕ} {Param : Type*} (op : TimeReversalOp)
    (f : Fin N → Fin N → Param → ℝ) (u : ℝ → ℝ) (Γ : PhaseSpace N) (C : Param) :
    centralPairPotential f u (multiPhaseMap (fun _ ↦ op) Γ) C =
      centralPairPotential f u Γ C := by
  simp only [centralPairPotential, multiPhaseMap_apply, TimeReversalOp.phaseMap_fst,
    pairDist_matMul_eq]

/-- Single-particle Coulomb ring-shaped (Hartmann) potential (Eq. (2.54)):
$U(x, y, z) = -Z / \sqrt{x^2 + y^2 + z^2} + \frac{1}{2} Q / (x^2 + y^2)$. -/
noncomputable def hartmannSingle (Z Q : ℝ) (x : Euclid3) : ℝ :=
  -Z / ‖x‖ + (1 / 2) * Q * (1 / (x 0 ^ 2 + x 1 ^ 2))

/-- $N$-particle Hartmann potential (Eq. (2.54)). -/
noncomputable def hartmannPotential {N : ℕ} (Z Q : ℝ) (Γ : PhaseSpace N) : ℝ :=
  ∑ i : Fin N, hartmannSingle Z Q (Γ i).1

/-- Diagonal operations preserve $x^2 + y^2$ (Eq. (2.55)). -/
theorem cylindricalRadiusSq_diag_eq (s₁ s₂ s₃ : Bool) (x : Euclid3) :
    let xT := matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x
    xT 0 ^ 2 + xT 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [TimeReversalOp.matMul_diag, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs1 := signVal_mul_self s₁
  have hs2 := signVal_mul_self s₂
  linear_combination (x 0 ^ 2) * hs1 + (x 1 ^ 2) * hs2

/-- Non-diagonal $xy$-swap operations preserve $x^2 + y^2$ (Eq. (2.56)). -/
theorem cylindricalRadiusSq_swapXY_eq (sP s₃ : Bool) (x : Euclid3) :
    let xT := matMulEuclid3 (TimeReversalOp.swapXY sP s₃).matrix x
    xT 0 ^ 2 + xT 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [TimeReversalOp.matMul_swapXY, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsP := signVal_mul_self sP
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * hsP

/-- Example 2.2 (Eqs. (2.54)–(2.55)): the Hartmann potential is invariant under all $8$
diagonal generalized time-reversal operations. -/
theorem hartmannPotential_diag_tri {N : ℕ} (Z Q : ℝ) (s₁ s₂ s₃ : Bool) (Γ : PhaseSpace N) :
    hartmannPotential Z Q (multiPhaseMap (fun _ ↦ TimeReversalOp.diag s₁ s₂ s₃) Γ) =
      hartmannPotential Z Q Γ := by
  simp only [hartmannPotential, hartmannSingle, multiPhaseMap_apply, TimeReversalOp.phaseMap_fst,
    (TimeReversalOp.diag s₁ s₂ s₃).norm_matMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cylindricalRadiusSq_diag_eq]

/-- Example 2.2 (Eqs. (2.54), (2.56)): the Hartmann potential is invariant under all $4$
non-diagonal $xy$-swap operations, and hence imposes no restrictions beyond
$\boldsymbol{B} = (0, 0, B_0)$. -/
theorem hartmannPotential_swapXY_tri {N : ℕ} (Z Q : ℝ) (sP s₃ : Bool) (Γ : PhaseSpace N) :
    hartmannPotential Z Q (multiPhaseMap (fun _ ↦ TimeReversalOp.swapXY sP s₃) Γ) =
      hartmannPotential Z Q Γ := by
  simp only [hartmannPotential, hartmannSingle, multiPhaseMap_apply, TimeReversalOp.phaseMap_fst,
    (TimeReversalOp.swapXY sP s₃).norm_matMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cylindricalRadiusSq_swapXY_eq]

/-- Single-particle momentum-dependent classical fermion-like potential (Eq. (2.57)):
$U(\boldsymbol{p}_i) = E_p / (1 + \exp(b_p(\lVert \boldsymbol{p}_i \rVert^2 - 1)))$. -/
noncomputable def fermiMomentumSingle (Ep bp : ℝ) (p : Euclid3) : ℝ :=
  Ep / (1 + Real.exp (bp * (‖p‖ ^ 2 - 1)))

/-- $N$-particle momentum-dependent potential (Eq. (2.57)). -/
noncomputable def fermiMomentumPotential {N : ℕ} (Ep bp : ℝ) (Γ : PhaseSpace N) : ℝ :=
  ∑ i : Fin N, fermiMomentumSingle Ep bp (Γ i).2

/-- Example 2.3 (Eq. (2.57)): the momentum-dependent classical fermion-like potential is
invariant under all $20$ generalized time-reversal operations. -/
theorem fermiMomentumPotential_tri {N : ℕ} (op : TimeReversalOp) (Ep bp : ℝ)
    (Γ : PhaseSpace N) :
    fermiMomentumPotential Ep bp (multiPhaseMap (fun _ ↦ op) Γ) =
      fermiMomentumPotential Ep bp Γ := by
  simp only [fermiMomentumPotential, fermiMomentumSingle, multiPhaseMap_apply,
    TimeReversalOp.phaseMap_snd, norm_neg, op.norm_matMul]

/-- Polarisable Ion Model (PIM) Coulomb charge term $U_{\mathrm{charge}}$ (Eq. (2.59)). -/
noncomputable def pimChargePotential {N : ℕ} (q : Fin N → ℝ) (X : Fin N → Euclid3) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (q i * q j) / pairDist X i j

/-- PIM dispersion term $U_{\mathrm{dispersion}}$ (Eq. (2.60)). -/
noncomputable def pimDispersionPotential {N : ℕ} (C6 C8 : Fin N → Fin N → ℝ)
    (f6 f8 : Fin N → Fin N → ℝ → ℝ) (X : Fin N → Euclid3) : ℝ :=
  -∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
    (C6 i j / (pairDist X i j) ^ 6 * f6 i j (pairDist X i j) +
      C8 i j / (pairDist X i j) ^ 8 * f8 i j (pairDist X i j))

/-- PIM short-range repulsion term $U_{\mathrm{repulsion}}$ (Eq. (2.61)). -/
noncomputable def pimRepulsionPotential {N : ℕ} (Bmat α : Fin N → Fin N → ℝ)
    (X : Fin N → Euclid3) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Bmat i j * Real.exp (-α i j * pairDist X i j)

/-- PIM polarization term $U_{\mathrm{polarization}}$ (Eq. (2.62)) for positions
$\boldsymbol{X}$ and induced dipole moments $\boldsymbol{\mu}$. -/
noncomputable def pimPolarizationPotential {N : ℕ} (q α : Fin N → ℝ)
    (f4 : Fin N → Fin N → ℝ → ℝ) (X μ : Fin N → Euclid3) : ℝ :=
  (∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
    ((q i * inner ℝ (X i - X j) (μ j)) / (pairDist X i j) ^ 3 * f4 i j (pairDist X i j) -
      (q j * inner ℝ (X i - X j) (μ i)) / (pairDist X i j) ^ 3 * f4 j i (pairDist X i j))) +
  (∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
    (inner ℝ (μ i) (μ j) / (pairDist X i j) ^ 3 -
      3 * inner ℝ (X i - X j) (μ i) * inner ℝ (X i - X j) (μ j) / (pairDist X i j) ^ 5)) +
  ∑ i : Fin N, ‖μ i‖ ^ 2 / (2 * α i)

/-- Total Polarisable Ion Model potential $U = U_{\mathrm{charge}} + U_{\mathrm{dispersion}} +
U_{\mathrm{repulsion}} + U_{\mathrm{polarization}}$ (Eq. (2.58)). -/
noncomputable def pimPotential {N : ℕ} (q α : Fin N → ℝ) (C6 C8 Bmat αPair : Fin N → Fin N → ℝ)
    (f4 f6 f8 : Fin N → Fin N → ℝ → ℝ) (X μ : Fin N → Euclid3) : ℝ :=
  pimChargePotential q X + pimDispersionPotential C6 C8 f6 f8 X +
    pimRepulsionPotential Bmat αPair X + pimPolarizationPotential q α f4 X μ

/-- Example 2.4 (Eq. (2.59)): $U_{\mathrm{charge}}$ is invariant under all $20$ operations. -/
theorem pimChargePotential_tri {N : ℕ} (op : TimeReversalOp) (q : Fin N → ℝ)
    (X : Fin N → Euclid3) :
    pimChargePotential q (fun k ↦ matMulEuclid3 op.matrix (X k)) = pimChargePotential q X := by
  simp only [pimChargePotential, pairDist_matMul_eq]

/-- Example 2.4 (Eq. (2.60)): $U_{\mathrm{dispersion}}$ is invariant under all $20$ operations. -/
theorem pimDispersionPotential_tri {N : ℕ} (op : TimeReversalOp) (C6 C8 : Fin N → Fin N → ℝ)
    (f6 f8 : Fin N → Fin N → ℝ → ℝ) (X : Fin N → Euclid3) :
    pimDispersionPotential C6 C8 f6 f8 (fun k ↦ matMulEuclid3 op.matrix (X k)) =
      pimDispersionPotential C6 C8 f6 f8 X := by
  simp only [pimDispersionPotential, pairDist_matMul_eq]

/-- Example 2.4 (Eq. (2.61)): $U_{\mathrm{repulsion}}$ is invariant under all $20$ operations. -/
theorem pimRepulsionPotential_tri {N : ℕ} (op : TimeReversalOp) (Bmat α : Fin N → Fin N → ℝ)
    (X : Fin N → Euclid3) :
    pimRepulsionPotential Bmat α (fun k ↦ matMulEuclid3 op.matrix (X k)) =
      pimRepulsionPotential Bmat α X := by
  simp only [pimRepulsionPotential, pairDist_matMul_eq]

/-- Example 2.4 (Eqs. (2.58), (2.62)): if the induced dipoles transform equivariantly under
$\mathcal{M}_M$, the full PIM potential is invariant. -/
theorem pimPotential_tri_of_equivariant_dipoles {N : ℕ} (op : TimeReversalOp) (q α : Fin N → ℝ)
    (C6 C8 Bmat αPair : Fin N → Fin N → ℝ) (f4 f6 f8 : Fin N → Fin N → ℝ → ℝ)
    (X μ : Fin N → Euclid3) :
    pimPotential q α C6 C8 Bmat αPair f4 f6 f8
        (fun k ↦ matMulEuclid3 op.matrix (X k)) (fun k ↦ matMulEuclid3 op.matrix (μ k)) =
      pimPotential q α C6 C8 Bmat αPair f4 f6 f8 X μ := by
  have hinner : ∀ u v : Euclid3,
      inner ℝ (matMulEuclid3 op.matrix u) (matMulEuclid3 op.matrix v) = inner ℝ u v :=
    fun u v ↦ inner_matMulEuclid3_of_orthogonal op.matrix_mem_orthogonalGroup u v
  simp only [pimPotential, pimChargePotential_tri, pimDispersionPotential_tri,
    pimRepulsionPotential_tri, pimPolarizationPotential, pairDist_matMul_eq, ← matMulEuclid3_sub,
    hinner, op.norm_matMul]

end Papers.arxiv_2008_05193
