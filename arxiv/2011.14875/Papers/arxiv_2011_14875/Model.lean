module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Immanuel Bomze, Markus Gabl, "Uncertainty Preferences in Robust Mixed-Integer Linear Optimization
with Endogenous Uncertainty", arXiv:2011.14875 (SIOPT 2022, DOI: 10.1137/20m1355422),
https://arxiv.org/abs/2011.14875. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.MixedSlaterDuality

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Endogenous Uncertainty Models, Robust Duality, and Finite Mixed-Integer Reformulations

Formalization of Section 1.4 (Notation and preliminaries) and Section 2 (The model) of Bomze and
Gabl, *Uncertainty Preferences in Robust Mixed-Integer Linear Optimization with Endogenous
Uncertainty* (`arXiv:2011.14875`):

1. **Affine uncertain data, conic unit-slice uncertainty sets, domains, and regime indicators**:
   affine vector and scalar uncertainty maps (`affineVec`, `affineScalar`), conic unit-slice
   uncertainty sets (`conicUncertaintySet`) connected directly to `ProperCone.unitSlice` and
   `ProperCone.HasTrivialZeroSlice`, standard decision domains (`nonnegDomain`,
   `mixedBinaryDomain`, `unrestrictedMixedBinaryDomain`), and regime indicators
   (`regimeIndicator`).
2. **Robust counterpart `(RC-s)`, ε-constraint model, and bilevel model `(UPP)`**:
   worst-case objective (`worstCaseObj`, `worstCaseObjEReal`), robust feasibility and optimality
   (`IsRobustFeasible`, `IsRobustOptimal`, `robustOptVal`, `robustOptValEReal`, `robustOptSet`),
   multi-objective ε-constraint feasibility (`IsEpsConstraintFeasible`), and bilevel `(UPP)`
   feasibility (`IsUPPFeasible`) with its feasibility characterization.
3. **Robust LP duality (`thm:PrimalworstEqualsDualbest`) and optimal-set characterization
   (`cor:CharacterizingRxB`)**:
   equality in `EReal` between the Lagrangian dual of `(RC-s)` and the sign-corrected dual-best
   problem (with $-y \in \mathbb{R}^m_+$, i.e., $y \le 0$) proved via Sion's minimax theorem
   (`Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn`), primal--dual weak duality, and
   the zero-duality-gap characterization of optimal primal--dual pairs and
   $\mathcal{R}^s_{\mathrm{opt}}$.
4. **Finite reformulations for mixed-integer problems (`thm:BinrayRef1`, `thm:BinrayRef2`)**:
   the big-$M$ reformulation using regime optimal values $\varphi_j$ and regime indicators $r^s_j$,
   and the big-$M$-free reformulation when constraint uncertainty is regime-independent, each
   proved for arbitrary domains $X_0$ and specialized to `unrestrictedMixedBinaryDomain` and
   `mixedBinaryDomain`.
5. **Formalization note counterexamples and intended-domain non-vacuity witnesses**:
   explicit $1 \times 1$ counterexamples showing that literal $y \in \mathbb{R}^m_+$ in
   the dual-best formulation and Corollary 1 makes the dual-best problem unbounded
   above and admits non-optimal primal solutions, alongside concrete `Fin 2` conic and multi-regime
   witnesses satisfying all hypotheses simultaneously.

## Main declarations

- `Papers.«arxiv-2011.14875».affineVec`, `affineScalar`, `conicUncertaintySet`,
  `isCompact_conicUncertaintySet_iff_hasTrivialZeroSlice`,
  `forall_mem_conicUncertaintySet_dotProduct_le_iff`.
- `Papers.«arxiv-2011.14875».nonnegDomain`, `mixedBinaryDomain`,
  `unrestrictedMixedBinaryDomain`, `regimeIndicator`.
- `Papers.«arxiv-2011.14875».worstCaseObj`, `worstCaseObjEReal`, `IsRobustFeasible`,
  `robustOptVal`, `robustOptValEReal`, `IsRobustOptimal`, `robustOptSet`,
  `IsEpsConstraintFeasible`, `IsUPPFeasible`, `upp_feasible_nonempty_iff`.
- `Papers.«arxiv-2011.14875».worstCaseConstraint`, `robustLagrangian`,
  `robustLagrangianDualValEReal`, `IsDualBestFeasible`, `dualBestObj`, `dualBestValEReal`,
  `IsDualBestOptimal`, `dualBestObj_le_worstCaseObj_of_feasible`,
  `thm_primalWorstEqualsDualBest`, `cor_characterizingRxB_pair`, `cor_characterizingRxB`.
- `Papers.«arxiv-2011.14875».thm_binrayRef1`,
  `thm_binrayRef1_unrestrictedMixedBinary`, `thm_binrayRef1_mixedBinary`,
  `thm_binrayRef2`, `thm_binrayRef2_mixedBinary`.
- `Papers.«arxiv-2011.14875».IsDualBestFeasibleNonnegY`,
  `counterexample_dualBest_nonneg_y_unbounded`, `counterexample_cor_characterizingRxB_nonneg_y`,
  `soc_conicUncertaintySet_witness`, `fin2_endogenous_model_witness`.

## Source correspondence

Corresponds to Sections 1.4 and 2 of `SIOPT-final-arXiv.tex`:
- Section 1.4:
  `affineVec`, `affineScalar`, `conicUncertaintySet`,
  `isCompact_conicUncertaintySet_iff_hasTrivialZeroSlice`, `nonnegDomain`, `mixedBinaryDomain`,
  `unrestrictedMixedBinaryDomain`, `regimeIndicator`.
- `(RC-s)`, ε-constraint model, `(UPP)`:
  `worstCaseObj`, `IsRobustFeasible`, `robustOptVal`, `IsRobustOptimal`, `robustOptSet`,
  `IsEpsConstraintFeasible`, `IsUPPFeasible`, `upp_feasible_nonempty_iff`.
- Dual-best formulation, Theorem 1:
  `robustLagrangianDualValEReal`, `dualBestValEReal`, `thm_primalWorstEqualsDualBest`.
- Corollary 1: `cor_characterizingRxB_pair`, `cor_characterizingRxB`.
- Theorem 2: `thm_binrayRef1`, `thm_binrayRef1_unrestrictedMixedBinary`,
  `thm_binrayRef1_mixedBinary`.
- Theorem 3: `thm_binrayRef2`, `thm_binrayRef2_mixedBinary`.

## Formalization Notes

- **Dual multiplier sign discrepancy in the dual-best formulation / Corollary 1**:
  The primal robust counterpart `(RC-s)` uses upper-bounded constraints
  $a_i(u_i)^\top x \le b_i(u_i)$ with $x \in \mathbb{R}^n_+$, so its Lagrangian dual in variables
  $y_i = -\lambda_i$ requires $-y \in \mathbb{R}^m_+$ (i.e., $y \le 0$), matching
  the column-wise dual formulation in Section 3.1. In the dual-best formulation and
  Corollary 1, the source writes $y \in \mathbb{R}^m_+$ ($y \ge 0$). With
  $y \ge 0$, weak duality fails already on the deterministic $1 \times 1$ LP
  $\inf_{x \ge 0} \{x : 0 \cdot x \le 1\} = 0$: the literal dual-best objective is unbounded above
  (`counterexample_dualBest_nonneg_y_unbounded`), and $(x, y) = (1/2, 1)$ satisfies all three
  conditions of Corollary 1 while $x = 1/2 \notin \mathcal{R}_{\mathrm{opt}}$
  (`counterexample_cor_characterizingRxB_nonneg_y`). Replacing $y \in \mathbb{R}^m_+$ by
  $-y \in \mathbb{R}^m_+$ ($y \le 0$) restores both results (`thm_primalWorstEqualsDualBest`,
  `cor_characterizingRxB_pair`, `cor_characterizingRxB`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2011_14875

/-! ### Section 1.4: Affine uncertain data, conic unit-slice sets, domains, and indicators -/

section AffineData

variable {n q : Type*} [Fintype q]

/-- Affine vector-valued uncertain datum `u ↦ a0 + A *ᵥ u`. -/
def affineVec (a0 : n → ℝ) (A : Matrix n q ℝ) (u : q → ℝ) : n → ℝ :=
  a0 + A *ᵥ u

lemma affineVec_def (a0 : n → ℝ) (A : Matrix n q ℝ) (u : q → ℝ) :
    affineVec a0 A u = a0 + A *ᵥ u := rfl

@[simp, grind =] lemma affineVec_apply (a0 : n → ℝ) (A : Matrix n q ℝ) (u : q → ℝ) (j : n) :
    affineVec a0 A u j = a0 j + (A *ᵥ u) j := rfl

private lemma affineVec_dotProduct [Fintype n] (a0 : n → ℝ) (A : Matrix n q ℝ) (u : q → ℝ)
    (x : n → ℝ) : affineVec a0 A u ⬝ᵥ x = a0 ⬝ᵥ x + (Aᵀ *ᵥ x) ⬝ᵥ u := by
  rw [affineVec_def, add_dotProduct, dotProduct_comm (A *ᵥ u) x, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

private lemma continuous_affineVec_dotProduct [Fintype n] (a0 : n → ℝ) (A : Matrix n q ℝ)
    (x : n → ℝ) : Continuous (fun u : q → ℝ ↦ affineVec a0 A u ⬝ᵥ x) := by
  have heq : (fun u : q → ℝ ↦ affineVec a0 A u ⬝ᵥ x) =
      fun u ↦ a0 ⬝ᵥ x + ∑ k : q, (Aᵀ *ᵥ x) k * u k := by
    ext u; rw [affineVec_dotProduct]; rfl
  rw [heq]
  exact continuous_const.add <|
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (continuous_apply k)

private lemma continuous_affineVec_dotProduct_right [Fintype n] (a0 : n → ℝ) (A : Matrix n q ℝ)
    (u : q → ℝ) : Continuous (fun x : n → ℝ ↦ affineVec a0 A u ⬝ᵥ x) := by
  have heq : (fun x : n → ℝ ↦ affineVec a0 A u ⬝ᵥ x) =
      fun x ↦ ∑ j : n, affineVec a0 A u j * x j := by ext x; rfl
  rw [heq]
  exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- Affine scalar-valued uncertain datum `u ↦ b0 + b ⬝ᵥ u`. -/
def affineScalar (b0 : ℝ) (b : q → ℝ) (u : q → ℝ) : ℝ :=
  b0 + b ⬝ᵥ u

lemma affineScalar_def (b0 : ℝ) (b : q → ℝ) (u : q → ℝ) :
    affineScalar b0 b u = b0 + b ⬝ᵥ u := rfl

@[simp, grind =] lemma affineScalar_apply (b0 : ℝ) (b : q → ℝ) (u : q → ℝ) :
    affineScalar b0 b u = b0 + b ⬝ᵥ u := rfl

private lemma continuous_affineScalar (b0 : ℝ) (b : q → ℝ) :
    Continuous (fun u : q → ℝ ↦ affineScalar b0 b u) := by
  have heq : (fun u : q → ℝ ↦ affineScalar b0 b u) = fun u ↦ b0 + ∑ k : q, b k * u k := by
    ext u; rfl
  rw [heq]
  exact continuous_const.add <|
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (continuous_apply k)

end AffineData

section ConicUncertaintySet

variable {q : Type*} [Fintype q]

/-- Conic unit-slice uncertainty set `{u : q → ℝ | (1, u) ∈ K}` induced by a proper cone
`K ⊆ WithLp 2 (ℝ × EuclideanSpace ℝ q)`. -/
def conicUncertaintySet (K : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))) : Set (q → ℝ) :=
  {u | WithLp.toLp 2 u ∈ K.unitSlice}

lemma conicUncertaintySet_def (K : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))) :
    conicUncertaintySet K = {u | WithLp.toLp 2 u ∈ K.unitSlice} := rfl

@[simp, grind =] lemma mem_conicUncertaintySet_iff
    {K : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))} {u : q → ℝ} :
    u ∈ conicUncertaintySet K ↔ WithLp.toLp 2 ((1 : ℝ), WithLp.toLp 2 u) ∈ K := .rfl

private lemma conicUncertaintySet_eq_image_unitSlice
    (K : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))) :
    conicUncertaintySet K = WithLp.ofLp '' K.unitSlice := by
  ext u; refine ⟨fun hu ↦ ⟨WithLp.toLp 2 u, hu, rfl⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩; simpa [conicUncertaintySet_def] using hv

/-- `conicUncertaintySet K` is always convex. -/
theorem convex_conicUncertaintySet (K : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))) :
    Convex ℝ (conicUncertaintySet K) := fun _ hu _ hv _ _ ha hb hab ↦ by
  rw [conicUncertaintySet_def, Set.mem_ofPred_eq] at hu hv ⊢
  simpa using K.convex_unitSlice hu hv ha hb hab

/-- `conicUncertaintySet K` is always closed. -/
theorem isClosed_conicUncertaintySet (K : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))) :
    IsClosed (conicUncertaintySet K) :=
  K.isClosed_unitSlice.preimage (PiLp.continuous_toLp 2 (fun _ : q ↦ ℝ))

@[simp] lemma conicUncertaintySet_nonempty_iff
    {K : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))} :
    (conicUncertaintySet K).Nonempty ↔ K.unitSlice.Nonempty := by
  rw [conicUncertaintySet_eq_image_unitSlice]; exact Set.image_nonempty

/-- A nonempty conic unit-slice uncertainty set in `q → ℝ` is compact if and only if the defining
proper cone has trivial zero slice (`(0, x) ∈ K → x = 0`). -/
theorem isCompact_conicUncertaintySet_iff_hasTrivialZeroSlice
    {K : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    (hne : (conicUncertaintySet K).Nonempty) :
    IsCompact (conicUncertaintySet K) ↔ K.HasTrivialZeroSlice := by
  rw [← ProperCone.isCompact_unitSlice_iff_hasTrivialZeroSlice
    (conicUncertaintySet_nonempty_iff.mp hne)]
  let e : EuclideanSpace ℝ q ≃ₜ (q → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : q ↦ ℝ)).toHomeomorph
  change IsCompact (conicUncertaintySet K) ↔ _
  rw [show conicUncertaintySet K = e '' K.unitSlice from conicUncertaintySet_eq_image_unitSlice K]
  exact e.isCompact_image

private lemma euclidean_inner_eq_dotProduct (d u : q → ℝ) :
    inner ℝ (WithLp.toLp 2 d : EuclideanSpace ℝ q) (WithLp.toLp 2 u) = d ⬝ᵥ u := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Conic support-function duality on `conicUncertaintySet K`: when `K` is salient with trivial
zero slice and nonempty unit slice, `d ⬝ᵥ u ≤ ρ` for all `u ∈ conicUncertaintySet K` if and only
if `(ρ, -d)` has nonnegative inner product with every vector in `K` (membership in `K*`). -/
theorem forall_mem_conicUncertaintySet_dotProduct_le_iff
    {K : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    (hsal : K.IsSalient) (hzero : K.HasTrivialZeroSlice)
    (hne : (conicUncertaintySet K).Nonempty) {d : q → ℝ} {ρ : ℝ} :
    (∀ u ∈ conicUncertaintySet K, d ⬝ᵥ u ≤ ρ) ↔
      ∀ z ∈ K, 0 ≤ ρ * z.fst - z.snd.ofLp ⬝ᵥ d := by
  have h1 : (∀ u ∈ conicUncertaintySet K, d ⬝ᵥ u ≤ ρ) ↔
      ∀ v ∈ K.unitSlice, inner ℝ (WithLp.toLp 2 d) v ≤ ρ := by
    refine ⟨fun h v hv ↦ ?_, fun h u hu ↦ ?_⟩
    · rw [← WithLp.toLp_ofLp 2 v, euclidean_inner_eq_dotProduct]
      exact h v.ofLp hv
    · rw [← euclidean_inner_eq_dotProduct]
      exact h (WithLp.toLp 2 u) hu
  rw [h1, ProperCone.forall_mem_unitSlice_inner_le_iff_of_isSalient hsal hzero
    (conicUncertaintySet_nonempty_iff.mp hne), ProperCone.mem_innerDual]
  have hdot : ∀ z : WithLp 2 (ℝ × EuclideanSpace ℝ q),
      inner ℝ z (WithLp.toLp 2 (ρ, -(WithLp.toLp 2 d : EuclideanSpace ℝ q))) =
        ρ * z.fst - z.snd.ofLp ⬝ᵥ d := fun z ↦ by
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, inner_neg_right]
    change ρ * z.fst + -inner ℝ z.snd (WithLp.toLp 2 d) = ρ * z.fst - z.snd.ofLp ⬝ᵥ d
    rw [← WithLp.toLp_ofLp 2 z.snd, euclidean_inner_eq_dotProduct, WithLp.ofLp_toLp]
    ring
  exact ⟨fun h z hz ↦ (hdot z) ▸ h hz, fun h z hz ↦ (hdot z).symm ▸ h z hz⟩

end ConicUncertaintySet

section DomainsAndIndicators

/-- The nonnegative orthant `ℝ^n_+`. -/
def nonnegDomain (n : Type*) : Set (n → ℝ) := {x | ∀ j, 0 ≤ x j}

lemma nonnegDomain_def (n : Type*) : nonnegDomain n = {x | ∀ j, 0 ≤ x j} := rfl

@[simp, grind =] lemma mem_nonnegDomain_iff {n : Type*} {x : n → ℝ} :
    x ∈ nonnegDomain n ↔ ∀ j, 0 ≤ x j := .rfl

/-- `nonnegDomain n` is convex. -/
theorem convex_nonnegDomain (n : Type*) : Convex ℝ (nonnegDomain n) :=
  fun _ hx _ hy _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

lemma zero_mem_nonnegDomain (n : Type*) : (0 : n → ℝ) ∈ nonnegDomain n := fun _ ↦ le_rfl

/-- The mixed-binary nonnegative domain `ℝ^{n₁}_+ × {0, 1}^{n₂}`. -/
def mixedBinaryDomain (n₁ n₂ : Type*) : Set (n₁ ⊕ n₂ → ℝ) :=
  {x | (∀ j, 0 ≤ x (.inl j)) ∧ (∀ k, x (.inr k) = 0 ∨ x (.inr k) = 1)}

lemma mixedBinaryDomain_def (n₁ n₂ : Type*) :
    mixedBinaryDomain n₁ n₂ =
      {x | (∀ j, 0 ≤ x (.inl j)) ∧ (∀ k, x (.inr k) = 0 ∨ x (.inr k) = 1)} := rfl

@[simp, grind =] lemma mem_mixedBinaryDomain_iff {n₁ n₂ : Type*} {x : n₁ ⊕ n₂ → ℝ} :
    x ∈ mixedBinaryDomain n₁ n₂ ↔
      (∀ j, 0 ≤ x (.inl j)) ∧ (∀ k, x (.inr k) = 0 ∨ x (.inr k) = 1) := .rfl

/-- The unrestricted-continuous mixed-binary domain `ℝ^{n₁} × {0, 1}^{n₂}`. -/
def unrestrictedMixedBinaryDomain (n₁ n₂ : Type*) : Set (n₁ ⊕ n₂ → ℝ) :=
  {x | ∀ k, x (.inr k) = 0 ∨ x (.inr k) = 1}

lemma unrestrictedMixedBinaryDomain_def (n₁ n₂ : Type*) :
    unrestrictedMixedBinaryDomain n₁ n₂ = {x | ∀ k, x (.inr k) = 0 ∨ x (.inr k) = 1} := rfl

@[simp, grind =] lemma mem_unrestrictedMixedBinaryDomain_iff {n₁ n₂ : Type*} {x : n₁ ⊕ n₂ → ℝ} :
    x ∈ unrestrictedMixedBinaryDomain n₁ n₂ ↔ ∀ k, x (.inr k) = 0 ∨ x (.inr k) = 1 := .rfl

/-- Regime indicator `r^s_j = 1` if `s = j` and `0` otherwise. -/
def regimeIndicator {σ : Type*} [DecidableEq σ] (s j : σ) : ℝ := if s = j then 1 else 0

lemma regimeIndicator_def {σ : Type*} [DecidableEq σ] (s j : σ) :
    regimeIndicator s j = if s = j then 1 else 0 := rfl

@[simp, grind =] lemma regimeIndicator_self {σ : Type*} [DecidableEq σ] (s : σ) :
    regimeIndicator s s = 1 := by simp [regimeIndicator_def]

@[simp, grind =] lemma regimeIndicator_of_ne {σ : Type*} [DecidableEq σ] {s j : σ} (h : s ≠ j) :
    regimeIndicator s j = 0 := by simp [regimeIndicator_def, h]

/-- Each entry of `regimeIndicator` is binary (`0` or `1`). -/
theorem regimeIndicator_zero_or_one {σ : Type*} [DecidableEq σ] (s j : σ) :
    regimeIndicator s j = 0 ∨ regimeIndicator s j = 1 := by
  by_cases h : s = j
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

/-- The entries of `regimeIndicator s` sum to `1` over any finite regime set. -/
@[simp] theorem sum_regimeIndicator {σ : Type*} [Fintype σ] [DecidableEq σ] (s : σ) :
    ∑ j : σ, regimeIndicator s j = 1 := by
  rw [Finset.sum_eq_single s]
  · exact regimeIndicator_self s
  · intro j _ hjs; exact regimeIndicator_of_ne hjs.symm
  · intro hs; exact False.elim (hs (Finset.mem_univ s))

end DomainsAndIndicators

/-! ### Section 2.1: Robust counterpart `(RC-s)`, ε-constraint model, and `(UPP)` -/

section RobustModel

variable {n m q₀ q_c σ : Type*} [Fintype n] [Fintype q₀] [Fintype q_c]

/-- Real-valued worst-case objective `sup_{u₀ ∈ U0} (c(u₀)ᵀ x)`. Meaningful when `U0` is nonempty
and compact (so the image is nonempty and bounded above). -/
noncomputable def worstCaseObj (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ)) (x : n → ℝ) :
    ℝ :=
  sSup ((fun u ↦ affineVec c0 C u ⬝ᵥ x) '' U0)

lemma worstCaseObj_def (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ)) (x : n → ℝ) :
    worstCaseObj c0 C U0 x = sSup ((fun u ↦ affineVec c0 C u ⬝ᵥ x) '' U0) := rfl

/-- `EReal`-valued worst-case objective `⨆ u₀ ∈ U0, (c(u₀)ᵀ x : EReal)`. -/
noncomputable def worstCaseObjEReal (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (x : n → ℝ) : EReal :=
  ⨆ u ∈ U0, ((affineVec c0 C u ⬝ᵥ x : ℝ) : EReal)

lemma worstCaseObjEReal_def (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ)) (x : n → ℝ) :
    worstCaseObjEReal c0 C U0 x = ⨆ u ∈ U0, ((affineVec c0 C u ⬝ᵥ x : ℝ) : EReal) := rfl

private lemma worstCaseObj_bddAbove_of_isCompact {c0 : n → ℝ} {C : Matrix n q₀ ℝ}
    {U0 : Set (q₀ → ℝ)} (hcomp : IsCompact U0) (x : n → ℝ) :
    BddAbove ((fun u ↦ affineVec c0 C u ⬝ᵥ x) '' U0) :=
  (hcomp.image (continuous_affineVec_dotProduct c0 C x)).bddAbove

/-- For compact `U0`, every realization `u ∈ U0` bounds `worstCaseObj` from below. -/
theorem affineVec_dotProduct_le_worstCaseObj (c0 : n → ℝ) (C : Matrix n q₀ ℝ) {U0 : Set (q₀ → ℝ)}
    (hcomp : IsCompact U0) (x : n → ℝ) {u : q₀ → ℝ} (hu : u ∈ U0) :
    affineVec c0 C u ⬝ᵥ x ≤ worstCaseObj c0 C U0 x :=
  le_csSup (worstCaseObj_bddAbove_of_isCompact hcomp x) ⟨u, hu, rfl⟩

/-- For nonempty compact `U0`, `worstCaseObj c0 C U0 x ≤ t` iff `c(u)ᵀ x ≤ t` for all `u ∈ U0`. -/
theorem worstCaseObj_le_iff {c0 : n → ℝ} {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)}
    (hne : U0.Nonempty) (hcomp : IsCompact U0) {x : n → ℝ} {t : ℝ} :
    worstCaseObj c0 C U0 x ≤ t ↔ ∀ u ∈ U0, affineVec c0 C u ⬝ᵥ x ≤ t := by
  refine ⟨fun h u hu ↦ (affineVec_dotProduct_le_worstCaseObj c0 C hcomp x hu).trans h, fun h ↦ ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- For nonempty compact `U0`, the worst-case objective is attained at some `u ∈ U0`. -/
theorem exists_worstCaseObj_eq {c0 : n → ℝ} {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)}
    (hne : U0.Nonempty) (hcomp : IsCompact U0) (x : n → ℝ) :
    ∃ u ∈ U0, affineVec c0 C u ⬝ᵥ x = worstCaseObj c0 C U0 x := by
  obtain ⟨u, hu, hmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_affineVec_dotProduct c0 C x).continuousOn
  refine ⟨u, hu, le_antisymm (affineVec_dotProduct_le_worstCaseObj c0 C hcomp x hu) ?_⟩
  exact (worstCaseObj_le_iff hne hcomp).mpr fun v hv ↦ hmax hv

/-- For nonempty compact `U0`, `worstCaseObjEReal` coincides with `(worstCaseObj ... : EReal)`. -/
theorem worstCaseObjEReal_eq_coe {c0 : n → ℝ} {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)}
    (hne : U0.Nonempty) (hcomp : IsCompact U0) (x : n → ℝ) :
    worstCaseObjEReal c0 C U0 x = (worstCaseObj c0 C U0 x : EReal) := by
  obtain ⟨uStar, huStar, hval⟩ := exists_worstCaseObj_eq hne hcomp x
  apply le_antisymm
  · exact iSup₂_le fun u hu ↦
      EReal.coe_le_coe_iff.mpr (affineVec_dotProduct_le_worstCaseObj c0 C hcomp x hu)
  · rw [← hval]
    exact le_iSup₂_of_le uStar huStar le_rfl

/-- Robust feasibility for `(RC-s)`: `x ∈ X₀` and `a_i(u)ᵀ x ≤ b_i(u)` for all `i` and
`u ∈ Ui i`. -/
def IsRobustFeasible (X₀ : Set (n → ℝ)) (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ)
    (b0 : m → ℝ) (b : m → q_c → ℝ) (Ui : m → Set (q_c → ℝ)) (x : n → ℝ) : Prop :=
  x ∈ X₀ ∧ ∀ i, ∀ u ∈ Ui i, affineVec (a0 i) (A i) u ⬝ᵥ x ≤ affineScalar (b0 i) (b i) u

lemma isRobustFeasible_def (X₀ : Set (n → ℝ)) (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ)
    (b0 : m → ℝ) (b : m → q_c → ℝ) (Ui : m → Set (q_c → ℝ)) (x : n → ℝ) :
    IsRobustFeasible X₀ a0 A b0 b Ui x =
      (x ∈ X₀ ∧ ∀ i, ∀ u ∈ Ui i, affineVec (a0 i) (A i) u ⬝ᵥ x ≤ affineScalar (b0 i) (b i) u) :=
  rfl

@[simp, grind =] lemma isRobustFeasible_iff {X₀ : Set (n → ℝ)} {a0 : m → n → ℝ}
    {A : m → Matrix n q_c ℝ} {b0 : m → ℝ} {b : m → q_c → ℝ} {Ui : m → Set (q_c → ℝ)}
    {x : n → ℝ} :
    IsRobustFeasible X₀ a0 A b0 b Ui x ↔
      x ∈ X₀ ∧ ∀ i, ∀ u ∈ Ui i, affineVec (a0 i) (A i) u ⬝ᵥ x ≤ affineScalar (b0 i) (b i) u :=
  .rfl

/-- Real-valued optimal value `φ_s` of `(RC-s)`. Meaningful when the feasible set is nonempty and
the worst-case objective is bounded below on it. -/
noncomputable def robustOptVal (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ)
    (U0 : Set (q₀ → ℝ)) (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) : ℝ :=
  sInf (worstCaseObj c0 C U0 '' {x | IsRobustFeasible X₀ a0 A b0 b Ui x})

lemma robustOptVal_def (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) :
    robustOptVal X₀ c0 C U0 a0 A b0 b Ui =
      sInf (worstCaseObj c0 C U0 '' {x | IsRobustFeasible X₀ a0 A b0 b Ui x}) := rfl

/-- `EReal`-valued optimal value of `(RC-s)`, distinguishing infeasibility (`⊤`) and unboundedness
(`⊥`) cleanly. -/
noncomputable def robustOptValEReal (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ)
    (U0 : Set (q₀ → ℝ)) (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) : EReal :=
  ⨅ x ∈ {x | IsRobustFeasible X₀ a0 A b0 b Ui x}, worstCaseObjEReal c0 C U0 x

lemma robustOptValEReal_def (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) :
    robustOptValEReal X₀ c0 C U0 a0 A b0 b Ui =
      ⨅ x ∈ {x | IsRobustFeasible X₀ a0 A b0 b Ui x}, worstCaseObjEReal c0 C U0 x := rfl

/-- Robust optimality for `(RC-s)`: `x` is robustly feasible and minimizes `worstCaseObj` over all
robustly feasible points. -/
def IsRobustOptimal (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) (x : n → ℝ) : Prop :=
  IsRobustFeasible X₀ a0 A b0 b Ui x ∧
    ∀ x', IsRobustFeasible X₀ a0 A b0 b Ui x' →
      worstCaseObj c0 C U0 x ≤ worstCaseObj c0 C U0 x'

lemma isRobustOptimal_def (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) (x : n → ℝ) :
    IsRobustOptimal X₀ c0 C U0 a0 A b0 b Ui x =
      (IsRobustFeasible X₀ a0 A b0 b Ui x ∧
        ∀ x', IsRobustFeasible X₀ a0 A b0 b Ui x' →
          worstCaseObj c0 C U0 x ≤ worstCaseObj c0 C U0 x') := rfl

@[simp, grind =] lemma isRobustOptimal_iff {X₀ : Set (n → ℝ)} {c0 : n → ℝ} {C : Matrix n q₀ ℝ}
    {U0 : Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ} {b : m → q_c → ℝ}
    {Ui : m → Set (q_c → ℝ)} {x : n → ℝ} :
    IsRobustOptimal X₀ c0 C U0 a0 A b0 b Ui x ↔
      IsRobustFeasible X₀ a0 A b0 b Ui x ∧
        ∀ x', IsRobustFeasible X₀ a0 A b0 b Ui x' →
          worstCaseObj c0 C U0 x ≤ worstCaseObj c0 C U0 x' := .rfl

/-- The set `R^s_{opt}` of robustly optimal solutions to `(RC-s)`. -/
def robustOptSet (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) : Set (n → ℝ) :=
  {x | IsRobustOptimal X₀ c0 C U0 a0 A b0 b Ui x}

lemma robustOptSet_def (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) :
    robustOptSet X₀ c0 C U0 a0 A b0 b Ui = {x | IsRobustOptimal X₀ c0 C U0 a0 A b0 b Ui x} := rfl

@[simp, grind =] lemma mem_robustOptSet_iff {X₀ : Set (n → ℝ)} {c0 : n → ℝ} {C : Matrix n q₀ ℝ}
    {U0 : Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ} {b : m → q_c → ℝ}
    {Ui : m → Set (q_c → ℝ)} {x : n → ℝ} :
    x ∈ robustOptSet X₀ c0 C U0 a0 A b0 b Ui ↔ IsRobustOptimal X₀ c0 C U0 a0 A b0 b Ui x := .rfl

/-- Every robustly optimal solution attains `robustOptVal`. -/
theorem worstCaseObj_eq_robustOptVal_of_isRobustOptimal {X₀ : Set (n → ℝ)} {c0 : n → ℝ}
    {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ}
    {b0 : m → ℝ} {b : m → q_c → ℝ} {Ui : m → Set (q_c → ℝ)} {x : n → ℝ}
    (hopt : IsRobustOptimal X₀ c0 C U0 a0 A b0 b Ui x) :
    worstCaseObj c0 C U0 x = robustOptVal X₀ c0 C U0 a0 A b0 b Ui := by
  have hne : (worstCaseObj c0 C U0 '' {x' | IsRobustFeasible X₀ a0 A b0 b Ui x'}).Nonempty :=
    ⟨worstCaseObj c0 C U0 x, x, hopt.1, rfl⟩
  have hbdd : BddBelow (worstCaseObj c0 C U0 '' {x' | IsRobustFeasible X₀ a0 A b0 b Ui x'}) := by
    refine ⟨worstCaseObj c0 C U0 x, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    exact hopt.2 x' hx'
  refine le_antisymm (le_csInf hne ?_) (csInf_le hbdd ⟨x, hopt.1, rfl⟩)
  rintro _ ⟨x', hx', rfl⟩
  exact hopt.2 x' hx'

/-- Under lower boundedness of `worstCaseObj` over the feasible set, robust optimality is equivalent
to feasibility together with `worstCaseObj ≤ robustOptVal`. -/
theorem isRobustOptimal_iff_feasible_and_le_robustOptVal {X₀ : Set (n → ℝ)} {c0 : n → ℝ}
    {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ}
    {b0 : m → ℝ} {b : m → q_c → ℝ} {Ui : m → Set (q_c → ℝ)}
    (hbdd : BddBelow (worstCaseObj c0 C U0 '' {x' | IsRobustFeasible X₀ a0 A b0 b Ui x'}))
    {x : n → ℝ} :
    IsRobustOptimal X₀ c0 C U0 a0 A b0 b Ui x ↔
      IsRobustFeasible X₀ a0 A b0 b Ui x ∧
        worstCaseObj c0 C U0 x ≤ robustOptVal X₀ c0 C U0 a0 A b0 b Ui := by
  refine ⟨fun hopt ↦ ⟨hopt.1, (worstCaseObj_eq_robustOptVal_of_isRobustOptimal hopt).le⟩,
    fun ⟨hfeas, hle⟩ ↦ ⟨hfeas, fun x' hx' ↦ hle.trans (csInf_le hbdd ⟨x', hx', rfl⟩)⟩⟩

/-- For nonempty compact `U0`, every robustly optimal solution determines `robustOptValEReal`. -/
theorem robustOptValEReal_eq_coe_of_isRobustOptimal {X₀ : Set (n → ℝ)} {c0 : n → ℝ}
    {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ}
    {b0 : m → ℝ} {b : m → q_c → ℝ} {Ui : m → Set (q_c → ℝ)}
    (hne : U0.Nonempty) (hcomp : IsCompact U0) {x : n → ℝ}
    (hopt : IsRobustOptimal X₀ c0 C U0 a0 A b0 b Ui x) :
    robustOptValEReal X₀ c0 C U0 a0 A b0 b Ui = (worstCaseObj c0 C U0 x : EReal) := by
  apply le_antisymm
  · rw [← worstCaseObjEReal_eq_coe hne hcomp x]
    exact iInf₂_le x hopt.1
  · refine le_iInf₂ fun x' hx' ↦ ?_
    rw [worstCaseObjEReal_eq_coe hne hcomp x']
    exact EReal.coe_le_coe_iff.mpr (hopt.2 x' hx')

/-- Feasibility for the bilevel model `(UPP)`: `(x, s)` is feasible iff `x ∈ R^s_{opt}`. -/
def IsUPPFeasible (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : σ → Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : σ → m → Set (q_c → ℝ)) (x : n → ℝ) (s : σ) : Prop :=
  IsRobustOptimal X₀ c0 C (U0 s) a0 A b0 b (Ui s) x

lemma isUPPFeasible_def (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : σ → Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : σ → m → Set (q_c → ℝ)) (x : n → ℝ) (s : σ) :
    IsUPPFeasible X₀ c0 C U0 a0 A b0 b Ui x s =
      IsRobustOptimal X₀ c0 C (U0 s) a0 A b0 b (Ui s) x := rfl

@[simp, grind =] lemma isUPPFeasible_iff {X₀ : Set (n → ℝ)} {c0 : n → ℝ} {C : Matrix n q₀ ℝ}
    {U0 : σ → Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ}
    {b : m → q_c → ℝ} {Ui : σ → m → Set (q_c → ℝ)} {x : n → ℝ} {s : σ} :
    IsUPPFeasible X₀ c0 C U0 a0 A b0 b Ui x s ↔
      IsRobustOptimal X₀ c0 C (U0 s) a0 A b0 b (Ui s) x := .rfl

/-- `(UPP)` is feasible if and only if there exists at least one regime `s` for which `(RC-s)` is
feasible and attains its optimal value. -/
theorem upp_feasible_nonempty_iff (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ)
    (U0 : σ → Set (q₀ → ℝ)) (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ)
    (b : m → q_c → ℝ) (Ui : σ → m → Set (q_c → ℝ)) :
    (∃ x s, IsUPPFeasible X₀ c0 C U0 a0 A b0 b Ui x s) ↔
      ∃ s, (robustOptSet X₀ c0 C (U0 s) a0 A b0 b (Ui s)).Nonempty := by
  refine ⟨fun ⟨x, s, h⟩ ↦ ⟨s, x, h⟩, fun ⟨s, x, h⟩ ↦ ⟨x, s, h⟩⟩

/-- Feasibility for the multi-objective ε-constraint model: `(x, s)` is robustly feasible under
regime `s` and its worst-case objective does not exceed `φStar + eps`. -/
def IsEpsConstraintFeasible (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ)
    (U0 : σ → Set (q₀ → ℝ)) (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ)
    (b : m → q_c → ℝ) (Ui : σ → m → Set (q_c → ℝ)) (φStar eps : ℝ) (x : n → ℝ) (s : σ) : Prop :=
  IsRobustFeasible X₀ a0 A b0 b (Ui s) x ∧ worstCaseObj c0 C (U0 s) x ≤ φStar + eps

lemma isEpsConstraintFeasible_def (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ)
    (U0 : σ → Set (q₀ → ℝ)) (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ)
    (b : m → q_c → ℝ) (Ui : σ → m → Set (q_c → ℝ)) (φStar eps : ℝ) (x : n → ℝ) (s : σ) :
    IsEpsConstraintFeasible X₀ c0 C U0 a0 A b0 b Ui φStar eps x s =
      (IsRobustFeasible X₀ a0 A b0 b (Ui s) x ∧ worstCaseObj c0 C (U0 s) x ≤ φStar + eps) := rfl

@[simp, grind =] lemma isEpsConstraintFeasible_iff {X₀ : Set (n → ℝ)} {c0 : n → ℝ}
    {C : Matrix n q₀ ℝ} {U0 : σ → Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ}
    {b0 : m → ℝ} {b : m → q_c → ℝ} {Ui : σ → m → Set (q_c → ℝ)} {φStar eps : ℝ}
    {x : n → ℝ} {s : σ} :
    IsEpsConstraintFeasible X₀ c0 C U0 a0 A b0 b Ui φStar eps x s ↔
      IsRobustFeasible X₀ a0 A b0 b (Ui s) x ∧ worstCaseObj c0 C (U0 s) x ≤ φStar + eps := .rfl

/-- For `0 ≤ eps`, any robustly optimal solution whose worst-case objective is at most `φStar` is
feasible for the ε-constraint model. -/
theorem isEpsConstraintFeasible_of_isRobustOptimal {X₀ : Set (n → ℝ)} {c0 : n → ℝ}
    {C : Matrix n q₀ ℝ} {U0 : σ → Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ}
    {b0 : m → ℝ} {b : m → q_c → ℝ} {Ui : σ → m → Set (q_c → ℝ)} {φStar eps : ℝ}
    {x : n → ℝ} {s : σ}
    (hopt : IsRobustOptimal X₀ c0 C (U0 s) a0 A b0 b (Ui s) x)
    (hle : worstCaseObj c0 C (U0 s) x ≤ φStar) (heps : 0 ≤ eps) :
    IsEpsConstraintFeasible X₀ c0 C U0 a0 A b0 b Ui φStar eps x s :=
  ⟨hopt.1, by linarith⟩

/-- Monotonicity of ε-constraint feasibility in the tolerance `eps`. -/
theorem isEpsConstraintFeasible_mono_eps {X₀ : Set (n → ℝ)} {c0 : n → ℝ} {C : Matrix n q₀ ℝ}
    {U0 : σ → Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ}
    {b : m → q_c → ℝ} {Ui : σ → m → Set (q_c → ℝ)} {φStar eps₁ eps₂ : ℝ} {x : n → ℝ} {s : σ}
    (h : IsEpsConstraintFeasible X₀ c0 C U0 a0 A b0 b Ui φStar eps₁ x s) (hle : eps₁ ≤ eps₂) :
    IsEpsConstraintFeasible X₀ c0 C U0 a0 A b0 b Ui φStar eps₂ x s :=
  ⟨h.1, by linarith [h.2]⟩

end RobustModel

/-! ### Section 2.2: Primal worst equals dual best and optimal-set characterization -/

section PrimalWorstDualBest

variable {n m q₀ q_c : Type*} [Fintype n] [Fintype m] [Fintype q₀] [Fintype q_c]

/-- Worst-case violation `sup_{u ∈ U} (a(u)ᵀ x - b(u))` of a single uncertain linear constraint,
valued in `ℝ`. Meaningful when `U` is nonempty and compact. -/
noncomputable def worstCaseConstraint (a0 : n → ℝ) (A : Matrix n q_c ℝ) (b0 : ℝ) (b : q_c → ℝ)
    (U : Set (q_c → ℝ)) (x : n → ℝ) : ℝ :=
  sSup ((fun u ↦ affineVec a0 A u ⬝ᵥ x - affineScalar b0 b u) '' U)

lemma worstCaseConstraint_def (a0 : n → ℝ) (A : Matrix n q_c ℝ) (b0 : ℝ) (b : q_c → ℝ)
    (U : Set (q_c → ℝ)) (x : n → ℝ) :
    worstCaseConstraint a0 A b0 b U x =
      sSup ((fun u ↦ affineVec a0 A u ⬝ᵥ x - affineScalar b0 b u) '' U) := rfl

private lemma continuous_constraintGap (a0 : n → ℝ) (A : Matrix n q_c ℝ) (b0 : ℝ) (b : q_c → ℝ)
    (x : n → ℝ) :
    Continuous (fun u : q_c → ℝ ↦ affineVec a0 A u ⬝ᵥ x - affineScalar b0 b u) :=
  (continuous_affineVec_dotProduct a0 A x).sub (continuous_affineScalar b0 b)

private lemma constraintGap_le_worstCaseConstraint {a0 : n → ℝ} {A : Matrix n q_c ℝ} {b0 : ℝ}
    {b : q_c → ℝ} {U : Set (q_c → ℝ)} (hcomp : IsCompact U) (x : n → ℝ) {u : q_c → ℝ}
    (hu : u ∈ U) :
    affineVec a0 A u ⬝ᵥ x - affineScalar b0 b u ≤ worstCaseConstraint a0 A b0 b U x :=
  le_csSup (hcomp.image (continuous_constraintGap a0 A b0 b x)).bddAbove ⟨u, hu, rfl⟩

private lemma exists_worstCaseConstraint_eq {a0 : n → ℝ} {A : Matrix n q_c ℝ} {b0 : ℝ}
    {b : q_c → ℝ} {U : Set (q_c → ℝ)} (hne : U.Nonempty) (hcomp : IsCompact U) (x : n → ℝ) :
    ∃ u ∈ U, affineVec a0 A u ⬝ᵥ x - affineScalar b0 b u = worstCaseConstraint a0 A b0 b U x := by
  obtain ⟨u, hu, hmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_constraintGap a0 A b0 b x).continuousOn
  refine ⟨u, hu, le_antisymm (constraintGap_le_worstCaseConstraint hcomp x hu) ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hmax hv

/-- For nonempty compact `U`, the robust constraint `∀ u ∈ U, a(u)ᵀ x ≤ b(u)` holds iff
`worstCaseConstraint a0 A b0 b U x ≤ 0`. -/
theorem worstCaseConstraint_le_zero_iff {a0 : n → ℝ} {A : Matrix n q_c ℝ} {b0 : ℝ} {b : q_c → ℝ}
    {U : Set (q_c → ℝ)} (hne : U.Nonempty) (hcomp : IsCompact U) {x : n → ℝ} :
    worstCaseConstraint a0 A b0 b U x ≤ 0 ↔
      ∀ u ∈ U, affineVec a0 A u ⬝ᵥ x ≤ affineScalar b0 b u := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ ?_⟩
  · linarith [(constraintGap_le_worstCaseConstraint hcomp x hu).trans h]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [h u hu]

/-- Standard Lagrangian of `(RC-s)` with multiplier `lam ∈ ℝ^m_+`:
`sup_{u₀ ∈ U0} c(u₀)ᵀ x + ∑ i, lam i * sup_{u_i ∈ Ui i} (a_i(u_i)ᵀ x - b_i(u_i))`. -/
noncomputable def robustLagrangian (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) (x : n → ℝ) (lam : m → ℝ) : ℝ :=
  worstCaseObj c0 C U0 x +
    ∑ i : m, lam i * worstCaseConstraint (a0 i) (A i) (b0 i) (b i) (Ui i) x

lemma robustLagrangian_def (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) (x : n → ℝ) (lam : m → ℝ) :
    robustLagrangian c0 C U0 a0 A b0 b Ui x lam =
      worstCaseObj c0 C U0 x +
        ∑ i : m, lam i * worstCaseConstraint (a0 i) (A i) (b0 i) (b i) (Ui i) x := rfl

/-- `EReal`-valued Lagrangian dual optimal value of `(RC-s)` over `X₀ = nonnegDomain n`:
`⨆ lam ∈ nonnegDomain m, ⨅ x ∈ nonnegDomain n, (robustLagrangian ... x lam : EReal)`. -/
noncomputable def robustLagrangianDualValEReal (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) : EReal :=
  ⨆ lam ∈ nonnegDomain m, ⨅ x ∈ nonnegDomain n,
    (robustLagrangian c0 C U0 a0 A b0 b Ui x lam : EReal)

lemma robustLagrangianDualValEReal_def (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) :
    robustLagrangianDualValEReal c0 C U0 a0 A b0 b Ui =
      ⨆ lam ∈ nonnegDomain m, ⨅ x ∈ nonnegDomain n,
        (robustLagrangian c0 C U0 a0 A b0 b Ui x lam : EReal) := rfl

end PrimalWorstDualBest

section DualBestDefs

variable {n m q₀ q_c : Type*} [Fintype m] [Fintype q₀] [Fintype q_c]

/-- Feasibility for the sign-corrected dual-best problem (`-y ∈ ℝ^m_+`, i.e., `∀ i, y i ≤ 0`,
`u0 ∈ U0`, `∀ i, u i ∈ Ui i`, and `∑ i, y i • a_i(u_i) ≤ c(u0)`). -/
def IsDualBestFeasible (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (Ui : m → Set (q_c → ℝ))
    (y : m → ℝ) (u0 : q₀ → ℝ) (u : m → q_c → ℝ) : Prop :=
  (∀ i, y i ≤ 0) ∧ u0 ∈ U0 ∧ (∀ i, u i ∈ Ui i) ∧
    (∑ i : m, y i • affineVec (a0 i) (A i) (u i)) ≤ affineVec c0 C u0

lemma isDualBestFeasible_def (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (Ui : m → Set (q_c → ℝ))
    (y : m → ℝ) (u0 : q₀ → ℝ) (u : m → q_c → ℝ) :
    IsDualBestFeasible c0 C U0 a0 A Ui y u0 u =
      ((∀ i, y i ≤ 0) ∧ u0 ∈ U0 ∧ (∀ i, u i ∈ Ui i) ∧
        (∑ i : m, y i • affineVec (a0 i) (A i) (u i)) ≤ affineVec c0 C u0) := rfl

@[simp, grind =] lemma isDualBestFeasible_iff {c0 : n → ℝ} {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)}
    {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {Ui : m → Set (q_c → ℝ)}
    {y : m → ℝ} {u0 : q₀ → ℝ} {u : m → q_c → ℝ} :
    IsDualBestFeasible c0 C U0 a0 A Ui y u0 u ↔
      (∀ i, y i ≤ 0) ∧ u0 ∈ U0 ∧ (∀ i, u i ∈ Ui i) ∧
        (∑ i : m, y i • affineVec (a0 i) (A i) (u i)) ≤ affineVec c0 C u0 := .rfl

/-- Objective `∑ i, b_i(u_i) * y_i` of the dual-best problem. -/
def dualBestObj (b0 : m → ℝ) (b : m → q_c → ℝ) (y : m → ℝ) (u : m → q_c → ℝ) : ℝ :=
  ∑ i : m, affineScalar (b0 i) (b i) (u i) * y i

lemma dualBestObj_def (b0 : m → ℝ) (b : m → q_c → ℝ) (y : m → ℝ) (u : m → q_c → ℝ) :
    dualBestObj b0 b y u = ∑ i : m, affineScalar (b0 i) (b i) (u i) * y i := rfl

@[simp, grind =] lemma dualBestObj_apply (b0 : m → ℝ) (b : m → q_c → ℝ) (y : m → ℝ)
    (u : m → q_c → ℝ) :
    dualBestObj b0 b y u = ∑ i : m, affineScalar (b0 i) (b i) (u i) * y i := rfl

/-- `EReal`-valued optimal value of the sign-corrected dual-best problem. -/
noncomputable def dualBestValEReal (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) : EReal :=
  ⨆ p ∈ {p : (m → ℝ) × (q₀ → ℝ) × (m → q_c → ℝ) |
    IsDualBestFeasible c0 C U0 a0 A Ui p.1 p.2.1 p.2.2}, (dualBestObj b0 b p.1 p.2.2 : EReal)

lemma dualBestValEReal_def (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) :
    dualBestValEReal c0 C U0 a0 A b0 b Ui =
      ⨆ p ∈ {p : (m → ℝ) × (q₀ → ℝ) × (m → q_c → ℝ) |
        IsDualBestFeasible c0 C U0 a0 A Ui p.1 p.2.1 p.2.2},
          (dualBestObj b0 b p.1 p.2.2 : EReal) := rfl

/-- Optimality predicate for the sign-corrected dual-best problem. -/
def IsDualBestOptimal (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) (y : m → ℝ) (u0 : q₀ → ℝ) (u : m → q_c → ℝ) : Prop :=
  IsDualBestFeasible c0 C U0 a0 A Ui y u0 u ∧
    ∀ y' u0' u', IsDualBestFeasible c0 C U0 a0 A Ui y' u0' u' →
      dualBestObj b0 b y' u' ≤ dualBestObj b0 b y u

lemma isDualBestOptimal_def (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) (y : m → ℝ) (u0 : q₀ → ℝ) (u : m → q_c → ℝ) :
    IsDualBestOptimal c0 C U0 a0 A b0 b Ui y u0 u =
      (IsDualBestFeasible c0 C U0 a0 A Ui y u0 u ∧
        ∀ y' u0' u', IsDualBestFeasible c0 C U0 a0 A Ui y' u0' u' →
          dualBestObj b0 b y' u' ≤ dualBestObj b0 b y u) := rfl

@[simp, grind =] lemma isDualBestOptimal_iff {c0 : n → ℝ} {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)}
    {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ} {b : m → q_c → ℝ}
    {Ui : m → Set (q_c → ℝ)} {y : m → ℝ} {u0 : q₀ → ℝ} {u : m → q_c → ℝ} :
    IsDualBestOptimal c0 C U0 a0 A b0 b Ui y u0 u ↔
      IsDualBestFeasible c0 C U0 a0 A Ui y u0 u ∧
        ∀ y' u0' u', IsDualBestFeasible c0 C U0 a0 A Ui y' u0' u' →
          dualBestObj b0 b y' u' ≤ dualBestObj b0 b y u := .rfl

/-- Every dual-best optimal solution determines `dualBestValEReal`. -/
theorem dualBestValEReal_eq_coe_of_isDualBestOptimal {c0 : n → ℝ} {C : Matrix n q₀ ℝ}
    {U0 : Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ} {b : m → q_c → ℝ}
    {Ui : m → Set (q_c → ℝ)} {y : m → ℝ} {u0 : q₀ → ℝ} {u : m → q_c → ℝ}
    (hopt : IsDualBestOptimal c0 C U0 a0 A b0 b Ui y u0 u) :
    dualBestValEReal c0 C U0 a0 A b0 b Ui = (dualBestObj b0 b y u : EReal) := by
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr (hopt.2 p.1 p.2.1 p.2.2 hp)
  · exact le_iSup₂_of_le (y, u0, u) hopt.1 le_rfl

end DualBestDefs

section DualBestDuality

variable {n m q₀ q_c : Type*} [Fintype n] [Fintype m] [Fintype q₀] [Fintype q_c]

private lemma finset_sum_smul_dotProduct (y : m → ℝ) (f : m → n → ℝ) (x : n → ℝ) :
    (∑ i : m, y i • f i) ⬝ᵥ x = ∑ i : m, y i * (f i ⬝ᵥ x) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Weak duality at a single uncertainty realization: for primal-feasible `x ∈ nonnegDomain n` and
dual-feasible `(y, u0, u)` (with `y ≤ 0`), `dualBestObj b0 b y u ≤ c(u0)ᵀ x`. -/
theorem dualBestObj_le_affineVec_dotProduct_of_feasible {c0 : n → ℝ} {C : Matrix n q₀ ℝ}
    {U0 : Set (q₀ → ℝ)} {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ} {b : m → q_c → ℝ}
    {Ui : m → Set (q_c → ℝ)} {x : n → ℝ} {y : m → ℝ} {u0 : q₀ → ℝ} {u : m → q_c → ℝ}
    (hP : IsRobustFeasible (nonnegDomain n) a0 A b0 b Ui x)
    (hD : IsDualBestFeasible c0 C U0 a0 A Ui y u0 u) :
    dualBestObj b0 b y u ≤ affineVec c0 C u0 ⬝ᵥ x := by
  rcases hP with ⟨hx_nonneg, hx_con⟩
  rcases hD with ⟨hy_nonpos, _, hu_mem, hdual⟩
  have h1 : dualBestObj b0 b y u ≤
      ∑ i : m, y i * (affineVec (a0 i) (A i) (u i) ⬝ᵥ x) := by
    rw [dualBestObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (affineScalar (b0 i) (b i) (u i)) (y i)]
    exact mul_le_mul_of_nonpos_left (hx_con i (u i) (hu_mem i)) (hy_nonpos i)
  have h2 := (finset_sum_smul_dotProduct y (fun i ↦ affineVec (a0 i) (A i) (u i)) x).symm
  have h3 : (∑ i : m, y i • affineVec (a0 i) (A i) (u i)) ⬝ᵥ x ≤ affineVec c0 C u0 ⬝ᵥ x :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hdual j) (hx_nonneg j)
  linarith

/-- Real-valued weak duality for compact `U0`: `dualBestObj b0 b y u ≤ worstCaseObj c0 C U0 x` for
every primal-feasible `x` and dual-feasible `(y, u0, u)`. -/
theorem dualBestObj_le_worstCaseObj_of_feasible {c0 : n → ℝ} {C : Matrix n q₀ ℝ}
    {U0 : Set (q₀ → ℝ)} (hU0_comp : IsCompact U0)
    {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ} {b : m → q_c → ℝ}
    {Ui : m → Set (q_c → ℝ)} {x : n → ℝ} {y : m → ℝ} {u0 : q₀ → ℝ} {u : m → q_c → ℝ}
    (hP : IsRobustFeasible (nonnegDomain n) a0 A b0 b Ui x)
    (hD : IsDualBestFeasible c0 C U0 a0 A Ui y u0 u) :
    dualBestObj b0 b y u ≤ worstCaseObj c0 C U0 x :=
  (dualBestObj_le_affineVec_dotProduct_of_feasible hP hD).trans
    (affineVec_dotProduct_le_worstCaseObj c0 C hU0_comp x hD.2.1)

/-- `EReal` weak duality without compactness assumptions: `dualBestValEReal ≤ robustOptValEReal`. -/
theorem dualBestValEReal_le_robustOptValEReal (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) :
    dualBestValEReal c0 C U0 a0 A b0 b Ui ≤
      robustOptValEReal (nonnegDomain n) c0 C U0 a0 A b0 b Ui := by
  refine iSup₂_le fun p hp ↦ le_iInf₂ fun x hx ↦ ?_
  exact le_iSup₂_of_le p.2.1 hp.2.1 <|
    EReal.coe_le_coe_iff.mpr (dualBestObj_le_affineVec_dotProduct_of_feasible hx hp)

private lemma iInf_nonnegDomain_dotProduct_add_eq_coe {v : n → ℝ} {d : ℝ} (hv : ∀ j, 0 ≤ v j) :
    (⨅ x ∈ nonnegDomain n, ((v ⬝ᵥ x + d : ℝ) : EReal)) = (d : EReal) := by
  apply le_antisymm
  · have h0 : v ⬝ᵥ (0 : n → ℝ) + d = d := by simp
    simpa [h0] using iInf₂_le (f := fun x (_ : x ∈ nonnegDomain n) ↦ ((v ⬝ᵥ x + d : ℝ) : EReal))
      (0 : n → ℝ) (zero_mem_nonnegDomain n)
  · refine le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
    have hdot : 0 ≤ v ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv j) (hx j)
    linarith

private lemma iInf_nonnegDomain_dotProduct_add_eq_bot {v : n → ℝ} {d : ℝ}
    (hv : ∃ j, v j < 0) :
    (⨅ x ∈ nonnegDomain n, ((v ⬝ᵥ x + d : ℝ) : EReal)) = ⊥ := by
  classical
  obtain ⟨j0, hj0⟩ := hv
  let infVal : EReal := ⨅ x ∈ nonnegDomain n, ((v ⬝ᵥ x + d : ℝ) : EReal)
  have hle_all : ∀ r : ℝ, infVal ≤ (r : EReal) := fun r ↦ by
    let t : ℝ := max 0 ((r - d) / v j0)
    have ht : 0 ≤ t := le_max_left 0 ((r - d) / v j0)
    let x : n → ℝ := Pi.single j0 t
    have hx : x ∈ nonnegDomain n := fun k ↦ by
      by_cases hkj : k = j0
      · subst k; simpa [x] using ht
      · simp [x, Pi.single_eq_of_ne hkj]
    have hdot : v ⬝ᵥ x = v j0 * t := by
      rw [dotProduct, Finset.sum_eq_single j0]
      · simp [x]
      · intro k _ hkj; simp [x, Pi.single_eq_of_ne hkj]
      · intro hj'; exact False.elim (hj' (Finset.mem_univ j0))
    have hle_r : v ⬝ᵥ x + d ≤ r := by
      rw [hdot]
      have h2 : v j0 * t ≤ v j0 * ((r - d) / v j0) :=
        mul_le_mul_of_nonpos_left (le_max_right _ _) hj0.le
      have h3 : v j0 * ((r - d) / v j0) = r - d := mul_div_cancel₀ (r - d) hj0.ne
      linarith
    exact (iInf₂_le x hx).trans (EReal.coe_le_coe_iff.mpr hle_r)
  cases h : infVal using EReal.rec with
  | bot => exact h
  | top =>
    have h0 := hle_all 0; rw [h] at h0
    exact False.elim ((EReal.coe_lt_top 0).not_ge h0)
  | coe a =>
    have h1 := hle_all (a - 1); rw [h, EReal.coe_le_coe_iff] at h1
    linarith

private def lagrangianKernel (c0 : n → ℝ) (C : Matrix n q₀ ℝ)
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (lam : m → ℝ) (x : n → ℝ) (u : (q₀ → ℝ) × (m → q_c → ℝ)) : ℝ :=
  affineVec c0 C u.1 ⬝ᵥ x +
    ∑ i : m, lam i * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x - affineScalar (b0 i) (b i) (u.2 i))

private lemma lagrangianKernel_eq_dotProduct_add (c0 : n → ℝ) (C : Matrix n q₀ ℝ)
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (lam : m → ℝ) (x : n → ℝ) (u : (q₀ → ℝ) × (m → q_c → ℝ)) :
    lagrangianKernel c0 C a0 A b0 b lam x u =
      (affineVec c0 C u.1 + ∑ i : m, lam i • affineVec (a0 i) (A i) (u.2 i)) ⬝ᵥ x +
        dualBestObj b0 b (-lam) u.2 := by
  dsimp only [lagrangianKernel]
  rw [add_dotProduct, finset_sum_smul_dotProduct, dualBestObj_def]
  have hsum : ∑ i : m, lam i * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x -
        affineScalar (b0 i) (b i) (u.2 i)) =
      (∑ i : m, lam i * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x)) +
        ∑ i : m, affineScalar (b0 i) (b i) (u.2 i) * (-lam) i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.neg_apply]; ring
  rw [hsum, add_assoc]

private lemma iInf_robustLagrangian_eq_iSup_iInf (c0 : n → ℝ) (C : Matrix n q₀ ℝ)
    {U0 : Set (q₀ → ℝ)} (hU0_ne : U0.Nonempty) (hU0_comp : IsCompact U0) (hU0_conv : Convex ℝ U0)
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    {Ui : m → Set (q_c → ℝ)} (hUi_ne : ∀ i, (Ui i).Nonempty) (hUi_comp : ∀ i, IsCompact (Ui i))
    (hUi_conv : ∀ i, Convex ℝ (Ui i)) {lam : m → ℝ} (hlam : lam ∈ nonnegDomain m) :
    (⨅ x ∈ nonnegDomain n, (robustLagrangian c0 C U0 a0 A b0 b Ui x lam : EReal)) =
      ⨆ u ∈ U0 ×ˢ Set.univ.pi Ui, ⨅ x ∈ nonnegDomain n,
        (lagrangianKernel c0 C a0 A b0 b lam x u : EReal) := by
  let U : Set ((q₀ → ℝ) × (m → q_c → ℝ)) := U0 ×ˢ Set.univ.pi Ui
  have hU_ne : U.Nonempty := by
    choose u_wit hu_wit using hUi_ne
    obtain ⟨u0_wit, hu0_wit⟩ := hU0_ne
    exact ⟨(u0_wit, u_wit), hu0_wit, fun i _ ↦ hu_wit i⟩
  have hU_conv : Convex ℝ U := hU0_conv.prod (convex_pi fun i _ ↦ hUi_conv i)
  have hU_comp : IsCompact U := hU0_comp.prod (isCompact_univ_pi hUi_comp)
  let L := lagrangianKernel c0 C a0 A b0 b lam
  have hL_sup : ∀ x : n → ℝ,
      (robustLagrangian c0 C U0 a0 A b0 b Ui x lam : EReal) = ⨆ u ∈ U, (L x u : EReal) := by
    intro x
    obtain ⟨u0Star, hu0Star, hu0_eq⟩ := exists_worstCaseObj_eq hU0_ne hU0_comp x
    have hex_i : ∀ i : m, ∃ ui ∈ Ui i,
        affineVec (a0 i) (A i) ui ⬝ᵥ x - affineScalar (b0 i) (b i) ui =
          worstCaseConstraint (a0 i) (A i) (b0 i) (b i) (Ui i) x :=
      fun i ↦ exists_worstCaseConstraint_eq (hUi_ne i) (hUi_comp i) x
    choose uiStar huiStar hui_eq using hex_i
    apply le_antisymm
    · have hmem : (u0Star, uiStar) ∈ U := ⟨hu0Star, fun i _ ↦ huiStar i⟩
      have hval : L x (u0Star, uiStar) = robustLagrangian c0 C U0 a0 A b0 b Ui x lam := by
        dsimp only [L, lagrangianKernel, robustLagrangian]
        rw [hu0_eq]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hui_eq i]
      rw [← hval]
      exact le_iSup₂_of_le (u0Star, uiStar) hmem le_rfl
    · refine iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_
      refine add_le_add (affineVec_dotProduct_le_worstCaseObj c0 C hU0_comp x hu.1) ?_
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (constraintGap_le_worstCaseConstraint (hUi_comp i) x (hu.2 i (Set.mem_univ i))) (hlam i)
  have hcont_x : ∀ u ∈ U, ContinuousOn (fun x ↦ L x u) (nonnegDomain n) := fun u _ ↦ by
    refine ((continuous_affineVec_dotProduct_right c0 C u.1).add ?_).continuousOn
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      ((continuous_affineVec_dotProduct_right (a0 i) (A i) (u.2 i)).sub continuous_const)
  have hconv_x : ∀ u ∈ U, ConvexOn ℝ (nonnegDomain n) (fun x ↦ L x u) := fun u _ ↦ by
    refine ⟨convex_nonnegDomain n, fun x _ y _ p q _ _ hpq ↦ ?_⟩
    have hlin : L (p • x + q • y) u = p * L x u + q * L y u := by
      dsimp only [L, lagrangianKernel]
      have hdot_c : affineVec c0 C u.1 ⬝ᵥ (p • x + q • y) =
          p * (affineVec c0 C u.1 ⬝ᵥ x) + q * (affineVec c0 C u.1 ⬝ᵥ y) := by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hsum :
          ∑ i : m, lam i * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ (p • x + q • y) -
              affineScalar (b0 i) (b i) (u.2 i)) =
          p * (∑ i : m, lam i * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x -
              affineScalar (b0 i) (b i) (u.2 i))) +
          q * (∑ i : m, lam i * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ y -
              affineScalar (b0 i) (b i) (u.2 i))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdot_i : affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ (p • x + q • y) =
            p * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x) +
              q * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ y) := by
          simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have h1 : (p + q) * affineScalar (b0 i) (b i) (u.2 i) =
            affineScalar (b0 i) (b i) (u.2 i) := by rw [hpq, one_mul]
        rw [hdot_i]
        calc
          lam i * (p * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x) +
              q * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ y) -
              affineScalar (b0 i) (b i) (u.2 i))
              = lam i * (p * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x) +
                  q * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ y) -
                  (p + q) * affineScalar (b0 i) (b i) (u.2 i)) := by rw [h1]
          _ = p * (lam i * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x -
                affineScalar (b0 i) (b i) (u.2 i))) +
              q * (lam i * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ y -
                affineScalar (b0 i) (b i) (u.2 i))) := by ring
      rw [hdot_c, hsum]; ring
    exact hlin.le
  have hcont_u : ∀ x ∈ nonnegDomain n, ContinuousOn (fun u ↦ L x u) U := fun x _ ↦ by
    refine (((continuous_affineVec_dotProduct c0 C x).comp continuous_fst).add ?_).continuousOn
    refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_
    exact (continuous_constraintGap (a0 i) (A i) (b0 i) (b i) x).comp
      ((continuous_apply i).comp continuous_snd)
  have hconc_u : ∀ x ∈ nonnegDomain n, ConcaveOn ℝ U (fun u ↦ L x u) := fun x _ ↦ by
    refine ⟨hU_conv, fun u _ v _ p q _ _ hpq ↦ ?_⟩
    have haff_c : affineVec c0 C (p • u.1 + q • v.1) ⬝ᵥ x =
        p * (affineVec c0 C u.1 ⬝ᵥ x) + q * (affineVec c0 C v.1 ⬝ᵥ x) := by
      rw [affineVec_dotProduct, affineVec_dotProduct, affineVec_dotProduct,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : (p + q) * (c0 ⬝ᵥ x) = c0 ⬝ᵥ x := by rw [hpq, one_mul]
      linarith
    have haff_a : ∀ (i : m), affineVec (a0 i) (A i) (p • u.2 i + q • v.2 i) ⬝ᵥ x =
        p * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x) +
          q * (affineVec (a0 i) (A i) (v.2 i) ⬝ᵥ x) := fun i ↦ by
      rw [affineVec_dotProduct, affineVec_dotProduct, affineVec_dotProduct,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : (p + q) * (a0 i ⬝ᵥ x) = a0 i ⬝ᵥ x := by rw [hpq, one_mul]
      linarith
    have haff_b : ∀ (i : m), affineScalar (b0 i) (b i) (p • u.2 i + q • v.2 i) =
        p * affineScalar (b0 i) (b i) (u.2 i) + q * affineScalar (b0 i) (b i) (v.2 i) := fun i ↦ by
      simp only [affineScalar_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 : (p + q) * b0 i = b0 i := by rw [hpq, one_mul]
      linarith
    have hlin : L x (p • u + q • v) = p * L x u + q * L x v := by
      change affineVec c0 C (p • u.1 + q • v.1) ⬝ᵥ x +
          ∑ i : m, lam i * (affineVec (a0 i) (A i) (p • u.2 i + q • v.2 i) ⬝ᵥ x -
            affineScalar (b0 i) (b i) (p • u.2 i + q • v.2 i)) =
        p * L x u + q * L x v
      dsimp only [L, lagrangianKernel]
      have hsum :
          ∑ i : m, lam i * (affineVec (a0 i) (A i) (p • u.2 i + q • v.2 i) ⬝ᵥ x -
              affineScalar (b0 i) (b i) (p • u.2 i + q • v.2 i)) =
          p * (∑ i : m, lam i * (affineVec (a0 i) (A i) (u.2 i) ⬝ᵥ x -
              affineScalar (b0 i) (b i) (u.2 i))) +
          q * (∑ i : m, lam i * (affineVec (a0 i) (A i) (v.2 i) ⬝ᵥ x -
              affineScalar (b0 i) (b i) (v.2 i))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [haff_a i, haff_b i]; ring
      rw [haff_c, hsum]; ring
    exact hlin.ge
  calc
    (⨅ x ∈ nonnegDomain n, (robustLagrangian c0 C U0 a0 A b0 b Ui x lam : EReal))
        = ⨅ x ∈ nonnegDomain n, ⨆ u ∈ U, (L x u : EReal) := by simp_rw [hL_sup]
    _ = ⨆ u ∈ U, ⨅ x ∈ nonnegDomain n, (L x u : EReal) :=
          (Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
            hU_ne hU_conv hU_comp hcont_x hconv_x hcont_u hconc_u).symm

/-- **Primal worst equals dual best (sign-corrected)**: when the row-wise uncertainty sets `U0` and
`Ui i` are nonempty, compact, and convex, the Lagrangian dual of `(RC-s)` over `X₀ = ℝ^n_+` equals
the sign-corrected dual-best problem (with `-y ∈ ℝ^m_+`, i.e., `y ≤ 0`) in `EReal`. -/
theorem thm_primalWorstEqualsDualBest (c0 : n → ℝ) (C : Matrix n q₀ ℝ) {U0 : Set (q₀ → ℝ)}
    (hU0_ne : U0.Nonempty) (hU0_comp : IsCompact U0) (hU0_conv : Convex ℝ U0)
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    {Ui : m → Set (q_c → ℝ)} (hUi_ne : ∀ i, (Ui i).Nonempty) (hUi_comp : ∀ i, IsCompact (Ui i))
    (hUi_conv : ∀ i, Convex ℝ (Ui i)) :
    dualBestValEReal c0 C U0 a0 A b0 b Ui =
      robustLagrangianDualValEReal c0 C U0 a0 A b0 b Ui := by
  let U : Set ((q₀ → ℝ) × (m → q_c → ℝ)) := U0 ×ˢ Set.univ.pi Ui
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ ?_
    rcases hp with ⟨hy_nonpos, hu0, hui, hdual⟩
    let lam : m → ℝ := -p.1
    have hlam : lam ∈ nonnegDomain m := fun i ↦ neg_nonneg.mpr (hy_nonpos i)
    have huU : (p.2.1, p.2.2) ∈ U := ⟨hu0, fun i _ ↦ hui i⟩
    have hv : ∀ j : n, 0 ≤ (affineVec c0 C p.2.1 +
        ∑ i : m, lam i • affineVec (a0 i) (A i) (p.2.2 i)) j := fun j ↦ by
      have hj := hdual j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lam, Pi.neg_apply,
        neg_mul, Finset.sum_neg_distrib] at hj ⊢
      linarith
    have hinner : (⨅ x ∈ nonnegDomain n,
        (lagrangianKernel c0 C a0 A b0 b lam x (p.2.1, p.2.2) : EReal)) =
        (dualBestObj b0 b p.1 p.2.2 : EReal) := by
      have hrew : ∀ x : n → ℝ,
          lagrangianKernel c0 C a0 A b0 b lam x (p.2.1, p.2.2) =
            (affineVec c0 C p.2.1 +
              ∑ i : m, lam i • affineVec (a0 i) (A i) (p.2.2 i)) ⬝ᵥ x +
                dualBestObj b0 b p.1 p.2.2 := fun x ↦ by
        have hk := lagrangianKernel_eq_dotProduct_add c0 C a0 A b0 b lam x (p.2.1, p.2.2)
        rwa [show -lam = p.1 from neg_neg p.1] at hk
      simp_rw [hrew]
      exact iInf_nonnegDomain_dotProduct_add_eq_coe hv
    rw [robustLagrangianDualValEReal_def]
    refine le_iSup₂_of_le lam hlam ?_
    rw [iInf_robustLagrangian_eq_iSup_iInf c0 C hU0_ne hU0_comp hU0_conv a0 A b0 b
      hUi_ne hUi_comp hUi_conv hlam]
    exact le_iSup₂_of_le (p.2.1, p.2.2) huU hinner.ge
  · refine iSup₂_le fun lam hlam ↦ ?_
    rw [iInf_robustLagrangian_eq_iSup_iInf c0 C hU0_ne hU0_comp hU0_conv a0 A b0 b
      hUi_ne hUi_comp hUi_conv hlam]
    refine iSup₂_le fun u hu ↦ ?_
    let v : n → ℝ := affineVec c0 C u.1 + ∑ i : m, lam i • affineVec (a0 i) (A i) (u.2 i)
    have hrew : ∀ x : n → ℝ,
        lagrangianKernel c0 C a0 A b0 b lam x u =
          v ⬝ᵥ x + dualBestObj b0 b (-lam) u.2 :=
      fun x ↦ lagrangianKernel_eq_dotProduct_add c0 C a0 A b0 b lam x u
    simp_rw [hrew]
    by_cases hv : ∀ j : n, 0 ≤ v j
    · rw [iInf_nonnegDomain_dotProduct_add_eq_coe hv]
      have hfeas : IsDualBestFeasible c0 C U0 a0 A Ui (-lam) u.1 u.2 := by
        refine ⟨fun i ↦ neg_nonpos.mpr (hlam i), hu.1, fun i ↦ hu.2 i (Set.mem_univ i), fun j ↦ ?_⟩
        have hj := hv j
        simp only [v, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
          neg_mul, Finset.sum_neg_distrib] at hj ⊢
        linarith
      exact le_iSup₂_of_le (-lam, u.1, u.2) hfeas le_rfl
    · push Not at hv
      rw [iInf_nonnegDomain_dotProduct_add_eq_bot hv]
      exact bot_le

/-- **Optimal primal--dual pair characterization (sign-corrected)**: assuming compact `U0` and zero
duality gap between `(RC-s)` and the sign-corrected dual-best problem, `(x, (y, u0, u))` is an
optimal primal--dual pair if and only if `x ∈ ℝ^n_+`, `y ≤ 0`, `u0 ∈ U0`, `∀ i, u i ∈ Ui i`, and the
zero-duality-gap, primal-feasibility, and dual-feasibility inequalities hold. -/
theorem cor_characterizingRxB_pair {c0 : n → ℝ} {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)}
    (hU0_comp : IsCompact U0)
    {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ} {b : m → q_c → ℝ}
    {Ui : m → Set (q_c → ℝ)}
    (hstrong : dualBestValEReal c0 C U0 a0 A b0 b Ui =
      robustOptValEReal (nonnegDomain n) c0 C U0 a0 A b0 b Ui)
    {x : n → ℝ} {y : m → ℝ} {u0 : q₀ → ℝ} {u : m → q_c → ℝ} :
    (IsRobustOptimal (nonnegDomain n) c0 C U0 a0 A b0 b Ui x ∧
        IsDualBestOptimal c0 C U0 a0 A b0 b Ui y u0 u) ↔
      (x ∈ nonnegDomain n ∧ (∀ i, y i ≤ 0) ∧ u0 ∈ U0 ∧ (∀ i, u i ∈ Ui i) ∧
        worstCaseObj c0 C U0 x ≤ dualBestObj b0 b y u ∧
        (∀ i, ∀ ui ∈ Ui i, affineVec (a0 i) (A i) ui ⬝ᵥ x ≤ affineScalar (b0 i) (b i) ui) ∧
        (∑ i : m, y i • affineVec (a0 i) (A i) (u i)) ≤ affineVec c0 C u0) := by
  refine ⟨fun ⟨hP_opt, hD_opt⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hU0_ne : U0.Nonempty := ⟨u0, hD_opt.1.2.1⟩
    have hP_val := robustOptValEReal_eq_coe_of_isRobustOptimal hU0_ne hU0_comp hP_opt
    have hD_val := dualBestValEReal_eq_coe_of_isDualBestOptimal hD_opt
    have heq : dualBestObj b0 b y u = worstCaseObj c0 C U0 x := by
      apply EReal.coe_eq_coe_iff.mp
      rw [← hD_val, ← hP_val, hstrong]
    exact ⟨hP_opt.1.1, hD_opt.1.1, hD_opt.1.2.1, hD_opt.1.2.2.1, heq.ge, hP_opt.1.2,
      hD_opt.1.2.2.2⟩
  · rcases h with ⟨hx_nn, hy_np, hu0, hu_mem, hgap, hP_con, hD_con⟩
    have hP_feas : IsRobustFeasible (nonnegDomain n) a0 A b0 b Ui x := ⟨hx_nn, hP_con⟩
    have hD_feas : IsDualBestFeasible c0 C U0 a0 A Ui y u0 u := ⟨hy_np, hu0, hu_mem, hD_con⟩
    refine ⟨⟨hP_feas, fun x' hx' ↦ ?_⟩, ⟨hD_feas, fun y' u0' u' hD' ↦ ?_⟩⟩
    · exact hgap.trans (dualBestObj_le_worstCaseObj_of_feasible hU0_comp hx' hD_feas)
    · exact (dualBestObj_le_worstCaseObj_of_feasible hU0_comp hP_feas hD').trans hgap

/-- **Characterization of `R^s_{opt}` (sign-corrected)**: assuming compact `U0`, strong duality
between `(RC-s)` and the sign-corrected dual-best problem, and dual attainment, `x ∈ R^s_{opt}` iff
`x ∈ ℝ^n_+` and there exist `y ≤ 0`, `u0 ∈ U0`, and `u_i ∈ Ui i` satisfying zero duality gap,
primal feasibility, and dual feasibility. -/
theorem cor_characterizingRxB {c0 : n → ℝ} {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)}
    (hU0_comp : IsCompact U0)
    {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {b0 : m → ℝ} {b : m → q_c → ℝ}
    {Ui : m → Set (q_c → ℝ)}
    (hstrong : dualBestValEReal c0 C U0 a0 A b0 b Ui =
      robustOptValEReal (nonnegDomain n) c0 C U0 a0 A b0 b Ui)
    (hD_att : ∃ yStar u0Star uStar, IsDualBestOptimal c0 C U0 a0 A b0 b Ui yStar u0Star uStar)
    {x : n → ℝ} :
    x ∈ robustOptSet (nonnegDomain n) c0 C U0 a0 A b0 b Ui ↔
      x ∈ nonnegDomain n ∧
        ∃ y u0 u, (∀ i, y i ≤ 0) ∧ u0 ∈ U0 ∧ (∀ i, u i ∈ Ui i) ∧
          worstCaseObj c0 C U0 x ≤ dualBestObj b0 b y u ∧
          (∀ i, ∀ ui ∈ Ui i, affineVec (a0 i) (A i) ui ⬝ᵥ x ≤ affineScalar (b0 i) (b i) ui) ∧
          (∑ i : m, y i • affineVec (a0 i) (A i) (u i)) ≤ affineVec c0 C u0 := by
  refine ⟨fun hx_opt ↦ ?_, fun ⟨hx_nn, y, u0, u, hy_np, hu0, hu_mem, hgap, hP_con, hD_con⟩ ↦ ?_⟩
  · obtain ⟨yStar, u0Star, uStar, hD_opt⟩ := hD_att
    have hpair := (cor_characterizingRxB_pair hU0_comp hstrong).mp ⟨hx_opt, hD_opt⟩
    exact ⟨hpair.1, yStar, u0Star, uStar, hpair.2⟩
  · exact ((cor_characterizingRxB_pair hU0_comp hstrong).mpr
      ⟨hx_nn, hy_np, hu0, hu_mem, hgap, hP_con, hD_con⟩).1

end DualBestDuality

/-! ### Section 2.3: Finite reformulations for mixed-integer problems -/

section FiniteReformulations

variable {n n₁ n₂ m q₀ q_c σ : Type*} [Fintype n] [Fintype n₁] [Fintype n₂] [Fintype q₀]
  [Fintype q_c]

/-- **Big-$M$ finite reformulation of `(UPP)` over a general domain `X₀`**: for a finite regime set
`σ`, if `(RC-s)` is bounded below and `M j ≥ φ_max - φ_j` for all `j : σ` (where `φ_j` is the
optimal value of `(RC-j)` and `φ_max = sSup (Set.range φ)`), then `(x, s)` is feasible for `(UPP)`
iff `x` is robustly feasible under regime `s` and
`worstCaseObj c0 C (U0 s) x ≤ φ_j + (1 - r^s_j) * M_j` for all `j : σ`. -/
theorem thm_binrayRef1 [Finite σ] [DecidableEq σ]
    (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : σ → Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : σ → m → Set (q_c → ℝ)) (M : σ → ℝ) (x : n → ℝ) (s : σ)
    (hbdd : BddBelow (worstCaseObj c0 C (U0 s) '' {x' | IsRobustFeasible X₀ a0 A b0 b (Ui s) x'}))
    (hM : ∀ j : σ,
      sSup (Set.range fun k : σ ↦ robustOptVal X₀ c0 C (U0 k) a0 A b0 b (Ui k)) -
        robustOptVal X₀ c0 C (U0 j) a0 A b0 b (Ui j) ≤ M j) :
    IsUPPFeasible X₀ c0 C U0 a0 A b0 b Ui x s ↔
      (∀ j : σ, worstCaseObj c0 C (U0 s) x ≤
          robustOptVal X₀ c0 C (U0 j) a0 A b0 b (Ui j) + (1 - regimeIndicator s j) * M j) ∧
        IsRobustFeasible X₀ a0 A b0 b (Ui s) x := by
  let φ : σ → ℝ := fun k ↦ robustOptVal X₀ c0 C (U0 k) a0 A b0 b (Ui k)
  let φMax : ℝ := sSup (Set.range φ)
  have hφ_le : φ s ≤ φMax := le_csSup (Set.finite_range φ).bddAbove ⟨s, rfl⟩
  refine ⟨fun hopt ↦ ⟨fun j ↦ ?_, hopt.1⟩, fun ⟨hbigM, hfeas⟩ ↦ ?_⟩
  · have hval : worstCaseObj c0 C (U0 s) x = φ s :=
      worstCaseObj_eq_robustOptVal_of_isRobustOptimal hopt
    by_cases hsj : s = j
    · subst hsj; simp [hval, φ]
    · simp only [regimeIndicator_of_ne hsj, sub_zero, one_mul]
      have hMj := hM j
      dsimp only [φ, φMax] at hφ_le hval ⊢
      linarith
  · have hs := hbigM s
    simp only [regimeIndicator_self, sub_self, zero_mul, add_zero] at hs
    exact (isRobustOptimal_iff_feasible_and_le_robustOptVal hbdd).mpr ⟨hfeas, hs⟩

/-- Specialization of `thm_binrayRef1` to `unrestrictedMixedBinaryDomain n₁ n₂`. -/
theorem thm_binrayRef1_unrestrictedMixedBinary [Finite σ] [DecidableEq σ]
    (c0 : n₁ ⊕ n₂ → ℝ) (C : Matrix (n₁ ⊕ n₂) q₀ ℝ) (U0 : σ → Set (q₀ → ℝ))
    (a0 : m → n₁ ⊕ n₂ → ℝ) (A : m → Matrix (n₁ ⊕ n₂) q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : σ → m → Set (q_c → ℝ)) (M : σ → ℝ) (x : n₁ ⊕ n₂ → ℝ) (s : σ)
    (hbdd : BddBelow (worstCaseObj c0 C (U0 s) ''
      {x' | IsRobustFeasible (unrestrictedMixedBinaryDomain n₁ n₂) a0 A b0 b (Ui s) x'}))
    (hM : ∀ j : σ,
      sSup (Set.range fun k : σ ↦
          robustOptVal (unrestrictedMixedBinaryDomain n₁ n₂) c0 C (U0 k) a0 A b0 b (Ui k)) -
        robustOptVal (unrestrictedMixedBinaryDomain n₁ n₂) c0 C (U0 j) a0 A b0 b (Ui j) ≤ M j) :
    IsUPPFeasible (unrestrictedMixedBinaryDomain n₁ n₂) c0 C U0 a0 A b0 b Ui x s ↔
      (∀ j : σ, worstCaseObj c0 C (U0 s) x ≤
          robustOptVal (unrestrictedMixedBinaryDomain n₁ n₂) c0 C (U0 j) a0 A b0 b (Ui j) +
            (1 - regimeIndicator s j) * M j) ∧
        IsRobustFeasible (unrestrictedMixedBinaryDomain n₁ n₂) a0 A b0 b (Ui s) x :=
  thm_binrayRef1 _ c0 C U0 a0 A b0 b Ui M x s hbdd hM

/-- Specialization of `thm_binrayRef1` to `mixedBinaryDomain n₁ n₂`. -/
theorem thm_binrayRef1_mixedBinary [Finite σ] [DecidableEq σ]
    (c0 : n₁ ⊕ n₂ → ℝ) (C : Matrix (n₁ ⊕ n₂) q₀ ℝ) (U0 : σ → Set (q₀ → ℝ))
    (a0 : m → n₁ ⊕ n₂ → ℝ) (A : m → Matrix (n₁ ⊕ n₂) q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : σ → m → Set (q_c → ℝ)) (M : σ → ℝ) (x : n₁ ⊕ n₂ → ℝ) (s : σ)
    (hbdd : BddBelow (worstCaseObj c0 C (U0 s) ''
      {x' | IsRobustFeasible (mixedBinaryDomain n₁ n₂) a0 A b0 b (Ui s) x'}))
    (hM : ∀ j : σ,
      sSup (Set.range fun k : σ ↦
          robustOptVal (mixedBinaryDomain n₁ n₂) c0 C (U0 k) a0 A b0 b (Ui k)) -
        robustOptVal (mixedBinaryDomain n₁ n₂) c0 C (U0 j) a0 A b0 b (Ui j) ≤ M j) :
    IsUPPFeasible (mixedBinaryDomain n₁ n₂) c0 C U0 a0 A b0 b Ui x s ↔
      (∀ j : σ, worstCaseObj c0 C (U0 s) x ≤
          robustOptVal (mixedBinaryDomain n₁ n₂) c0 C (U0 j) a0 A b0 b (Ui j) +
            (1 - regimeIndicator s j) * M j) ∧
        IsRobustFeasible (mixedBinaryDomain n₁ n₂) a0 A b0 b (Ui s) x :=
  thm_binrayRef1 _ c0 C U0 a0 A b0 b Ui M x s hbdd hM

/-- **Big-$M$-free finite reformulation of `(UPP)` over a general domain `X₀`**: when constraint
uncertainty sets `Ui` do not depend on `s` and `z j ∈ R^j_{opt}` is a chosen robustly optimal
solution for each regime `j : σ`, `(x, s)` is feasible for `(UPP)` iff `x` is robustly feasible and
`worstCaseObj c0 C (U0 s) x ≤ worstCaseObj c0 C (U0 s) (z j)` for every `j : σ`. -/
theorem thm_binrayRef2 (X₀ : Set (n → ℝ)) (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : σ → Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (b0 : m → ℝ) (b : m → q_c → ℝ)
    (Ui : m → Set (q_c → ℝ)) (z : σ → n → ℝ)
    (hz : ∀ j : σ, z j ∈ robustOptSet X₀ c0 C (U0 j) a0 A b0 b Ui) (x : n → ℝ) (s : σ) :
    IsUPPFeasible X₀ c0 C U0 a0 A b0 b (fun _ ↦ Ui) x s ↔
      (∀ j : σ, worstCaseObj c0 C (U0 s) x ≤ worstCaseObj c0 C (U0 s) (z j)) ∧
        IsRobustFeasible X₀ a0 A b0 b Ui x :=
  ⟨fun hopt ↦ ⟨fun j ↦ hopt.2 (z j) (hz j).1, hopt.1⟩,
    fun ⟨hle, hfeas⟩ ↦ ⟨hfeas, fun x' hx' ↦ (hle s).trans ((hz s).2 x' hx')⟩⟩

/-- Specialization of `thm_binrayRef2` to `mixedBinaryDomain n₁ n₂`. -/
theorem thm_binrayRef2_mixedBinary (c0 : n₁ ⊕ n₂ → ℝ) (C : Matrix (n₁ ⊕ n₂) q₀ ℝ)
    (U0 : σ → Set (q₀ → ℝ)) (a0 : m → n₁ ⊕ n₂ → ℝ) (A : m → Matrix (n₁ ⊕ n₂) q_c ℝ)
    (b0 : m → ℝ) (b : m → q_c → ℝ) (Ui : m → Set (q_c → ℝ)) (z : σ → n₁ ⊕ n₂ → ℝ)
    (hz : ∀ j : σ, z j ∈ robustOptSet (mixedBinaryDomain n₁ n₂) c0 C (U0 j) a0 A b0 b Ui)
    (x : n₁ ⊕ n₂ → ℝ) (s : σ) :
    IsUPPFeasible (mixedBinaryDomain n₁ n₂) c0 C U0 a0 A b0 b (fun _ ↦ Ui) x s ↔
      (∀ j : σ, worstCaseObj c0 C (U0 s) x ≤ worstCaseObj c0 C (U0 s) (z j)) ∧
        IsRobustFeasible (mixedBinaryDomain n₁ n₂) a0 A b0 b Ui x :=
  thm_binrayRef2 _ c0 C U0 a0 A b0 b Ui z hz x s

end FiniteReformulations

/-! ### Source discrepancy counterexamples and intended-domain non-vacuity witnesses -/

section ErrataAndWitnesses

/-- Literal (uncorrected) dual-best feasibility predicate with `y ∈ ℝ^m_+` (`∀ i, 0 ≤ y i`), used
to document the sign discrepancy in the dual-best formulation. -/
def IsDualBestFeasibleNonnegY {n m q₀ q_c : Type*} [Fintype m] [Fintype q₀] [Fintype q_c]
    (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (Ui : m → Set (q_c → ℝ))
    (y : m → ℝ) (u0 : q₀ → ℝ) (u : m → q_c → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ u0 ∈ U0 ∧ (∀ i, u i ∈ Ui i) ∧
    (∑ i : m, y i • affineVec (a0 i) (A i) (u i)) ≤ affineVec c0 C u0

lemma isDualBestFeasibleNonnegY_def {n m q₀ q_c : Type*} [Fintype m] [Fintype q₀] [Fintype q_c]
    (c0 : n → ℝ) (C : Matrix n q₀ ℝ) (U0 : Set (q₀ → ℝ))
    (a0 : m → n → ℝ) (A : m → Matrix n q_c ℝ) (Ui : m → Set (q_c → ℝ))
    (y : m → ℝ) (u0 : q₀ → ℝ) (u : m → q_c → ℝ) :
    IsDualBestFeasibleNonnegY c0 C U0 a0 A Ui y u0 u =
      ((∀ i, 0 ≤ y i) ∧ u0 ∈ U0 ∧ (∀ i, u i ∈ Ui i) ∧
        (∑ i : m, y i • affineVec (a0 i) (A i) (u i)) ≤ affineVec c0 C u0) := rfl

@[simp, grind =] lemma isDualBestFeasibleNonnegY_iff {n m q₀ q_c : Type*} [Fintype m] [Fintype q₀]
    [Fintype q_c] {c0 : n → ℝ} {C : Matrix n q₀ ℝ} {U0 : Set (q₀ → ℝ)}
    {a0 : m → n → ℝ} {A : m → Matrix n q_c ℝ} {Ui : m → Set (q_c → ℝ)}
    {y : m → ℝ} {u0 : q₀ → ℝ} {u : m → q_c → ℝ} :
    IsDualBestFeasibleNonnegY c0 C U0 a0 A Ui y u0 u ↔
      (∀ i, 0 ≤ y i) ∧ u0 ∈ U0 ∧ (∀ i, u i ∈ Ui i) ∧
        (∑ i : m, y i • affineVec (a0 i) (A i) (u i)) ≤ affineVec c0 C u0 := .rfl

/-- **Counterexample to literal `y ≥ 0` in the dual-best problem**: on the deterministic
$1 \times 1$ LP $\inf_{x \ge 0} \{x : 0 \cdot x \le 1\}$ with nonempty compact convex singleton
uncertainty sets `{0}`, the primal optimal value, Lagrangian dual value, and sign-corrected
dual-best value all equal `0`, whereas with `y ≥ 0` the dual-best objective exceeds every real
bound `M`. -/
theorem counterexample_dualBest_nonneg_y_unbounded :
    let c0 : Fin 1 → ℝ := fun _ ↦ 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let U0 : Set (Fin 1 → ℝ) := {0}
    let a0 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let b0 : Fin 1 → ℝ := fun _ ↦ 1
    let b : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let Ui : Fin 1 → Set (Fin 1 → ℝ) := fun _ ↦ {0}
    robustOptValEReal (nonnegDomain (Fin 1)) c0 C U0 a0 A b0 b Ui = (0 : EReal) ∧
      robustLagrangianDualValEReal c0 C U0 a0 A b0 b Ui = (0 : EReal) ∧
      dualBestValEReal c0 C U0 a0 A b0 b Ui = (0 : EReal) ∧
      (∀ M : ℝ, ∃ y, IsDualBestFeasibleNonnegY c0 C U0 a0 A Ui y 0 (fun _ ↦ 0) ∧
        M < dualBestObj b0 b y (fun _ ↦ 0)) := by
  intro c0 C U0 a0 A b0 b Ui
  have hwco : ∀ x : Fin 1 → ℝ, worstCaseObj c0 C U0 x = x 0 :=
    fun x ↦ by simp [worstCaseObj_def, U0, c0, C, dotProduct]
  have hP_opt : IsRobustOptimal (nonnegDomain (Fin 1)) c0 C U0 a0 A b0 b Ui 0 :=
    ⟨⟨zero_mem_nonnegDomain _, fun _ _ _ ↦ by simp [affineVec_def, a0, A, b0, b]⟩,
      fun x' hx' ↦ by simpa only [hwco, Pi.zero_apply] using hx'.1 0⟩
  have hP_val : robustOptValEReal (nonnegDomain (Fin 1)) c0 C U0 a0 A b0 b Ui = (0 : EReal) := by
    rw [robustOptValEReal_eq_coe_of_isRobustOptimal (Set.singleton_nonempty 0)
      isCompact_singleton hP_opt, hwco]; rfl
  have hD_opt : IsDualBestOptimal c0 C U0 a0 A b0 b Ui 0 0 (fun _ ↦ 0) :=
    ⟨⟨fun _ ↦ le_rfl, rfl, fun _ ↦ rfl, fun _ ↦ by simp [affineVec_def, c0, C]⟩,
      fun y' _ _ hD' ↦ by simpa [b0, b] using hD'.1 0⟩
  have hD_val : dualBestValEReal c0 C U0 a0 A b0 b Ui = (0 : EReal) := by
    rw [dualBestValEReal_eq_coe_of_isDualBestOptimal hD_opt]; simp
  have hLag_val : robustLagrangianDualValEReal c0 C U0 a0 A b0 b Ui = (0 : EReal) := by
    rw [← thm_primalWorstEqualsDualBest c0 C (Set.singleton_nonempty 0) isCompact_singleton
      (convex_singleton 0) a0 A b0 b (fun _ ↦ Set.singleton_nonempty 0)
      (fun _ ↦ isCompact_singleton) (fun _ ↦ convex_singleton 0), hD_val]
  refine ⟨hP_val, hLag_val, hD_val, fun M ↦ ⟨fun _ ↦ max 0 (M + 1),
    ⟨fun _ ↦ le_max_left _ _, rfl, fun _ ↦ rfl, fun _ ↦ by simp [affineVec_def, a0, A, c0, C]⟩,
    by simp only [dualBestObj_apply, affineScalar_apply, b0, b, dotProduct_zero, add_zero, one_mul,
      Fin.sum_univ_one]; linarith [le_max_right (0 : ℝ) (M + 1)]⟩⟩

/-- **Counterexample to literal `y ≥ 0` in the `R^s_{opt}` characterization**: on
$\inf_{x \ge 0} \{x : 0 \cdot x \le 1\}$, the non-optimal point `x = 1/2` paired with `y = 1 ≥ 0`
satisfies zero duality gap (`1/2 ≤ 1`), primal feasibility, and dual feasibility with `y ≥ 0`, yet
`x ∉ R_{opt}`. -/
theorem counterexample_cor_characterizingRxB_nonneg_y :
    let c0 : Fin 1 → ℝ := fun _ ↦ 1; let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let U0 : Set (Fin 1 → ℝ) := {0}; let a0 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0; let b0 : Fin 1 → ℝ := fun _ ↦ 1
    let b : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0; let Ui : Fin 1 → Set (Fin 1 → ℝ) := fun _ ↦ {0}
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 2; let y : Fin 1 → ℝ := fun _ ↦ 1
    x ∈ nonnegDomain (Fin 1) ∧
      IsDualBestFeasibleNonnegY c0 C U0 a0 A Ui y 0 (fun _ ↦ 0) ∧
      worstCaseObj c0 C U0 x ≤ dualBestObj b0 b y (fun _ ↦ 0) ∧
      IsRobustFeasible (nonnegDomain (Fin 1)) a0 A b0 b Ui x ∧
      ¬ IsRobustOptimal (nonnegDomain (Fin 1)) c0 C U0 a0 A b0 b Ui x := by
  intro c0 C U0 a0 A b0 b Ui x y
  have hwco : ∀ z : Fin 1 → ℝ, worstCaseObj c0 C U0 z = z 0 :=
    fun z ↦ by simp [worstCaseObj_def, U0, c0, C, dotProduct]
  refine ⟨fun _ ↦ by norm_num [x],
    ⟨fun _ ↦ zero_le_one, rfl, fun _ ↦ rfl, fun _ ↦ by simp [affineVec_def, a0, A, c0, C]⟩,
    by rw [hwco]; simp [x, y, b0, b]; norm_num,
    ⟨fun _ ↦ by norm_num [x], fun _ _ _ ↦ by simp [affineVec_def, a0, A, b0, b]⟩, fun hopt ↦ ?_⟩
  have hle := hopt.2 0 ⟨zero_mem_nonnegDomain _, fun _ _ _ ↦ by simp [affineVec_def, a0, A, b0, b]⟩
  rw [hwco, hwco] at hle; norm_num [x] at hle

/-- **Conic unit-slice uncertainty witness**: on `ProperCone.secondOrderCone (EuclideanSpace ℝ q)`,
`conicUncertaintySet` is nonempty, convex, compact (via `HasTrivialZeroSlice`), and satisfies exact
conic support-function duality (`forall_mem_conicUncertaintySet_dotProduct_le_iff`). -/
theorem soc_conicUncertaintySet_witness {q : Type*} [Fintype q] (d : q → ℝ) (ρ : ℝ) :
    (conicUncertaintySet (ProperCone.secondOrderCone (EuclideanSpace ℝ q))).Nonempty ∧
      Convex ℝ (conicUncertaintySet (ProperCone.secondOrderCone (EuclideanSpace ℝ q))) ∧
      IsCompact (conicUncertaintySet (ProperCone.secondOrderCone (EuclideanSpace ℝ q))) ∧
      ((∀ u ∈ conicUncertaintySet (ProperCone.secondOrderCone (EuclideanSpace ℝ q)), d ⬝ᵥ u ≤ ρ) ↔
        ∀ z ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ q),
          0 ≤ ρ * z.fst - z.snd.ofLp ⬝ᵥ d) := by
  have hne : (conicUncertaintySet (ProperCone.secondOrderCone (EuclideanSpace ℝ q))).Nonempty :=
    ⟨0, by rw [mem_conicUncertaintySet_iff, ProperCone.mem_secondOrderCone_iff]; simp⟩
  have hzero : (ProperCone.secondOrderCone (EuclideanSpace ℝ q)).HasTrivialZeroSlice :=
    ProperCone.hasTrivialZeroSlice_secondOrderCone (EuclideanSpace ℝ q)
  have hsal : (ProperCone.secondOrderCone (EuclideanSpace ℝ q)).IsSalient :=
    ProperCone.isSalient_secondOrderCone
  exact ⟨hne, convex_conicUncertaintySet (ProperCone.secondOrderCone (EuclideanSpace ℝ q)),
    (isCompact_conicUncertaintySet_iff_hasTrivialZeroSlice hne).mpr hzero,
    forall_mem_conicUncertaintySet_dotProduct_le_iff hsal hzero hne⟩

/-- **Intended-domain multi-regime non-vacuity witness (`Fin 2` variables, `Fin 2` regimes)**:
constructs a two-variable, two-regime endogenously uncertain robust LP with non-singleton box
uncertainty sets (`U0 0 = [0, 0] × [0, 1]`, `U0 1 = [0, 2] × [0, 1]`, `Ui _ = [0, 1]`), verifying
simultaneously all hypotheses and conclusions of `thm_primalWorstEqualsDualBest`,
`cor_characterizingRxB`, `thm_binrayRef1`, and `thm_binrayRef2`. -/
theorem fin2_endogenous_model_witness :
    let c0 : Fin 2 → ℝ := ![2, 2]; let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U0 : Fin 2 → Set (Fin 2 → ℝ) := ![Set.Icc 0 ![0, 1], Set.Icc 0 ![2, 1]]
    let a0 : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-1, -1]
    let A : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
    let b0 : Fin 1 → ℝ := fun _ ↦ -1; let b : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![-1]
    let Ui : Fin 1 → Set (Fin 1 → ℝ) := fun _ ↦ Set.Icc 0 (fun _ ↦ 1)
    let x0 : Fin 2 → ℝ := ![2, 0]; let x1 : Fin 2 → ℝ := ![0, 2]
    let z : Fin 2 → Fin 2 → ℝ := ![x0, x1]; let M : Fin 2 → ℝ := ![2, 0]
    (∀ s, (U0 s).Nonempty ∧ IsCompact (U0 s) ∧ Convex ℝ (U0 s)) ∧
    (∀ i, (Ui i).Nonempty ∧ IsCompact (Ui i) ∧ Convex ℝ (Ui i)) ∧
    dualBestValEReal c0 C (U0 0) a0 A b0 b Ui =
      robustLagrangianDualValEReal c0 C (U0 0) a0 A b0 b Ui ∧
    dualBestValEReal c0 C (U0 0) a0 A b0 b Ui =
      robustOptValEReal (nonnegDomain (Fin 2)) c0 C (U0 0) a0 A b0 b Ui ∧
    IsRobustOptimal (nonnegDomain (Fin 2)) c0 C (U0 0) a0 A b0 b Ui x0 ∧
    IsDualBestOptimal c0 C (U0 0) a0 A b0 b Ui ![-2] ![0, 1] (fun _ ↦ ![1]) ∧
    (∀ j : Fin 2,
      sSup (Set.range fun k : Fin 2 ↦
          robustOptVal (nonnegDomain (Fin 2)) c0 C (U0 k) a0 A b0 b Ui) -
        robustOptVal (nonnegDomain (Fin 2)) c0 C (U0 j) a0 A b0 b Ui ≤ M j) ∧
    IsUPPFeasible (nonnegDomain (Fin 2)) c0 C U0 a0 A b0 b (fun _ ↦ Ui) x0 0 ∧
    (∀ j : Fin 2, z j ∈ robustOptSet (nonnegDomain (Fin 2)) c0 C (U0 j) a0 A b0 b Ui) ∧
    IsUPPFeasible (nonnegDomain (Fin 2)) c0 C U0 a0 A b0 b (fun _ ↦ Ui) x1 1 := by
  intro c0 C U0 a0 A b0 b Ui x0 x1 z M
  have hU0_props : ∀ s : Fin 2, (U0 s).Nonempty ∧ IsCompact (U0 s) ∧ Convex ℝ (U0 s) := fun s ↦ by
    fin_cases s <;>
      exact ⟨⟨0, le_rfl, fun j ↦ by fin_cases j <;> norm_num⟩, isCompact_Icc, convex_Icc _ _⟩
  have hUi_props : ∀ i : Fin 1, (Ui i).Nonempty ∧ IsCompact (Ui i) ∧ Convex ℝ (Ui i) := fun _ ↦
    ⟨⟨0, le_rfl, fun _ ↦ zero_le_one⟩, isCompact_Icc, convex_Icc _ _⟩
  have hfeas_iff : ∀ x : Fin 2 → ℝ,
      IsRobustFeasible (nonnegDomain (Fin 2)) a0 A b0 b Ui x ↔
        (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 2 ≤ x 0 + x 1) := fun x ↦ by
    refine ⟨fun ⟨hx_nn, hx_con⟩ ↦ ⟨hx_nn 0, hx_nn 1, ?_⟩,
      fun ⟨hx0, hx1, hsum⟩ ↦ ⟨fun j ↦ by fin_cases j <;> assumption, fun _ u hu ↦ ?_⟩⟩
    · have h1 := hx_con 0 (fun _ ↦ 1) ⟨fun _ ↦ zero_le_one, le_rfl⟩
      simp only [affineVec_def, affineScalar_def, a0, A, b0, b, Matrix.zero_mulVec, add_zero,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      linarith
    · have hu1 : u 0 ≤ 1 := hu.2 0
      simp only [affineVec_def, affineScalar_def, a0, A, b0, b, Matrix.zero_mulVec, add_zero,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  have hwco0 : ∀ x : Fin 2 → ℝ, x ∈ nonnegDomain (Fin 2) →
      worstCaseObj c0 C (U0 0) x = 2 * x 0 + 3 * x 1 := fun x hx ↦ by
    apply le_antisymm
    · refine (worstCaseObj_le_iff (hU0_props 0).1 (hU0_props 0).2.1).mpr fun u hu ↦ ?_
      have hu0 : u 0 ≤ 0 := hu.2 0; have hu1 : u 1 ≤ 1 := hu.2 1
      simp only [affineVec_def, c0, C, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hx 0, hx 1]
    · have hmem : (![0, 1] : Fin 2 → ℝ) ∈ U0 0 := ⟨fun j ↦ by fin_cases j <;> norm_num, le_rfl⟩
      have hle := affineVec_dotProduct_le_worstCaseObj c0 C (hU0_props 0).2.1 x hmem
      simp only [affineVec_def, c0, C, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
      linarith
  have hwco1 : ∀ x : Fin 2 → ℝ, x ∈ nonnegDomain (Fin 2) →
      worstCaseObj c0 C (U0 1) x = 4 * x 0 + 3 * x 1 := fun x hx ↦ by
    apply le_antisymm
    · refine (worstCaseObj_le_iff (hU0_props 1).1 (hU0_props 1).2.1).mpr fun u hu ↦ ?_
      have hu0 : u 0 ≤ 2 := hu.2 0; have hu1 : u 1 ≤ 1 := hu.2 1
      simp only [affineVec_def, c0, C, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hx 0, hx 1]
    · have hmem : (![2, 1] : Fin 2 → ℝ) ∈ U0 1 := ⟨fun j ↦ by fin_cases j <;> norm_num, le_rfl⟩
      have hle := affineVec_dotProduct_le_worstCaseObj c0 C (hU0_props 1).2.1 x hmem
      simp only [affineVec_def, c0, C, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
        Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
      linarith
  have hx0_opt : IsRobustOptimal (nonnegDomain (Fin 2)) c0 C (U0 0) a0 A b0 b Ui x0 := by
    have hx0_feas : IsRobustFeasible (nonnegDomain (Fin 2)) a0 A b0 b Ui x0 :=
      (hfeas_iff x0).mpr ⟨by norm_num [x0], by norm_num [x0], by norm_num [x0]⟩
    refine ⟨hx0_feas, fun x' hx' ↦ ?_⟩
    rw [hwco0 x0 hx0_feas.1, hwco0 x' hx'.1]
    obtain ⟨_, _, hsum'⟩ := (hfeas_iff x').mp hx'
    simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hx'.1 1]
  have hx1_opt : IsRobustOptimal (nonnegDomain (Fin 2)) c0 C (U0 1) a0 A b0 b Ui x1 := by
    have hx1_feas : IsRobustFeasible (nonnegDomain (Fin 2)) a0 A b0 b Ui x1 :=
      (hfeas_iff x1).mpr ⟨by norm_num [x1], by norm_num [x1], by norm_num [x1]⟩
    refine ⟨hx1_feas, fun x' hx' ↦ ?_⟩
    rw [hwco1 x1 hx1_feas.1, hwco1 x' hx'.1]
    obtain ⟨_, _, hsum'⟩ := (hfeas_iff x').mp hx'
    simp only [x1, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hx'.1 0]
  have hD0_feas : IsDualBestFeasible c0 C (U0 0) a0 A Ui ![-2] ![0, 1] (fun _ ↦ ![1]) :=
    ⟨fun i ↦ by fin_cases i; norm_num, ⟨fun j ↦ by fin_cases j <;> norm_num, le_rfl⟩,
      fun _ ↦ ⟨fun j ↦ by fin_cases j; norm_num, fun j ↦ by fin_cases j; norm_num⟩,
      fun j ↦ by fin_cases j <;> simp [affineVec_def, a0, A, c0, C]⟩
  have hD0_val_eq : dualBestObj b0 b ![-2] (fun _ ↦ ![1]) = 4 := by
    simp [b0, b, dotProduct]; norm_num
  have hx0_val_eq : worstCaseObj c0 C (U0 0) x0 = 4 := by rw [hwco0 x0 hx0_opt.1.1]; norm_num [x0]
  have hD0_opt : IsDualBestOptimal c0 C (U0 0) a0 A b0 b Ui ![-2] ![0, 1] (fun _ ↦ ![1]) :=
    ⟨hD0_feas, fun _ _ _ hD' ↦ by
      linarith [dualBestObj_le_worstCaseObj_of_feasible (hU0_props 0).2.1 hx0_opt.1 hD']⟩
  have hstrong0 : dualBestValEReal c0 C (U0 0) a0 A b0 b Ui =
      robustOptValEReal (nonnegDomain (Fin 2)) c0 C (U0 0) a0 A b0 b Ui := by
    rw [dualBestValEReal_eq_coe_of_isDualBestOptimal hD0_opt,
      robustOptValEReal_eq_coe_of_isRobustOptimal (hU0_props 0).1 (hU0_props 0).2.1 hx0_opt,
      hD0_val_eq, hx0_val_eq]
  have hφ0 : robustOptVal (nonnegDomain (Fin 2)) c0 C (U0 0) a0 A b0 b Ui = 4 := by
    rw [← worstCaseObj_eq_robustOptVal_of_isRobustOptimal hx0_opt, hx0_val_eq]
  have hφ1 : robustOptVal (nonnegDomain (Fin 2)) c0 C (U0 1) a0 A b0 b Ui = 6 := by
    rw [← worstCaseObj_eq_robustOptVal_of_isRobustOptimal hx1_opt, hwco1 x1 hx1_opt.1.1]
    norm_num [x1]
  have hφMax : sSup (Set.range fun k : Fin 2 ↦
      robustOptVal (nonnegDomain (Fin 2)) c0 C (U0 k) a0 A b0 b Ui) = 6 := by
    refine le_antisymm (csSup_le ⟨4, 0, hφ0⟩ ?_) (le_csSup (Set.finite_range _).bddAbove ⟨1, hφ1⟩)
    rintro _ ⟨k, rfl⟩; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · dsimp only; rw [hφ0]; norm_num
    · dsimp only; rw [hφ1]
  have hM : ∀ j : Fin 2,
      sSup (Set.range fun k : Fin 2 ↦
          robustOptVal (nonnegDomain (Fin 2)) c0 C (U0 k) a0 A b0 b Ui) -
        robustOptVal (nonnegDomain (Fin 2)) c0 C (U0 j) a0 A b0 b Ui ≤ M j := fun j ↦ by
    rw [hφMax]; rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [hφ0]; norm_num [M]
    · rw [hφ1]; norm_num [M]
  exact ⟨hU0_props, hUi_props,
    thm_primalWorstEqualsDualBest c0 C (hU0_props 0).1 (hU0_props 0).2.1 (hU0_props 0).2.2
      a0 A b0 b (fun i ↦ (hUi_props i).1) (fun i ↦ (hUi_props i).2.1) (fun i ↦ (hUi_props i).2.2),
    hstrong0, hx0_opt, hD0_opt, hM, hx0_opt, fun j ↦ by fin_cases j; exacts [hx0_opt, hx1_opt],
    hx1_opt⟩

end ErrataAndWitnesses

end Papers.arxiv_2011_14875
