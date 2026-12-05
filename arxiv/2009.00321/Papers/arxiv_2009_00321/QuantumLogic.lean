module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Patrick Fraser, Nuriya Nurgalieva, Lídia del Rio, "Quantum epistemology and constructivism",
   arXiv:2009.00321v2, https://arxiv.org/abs/2009.00321,
   DOI: https://doi.org/10.1007/s10992-023-09717-4. Original paper copyright (c) 2020-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Birkhoff–von Neumann Quantum Propositions and the Born Rule

Pure-Mathlib Hilbert-space foundations for projective quantum measurements, Birkhoff–von Neumann
quantum logic connectives on closed subspaces, the Born rule, and Lüders conditional probability-one
inferences, used in `Papers.arxiv_2009_00321.FrauchigerRenner` to formalize Theorem 1
(Frauchiger–Renner) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Born probability (`bornProb`)**: `‖M.starProjection ψ‖ ^ 2` for any subspace `M` admitting an
  orthogonal projection (`M.HasOrthogonalProjection`), with nonnegativity, zero/positivity
  characterizations, and unit-vector one-dimensional overlap identity
  `bornProb_span_singleton`.
- **Lüders conditional probability one (`BornCondProbOne`, `bornCondProbOne_iff_ratio_eq_one`)**:
  post-measurement state `M.starProjection ψ` is nonzero and lies in `N`, proved equivalent to
  `bornProb ψ M ≠ 0 ∧ bornProb (M.starProjection ψ) N / bornProb ψ M = 1`.
- **Mutual exclusivity and Birkhoff–von Neumann connectives (`MutuallyExclusive`, `qNeg`, `qAnd`,
  `qOr`)**: orthogonal exclusion `M ≤ Nᗮ`, contraposition (`qNeg_antitone`), double orthogonal
  complementation (`qNeg_qNeg_eq_self`), and zero Born probability on mutually exclusive outcomes
  (`bornProb_eq_zero_of_mem_of_mutuallyExclusive`).

## Main declarations

- `Papers.arxiv_2009_00321.bornProb`: projective Born probability `‖M.starProjection ψ‖ ^ 2`.
- `Papers.arxiv_2009_00321.BornCondProbOne`,
  `Papers.arxiv_2009_00321.bornCondProbOne_iff_ratio_eq_one`: Lüders conditional probability-one
  relation and ratio characterization.
- `Papers.arxiv_2009_00321.MutuallyExclusive`,
  `Papers.arxiv_2009_00321.bornProb_eq_zero_of_mem_of_mutuallyExclusive`: orthogonality of
  mutually exclusive measurement outcomes.
- `Papers.arxiv_2009_00321.qNeg`, `Papers.arxiv_2009_00321.qAnd`, `Papers.arxiv_2009_00321.qOr`,
  `Papers.arxiv_2009_00321.qNeg_antitone`, `Papers.arxiv_2009_00321.qNeg_qNeg_eq_self`:
  Birkhoff–von Neumann subspace connectives.
-/

public section

namespace Papers.arxiv_2009_00321

section BornRuleAndSubspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Quantum negation `Mᗮ` (orthogonal complement) on subspaces of `H`. -/
@[expose] noncomputable def qNeg (M : Submodule ℂ H) : Submodule ℂ H := Mᗮ

/-- Quantum conjunction `M ⊓ N` (subspace intersection). -/
@[expose] def qAnd (M N : Submodule ℂ H) : Submodule ℂ H := M ⊓ N

/-- Quantum disjunction `M ⊔ N` (subspace join). -/
@[expose] def qOr (M N : Submodule ℂ H) : Submodule ℂ H := M ⊔ N

/-- Mutual exclusivity of two projective measurement outcomes: `M ≤ Nᗮ`. -/
@[expose] def MutuallyExclusive (M N : Submodule ℂ H) : Prop := M ≤ Nᗮ

/-- Construct `MutuallyExclusive M N` from subspace orthogonality `M ≤ Nᗮ`. -/
theorem mutuallyExclusive_of_le_orthogonal {M N : Submodule ℂ H} (h : M ≤ Nᗮ) :
    MutuallyExclusive M N := h

/-- Contraposition for Birkhoff–von Neumann subspace inclusion: `M ≤ N → Nᗮ ≤ Mᗮ`. -/
theorem qNeg_antitone {M N : Submodule ℂ H} (h : M ≤ N) : qNeg N ≤ qNeg M :=
  Submodule.orthogonal_le h

/-- Double orthogonal complementation `Mᗮᗮ = M` for any subspace admitting an orthogonal
projection. -/
theorem qNeg_qNeg_eq_self (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    qNeg (qNeg M) = M :=
  Submodule.orthogonal_orthogonal M

/-- Projective Born probability `‖P_M |ψ⟩‖²` of observing measurement outcome `M` in state `ψ`. -/
@[expose] noncomputable def bornProb (ψ : H) (M : Submodule ℂ H)
    [M.HasOrthogonalProjection] : ℝ :=
  ‖M.starProjection ψ‖ ^ 2

/-- Congruence of `bornProb` under subspace equality. -/
theorem bornProb_congr {M N : Submodule ℂ H}
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]
    (h : M = N) (ψ : H) : bornProb ψ M = bornProb ψ N := by
  subst h
  rfl

/-- Born probabilities are nonnegative. -/
theorem bornProb_nonneg (ψ : H) (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    0 ≤ bornProb ψ M :=
  sq_nonneg _

/-- `bornProb ψ M = 0` iff the projection of `ψ` onto `M` vanishes. -/
theorem bornProb_eq_zero_iff (ψ : H) (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    bornProb ψ M = 0 ↔ M.starProjection ψ = 0 := by
  simp [bornProb]

/-- `0 < bornProb ψ M` iff the projection of `ψ` onto `M` is nonzero. -/
theorem bornProb_pos_iff (ψ : H) (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    0 < bornProb ψ M ↔ M.starProjection ψ ≠ 0 := by
  constructor
  · intro hpos hzero
    rw [bornProb, hzero, norm_zero, zero_pow two_ne_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- If `ψ ∈ M`, then `bornProb ψ M = ‖ψ‖²`. -/
theorem bornProb_of_mem {ψ : H} {M : Submodule ℂ H} [M.HasOrthogonalProjection]
    (hψ : ψ ∈ M) : bornProb ψ M = ‖ψ‖ ^ 2 := by
  rw [bornProb, Submodule.starProjection_eq_self_iff.mpr hψ]

/-- Born probability onto the 1-dimensional subspace spanned by a unit vector `e` equals the
squared modulus `|⟨e | ψ⟩|²`. -/
theorem bornProb_span_singleton {ψ e : H} (he : ‖e‖ = 1)
    [(Submodule.span ℂ ({e} : Set H)).HasOrthogonalProjection] :
    bornProb ψ (Submodule.span ℂ ({e} : Set H)) = Complex.normSq (inner ℂ e ψ) := by
  let S : Submodule ℂ H := Submodule.span ℂ ({e} : Set H)
  have hmem : inner ℂ e ψ • e ∈ S :=
    Submodule.smul_mem S _ (Submodule.subset_span rfl)
  have horth : ψ - inner ℂ e ψ • e ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hee : inner ℂ e e = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he]
      simp
    rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, hee]
    ring
  have hproj : S.starProjection ψ = inner ℂ e ψ • e := by
    have hdiff : S.starProjection (ψ - inner ℂ e ψ • e) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff S).mpr horth
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hmem, sub_eq_zero] at hdiff
    exact hdiff
  rw [bornProb, hproj, norm_smul, he, mul_one, ← Complex.normSq_eq_norm_sq]

/-- Lüders conditional Born probability one: outcome `M` has nonzero probability in state `ψ` and
the post-measurement projected state `P_M |ψ⟩` lies in `N`. -/
@[expose] def BornCondProbOne (ψ : H) (M N : Submodule ℂ H)
    [M.HasOrthogonalProjection] : Prop :=
  M.starProjection ψ ≠ 0 ∧ M.starProjection ψ ∈ N

/-- Equivalence between `BornCondProbOne ψ M N` and exact conditional Born probability
`P(N | M, ψ) = ‖P_N P_M |ψ⟩‖² / ‖P_M |ψ⟩‖² = 1` with `P(M, ψ) ≠ 0`. -/
theorem bornCondProbOne_iff_ratio_eq_one (ψ : H) (M N : Submodule ℂ H)
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] [Nᗮ.HasOrthogonalProjection] :
    BornCondProbOne ψ M N ↔
      bornProb ψ M ≠ 0 ∧ bornProb (M.starProjection ψ) N / bornProb ψ M = 1 := by
  let w : H := M.starProjection ψ
  have hpyth : ‖w‖ ^ 2 = ‖N.starProjection w‖ ^ 2 + ‖Nᗮ.starProjection w‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection w N
  constructor
  · rintro ⟨hne, hmem⟩
    have hbp : bornProb ψ M ≠ 0 := mt (bornProb_eq_zero_iff ψ M).mp hne
    refine ⟨hbp, ?_⟩
    rw [bornProb_of_mem hmem]
    exact div_self hbp
  · rintro ⟨hbp, hratio⟩
    have hne : w ≠ 0 := mt (bornProb_eq_zero_iff ψ M).mpr hbp
    have heq : ‖N.starProjection w‖ ^ 2 = ‖w‖ ^ 2 := by
      have h1 : bornProb w N = bornProb ψ M := (div_eq_one_iff_eq hbp).mp hratio
      simpa [bornProb, w] using h1
    have horth_sq : ‖Nᗮ.starProjection w‖ ^ 2 = 0 := by linarith
    have horth_zero : Nᗮ.starProjection w = 0 := by
      have hnorm : ‖Nᗮ.starProjection w‖ = 0 := sq_eq_zero_iff.mp horth_sq
      exact norm_eq_zero.mp hnorm
    have hmem_orth : w ∈ Nᗮᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff Nᗮ).mp horth_zero
    rw [Submodule.orthogonal_orthogonal] at hmem_orth
    exact ⟨hne, hmem_orth⟩

/-- A state lying in outcome `M` has Born probability zero for any mutually exclusive outcome `N`.
-/
theorem bornProb_eq_zero_of_mem_of_mutuallyExclusive {ψ : H} {M N : Submodule ℂ H}
    [N.HasOrthogonalProjection] (hexcl : MutuallyExclusive M N) (hψ : ψ ∈ M) :
    bornProb ψ N = 0 :=
  (bornProb_eq_zero_iff ψ N).mpr ((Submodule.starProjection_apply_eq_zero_iff N).mpr (hexcl hψ))

end BornRuleAndSubspaces

end Papers.arxiv_2009_00321
