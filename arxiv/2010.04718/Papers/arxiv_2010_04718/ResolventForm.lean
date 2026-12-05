module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Knight, "Translation of
   Tschebotarow's \"The Resolvent Problem\"", arXiv:2010.04718 (v1),
   https://arxiv.org/abs/2010.04718v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Chebotarev's Galois Resolvent Form and Critical-Point Vanishing Criterion

Formalizes the resolvent form $\Phi(t_1, \dots, t_n)$ and its root-coincidence vanishing
criterion from N. G. Tschebotaröw's *The Resolvent Problem* (`arXiv:2010.04718v1`, equations
`(10)`–`(12)`, lines 166–187).

## Main declarations

- `resolventForm`: the evaluated resolvent product
  $\Phi_G(x; t) = \prod_{\sigma \in G} \sum_{i \in \alpha} t_i x_{\sigma(i)}$.
- `resolventMvPoly`: the homogeneous multivariate polynomial
  $\Phi_G(x) = \prod_{\sigma \in G} \sum_{i \in \alpha} C(x_{\sigma(i)}) X_i$.
- `resolventMvPoly_isHomogeneous`: $\Phi_G(x)$ is homogeneous of total degree $|G|$.
- `resolventForm_perm_invariant`, `resolventMvPoly_perm_invariant`: permuting the roots $x$ by any
  $\tau \in G$ leaves $\Phi_G(x; t)$ and $\Phi_G(x)$ unchanged.
- `CoincidesAlong`, `ZeroBlockSums`: the root-coincidence partition condition `(11)` and the
  block-sum linear relations `(12)`.
- `resolventForm_eq_zero_of_coincidesAlong`: if the roots coincide along $P$ and the block sums
  of $t$ vanish, then $\Phi_G(x; t) = 0$.
- `resolventForm_genericBlocks_eq_zero_iff`: for algebraically independent block values over an
  integral domain, $\Phi_G(x; t) = 0$ if and only if the block-sum relations `(12)` hold after
  permuting the indices by some $\sigma \in G$.

## Source correspondence

- `Translation_of_Tschebotarow_Resolvent_Problem.tex`,
  equations `(10)`–`(12)` and lines 166–187 (`arXiv:2010.04718v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_04718

section ResolventForm

variable {α : Type*} [Fintype α] {R : Type*} [CommRing R]

/-- Chebotarev's Galois/monodromy resolvent form evaluated at parameters `t : α → R` and root
family `x : α → R` for a finite permutation group `G ≤ Equiv.Perm α`:
$$\Phi_G(x; t) = \prod_{\sigma \in G} \sum_{i \in \alpha} t_i x_{\sigma(i)}.$$ -/
def resolventForm (G : Subgroup (Equiv.Perm α)) [Fintype G] (x t : α → R) : R :=
  ∏ σ : G, ∑ i : α, t i * x (σ.1 i)

/-- Defining equation for `resolventForm`. -/
theorem resolventForm_def (G : Subgroup (Equiv.Perm α)) [Fintype G] (x t : α → R) :
    resolventForm G x t = ∏ σ : G, ∑ i : α, t i * x (σ.1 i) := by
  unfold resolventForm
  rfl

/-- Chebotarev's resolvent form as a multivariate polynomial in indeterminates `t_i = X i`
with coefficients determined by the roots `x : α → R`. -/
noncomputable def resolventMvPoly (G : Subgroup (Equiv.Perm α)) [Fintype G] (x : α → R) :
    MvPolynomial α R :=
  ∏ σ : G, ∑ i : α, MvPolynomial.C (x (σ.1 i)) * MvPolynomial.X i

/-- Defining equation for `resolventMvPoly`. -/
theorem resolventMvPoly_def (G : Subgroup (Equiv.Perm α)) [Fintype G] (x : α → R) :
    resolventMvPoly G x = ∏ σ : G, ∑ i : α, MvPolynomial.C (x (σ.1 i)) * MvPolynomial.X i := by
  unfold resolventMvPoly
  rfl

/-- Evaluating `resolventMvPoly G x` at `t : α → R` recovers `resolventForm G x t`. -/
@[simp]
theorem eval_resolventMvPoly (G : Subgroup (Equiv.Perm α)) [Fintype G] (x t : α → R) :
    MvPolynomial.eval t (resolventMvPoly G x) = resolventForm G x t := by
  simp [resolventMvPoly, resolventForm, map_prod, map_sum, mul_comm]

/-- The resolvent polynomial `resolventMvPoly G x` is homogeneous of total degree `|G|`. -/
theorem resolventMvPoly_isHomogeneous (G : Subgroup (Equiv.Perm α)) [Fintype G] (x : α → R) :
    (resolventMvPoly G x).IsHomogeneous (Fintype.card G) := by
  rw [resolventMvPoly_def]
  have hlin : ∀ σ ∈ (Finset.univ : Finset G),
      (∑ i : α, MvPolynomial.C (x (σ.1 i)) * MvPolynomial.X i).IsHomogeneous 1 := by
    intro σ _
    exact MvPolynomial.IsHomogeneous.sum _ _ 1 fun i _ ↦
      MvPolynomial.isHomogeneous_C_mul_X (x (σ.1 i)) i
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ ↦ 1) hlin

/-- Invariance of `resolventForm G x t` under permuting the roots `x` by an element `τ ∈ G`. -/
theorem resolventForm_perm_invariant (G : Subgroup (Equiv.Perm α)) [Fintype G] (x t : α → R)
    {τ : Equiv.Perm α} (hτ : τ ∈ G) :
    resolventForm G (fun i ↦ x (τ i)) t = resolventForm G x t := by
  rw [resolventForm_def, resolventForm_def]
  let mulLeft : G ≃ G := Equiv.mulLeft ⟨τ, hτ⟩
  refine Fintype.prod_equiv mulLeft _ _ fun σ ↦ ?_
  simp [mulLeft]

/-- Invariance of the polynomial `resolventMvPoly G x` under permuting the roots `x` by `τ ∈ G`. -/
theorem resolventMvPoly_perm_invariant (G : Subgroup (Equiv.Perm α)) [Fintype G] (x : α → R)
    {τ : Equiv.Perm α} (hτ : τ ∈ G) :
    resolventMvPoly G (fun i ↦ x (τ i)) = resolventMvPoly G x := by
  rw [resolventMvPoly_def, resolventMvPoly_def]
  let mulLeft : G ≃ G := Equiv.mulLeft ⟨τ, hτ⟩
  refine Fintype.prod_equiv mulLeft _ _ fun σ ↦ ?_
  simp [mulLeft]

/-- Root-coincidence condition `(11)`: roots `x : α → R` take equal values on each equivalence
class of the partition `P : Setoid α`. -/
def CoincidesAlong (P : Setoid α) (x : α → R) : Prop :=
  ∀ i j : α, P.r i j → x i = x j

/-- Linear vanishing condition `(12)`: the sum of `t i` over every block of the partition `P`
is zero. -/
def ZeroBlockSums (P : Setoid α) [DecidableRel P.r] (t : α → R) : Prop :=
  ∀ B : Quotient P,
    ∑ i ∈ Finset.univ.filter (fun i : α ↦ Quotient.mk P i = B), t i = 0

/-- Sufficiency of `(12)` for vanishing of $\Phi_G(x; t)$ at a critical point satisfying `(11)`:
if `x` is constant on each block of `P` and the block sums of `t` vanish, then
`resolventForm G x t = 0`. -/
theorem resolventForm_eq_zero_of_coincidesAlong (G : Subgroup (Equiv.Perm α)) [Fintype G]
    (P : Setoid α) [DecidableRel P.r] {x t : α → R}
    (hx : CoincidesAlong P x) (ht : ZeroBlockSums P t) :
    resolventForm G x t = 0 := by
  classical
  rw [resolventForm_def]
  refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
  have hblock : ∀ B : Quotient P,
      ∑ i ∈ Finset.univ.filter (fun i : α ↦ Quotient.mk P i = B), t i * x i = 0 := by
    intro B
    obtain ⟨i₀, rfl⟩ := Quotient.exists_rep B
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : α ↦ Quotient.mk P i = Quotient.mk P i₀),
        t i * x i = t i * x i₀ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hx i i₀ (Quotient.exact hi.2)]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ht (Quotient.mk P i₀), zero_mul]
  have hpart :
      ∑ i : α, t i * x i =
        ∑ B : Quotient P,
          ∑ i ∈ Finset.univ.filter (fun i : α ↦ Quotient.mk P i = B), t i * x i := by
    symm
    exact Finset.sum_fiberwise Finset.univ (fun i : α ↦ Quotient.mk P i) (fun i ↦ t i * x i)
  simp [hpart, hblock]

/-- Necessity and sufficiency of `(12)` up to $G$-action on the generic block-coincidence locus:
over an integral domain `R₀`, when distinct blocks `B : Quotient P` are assigned algebraically
independent values `X B` in `MvPolynomial (Quotient P) R₀`, the resolvent form vanishes at
`t : α → R₀` if and only if `ZeroBlockSums P (fun i ↦ t (σ.1⁻¹ i))` holds for some `σ ∈ G`. -/
theorem resolventForm_genericBlocks_eq_zero_iff {R₀ : Type*} [CommRing R₀] [IsDomain R₀]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] (P : Setoid α) [DecidableRel P.r] (t : α → R₀) :
    resolventForm G
      (fun i : α ↦ (MvPolynomial.X (Quotient.mk P i) : MvPolynomial (Quotient P) R₀))
      (fun i : α ↦ MvPolynomial.C (t i)) = 0 ↔
    ∃ σ : G, ZeroBlockSums P (fun i : α ↦ t (σ.1⁻¹ i)) := by
  classical
  rw [resolventForm_def, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨σ, _, hσ⟩
    refine ⟨σ, fun B ↦ ?_⟩
    have heval := congrArg (MvPolynomial.eval (Pi.single B (1 : R₀))) hσ
    rw [map_zero, map_sum] at heval
    have hterm : ∀ i : α,
        MvPolynomial.eval (Pi.single B (1 : R₀))
          (MvPolynomial.C (t i) * MvPolynomial.X (Quotient.mk P (σ.1 i))) =
        if Quotient.mk P (σ.1 i) = B then t i else 0 := by
      intro i
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.single_apply]
      split_ifs with h
      · exact mul_one _
      · exact mul_zero _
    simp_rw [hterm, ← Finset.sum_filter] at heval
    have hbij :
        ∑ i ∈ Finset.univ.filter (fun i : α ↦ Quotient.mk P (σ.1 i) = B), t i =
          ∑ j ∈ Finset.univ.filter (fun j : α ↦ Quotient.mk P j = B), t (σ.1⁻¹ j) := by
      refine Finset.sum_bij (fun i _ ↦ σ.1 i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2⟩
      · intro i₁ _ i₂ _ h
        exact σ.1.injective h
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨σ.1⁻¹ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply _ j⟩
        simpa using hj.2
      · intro i _
        simp
    rwa [← hbij]
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, Finset.mem_univ σ, ?_⟩
    have hsplit :
        ∑ i : α, MvPolynomial.C (t i) *
          (MvPolynomial.X (Quotient.mk P (σ.1 i)) : MvPolynomial (Quotient P) R₀) =
        ∑ B : Quotient P,
          ∑ i ∈ Finset.univ.filter (fun i : α ↦ Quotient.mk P (σ.1 i) = B),
            MvPolynomial.C (t i) * MvPolynomial.X (Quotient.mk P (σ.1 i)) := by
      symm
      exact Finset.sum_fiberwise Finset.univ (fun i : α ↦ Quotient.mk P (σ.1 i)) _
    rw [hsplit]
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    have hconst :
        ∀ i ∈ Finset.univ.filter (fun i : α ↦ Quotient.mk P (σ.1 i) = B),
          MvPolynomial.C (t i) *
            (MvPolynomial.X (Quotient.mk P (σ.1 i)) : MvPolynomial (Quotient P) R₀) =
          MvPolynomial.C (t i) * MvPolynomial.X B := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hi.2]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← map_sum]
    have hsum :
        ∑ i ∈ Finset.univ.filter (fun i : α ↦ Quotient.mk P (σ.1 i) = B), t i = 0 := by
      have hbij :
          ∑ i ∈ Finset.univ.filter (fun i : α ↦ Quotient.mk P (σ.1 i) = B), t i =
            ∑ j ∈ Finset.univ.filter (fun j : α ↦ Quotient.mk P j = B), t (σ.1⁻¹ j) := by
        refine Finset.sum_bij (fun i _ ↦ σ.1 i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩
        · intro i₁ _ i₂ _ h
          exact σ.1.injective h
        · intro j hj
          rw [Finset.mem_filter] at hj
          refine ⟨σ.1⁻¹ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Equiv.apply_symm_apply _ j⟩
          simpa using hj.2
        · intro i _
          simp
      rw [hbij]
      exact hσ B
    rw [hsum, map_zero, zero_mul]

end ResolventForm

end Papers.arxiv_2010_04718
