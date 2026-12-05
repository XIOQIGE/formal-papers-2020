module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angshuman R. Goswami and Zsolt Páles, "On approximately convex and affine functions",
arXiv:2012.12066v1 (2020-12-22), https://arxiv.org/abs/2012.12066v1.
Original paper copyright (c) 2020 Angshuman R. Goswami and Zsolt Páles, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_12066.Defs

/-!
# Section 2: Basic Structural and Closure Properties

Structural, cone-closure, inclusion, lattice, limit, and composition closure properties for
approximately convex, approximately affine, and approximately Hölder functions, formalizing
Section 2 of Angshuman R. Goswami and Zsolt Páles, *On approximately convex and affine functions*
(`arXiv:2012.12066v1`, 2020-12-22).

## Main declarations

- **Nonnegative linear combinations and convexity of $\mathscr{C}_\Phi(I)$**:
  - `Papers.arxiv_2012_12066.isErrorFun_sum_smul`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_sum_smul`,
    `Papers.arxiv_2012_12066.IsPhiConvexOn.congr_fun`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_sum_smul_set`,
    `Papers.arxiv_2012_12066.IsPhiConvexOn.add`,
    `Papers.arxiv_2012_12066.IsPhiConvexOn.smul_of_nonneg`,
    `Papers.arxiv_2012_12066.convex_isPhiConvexOn`.
- **Linear combinations, central symmetry, and convexity of $\mathscr{A}_\Phi(I)$**:
  - `Papers.arxiv_2012_12066.isErrorFun_sum_abs_smul`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_sum_abs_smul`,
    `Papers.arxiv_2012_12066.IsPhiAffineOn.congr_fun`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_sum_abs_smul_set`,
    `Papers.arxiv_2012_12066.IsPhiAffineOn.neg`,
    `Papers.arxiv_2012_12066.IsPhiAffineOn.add`,
    `Papers.arxiv_2012_12066.IsPhiAffineOn.smul_of_nonneg`,
    `Papers.arxiv_2012_12066.convex_isPhiAffineOn`.
- **Inclusions and intersections with $\mathscr{H}_\Phi(I)$**:
  - `Papers.arxiv_2012_12066.IsPhiAffineOn.isPhiConvexOn`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_iff_isPhiConvexOn_and_neg`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_set_eq_inter_neg`,
    `Papers.arxiv_2012_12066.IsPhiHolderOn.isPhiAffineOn`,
    `Papers.arxiv_2012_12066.isPhiHolderOn_subset_isPhiAffineOn`,
    `Papers.arxiv_2012_12066.IsPhiHolderOn.isPhiConvexOn`,
    `Papers.arxiv_2012_12066.IsPhiHolderOn.add_isPhiConvexOn`,
    `Papers.arxiv_2012_12066.IsPhiHolderOn.add_isPhiAffineOn`,
    `Papers.arxiv_2012_12066.isPhiHolderOn_add_isPhiConvexOn_set`,
    `Papers.arxiv_2012_12066.isPhiHolderOn_add_isPhiAffineOn_set`.
- **Pointwise extrema, upper limits, and pointwise limits**:
  - `Papers.arxiv_2012_12066.isPhiConvexOn_iSup`, `Papers.arxiv_2012_12066.isPhiConvexOn_sSup`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_iInf_of_chain`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_sInf_of_chain`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_limsup`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_iInf_of_chain`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_sInf_of_chain`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_iSup_of_chain`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_sSup_of_chain`,
    `Papers.arxiv_2012_12066.isPhiAffineOn_of_tendsto`.
- **Monotone sublinear composition and non-degenerate witnesses**:
  - `Papers.arxiv_2012_12066.IsPhiConvexOn.comp_monotone_isSublinear`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_max_zero_sq_sub_one`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_max_zero_one_sub_abs`,
    `Papers.arxiv_2012_12066.not_convexOn_max_zero_one_sub_abs`.

## Source correspondence

- Proposition 2.1: `Papers.arxiv_2012_12066.isErrorFun_sum_smul`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_sum_smul`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_sum_smul_set`,
  `Papers.arxiv_2012_12066.convex_isPhiConvexOn`.
- Proposition 2.2: `Papers.arxiv_2012_12066.isErrorFun_sum_abs_smul`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_sum_abs_smul`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_sum_abs_smul_set`,
  `Papers.arxiv_2012_12066.IsPhiAffineOn.neg`,
  `Papers.arxiv_2012_12066.convex_isPhiAffineOn`.
- Proposition 2.3: `Papers.arxiv_2012_12066.IsPhiHolderOn.isPhiAffineOn`,
  `Papers.arxiv_2012_12066.isPhiHolderOn_subset_isPhiAffineOn`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_iff_isPhiConvexOn_and_neg`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_set_eq_inter_neg`.
- Corollary 2.4: `Papers.arxiv_2012_12066.IsPhiHolderOn.add_isPhiConvexOn`,
  `Papers.arxiv_2012_12066.IsPhiHolderOn.add_isPhiAffineOn`,
  `Papers.arxiv_2012_12066.isPhiHolderOn_add_isPhiConvexOn_set`,
  `Papers.arxiv_2012_12066.isPhiHolderOn_add_isPhiAffineOn_set`.
- Proposition 2.5: `Papers.arxiv_2012_12066.isPhiConvexOn_iSup`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_sSup`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_iInf_of_chain`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_sInf_of_chain`.
- Corollary 2.6: `Papers.arxiv_2012_12066.isPhiConvexOn_limsup`.
- Proposition 2.7: `Papers.arxiv_2012_12066.isPhiAffineOn_iInf_of_chain`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_sInf_of_chain`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_iSup_of_chain`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_sSup_of_chain`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_of_tendsto`.
- Theorem 2.8: `Papers.arxiv_2012_12066.IsPhiConvexOn.comp_monotone_isSublinear`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_max_zero_sq_sub_one`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_max_zero_one_sub_abs`,
  `Papers.arxiv_2012_12066.not_convexOn_max_zero_one_sub_abs`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2012_12066

/-! ### Cone closure and convexity of approximately convex functions -/

/-- A nonnegative linear combination of error functions on $I$ is an error function on $I$. -/
theorem isErrorFun_sum_smul {n : ℕ} {I : Set ℝ} {Φ : Fin n → ℝ → ℝ} {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hΦ : ∀ i, IsErrorFun I (Φ i)) :
    IsErrorFun I (fun t ↦ ∑ i, α i * Φ i t) :=
  isErrorFun_iff.mpr fun t ht ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (isErrorFun_iff.mp (hΦ i) t ht)

/-- A nonnegative linear combination $\sum_i \alpha_i f_i$ of $\Phi_i$-convex functions $f_i$ on
$I$ is $(\sum_i \alpha_i \Phi_i)$-convex on $I$. -/
theorem isPhiConvexOn_sum_smul {n : ℕ} {I : Set ℝ} {Φ : Fin n → ℝ → ℝ} {α : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} (hα : ∀ i, 0 ≤ α i) (hf : ∀ i, IsPhiConvexOn (Φ i) I (f i)) :
    IsPhiConvexOn (fun t ↦ ∑ i, α i * Φ i t) I (fun x ↦ ∑ i, α i * f i x) := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  have hterm : ∀ i : Fin n, α i * f i (t * x + (1 - t) * y) ≤
      α i * (t * f i x + (1 - t) * f i y +
        t * Φ i ((1 - t) * |x - y|) + (1 - t) * Φ i (t * |x - y|)) := fun i ↦
    mul_le_mul_of_nonneg_left (isPhiConvexOn_iff.mp (hf i) x hx y hy t ht) (hα i)
  calc
    ∑ i, α i * f i (t * x + (1 - t) * y)
      ≤ ∑ i, α i * (t * f i x + (1 - t) * f i y +
          t * Φ i ((1 - t) * |x - y|) + (1 - t) * Φ i (t * |x - y|)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = t * (∑ i, α i * f i x) + (1 - t) * (∑ i, α i * f i y) +
          t * (∑ i, α i * Φ i ((1 - t) * |x - y|)) +
          (1 - t) * (∑ i, α i * Φ i (t * |x - y|)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise agreement on a convex set $I$ preserves `IsPhiConvexOn`. -/
theorem IsPhiConvexOn.congr_fun {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ} (hconv : Convex ℝ I)
    (hf : IsPhiConvexOn Φ I f) (hfg : Set.EqOn f g I) : IsPhiConvexOn Φ I g := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  have hmem : t * x + (1 - t) * y ∈ I :=
    hconv hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  rw [← hfg hmem, ← hfg hx, ← hfg hy]
  exact isPhiConvexOn_iff.mp hf x hx y hy t ht

/-- Minkowski set-inclusion form of nonnegative linear closure on a convex set $I$: any function
agreeing on $I$ with $\sum_i \alpha_i g_i$ for $\Phi_i$-convex functions $g_i$ is
$(\sum_i \alpha_i \Phi_i)$-convex on $I$. -/
theorem isPhiConvexOn_sum_smul_set {I : Set ℝ} (hconv : Convex ℝ I) {n : ℕ}
    (Φ : Fin n → ℝ → ℝ) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) :
    {h : ℝ → ℝ | ∃ g : Fin n → ℝ → ℝ,
      (∀ i, IsPhiConvexOn (Φ i) I (g i)) ∧ Set.EqOn h (fun x ↦ ∑ i, α i * g i x) I} ⊆
      {h : ℝ → ℝ | IsPhiConvexOn (fun t ↦ ∑ i, α i * Φ i t) I h} := by
  rintro h ⟨g, hg, hEq⟩
  exact (isPhiConvexOn_sum_smul hα hg).congr_fun hconv hEq.symm

/-- Pointwise sum of a $\Phi$-convex function and a $\Psi$-convex function on $I$ is
$(\Phi + \Psi)$-convex on $I$. -/
theorem IsPhiConvexOn.add {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ I f) (hg : IsPhiConvexOn Ψ I g) :
    IsPhiConvexOn (Φ + Ψ) I (f + g) := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  have h1 := isPhiConvexOn_iff.mp hf x hx y hy t ht
  have h2 := isPhiConvexOn_iff.mp hg x hx y hy t ht
  simp only [Pi.add_apply]
  linarith

/-- Nonnegative scalar multiple of a $\Phi$-convex function on $I$ is $(c \cdot \Phi)$-convex on
$I$. -/
theorem IsPhiConvexOn.smul_of_nonneg {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : IsPhiConvexOn Φ I f) :
    IsPhiConvexOn (c • Φ) I (c • f) := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  have h := mul_le_mul_of_nonneg_left (isPhiConvexOn_iff.mp hf x hx y hy t ht) hc
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- For every $\Phi : \mathbb{R} \to \mathbb{R}$ and $I \subseteq \mathbb{R}$, the class
$\{f : \mathbb{R} \to \mathbb{R} \mid \mathrm{IsPhiConvexOn}\; \Phi\; I\; f\}$ is convex. -/
theorem convex_isPhiConvexOn (Φ : ℝ → ℝ) (I : Set ℝ) :
    Convex ℝ {f : ℝ → ℝ | IsPhiConvexOn Φ I f} := by
  intro f hf g hg a b ha hb hab
  rw [Set.mem_ofPred_eq] at hf hg ⊢
  have hsum : IsPhiConvexOn (a • Φ + b • Φ) I (a • f + b • g) :=
    (hf.smul_of_nonneg ha).add (hg.smul_of_nonneg hb)
  have hΦ : a • Φ + b • Φ = Φ := by
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  rwa [hΦ] at hsum

/-! ### Linear combinations, central symmetry, and convexity of approximately affine functions -/

/-- A linear combination with absolute-value weights of error functions on $I$ is an error function
on $I$. -/
theorem isErrorFun_sum_abs_smul {n : ℕ} {I : Set ℝ} {Φ : Fin n → ℝ → ℝ} (α : Fin n → ℝ)
    (hΦ : ∀ i, IsErrorFun I (Φ i)) :
    IsErrorFun I (fun t ↦ ∑ i, |α i| * Φ i t) :=
  isErrorFun_sum_smul (fun i ↦ abs_nonneg (α i)) hΦ

/-- An arbitrary linear combination $\sum_i \alpha_i f_i$ of $\Phi_i$-affine functions $f_i$ on $I$
is $(\sum_i |\alpha_i| \Phi_i)$-affine on $I$. -/
theorem isPhiAffineOn_sum_abs_smul {n : ℕ} {I : Set ℝ} {Φ : Fin n → ℝ → ℝ} (α : Fin n → ℝ)
    {f : Fin n → ℝ → ℝ} (hf : ∀ i, IsPhiAffineOn (Φ i) I (f i)) :
    IsPhiAffineOn (fun t ↦ ∑ i, |α i| * Φ i t) I (fun x ↦ ∑ i, α i * f i x) := by
  rw [isPhiAffineOn_iff]
  intro x hx y hy t ht
  have hsplit : (∑ i, α i * f i (t * x + (1 - t) * y)) -
      t * (∑ i, α i * f i x) - (1 - t) * (∑ i, α i * f i y) =
      ∑ i, α i * (f i (t * x + (1 - t) * y) - t * f i x - (1 - t) * f i y) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm : ∀ i : Fin n, |α i| * |f i (t * x + (1 - t) * y) - t * f i x - (1 - t) * f i y| ≤
      |α i| * (t * Φ i ((1 - t) * |x - y|) + (1 - t) * Φ i (t * |x - y|)) := fun i ↦
    mul_le_mul_of_nonneg_left (isPhiAffineOn_iff.mp (hf i) x hx y hy t ht) (abs_nonneg (α i))
  calc
    |(∑ i, α i * f i (t * x + (1 - t) * y)) -
        t * (∑ i, α i * f i x) - (1 - t) * (∑ i, α i * f i y)|
      = |∑ i, α i * (f i (t * x + (1 - t) * y) - t * f i x - (1 - t) * f i y)| := by
          rw [hsplit]
    _ ≤ ∑ i, |α i * (f i (t * x + (1 - t) * y) - t * f i x - (1 - t) * f i y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |α i| * |f i (t * x + (1 - t) * y) - t * f i x - (1 - t) * f i y| :=
        Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i, |α i| * (t * Φ i ((1 - t) * |x - y|) + (1 - t) * Φ i (t * |x - y|)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = t * (∑ i, |α i| * Φ i ((1 - t) * |x - y|)) +
          (1 - t) * (∑ i, |α i| * Φ i (t * |x - y|)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise agreement on a convex set $I$ preserves `IsPhiAffineOn`. -/
theorem IsPhiAffineOn.congr_fun {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ} (hconv : Convex ℝ I)
    (hf : IsPhiAffineOn Φ I f) (hfg : Set.EqOn f g I) : IsPhiAffineOn Φ I g := by
  rw [isPhiAffineOn_iff]
  intro x hx y hy t ht
  have hmem : t * x + (1 - t) * y ∈ I :=
    hconv hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  rw [← hfg hmem, ← hfg hx, ← hfg hy]
  exact isPhiAffineOn_iff.mp hf x hx y hy t ht

/-- Minkowski set-inclusion form of linear closure on a convex set $I$: any function agreeing on
$I$ with $\sum_i \alpha_i g_i$ for $\Phi_i$-affine functions $g_i$ is
$(\sum_i |\alpha_i| \Phi_i)$-affine on $I$. -/
theorem isPhiAffineOn_sum_abs_smul_set {I : Set ℝ} (hconv : Convex ℝ I) {n : ℕ}
    (Φ : Fin n → ℝ → ℝ) (α : Fin n → ℝ) :
    {h : ℝ → ℝ | ∃ g : Fin n → ℝ → ℝ,
      (∀ i, IsPhiAffineOn (Φ i) I (g i)) ∧ Set.EqOn h (fun x ↦ ∑ i, α i * g i x) I} ⊆
      {h : ℝ → ℝ | IsPhiAffineOn (fun t ↦ ∑ i, |α i| * Φ i t) I h} := by
  rintro h ⟨g, hg, hEq⟩
  exact (isPhiAffineOn_sum_abs_smul α hg).congr_fun hconv hEq.symm

/-- Negation preserves $\Phi$-affinity: if $f$ is $\Phi$-affine on $I$, then so is $-f$. -/
theorem IsPhiAffineOn.neg {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} (hf : IsPhiAffineOn Φ I f) :
    IsPhiAffineOn Φ I (-f) := by
  rw [isPhiAffineOn_iff]
  intro x hx y hy t ht
  have h := isPhiAffineOn_iff.mp hf x hx y hy t ht
  simp only [Pi.neg_apply]
  rw [show -f (t * x + (1 - t) * y) - t * -f x - (1 - t) * -f y =
      -(f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y) by ring, abs_neg]
  exact h

/-- Pointwise sum of a $\Phi$-affine function and a $\Psi$-affine function on $I$ is
$(\Phi + \Psi)$-affine on $I$. -/
theorem IsPhiAffineOn.add {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsPhiAffineOn Φ I f) (hg : IsPhiAffineOn Ψ I g) :
    IsPhiAffineOn (Φ + Ψ) I (f + g) := by
  rw [isPhiAffineOn_iff]
  intro x hx y hy t ht
  have h1 := isPhiAffineOn_iff.mp hf x hx y hy t ht
  have h2 := isPhiAffineOn_iff.mp hg x hx y hy t ht
  have hsplit : (f + g) (t * x + (1 - t) * y) - t * (f + g) x - (1 - t) * (f + g) y =
      (f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y) +
        (g (t * x + (1 - t) * y) - t * g x - (1 - t) * g y) := by
    simp only [Pi.add_apply]; ring
  rw [hsplit]
  calc
    |(f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y) +
        (g (t * x + (1 - t) * y) - t * g x - (1 - t) * g y)|
      ≤ |f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y| +
          |g (t * x + (1 - t) * y) - t * g x - (1 - t) * g y| := abs_add_le _ _
    _ ≤ (t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|)) +
          (t * Ψ ((1 - t) * |x - y|) + (1 - t) * Ψ (t * |x - y|)) := add_le_add h1 h2
    _ = t * (Φ + Ψ) ((1 - t) * |x - y|) + (1 - t) * (Φ + Ψ) (t * |x - y|) := by
        simp only [Pi.add_apply]; ring

/-- Nonnegative scalar multiple of a $\Phi$-affine function on $I$ is $(c \cdot \Phi)$-affine on
$I$. -/
theorem IsPhiAffineOn.smul_of_nonneg {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : IsPhiAffineOn Φ I f) :
    IsPhiAffineOn (c • Φ) I (c • f) := by
  rw [isPhiAffineOn_iff]
  intro x hx y hy t ht
  have h := mul_le_mul_of_nonneg_left (isPhiAffineOn_iff.mp hf x hx y hy t ht) hc
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show c * f (t * x + (1 - t) * y) - t * (c * f x) - (1 - t) * (c * f y) =
      c * (f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y) by ring,
    abs_mul, abs_of_nonneg hc]
  linarith

/-- For every $\Phi : \mathbb{R} \to \mathbb{R}$ and $I \subseteq \mathbb{R}$, the class
$\{f : \mathbb{R} \to \mathbb{R} \mid \mathrm{IsPhiAffineOn}\; \Phi\; I\; f\}$ is convex. -/
theorem convex_isPhiAffineOn (Φ : ℝ → ℝ) (I : Set ℝ) :
    Convex ℝ {f : ℝ → ℝ | IsPhiAffineOn Φ I f} := by
  intro f hf g hg a b ha hb hab
  rw [Set.mem_ofPred_eq] at hf hg ⊢
  have hsum : IsPhiAffineOn (a • Φ + b • Φ) I (a • f + b • g) :=
    (hf.smul_of_nonneg ha).add (hg.smul_of_nonneg hb)
  have hΦ : a • Φ + b • Φ = Φ := by
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  rwa [hΦ] at hsum

/-! ### Relationship with approximate Hölder continuity and $\Phi$-convexity -/

/-- A function $f$ is $\Phi$-affine on $I$ if and only if both $f$ and $-f$ are $\Phi$-convex on
$I$. -/
theorem isPhiAffineOn_iff_isPhiConvexOn_and_neg {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsPhiAffineOn Φ I f ↔ IsPhiConvexOn Φ I f ∧ IsPhiConvexOn Φ I (-f) := by
  rw [isPhiAffineOn_iff, isPhiConvexOn_iff, isPhiConvexOn_iff]
  refine ⟨fun h ↦ ⟨fun x hx y hy t ht ↦ ?_, fun x hx y hy t ht ↦ ?_⟩,
      fun ⟨hf, hneg⟩ x hx y hy t ht ↦ ?_⟩
  · have hxy := (abs_le.mp (h x hx y hy t ht)).2
    linarith
  · have hxy := (abs_le.mp (h x hx y hy t ht)).1
    simp only [Pi.neg_apply]
    linarith
  · rw [abs_le]
    have h1 := hf x hx y hy t ht
    have h2 := hneg x hx y hy t ht
    simp only [Pi.neg_apply] at h2
    constructor <;> linarith

/-- Set-equality form of `isPhiAffineOn_iff_isPhiConvexOn_and_neg`:
$\mathscr{A}_\Phi(I) = \mathscr{C}_\Phi(I) \cap (-\mathscr{C}_\Phi(I))$. -/
theorem isPhiAffineOn_set_eq_inter_neg (Φ : ℝ → ℝ) (I : Set ℝ) :
    {f : ℝ → ℝ | IsPhiAffineOn Φ I f} =
      {f : ℝ → ℝ | IsPhiConvexOn Φ I f} ∩ Neg.neg ⁻¹' {f : ℝ → ℝ | IsPhiConvexOn Φ I f} := by
  ext f
  exact isPhiAffineOn_iff_isPhiConvexOn_and_neg

/-- Every $\Phi$-affine function on $I$ is $\Phi$-convex on $I$. -/
theorem IsPhiAffineOn.isPhiConvexOn {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiAffineOn Φ I f) : IsPhiConvexOn Φ I f :=
  (isPhiAffineOn_iff_isPhiConvexOn_and_neg.mp hf).1

/-- Every $\Phi$-Hölder function on a convex set $I \subseteq \mathbb{R}$ is $\Phi$-affine on
$I$. -/
theorem IsPhiHolderOn.isPhiAffineOn {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiHolderOn Φ I f) (hconv : Convex ℝ I) : IsPhiAffineOn Φ I f := by
  rw [isPhiAffineOn_iff]
  intro x hx y hy t ht
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hz : t * x + (1 - t) * y ∈ I := hconv hx hy ht.1 ht' (add_sub_cancel _ _)
  have h1 : |f (t * x + (1 - t) * y) - f x| ≤ Φ ((1 - t) * |x - y|) := by
    have h := isPhiHolderOn_iff.mp hf (t * x + (1 - t) * y) hz x hx
    rwa [show t * x + (1 - t) * y - x = -(1 - t) * (x - y) by ring,
      abs_mul, abs_neg, abs_of_nonneg ht'] at h
  have h2 : |f (t * x + (1 - t) * y) - f y| ≤ Φ (t * |x - y|) := by
    have h := isPhiHolderOn_iff.mp hf (t * x + (1 - t) * y) hz y hy
    rwa [show t * x + (1 - t) * y - y = t * (x - y) by ring,
      abs_mul, abs_of_nonneg ht.1] at h
  have hsplit : f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y =
      t * (f (t * x + (1 - t) * y) - f x) + (1 - t) * (f (t * x + (1 - t) * y) - f y) := by
    ring
  rw [hsplit]
  calc
    |t * (f (t * x + (1 - t) * y) - f x) + (1 - t) * (f (t * x + (1 - t) * y) - f y)|
      ≤ |t * (f (t * x + (1 - t) * y) - f x)| +
          |(1 - t) * (f (t * x + (1 - t) * y) - f y)| := abs_add_le _ _
    _ = t * |f (t * x + (1 - t) * y) - f x| + (1 - t) * |f (t * x + (1 - t) * y) - f y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg ht']
    _ ≤ t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ht.1) (mul_le_mul_of_nonneg_left h2 ht')

/-- Set-inclusion form of `IsPhiHolderOn.isPhiAffineOn`: on a convex set $I$,
$\mathscr{H}_\Phi(I) \subseteq \mathscr{A}_\Phi(I)$. -/
theorem isPhiHolderOn_subset_isPhiAffineOn (Φ : ℝ → ℝ) {I : Set ℝ} (hconv : Convex ℝ I) :
    {f : ℝ → ℝ | IsPhiHolderOn Φ I f} ⊆ {f : ℝ → ℝ | IsPhiAffineOn Φ I f} :=
  fun _ hf ↦ hf.isPhiAffineOn hconv

/-- Every $\Phi$-Hölder function on a convex set $I \subseteq \mathbb{R}$ is $\Phi$-convex on
$I$. -/
theorem IsPhiHolderOn.isPhiConvexOn {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiHolderOn Φ I f) (hconv : Convex ℝ I) : IsPhiConvexOn Φ I f :=
  (hf.isPhiAffineOn hconv).isPhiConvexOn

/-- The sum of a $\Phi$-Hölder function and a $\Psi$-convex function on a convex set $I$ is
$(\Phi + \Psi)$-convex on $I$. -/
theorem IsPhiHolderOn.add_isPhiConvexOn {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsPhiHolderOn Φ I f) (hg : IsPhiConvexOn Ψ I g) (hconv : Convex ℝ I) :
    IsPhiConvexOn (Φ + Ψ) I (f + g) :=
  (hf.isPhiConvexOn hconv).add hg

/-- The sum of a $\Phi$-Hölder function and a $\Psi$-affine function on a convex set $I$ is
$(\Phi + \Psi)$-affine on $I$. -/
theorem IsPhiHolderOn.add_isPhiAffineOn {Φ Ψ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsPhiHolderOn Φ I f) (hg : IsPhiAffineOn Ψ I g) (hconv : Convex ℝ I) :
    IsPhiAffineOn (Φ + Ψ) I (f + g) :=
  (hf.isPhiAffineOn hconv).add hg

/-- Set-inclusion form of `IsPhiHolderOn.add_isPhiConvexOn`: on a convex set $I$,
$\mathscr{H}_\Phi(I) + \mathscr{C}_\Psi(I) \subseteq \mathscr{C}_{\Phi + \Psi}(I)$. -/
theorem isPhiHolderOn_add_isPhiConvexOn_set (Φ Ψ : ℝ → ℝ) {I : Set ℝ} (hconv : Convex ℝ I) :
    {h : ℝ → ℝ | ∃ f g : ℝ → ℝ,
      IsPhiHolderOn Φ I f ∧ IsPhiConvexOn Ψ I g ∧ Set.EqOn h (f + g) I} ⊆
      {h : ℝ → ℝ | IsPhiConvexOn (Φ + Ψ) I h} := by
  rintro h ⟨f, g, hf, hg, hEq⟩
  exact (hf.add_isPhiConvexOn hg hconv).congr_fun hconv hEq.symm

/-- Set-inclusion form of `IsPhiHolderOn.add_isPhiAffineOn`: on a convex set $I$,
$\mathscr{H}_\Phi(I) + \mathscr{A}_\Psi(I) \subseteq \mathscr{A}_{\Phi + \Psi}(I)$. -/
theorem isPhiHolderOn_add_isPhiAffineOn_set (Φ Ψ : ℝ → ℝ) {I : Set ℝ} (hconv : Convex ℝ I) :
    {h : ℝ → ℝ | ∃ f g : ℝ → ℝ,
      IsPhiHolderOn Φ I f ∧ IsPhiAffineOn Ψ I g ∧ Set.EqOn h (f + g) I} ⊆
      {h : ℝ → ℝ | IsPhiAffineOn (Φ + Ψ) I h} := by
  rintro h ⟨f, g, hf, hg, hEq⟩
  exact (hf.add_isPhiAffineOn hg hconv).congr_fun hconv hEq.symm

/-! ### Closure under pointwise extrema, upper limits, and pointwise limits -/

/-- The pointwise supremum of a nonempty, pointwise bounded-above family of $\Phi$-convex functions
on $I$ is $\Phi$-convex on $I$. -/
theorem isPhiConvexOn_iSup {Φ : ℝ → ℝ} {I : Set ℝ} {ι : Type*} [Nonempty ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, IsPhiConvexOn Φ I (f i))
    (hbdd : ∀ x ∈ I, BddAbove (Set.range (fun i ↦ f i x))) :
    IsPhiConvexOn Φ I (fun x ↦ ⨆ i, f i x) := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  refine ciSup_le fun i ↦ ?_
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1 : t * f i x ≤ t * ⨆ j, f j x :=
    mul_le_mul_of_nonneg_left (le_ciSup (hbdd x hx) i) ht.1
  have h2 : (1 - t) * f i y ≤ (1 - t) * ⨆ j, f j y :=
    mul_le_mul_of_nonneg_left (le_ciSup (hbdd y hy) i) ht'
  linarith [isPhiConvexOn_iff.mp (hf i) x hx y hy t ht]

/-- Set-indexed pointwise supremum closure of $\Phi$-convexity on $I$. -/
theorem isPhiConvexOn_sSup {Φ : ℝ → ℝ} {I : Set ℝ} {F : Set (ℝ → ℝ)} (hne : F.Nonempty)
    (hF : ∀ f ∈ F, IsPhiConvexOn Φ I f)
    (hbdd : ∀ x ∈ I, BddAbove ((fun f : ℝ → ℝ ↦ f x) '' F)) :
    IsPhiConvexOn Φ I (fun x ↦ sSup ((fun f : ℝ → ℝ ↦ f x) '' F)) := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨f, hf_mem, rfl⟩
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1 : t * f x ≤ t * sSup ((fun g : ℝ → ℝ ↦ g x) '' F) :=
    mul_le_mul_of_nonneg_left (le_csSup (hbdd x hx) (Set.mem_image_of_mem _ hf_mem)) ht.1
  have h2 : (1 - t) * f y ≤ (1 - t) * sSup ((fun g : ℝ → ℝ ↦ g y) '' F) :=
    mul_le_mul_of_nonneg_left (le_csSup (hbdd y hy) (Set.mem_image_of_mem _ hf_mem)) ht'
  linarith [isPhiConvexOn_iff.mp (hF f hf_mem) x hx y hy t ht]

private lemma iInf_le_of_chain_aux {Φ : ℝ → ℝ} {I : Set ℝ} {ι : Type*} [Nonempty ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i, IsPhiConvexOn Φ I (f i))
    (hchain : ∀ i j, (∀ x ∈ I, f i x ≤ f j x) ∨ (∀ x ∈ I, f j x ≤ f i x))
    {x y t : ℝ} (hx : x ∈ I) (hy : y ∈ I) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hbddz : BddBelow (Set.range (fun i ↦ f i (t * x + (1 - t) * y)))) :
    ⨅ i, f i (t * x + (1 - t) * y) ≤
      t * (⨅ i, f i x) + (1 - t) * (⨅ i, f i y) +
        t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|) := by
  let z := t * x + (1 - t) * y
  let E := t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|)
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hpair : ∀ i j : ι, (⨅ m, f m z) ≤ t * f i x + (1 - t) * f j y + E := by
    intro i j
    obtain ⟨k, hkx, hky⟩ : ∃ k : ι, f k x ≤ f i x ∧ f k y ≤ f j y := by
      rcases hchain i j with hij | hji
      · exact ⟨i, le_rfl, hij y hy⟩
      · exact ⟨j, hji x hx, le_rfl⟩
    have hzk : (⨅ m, f m z) ≤ f k z := ciInf_le hbddz k
    have hfk := isPhiConvexOn_iff.mp (hf k) x hx y hy t ht
    have htx : t * f k x ≤ t * f i x := mul_le_mul_of_nonneg_left hkx ht.1
    have hty : (1 - t) * f k y ≤ (1 - t) * f j y := mul_le_mul_of_nonneg_left hky ht'
    linarith
  have hleft : ∀ j : ι, (⨅ m, f m z) ≤ t * (⨅ i, f i x) + (1 - t) * f j y + E := by
    intro j
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa only [zero_mul, zero_add] using hpair (Classical.arbitrary ι) j
    · have hdiv : ((⨅ m, f m z) - (1 - t) * f j y - E) / t ≤ ⨅ i, f i x :=
        le_ciInf fun i ↦ (div_le_iff₀ ht_pos).mpr (by linarith [hpair i j])
      have hmul := mul_le_mul_of_nonneg_left hdiv ht_pos.le
      rw [mul_div_cancel₀ _ ht_pos.ne'] at hmul
      linarith
  rcases eq_or_lt_of_le ht' with ht0 | ht'_pos
  · have ht1 : t = 1 := by linarith
    have h := hleft (Classical.arbitrary ι)
    dsimp only [z, E] at h
    simp only [ht1, sub_self, zero_mul, add_zero, one_mul] at h ⊢
    exact h
  · have hdiv : ((⨅ m, f m z) - t * (⨅ i, f i x) - E) / (1 - t) ≤ ⨅ j, f j y :=
      le_ciInf fun j ↦ (div_le_iff₀ ht'_pos).mpr (by linarith [hleft j])
    have hmul := mul_le_mul_of_nonneg_left hdiv ht'_pos.le
    rw [mul_div_cancel₀ _ ht'_pos.ne'] at hmul
    linarith

/-- The pointwise infimum of a nonempty, pointwise bounded-below chain of $\Phi$-convex functions
on a convex set $I$ is $\Phi$-convex on $I$. -/
theorem isPhiConvexOn_iInf_of_chain {Φ : ℝ → ℝ} {I : Set ℝ} (hconv : Convex ℝ I) {ι : Type*}
    [Nonempty ι] {f : ι → ℝ → ℝ} (hf : ∀ i, IsPhiConvexOn Φ I (f i))
    (hchain : ∀ i j, (∀ x ∈ I, f i x ≤ f j x) ∨ (∀ x ∈ I, f j x ≤ f i x))
    (hbdd : ∀ x ∈ I, BddBelow (Set.range (fun i ↦ f i x))) :
    IsPhiConvexOn Φ I (fun x ↦ ⨅ i, f i x) := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  have hz : t * x + (1 - t) * y ∈ I :=
    hconv hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  exact iInf_le_of_chain_aux hf hchain hx hy ht (hbdd _ hz)

/-- Set-indexed pointwise chain infimum closure of $\Phi$-convexity on a convex set $I$. -/
theorem isPhiConvexOn_sInf_of_chain {Φ : ℝ → ℝ} {I : Set ℝ} (hconv : Convex ℝ I)
    {F : Set (ℝ → ℝ)} (hne : F.Nonempty) (hF : ∀ f ∈ F, IsPhiConvexOn Φ I f)
    (hchain : ∀ f ∈ F, ∀ g ∈ F, (∀ x ∈ I, f x ≤ g x) ∨ (∀ x ∈ I, g x ≤ f x))
    (hbdd : ∀ x ∈ I, BddBelow ((fun f : ℝ → ℝ ↦ f x) '' F)) :
    IsPhiConvexOn Φ I (fun x ↦ sInf ((fun f : ℝ → ℝ ↦ f x) '' F)) := by
  have hsub : Nonempty F := hne.to_subtype
  have hEq : (fun x ↦ sInf ((fun f : ℝ → ℝ ↦ f x) '' F)) = fun x ↦ ⨅ f : F, f.1 x := by
    ext x
    rw [Set.image_eq_range]
    rfl
  rw [hEq]
  refine isPhiConvexOn_iInf_of_chain hconv (fun f ↦ hF f.1 f.2)
    (fun f g ↦ hchain f.1 f.2 g.1 g.2) fun x hx ↦ ?_
  simpa [Set.image_eq_range] using hbdd x hx

private lemma bddAbove_shift_of_isBoundedUnder {u : ℕ → ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u) (n : ℕ) :
    BddAbove (Set.range (fun k : ℕ ↦ u (n + k))) := by
  obtain ⟨M, hM⟩ := hbdd.eventually_le
  rw [Filter.eventually_atTop] at hM
  obtain ⟨N, hN⟩ := hM
  refine ⟨max M ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k ↦ u (n + k))), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ N
  · exact le_trans (Finset.le_sup' (fun j ↦ u (n + j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (le_max_right _ _)
  · exact (hN (n + k) (by omega)).trans (le_max_left _ _)

private lemma limsup_nat_eq_iInf_iSup {u : ℕ → ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u) :
    Filter.limsup u Filter.atTop = ⨅ n : ℕ, ⨆ k : ℕ, u (n + k) := by
  have hev : ∀ n : ℕ, ∀ᶠ m in Filter.atTop, u m ≤ ⨆ k : ℕ, u (n + k) := by
    intro n
    rw [Filter.eventually_atTop]
    refine ⟨n, fun m hm ↦ ?_⟩
    have hm_eq : n + (m - n) = m := Nat.add_sub_of_le hm
    simpa [hm_eq] using le_ciSup (bddAbove_shift_of_isBoundedUnder hbdd n) (m - n)
  have hbdd_inf : BddBelow (Set.range (fun n : ℕ ↦ ⨆ k : ℕ, u (n + k))) := by
    obtain ⟨c, hc⟩ := hcobdd
    refine ⟨c, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hc _ (Filter.eventually_map.mpr (hev n))
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun n ↦ Filter.limsup_le_of_le hcobdd (hev n)
  · refine Filter.le_limsup_of_le hbdd fun b hb ↦ ?_
    rw [Filter.eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    refine (ciInf_le hbdd_inf N).trans (ciSup_le fun k ↦ hN (N + k) (Nat.le_add_right N k))

/-- The pointwise `Filter.limsup` of a sequence of $\Phi$-convex functions on a convex set $I$,
assumed pointwise bounded above and cobounded below on $I$, is $\Phi$-convex on $I$. -/
theorem isPhiConvexOn_limsup {Φ : ℝ → ℝ} {I : Set ℝ} (hconv : Convex ℝ I) {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, IsPhiConvexOn Φ I (f n))
    (hbdd : ∀ x ∈ I, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ f n x))
    (hcobdd : ∀ x ∈ I, Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ f n x)) :
    IsPhiConvexOn Φ I (fun x ↦ Filter.limsup (fun n ↦ f n x) Filter.atTop) := by
  let g : ℕ → ℝ → ℝ := fun n x ↦ ⨆ k : ℕ, f (n + k) x
  have hg_conv : ∀ n : ℕ, IsPhiConvexOn Φ I (g n) := fun n ↦
    isPhiConvexOn_iSup (fun k ↦ hf (n + k))
      (fun x hx ↦ bddAbove_shift_of_isBoundedUnder (hbdd x hx) n)
  have hg_anti : ∀ {m n : ℕ}, m ≤ n → ∀ x ∈ I, g n x ≤ g m x := by
    intro m n hmn x hx
    refine ciSup_le fun k ↦ ?_
    have hidx : m + (n - m + k) = n + k := by omega
    simpa [g, hidx] using le_ciSup (bddAbove_shift_of_isBoundedUnder (hbdd x hx) m) (n - m + k)
  have hg_chain : ∀ m n : ℕ, (∀ x ∈ I, g m x ≤ g n x) ∨ (∀ x ∈ I, g n x ≤ g m x) := by
    intro m n
    rcases le_total m n with hmn | hnm
    · exact Or.inr (hg_anti hmn)
    · exact Or.inl (hg_anti hnm)
  have hg_bdd : ∀ x ∈ I, BddBelow (Set.range (fun n : ℕ ↦ g n x)) := by
    intro x hx
    obtain ⟨c, hc⟩ := hcobdd x hx
    refine ⟨c, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine hc _ (Filter.eventually_map.mpr ?_)
    rw [Filter.eventually_atTop]
    refine ⟨n, fun m hm ↦ ?_⟩
    have hm_eq : n + (m - n) = m := Nat.add_sub_of_le hm
    simpa [g, hm_eq] using le_ciSup (bddAbove_shift_of_isBoundedUnder (hbdd x hx) n) (m - n)
  have hinf : IsPhiConvexOn Φ I (fun x ↦ ⨅ n : ℕ, g n x) :=
    isPhiConvexOn_iInf_of_chain hconv hg_conv hg_chain hg_bdd
  refine hinf.congr_fun hconv fun x hx ↦ ?_
  exact (limsup_nat_eq_iInf_iSup (hbdd x hx) (hcobdd x hx)).symm

private lemma bddAbove_neg_range {ι : Type*} {u : ι → ℝ} (hbdd : BddBelow (Set.range u)) :
    BddAbove (Set.range (fun i ↦ -u i)) := by
  obtain ⟨c, hc⟩ := hbdd
  refine ⟨-c, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact neg_le_neg (hc ⟨i, rfl⟩)

private lemma bddBelow_neg_range {ι : Type*} {u : ι → ℝ} (hbdd : BddAbove (Set.range u)) :
    BddBelow (Set.range (fun i ↦ -u i)) := by
  obtain ⟨c, hc⟩ := hbdd
  refine ⟨-c, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact neg_le_neg (hc ⟨i, rfl⟩)

private lemma neg_iInf_eq_iSup_neg {ι : Type*} [Nonempty ι] {u : ι → ℝ}
    (hbdd : BddBelow (Set.range u)) : -(⨅ i, u i) = ⨆ i, -u i := by
  refine le_antisymm ?_ ?_
  · rw [neg_le]
    exact le_ciInf fun i ↦ neg_le.mp (le_ciSup (bddAbove_neg_range hbdd) i)
  · exact ciSup_le fun i ↦ neg_le_neg (ciInf_le hbdd i)

/-- The pointwise infimum of a nonempty, pointwise bounded-below chain of $\Phi$-affine functions
on $I$ is $\Phi$-affine on $I$. -/
theorem isPhiAffineOn_iInf_of_chain {Φ : ℝ → ℝ} {I : Set ℝ} {ι : Type*} [Nonempty ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i, IsPhiAffineOn Φ I (f i))
    (hchain : ∀ i j, (∀ x ∈ I, f i x ≤ f j x) ∨ (∀ x ∈ I, f j x ≤ f i x))
    (hbdd : ∀ x ∈ I, BddBelow (Set.range (fun i ↦ f i x))) :
    IsPhiAffineOn Φ I (fun x ↦ ⨅ i, f i x) := by
  rw [isPhiAffineOn_iff]
  intro x hx y hy t ht
  let z := t * x + (1 - t) * y
  let E := t * Φ ((1 - t) * |x - y|) + (1 - t) * Φ (t * |x - y|)
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  obtain ⟨cx, hcx⟩ := hbdd x hx
  obtain ⟨cy, hcy⟩ := hbdd y hy
  have hbddz : BddBelow (Set.range (fun i ↦ f i z)) := by
    refine ⟨t * cx + (1 - t) * cy - E, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hlow := (abs_le.mp (isPhiAffineOn_iff.mp (hf i) x hx y hy t ht)).1
    have hix : cx ≤ f i x := hcx ⟨i, rfl⟩
    have hiy : cy ≤ f i y := hcy ⟨i, rfl⟩
    have htx : t * cx ≤ t * f i x := mul_le_mul_of_nonneg_left hix ht.1
    have hty : (1 - t) * cy ≤ (1 - t) * f i y := mul_le_mul_of_nonneg_left hiy ht'
    linarith
  have hupper := iInf_le_of_chain_aux (fun i ↦ (hf i).isPhiConvexOn) hchain hx hy ht hbddz
  have hlower : t * (⨅ i, f i x) + (1 - t) * (⨅ i, f i y) - E ≤ ⨅ i, f i z := by
    refine le_ciInf fun i ↦ ?_
    have hlow := (abs_le.mp (isPhiAffineOn_iff.mp (hf i) x hx y hy t ht)).1
    have htx : t * (⨅ j, f j x) ≤ t * f i x :=
      mul_le_mul_of_nonneg_left (ciInf_le (hbdd x hx) i) ht.1
    have hty : (1 - t) * (⨅ j, f j y) ≤ (1 - t) * f i y :=
      mul_le_mul_of_nonneg_left (ciInf_le (hbdd y hy) i) ht'
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Set-indexed pointwise chain infimum closure of $\Phi$-affinity on $I$. -/
theorem isPhiAffineOn_sInf_of_chain {Φ : ℝ → ℝ} {I : Set ℝ} {F : Set (ℝ → ℝ)}
    (hne : F.Nonempty) (hF : ∀ f ∈ F, IsPhiAffineOn Φ I f)
    (hchain : ∀ f ∈ F, ∀ g ∈ F, (∀ x ∈ I, f x ≤ g x) ∨ (∀ x ∈ I, g x ≤ f x))
    (hbdd : ∀ x ∈ I, BddBelow ((fun f : ℝ → ℝ ↦ f x) '' F)) :
    IsPhiAffineOn Φ I (fun x ↦ sInf ((fun f : ℝ → ℝ ↦ f x) '' F)) := by
  have hsub : Nonempty F := hne.to_subtype
  have hEq : (fun x ↦ sInf ((fun f : ℝ → ℝ ↦ f x) '' F)) = fun x ↦ ⨅ f : F, f.1 x := by
    ext x
    rw [Set.image_eq_range]
    rfl
  rw [hEq]
  refine isPhiAffineOn_iInf_of_chain (fun f ↦ hF f.1 f.2)
    (fun f g ↦ hchain f.1 f.2 g.1 g.2) fun x hx ↦ ?_
  simpa [Set.image_eq_range] using hbdd x hx

/-- The pointwise supremum of a nonempty, pointwise bounded-above chain of $\Phi$-affine functions
on $I$ is $\Phi$-affine on $I$. -/
theorem isPhiAffineOn_iSup_of_chain {Φ : ℝ → ℝ} {I : Set ℝ} {ι : Type*} [Nonempty ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i, IsPhiAffineOn Φ I (f i))
    (hchain : ∀ i j, (∀ x ∈ I, f i x ≤ f j x) ∨ (∀ x ∈ I, f j x ≤ f i x))
    (hbdd : ∀ x ∈ I, BddAbove (Set.range (fun i ↦ f i x))) :
    IsPhiAffineOn Φ I (fun x ↦ ⨆ i, f i x) := by
  have hneg_chain : ∀ i j, (∀ x ∈ I, (-f i) x ≤ (-f j) x) ∨ (∀ x ∈ I, (-f j) x ≤ (-f i) x) := by
    intro i j
    rcases hchain i j with hij | hji
    · exact Or.inr fun x hx ↦ neg_le_neg (hij x hx)
    · exact Or.inl fun x hx ↦ neg_le_neg (hji x hx)
  have hneg_bdd : ∀ x ∈ I, BddBelow (Set.range (fun i ↦ (-f i) x)) :=
    fun x hx ↦ bddBelow_neg_range (hbdd x hx)
  have hinf := (isPhiAffineOn_iInf_of_chain (fun i ↦ (hf i).neg) hneg_chain hneg_bdd).neg
  have hEq : -(fun x ↦ ⨅ i, (-f i) x) = fun x ↦ ⨆ i, f i x := by
    ext x
    by_cases hbx : BddAbove (Set.range (fun i ↦ f i x))
    · simpa only [Pi.neg_apply, neg_neg] using neg_iInf_eq_iSup_neg (bddBelow_neg_range hbx)
    · have hnot : ¬ BddBelow (Set.range (fun i ↦ (-f i) x)) := by
        rintro ⟨c, hc⟩
        apply hbx
        refine ⟨-c, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact le_neg.mp (hc ⟨i, rfl⟩)
      simp only [Pi.neg_apply] at hnot ⊢
      rw [Real.iInf_of_not_bddBelow hnot, neg_zero, Real.iSup_of_not_bddAbove hbx]
  rwa [hEq] at hinf

/-- Set-indexed pointwise chain supremum closure of $\Phi$-affinity on $I$. -/
theorem isPhiAffineOn_sSup_of_chain {Φ : ℝ → ℝ} {I : Set ℝ} {F : Set (ℝ → ℝ)}
    (hne : F.Nonempty) (hF : ∀ f ∈ F, IsPhiAffineOn Φ I f)
    (hchain : ∀ f ∈ F, ∀ g ∈ F, (∀ x ∈ I, f x ≤ g x) ∨ (∀ x ∈ I, g x ≤ f x))
    (hbdd : ∀ x ∈ I, BddAbove ((fun f : ℝ → ℝ ↦ f x) '' F)) :
    IsPhiAffineOn Φ I (fun x ↦ sSup ((fun f : ℝ → ℝ ↦ f x) '' F)) := by
  have hsub : Nonempty F := hne.to_subtype
  have hEq : (fun x ↦ sSup ((fun f : ℝ → ℝ ↦ f x) '' F)) = fun x ↦ ⨆ f : F, f.1 x := by
    ext x
    rw [Set.image_eq_range]
    rfl
  rw [hEq]
  refine isPhiAffineOn_iSup_of_chain (fun f ↦ hF f.1 f.2)
    (fun f g ↦ hchain f.1 f.2 g.1 g.2) fun x hx ↦ ?_
  simpa [Set.image_eq_range] using hbdd x hx

/-- The pointwise limit on a convex set $I$ of a sequence of $\Phi$-affine functions on $I$ is
$\Phi$-affine on $I$. -/
theorem isPhiAffineOn_of_tendsto {Φ : ℝ → ℝ} {I : Set ℝ} (hconv : Convex ℝ I)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, IsPhiAffineOn Φ I (f n))
    (htend : ∀ x ∈ I, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 (g x))) :
    IsPhiAffineOn Φ I g := by
  rw [isPhiAffineOn_iff]
  intro x hx y hy t ht
  have hz : t * x + (1 - t) * y ∈ I :=
    hconv hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  have hlim : Filter.Tendsto
      (fun n ↦ |f n (t * x + (1 - t) * y) - t * f n x - (1 - t) * f n y|)
      Filter.atTop (𝓝 |g (t * x + (1 - t) * y) - t * g x - (1 - t) * g y|) :=
    (((htend _ hz).sub ((htend x hx).const_mul t)).sub ((htend y hy).const_mul (1 - t))).abs
  exact le_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ isPhiAffineOn_iff.mp (hf n) x hx y hy t ht)

/-! ### Composition with monotone sublinear functions -/

/-- If $\Phi \in \mathscr{E}_0(I)$, $f$ is $\Phi$-convex on $I$, and
$g : \mathbb{R} \to \mathbb{R}_{\ge 0}$ is monotone and sublinear, then
$g \circ \Phi \in \mathscr{E}_0(I)$ and $g \circ f$ is $(g \circ \Phi)$-convex on $I$. -/
theorem IsPhiConvexOn.comp_monotone_isSublinear {I : Set ℝ} {Φ f g : ℝ → ℝ}
    (hΦ : IsZeroErrorFun I Φ) (hf : IsPhiConvexOn Φ I f)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_mono : Monotone g) (hg_sub : IsSublinear g) :
    IsZeroErrorFun I (g ∘ Φ) ∧ IsPhiConvexOn (g ∘ Φ) I (g ∘ f) := by
  refine ⟨isZeroErrorFun_iff.mpr ⟨isErrorFun_iff.mpr fun t _ ↦ hg_nonneg (Φ t), ?_⟩, ?_⟩
  · rw [Function.comp_apply, (isZeroErrorFun_iff.mp hΦ).2, hg_sub.map_zero]
  · rw [isPhiConvexOn_iff]
    intro x hx y hy t ht
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hfx : f (t * x + (1 - t) * y) ≤
        t * (f x + Φ ((1 - t) * |x - y|)) + (1 - t) * (f y + Φ (t * |x - y|)) := by
      have h := isPhiConvexOn_iff.mp hf x hx y hy t ht
      linarith
    have h1 := hg_mono hfx
    have h2 : g (t * (f x + Φ ((1 - t) * |x - y|)) + (1 - t) * (f y + Φ (t * |x - y|))) ≤
        g (t * (f x + Φ ((1 - t) * |x - y|))) + g ((1 - t) * (f y + Φ (t * |x - y|))) :=
      hg_sub.subadditive _ _
    have h3 : g (t * (f x + Φ ((1 - t) * |x - y|))) =
        t * g (f x + Φ ((1 - t) * |x - y|)) :=
      hg_sub.map_mul_of_nonneg ht.1 _
    have h4 : g ((1 - t) * (f y + Φ (t * |x - y|))) =
        (1 - t) * g (f y + Φ (t * |x - y|)) :=
      hg_sub.map_mul_of_nonneg ht' _
    have h5 : t * g (f x + Φ ((1 - t) * |x - y|)) ≤
        t * (g (f x) + g (Φ ((1 - t) * |x - y|))) :=
      mul_le_mul_of_nonneg_left (hg_sub.subadditive _ _) ht.1
    have h6 : (1 - t) * g (f y + Φ (t * |x - y|)) ≤
        (1 - t) * (g (f y) + g (Φ (t * |x - y|))) :=
      mul_le_mul_of_nonneg_left (hg_sub.subadditive _ _) ht'
    simp only [Function.comp_apply]
    linarith

private lemma isSublinear_max_zero : IsSublinear (fun y : ℝ ↦ max y 0) := by
  rw [isSublinear_iff]
  refine ⟨fun a b ↦ max_le (add_le_add (le_max_left a 0) (le_max_left b 0))
    (add_nonneg (le_max_right a 0) (le_max_right b 0)), fun c y hc ↦ ?_⟩
  rw [mul_max_of_nonneg y 0 hc, mul_zero]

/-- Concrete non-degenerate witness for monotone sublinear composition: applying
$y \mapsto \max(y, 0)$ to the sign-changing $(t \mapsto t^2)$-convex function $x \mapsto x^2 - 1$ on
$(-1, 2)$ yields a $(t \mapsto t^2)$-convex function $x \mapsto \max(x^2 - 1, 0)$ on $(-1, 2)$. -/
theorem isPhiConvexOn_max_zero_sq_sub_one :
    IsPhiConvexOn (fun t ↦ t ^ 2) (Set.Ioo (-1 : ℝ) 2) (fun x ↦ max (x ^ 2 - 1) 0) := by
  let g : ℝ → ℝ := fun y ↦ max y 0
  have hΦ : IsZeroErrorFun (Set.Ioo (-1 : ℝ) 2) (fun t ↦ t ^ 2) :=
    isZeroErrorFun_iff.mpr ⟨isErrorFun_iff.mpr fun t _ ↦ sq_nonneg t, by norm_num⟩
  have hf : IsPhiConvexOn (fun t ↦ t ^ 2) (Set.Ioo (-1 : ℝ) 2) (fun x ↦ x ^ 2 - 1) := by
    rw [isPhiConvexOn_iff]
    intro x hx y hy t ht
    have hsq := isPhiConvexOn_iff.mp isPhiConvexOn_sq_Ioo x hx y hy t ht
    linarith
  have hcomp := (hf.comp_monotone_isSublinear hΦ (fun y ↦ le_max_right y 0)
    (fun _ _ h ↦ max_le_max_right 0 h) isSublinear_max_zero).2
  have hΦ_eq : g ∘ (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t ^ 2 := by
    ext t
    exact max_eq_left (sq_nonneg t)
  rwa [hΦ_eq] at hcomp

/-- Applying $y \mapsto \max(y, 0)$ to the $\mathrm{id}$-affine function $x \mapsto 1 - |x|$ yields
an $\mathrm{id}$-convex function $x \mapsto \max(1 - |x|, 0)$ on $\mathbb{R}$. -/
theorem isPhiConvexOn_max_zero_one_sub_abs :
    IsPhiConvexOn id Set.univ (fun x : ℝ ↦ max (1 - |x|) 0) := by
  have hid : IsZeroErrorFun Set.univ id :=
    isZeroErrorFun_iff.mpr ⟨isErrorFun_iff.mpr fun t ht ↦ (mem_errorDom_iff.mp ht).1, rfl⟩
  have h1 : IsPhiAffineOn 0 Set.univ (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isPhiAffineOn_zero_iff_exists_affine convex_univ).mpr ⟨0, 1, fun _ _ ↦ by ring⟩
  have hsub_abs : IsPhiAffineOn (0 + id) Set.univ ((fun _ : ℝ ↦ (1 : ℝ)) + fun x : ℝ ↦ -|x|) :=
    h1.add isPhiAffineOn_abs_univ.neg
  have hf : IsPhiConvexOn id Set.univ (fun x : ℝ ↦ 1 - |x|) := by
    have hf_aff := hsub_abs.isPhiConvexOn
    have hEq : ((fun _ : ℝ ↦ (1 : ℝ)) + fun x : ℝ ↦ -|x|) = fun x : ℝ ↦ 1 - |x| := by
      ext x
      simp only [Pi.add_apply, sub_eq_add_neg]
    rwa [zero_add, hEq] at hf_aff
  have hcomp := (hf.comp_monotone_isSublinear hid (fun y ↦ le_max_right y 0)
    (fun _ _ h ↦ max_le_max_right 0 h) isSublinear_max_zero).2
  refine hcomp.congr isOpen_univ convex_univ ?_ (Set.eqOn_refl _ _)
  intro t ht
  exact max_eq_left (mem_errorDom_iff.mp ht).1

/-- The $\mathrm{id}$-convex function $x \mapsto \max(1 - |x|, 0)$ is not classically convex on
$\mathbb{R}$, showing that monotone sublinear composition produces genuinely non-convex
approximately convex functions. -/
theorem not_convexOn_max_zero_one_sub_abs :
    ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ max (1 - |x|) 0) := by
  intro h
  have hmid := @h.2 (-1) (Set.mem_univ (-1)) 1 (Set.mem_univ 1) (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at hmid

end Papers.arxiv_2012_12066

end
