module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", arXiv:2006.04124 (v1), https://arxiv.org/abs/2006.04124.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Optimization.IntegerProgramming.BitPrecision.Truncation
public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Rat.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Foundational Definitions for Branching and Cutting-Plane Proofs

This module formalizes the basic geometric, bit-complexity, and proof-system definitions from
Sections 1 and 2 of Dadush and Tiwari, *"On the Complexity of Branching Proofs"*
(`arXiv:2006.04124v1`):

- Coordinate $\ell_1$ and $\ell_\infty$ norms (`realL1Norm`, `intLinfNorm`), scaled $\ell_1$ balls
  `l1Ball`, halfspaces (`halfspace`), and hyperplanes (`hyperplane`).
- Support functions (`supportFun`), supporting hyperplanes (`supportingHyperplane`), and exposed
  maximizing faces (`supportFace`), bridged directly to `ConvexBody.supportFun` and
  `ConvexBody.supportFace`.
- Binary bit-size (`ratBitSize`, `vecBitSize`, `matBitSize`) matching
  $1 + \lceil \log_2(|p| + 1) \rceil + \lceil \log_2(q + 1) \rceil$ via `Int.bitLength`.
- General branching proofs (`BranchingTree`, `BranchingTree.IsProofFor`, `BranchingTree.bitSize`),
  certified branching proofs with leaf Farkas multipliers (`CertifiedBranchingTree`,
  `CertifiedBranchingTree.IsProofFor`, `CertifiedBranchingTree.sparseBitSize`,
  `CertifiedBranchingTree.denseBitSize`), and enumerative branching proofs (`EnumBranchingTree`,
  `EnumBranchingTree.IsProofFor`).
- Chvátal–Gomory halfspaces and iterated cut application (`cgHalfspace`, `cgCut`, `cgCutList`),
  bridged to `elemCGClosure` and `iteratedCGClosure`.

## Main declarations

- `realL1Norm`, `intLinfNorm`, `l1Ball`, `halfspace`, `hyperplane`.
- `supportFun`, `supportingHyperplane`, `supportFace`, `supportFun_eq_convexBody_supportFun`.
- `ratBitSize`, `ratBitSize_eq_ceil_logb`, `vecBitSize`, `matBitSize`, `intIneqBitSize`.
- `BranchingTree`, `CertifiedBranchingTree`, `EnumBranchingTree`.
- `cgHalfspace`, `cgCut`, `cgCutList`, `iteratedCGClosure_subset_cgCutList`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`), Section 2:
  - Definitions 2.1–2.2: halfspace, hyperplane, support function, and supporting face;
  - Section 2.1, Definition 2.3 (Bit-size): `ratBitSize`, `vecBitSize`, `matBitSize`, tree
    bit-sizes;
  - Section 2.2, Definitions 2.4–2.6: Branching Proof, Certified Branching Proof, and Enumerative
    Branching Proof;
  - Section 2.5, Definition 2.13: Chvátal–Gomory Cut (`cgHalfspace`, `cgCut`, `cgCutList`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_04124

/-! ### Coordinate norms, balls, halfspaces, and hyperplanes -/

section GeometryBasics

/-- Real vector cast of an integer coordinate vector `a : Fin n → ℤ`. -/
def intToReal {n : ℕ} (a : Fin n → ℤ) : Fin n → ℝ :=
  fun i ↦ (a i : ℝ)

/-- Definitional unfolding of `intToReal`. -/
lemma intToReal_def {n : ℕ} (a : Fin n → ℤ) :
    intToReal a = fun i ↦ (a i : ℝ) :=
  rfl

/-- Coordinate evaluation of `intToReal`. -/
@[simp, grind =]
lemma intToReal_apply {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    intToReal a i = (a i : ℝ) :=
  rfl

/-- Negation commutes with `intToReal`. -/
@[simp]
lemma intToReal_neg {n : ℕ} (a : Fin n → ℤ) :
    intToReal (-a) = -intToReal a := by
  ext i
  simp

/-- Addition commutes with `intToReal`. -/
@[simp]
lemma intToReal_add {n : ℕ} (a b : Fin n → ℤ) :
    intToReal (a + b) = intToReal a + intToReal b := by
  ext i
  simp

/-- Subtraction commutes with `intToReal`. -/
@[simp]
lemma intToReal_sub {n : ℕ} (a b : Fin n → ℤ) :
    intToReal (a - b) = intToReal a - intToReal b := by
  ext i
  simp

/-- Integer scalar multiplication commutes with `intToReal`. -/
lemma intToReal_smul {n : ℕ} (c : ℤ) (a : Fin n → ℤ) :
    intToReal (c • a) = (c : ℝ) • intToReal a := by
  ext i
  simp

/-- The $\ell_1$ norm $\|x\|_1 = \sum_{i=1}^n |x_i|$ on $\mathbb{R}^n$. -/
def realL1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i|

/-- Definitional unfolding of `realL1Norm`. -/
lemma realL1Norm_def {n : ℕ} (x : Fin n → ℝ) :
    realL1Norm x = ∑ i : Fin n, |x i| :=
  rfl

/-- Nonnegativity of `realL1Norm`. -/
@[simp]
lemma realL1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ realL1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-- The scaled $\ell_1$ ball $R \mathbb{B}_1^n = \{x \in \mathbb{R}^n : \|x\|_1 \le R\}$. -/
def l1Ball (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  {x | realL1Norm x ≤ R}

/-- Definitional unfolding of `l1Ball`. -/
lemma l1Ball_def (n : ℕ) (R : ℝ) :
    l1Ball n R = {x | realL1Norm x ≤ R} :=
  rfl

/-- Membership in `l1Ball`. -/
@[simp, grind =]
lemma mem_l1Ball_iff {n : ℕ} {R : ℝ} {x : Fin n → ℝ} :
    x ∈ l1Ball n R ↔ realL1Norm x ≤ R :=
  Iff.rfl

/-- Exact integer $\ell_\infty$ norm $\|a\|_\infty = \max_i |a_i|$ on $\mathbb{Z}^n$. -/
def intLinfNorm {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (a i).natAbs

/-- Definitional unfolding of `intLinfNorm`. -/
lemma intLinfNorm_def {n : ℕ} (a : Fin n → ℤ) :
    intLinfNorm a = Finset.univ.sup fun i : Fin n ↦ (a i).natAbs :=
  rfl

/-- Coordinate bound for `intLinfNorm`. -/
lemma natAbs_le_intLinfNorm {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    (a i).natAbs ≤ intLinfNorm a :=
  Finset.le_sup (f := fun j : Fin n ↦ (a j).natAbs) (Finset.mem_univ i)

/-- Characterization of `intLinfNorm a ≤ k`. -/
lemma intLinfNorm_le_iff {n : ℕ} {a : Fin n → ℤ} {k : ℕ} :
    intLinfNorm a ≤ k ↔ ∀ i : Fin n, (a i).natAbs ≤ k := by
  simp [intLinfNorm_def]

/-- Negation preserves `intLinfNorm`. -/
@[simp]
lemma intLinfNorm_neg {n : ℕ} (a : Fin n → ℤ) :
    intLinfNorm (-a) = intLinfNorm a := by
  simp [intLinfNorm_def]

/-- `intLinfNorm a = 0` if and only if `a = 0`. -/
@[simp]
lemma intLinfNorm_eq_zero_iff {n : ℕ} {a : Fin n → ℤ} :
    intLinfNorm a = 0 ↔ a = 0 := by
  rw [← Nat.le_zero, intLinfNorm_le_iff]
  simp [funext_iff]

/-- Real sup norm of `intToReal a` equals `(intLinfNorm a : ℝ)`. -/
lemma norm_intToReal_eq {n : ℕ} (a : Fin n → ℤ) :
    ‖intToReal a‖ = (intLinfNorm a : ℝ) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, intToReal_apply, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast natAbs_le_intLinfNorm a i
  · rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with hemp | hne
    · simp [intLinfNorm_def, hemp]
    · obtain ⟨i, _, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin n ↦ (a j).natAbs)
      rw [intLinfNorm_def, hi]
      have hnorm := norm_le_pi_norm (intToReal a) i
      rw [Real.norm_eq_abs, intToReal_apply, ← Int.cast_abs, Int.abs_eq_natAbs] at hnorm
      exact hnorm

/-- Hölder inequality $|a \cdot x| \le \|a\|_\infty \|x\|_1$ on $\mathbb{R}^n$. -/
lemma abs_dotProduct_le_norm_mul_realL1Norm {n : ℕ} (a x : Fin n → ℝ) :
    |a ⬝ᵥ x| ≤ ‖a‖ * realL1Norm x := by
  calc |a ⬝ᵥ x|
      = |∑ i : Fin n, a i * x i| := rfl
    _ ≤ ∑ i : Fin n, |a i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |a i| * |x i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : Fin n, ‖a‖ * |x i| := by
        gcongr with i
        simpa [Real.norm_eq_abs] using norm_le_pi_norm a i
    _ = ‖a‖ * realL1Norm x := by rw [← Finset.mul_sum, realL1Norm_def]

/-- Hölder bound for integer normals: $|a \cdot x| \le \|a\|_\infty \|x\|_1$. -/
lemma abs_intToReal_dotProduct_le {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    |intToReal a ⬝ᵥ x| ≤ (intLinfNorm a : ℝ) * realL1Norm x := by
  simpa [norm_intToReal_eq] using abs_dotProduct_le_norm_mul_realL1Norm (intToReal a) x

/-- Halfspace $H_{a, b} = \{x \in \mathbb{R}^n : a \cdot x \le b\}$. -/
def halfspace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | a ⬝ᵥ x ≤ b}

/-- Definitional unfolding of `halfspace`. -/
lemma halfspace_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    halfspace a b = {x | a ⬝ᵥ x ≤ b} :=
  rfl

/-- Membership in `halfspace`. -/
@[simp, grind =]
lemma mem_halfspace_iff {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    x ∈ halfspace a b ↔ a ⬝ᵥ x ≤ b :=
  Iff.rfl

/-- Halfspaces are closed in $\mathbb{R}^n$. -/
lemma isClosed_halfspace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    IsClosed (halfspace a b) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ a ⬝ᵥ x) := by
    simp only [dotProduct]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  exact isClosed_Iic.preimage hcont

/-- Halfspaces are convex in $\mathbb{R}^n$. -/
lemma convex_halfspace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    Convex ℝ (halfspace a b) := by
  intro x hx y hy u v hu hv huv
  simp only [mem_halfspace_iff] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc u * (a ⬝ᵥ x) + v * (a ⬝ᵥ y)
      ≤ u * b + v * b := by gcongr
    _ = (u + v) * b := by ring
    _ = b := by rw [huv, one_mul]

/-- Hyperplane $H^=_{a, b} = \{x \in \mathbb{R}^n : a \cdot x = b\}$. -/
def hyperplane {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | a ⬝ᵥ x = b}

/-- Definitional unfolding of `hyperplane`. -/
lemma hyperplane_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    hyperplane a b = {x | a ⬝ᵥ x = b} :=
  rfl

/-- Membership in `hyperplane`. -/
@[simp, grind =]
lemma mem_hyperplane_iff {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    x ∈ hyperplane a b ↔ a ⬝ᵥ x = b :=
  Iff.rfl

/-- Hyperplanes are closed in $\mathbb{R}^n$. -/
lemma isClosed_hyperplane {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    IsClosed (hyperplane a b) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ a ⬝ᵥ x) := by
    simp only [dotProduct]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  exact isClosed_singleton.preimage hcont

/-- Hyperplanes are convex in $\mathbb{R}^n$. -/
lemma convex_hyperplane {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    Convex ℝ (hyperplane a b) := by
  intro x hx y hy u v hu hv huv
  simp only [mem_hyperplane_iff] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx, hy]
  calc u * b + v * b = (u + v) * b := by ring
    _ = b := by rw [huv, one_mul]

end GeometryBasics

/-! ### Support functions and supporting faces -/

section SupportFunctions

/-- Dot-product continuous linear functional on `Fin n → ℝ`. -/
def dotDual {n : ℕ} (a : Fin n → ℝ) : StrongDual ℝ (Fin n → ℝ) :=
  { toFun := fun x ↦ a ⬝ᵥ x
    map_add' := fun x y ↦ dotProduct_add a x y
    map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul]
    cont := by
      simp only [dotProduct]
      exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i) }

@[simp]
lemma dotDual_apply {n : ℕ} (a x : Fin n → ℝ) :
    dotDual a x = a ⬝ᵥ x :=
  rfl

/-- Support function $h_K(a) = \sup_{x \in K} a \cdot x$ for $K \subseteq \mathbb{R}^n$.
For nonempty compact $K$, this coincides with `ConvexBody.supportFun`. -/
noncomputable def supportFun {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) : ℝ :=
  sSup ((fun x ↦ a ⬝ᵥ x) '' K)

/-- Definitional unfolding of `supportFun`. -/
lemma supportFun_def {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) :
    supportFun K a = sSup ((fun x ↦ a ⬝ᵥ x) '' K) :=
  rfl

/-- Supporting hyperplane $H^=_K(a) = \{x \in \mathbb{R}^n : a \cdot x = h_K(a)\}$. -/
noncomputable def supportingHyperplane {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  hyperplane a (supportFun K a)

/-- Definitional unfolding of `supportingHyperplane`. -/
lemma supportingHyperplane_def {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) :
    supportingHyperplane K a = hyperplane a (supportFun K a) :=
  rfl

/-- Membership in `supportingHyperplane`. -/
@[simp, grind =]
lemma mem_supportingHyperplane_iff {n : ℕ} {K : Set (Fin n → ℝ)} {a x : Fin n → ℝ} :
    x ∈ supportingHyperplane K a ↔ a ⬝ᵥ x = supportFun K a :=
  Iff.rfl

/-- Supporting face $F_K(a) = K \cap H^=_K(a)$ of maximizers of $a \cdot x$ on $K$. -/
noncomputable def supportFace {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  K ∩ supportingHyperplane K a

/-- Definitional unfolding of `supportFace`. -/
lemma supportFace_def {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) :
    supportFace K a = K ∩ supportingHyperplane K a :=
  rfl

/-- Membership in `supportFace`. -/
@[simp, grind =]
lemma mem_supportFace_iff {n : ℕ} {K : Set (Fin n → ℝ)} {a x : Fin n → ℝ} :
    x ∈ supportFace K a ↔ x ∈ K ∧ a ⬝ᵥ x = supportFun K a :=
  Iff.rfl

/-- For a nonempty compact convex body `K`, `supportFun K a` agrees with `ConvexBody.supportFun`. -/
lemma supportFun_eq_convexBody_supportFun {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (a : Fin n → ℝ) :
    supportFun K a = ConvexBody.supportFun ⟨K, hK_conv, hK_cpt, hK_ne⟩ (dotDual a) := by
  rw [supportFun_def, ConvexBody.supportFun_def]
  rfl

/-- For a nonempty compact convex body `K`, `supportFace K a` agrees with
`ConvexBody.supportFace`. -/
lemma supportFace_eq_convexBody_supportFace {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (a : Fin n → ℝ) :
    supportFace K a = ConvexBody.supportFace ⟨K, hK_conv, hK_cpt, hK_ne⟩ (dotDual a) := by
  rw [supportFace_def, ConvexBody.supportFace_def,
    ← supportFun_eq_convexBody_supportFun hK_ne hK_cpt hK_conv a]
  rfl

/-- On any compact set $K$, every point $x \in K$ satisfies $a \cdot x \le h_K(a)$. -/
lemma dotProduct_le_supportFun {n : ℕ} {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K)
    (a : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ K) :
    a ⬝ᵥ x ≤ supportFun K a := by
  have himg_cpt : IsCompact ((fun y ↦ a ⬝ᵥ y) '' K) := hK_cpt.image (dotDual a).continuous
  exact le_csSup himg_cpt.bddAbove ⟨x, hx, rfl⟩

/-- On a nonempty compact set $K$, $h_K(a) \le c$ iff $a \cdot x \le c$ for all $x \in K$. -/
lemma supportFun_le_iff {n : ℕ} {K : Set (Fin n → ℝ)} (hK_ne : K.Nonempty)
    (hK_cpt : IsCompact K) (a : Fin n → ℝ) {c : ℝ} :
    supportFun K a ≤ c ↔ ∀ x ∈ K, a ⬝ᵥ x ≤ c := by
  have himg_ne : ((fun y ↦ a ⬝ᵥ y) '' K).Nonempty := hK_ne.image _
  have himg_cpt : IsCompact ((fun y ↦ a ⬝ᵥ y) '' K) := hK_cpt.image (dotDual a).continuous
  refine ⟨fun hc x hx ↦ (dotProduct_le_supportFun hK_cpt a hx).trans hc, fun hc ↦ ?_⟩
  refine csSup_le himg_ne ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

/-- On a nonempty compact set $K$, `supportFace K a` is nonempty (the maximum is attained). -/
lemma exists_mem_supportFace {n : ℕ} {K : Set (Fin n → ℝ)} (hK_ne : K.Nonempty)
    (hK_cpt : IsCompact K) (a : Fin n → ℝ) :
    ∃ x, x ∈ supportFace K a := by
  have himg_ne : ((fun y ↦ a ⬝ᵥ y) '' K).Nonempty := hK_ne.image _
  have himg_cpt : IsCompact ((fun y ↦ a ⬝ᵥ y) '' K) := hK_cpt.image (dotDual a).continuous
  obtain ⟨y, ⟨x, hx, rfl⟩, hmax⟩ := himg_cpt.exists_isMaxOn himg_ne continuousOn_id
  refine ⟨x, hx, le_antisymm (le_csSup himg_cpt.bddAbove ⟨x, hx, rfl⟩) ?_⟩
  refine csSup_le himg_ne ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hmax ⟨z, hz, rfl⟩

/-- Monotonicity of `supportFun` under set inclusion on nonempty compact sets. -/
lemma supportFun_mono {n : ℕ} {K₁ K₂ : Set (Fin n → ℝ)} (hK₁_ne : K₁.Nonempty)
    (hK₂_cpt : IsCompact K₂) (hsub : K₁ ⊆ K₂) (a : Fin n → ℝ) :
    supportFun K₁ a ≤ supportFun K₂ a := by
  refine csSup_le (hK₁_ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact dotProduct_le_supportFun hK₂_cpt a (hsub hx)

/-- `supportFace K a` is compact whenever `K` is compact. -/
lemma isCompact_supportFace {n : ℕ} {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K)
    (a : Fin n → ℝ) :
    IsCompact (supportFace K a) :=
  hK_cpt.inter_right (isClosed_hyperplane a (supportFun K a))

/-- `supportFace K a` is convex whenever `K` is convex. -/
lemma convex_supportFace {n : ℕ} {K : Set (Fin n → ℝ)} (hK_conv : Convex ℝ K)
    (a : Fin n → ℝ) :
    Convex ℝ (supportFace K a) :=
  hK_conv.inter (convex_hyperplane a (supportFun K a))

end SupportFunctions

/-! ### Binary bit-size of rationals, vectors, and matrices -/

section BitSizes

/-- Binary bit-size of a rational number $r = p / q$ in lowest terms ($q > 0$):
$\langle r \rangle = 1 + \lceil \log_2(|p| + 1) \rceil + \lceil \log_2(q + 1) \rceil$. -/
def ratBitSize (r : ℚ) : ℕ :=
  1 + r.num.natAbs.size + r.den.size

/-- Definitional unfolding of `ratBitSize`. -/
lemma ratBitSize_def (r : ℚ) :
    ratBitSize r = 1 + r.num.natAbs.size + r.den.size :=
  rfl

/-- Exact agreement between `ratBitSize r` and $1 + \lceil \log_2(|p| + 1) \rceil +
\lceil \log_2(q + 1) \rceil$. -/
theorem ratBitSize_eq_ceil_logb (r : ℚ) :
    ratBitSize r =
      1 + ⌈Real.logb 2 (|(r.num : ℝ)| + 1)⌉₊ + ⌈Real.logb 2 ((r.den : ℝ) + 1)⌉₊ := by
  rw [ratBitSize_def, PaperLib.Int.ceil_logb_two_abs_add_one_eq_bitLength,
    PaperLib.Int.bitLength_def]
  have hden : ⌈Real.logb 2 ((r.den : ℝ) + 1)⌉₊ = r.den.size := by
    have hcast : ((r.den : ℝ) + 1) = |((r.den : ℤ) : ℝ)| + 1 := by simp
    rw [hcast, PaperLib.Int.ceil_logb_two_abs_add_one_eq_bitLength,
      PaperLib.Int.bitLength_natCast]
  rw [hden]

/-- Every rational number has positive bit-size (`2 ≤ ratBitSize r`). -/
lemma two_le_ratBitSize (r : ℚ) : 2 ≤ ratBitSize r := by
  have hden : 1 ≤ r.den.size := Nat.size_le_size r.pos
  rw [ratBitSize_def]
  omega

/-- Numerator magnitude bound
$|r.\mathrm{num}| < 2^{r.\mathrm{num}.\mathrm{natAbs}.\mathrm{size}}$. -/
lemma natAbs_num_lt_two_pow (r : ℚ) :
    r.num.natAbs < 2 ^ r.num.natAbs.size :=
  Nat.lt_size_self r.num.natAbs

/-- Denominator magnitude bound $r.\mathrm{den} < 2^{r.\mathrm{den}.\mathrm{size}}$. -/
lemma den_lt_two_pow (r : ℚ) :
    r.den < 2 ^ r.den.size :=
  Nat.lt_size_self r.den

/-- Magnitude bound $|r| < 2^{\langle r \rangle}$ for every rational number $r$. -/
lemma abs_rat_lt_two_pow_ratBitSize (r : ℚ) :
    |(r : ℝ)| < (2 : ℝ) ^ ratBitSize r := by
  have hnum : |(r.num : ℝ)| < (2 : ℝ) ^ r.num.natAbs.size := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast natAbs_num_lt_two_pow r
  have hden1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hrat : |(r : ℝ)| = |(r.num : ℝ)| / (r.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos hden_pos]
  rw [hrat]
  calc |(r.num : ℝ)| / (r.den : ℝ)
      ≤ |(r.num : ℝ)| := div_le_self (abs_nonneg _) hden1
    _ < (2 : ℝ) ^ r.num.natAbs.size := hnum
    _ ≤ (2 : ℝ) ^ ratBitSize r := by
        gcongr
        · norm_num
        · rw [ratBitSize_def]
          omega

/-- Binary bit-size of a rational vector $c \in \mathbb{Q}^n$:
$\langle c \rangle = n + \sum_{i=1}^n \langle c_i \rangle$. -/
def vecBitSize {n : ℕ} (c : Fin n → ℚ) : ℕ :=
  n + ∑ i : Fin n, ratBitSize (c i)

/-- Definitional unfolding of `vecBitSize`. -/
lemma vecBitSize_def {n : ℕ} (c : Fin n → ℚ) :
    vecBitSize c = n + ∑ i : Fin n, ratBitSize (c i) :=
  rfl

/-- Binary bit-size of a rational matrix $A \in \mathbb{Q}^{m \times n}$:
$\langle A \rangle = m n + \sum_{i=1}^m \sum_{j=1}^n \langle A_{ij} \rangle$. -/
def matBitSize {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  m * n + ∑ i : Fin m, ∑ j : Fin n, ratBitSize (A i j)

/-- Definitional unfolding of `matBitSize`. -/
lemma matBitSize_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    matBitSize A = m * n + ∑ i : Fin m, ∑ j : Fin n, ratBitSize (A i j) :=
  rfl

/-- Binary bit-size of an integer inequality $a \cdot x \le b$ ($a \in \mathbb{Z}^n$,
$b \in \mathbb{Z}$). -/
def intIneqBitSize {n : ℕ} (a : Fin n → ℤ) (b : ℤ) : ℕ :=
  vecBitSize (fun i ↦ (a i : ℚ)) + ratBitSize (b : ℚ)

/-- Definitional unfolding of `intIneqBitSize`. -/
lemma intIneqBitSize_def {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    intIneqBitSize a b = vecBitSize (fun i ↦ (a i : ℚ)) + ratBitSize (b : ℚ) :=
  rfl

/-- Bound on `ratBitSize (z : ℚ)` in terms of `z.natAbs.size`. -/
lemma ratBitSize_intCast_eq (z : ℤ) :
    ratBitSize (z : ℚ) = 2 + z.natAbs.size := by
  simp only [ratBitSize_def, Rat.num_intCast, Rat.den_intCast]
  have h1 : (1 : ℕ).size = 1 := rfl
  rw [h1]
  omega

/-- Upper bound on `intIneqBitSize a b` in terms of `intLinfNorm a` and `b.natAbs`. -/
lemma intIneqBitSize_le {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    intIneqBitSize a b ≤
      n + n * (2 + (intLinfNorm a).size) + (2 + b.natAbs.size) := by
  rw [intIneqBitSize_def, vecBitSize_def, ratBitSize_intCast_eq]
  have hsum : ∑ i : Fin n, ratBitSize ((a i : ℤ) : ℚ) ≤ n * (2 + (intLinfNorm a).size) := by
    calc ∑ i : Fin n, ratBitSize ((a i : ℤ) : ℚ)
        = ∑ i : Fin n, (2 + (a i).natAbs.size) := by
            refine Finset.sum_congr rfl fun i _ ↦ ratBitSize_intCast_eq (a i)
      _ ≤ ∑ _i : Fin n, (2 + (intLinfNorm a).size) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : (a i).natAbs.size ≤ (intLinfNorm a).size :=
              Nat.size_le_size (natAbs_le_intLinfNorm a i)
            omega
      _ = n * (2 + (intLinfNorm a).size) := by simp
  omega

end BitSizes

/-! ### Branching proofs, certified branching proofs, and enumerative branching proofs -/

section BranchingProofs

/-- A general branching proof tree in $\mathbb{R}^n$: each internal node specifies an integer
disjunction $a \cdot x \le b$ (left child) or $a \cdot x \ge b + 1$, i.e. $-a \cdot x \le -b - 1$
(right child), and leaves carry no children. -/
inductive BranchingTree (n : ℕ) : Type
  | leaf : BranchingTree n
  | branch (a : Fin n → ℤ) (b : ℤ) (left right : BranchingTree n) : BranchingTree n

namespace BranchingTree

/-- Number of nodes $|\mathcal{T}|$ in a branching tree. -/
def size {n : ℕ} : BranchingTree n → ℕ
  | leaf => 1
  | branch _ _ l r => 1 + l.size + r.size

/-- Every branching tree has at least one node. -/
lemma one_le_size {n : ℕ} (T : BranchingTree n) : 1 ≤ T.size := by
  cases T with
  | leaf => simp [size]
  | branch _ _ _ _ =>
      simp [size]
      omega

/-- List of all edge labels `(a_e, b_e)` in `T`. -/
def edgeLabels {n : ℕ} : BranchingTree n → List ((Fin n → ℤ) × ℤ)
  | leaf => []
  | branch a b l r => (a, b) :: (-a, -b - 1) :: (l.edgeLabels ++ r.edgeLabels)

/-- Number of edges in a binary tree equals `T.size - 1`. -/
lemma edgeLabels_length {n : ℕ} (T : BranchingTree n) :
    T.edgeLabels.length = T.size - 1 := by
  induction T with
  | leaf => rfl
  | branch a b l r ihl ihr =>
      have hl := l.one_le_size
      have hr := r.one_le_size
      simp only [edgeLabels, List.length_cons, List.length_append, size, ihl, ihr]
      omega

/-- Validity of a branching tree `T` as an infeasibility proof for `K : Set (Fin n → ℝ)`:
every leaf has empty continuous relaxation $K_v = \emptyset$. -/
def IsProofFor {n : ℕ} (K : Set (Fin n → ℝ)) : BranchingTree n → Prop
  | leaf => K = ∅
  | branch a b l r =>
      l.IsProofFor (K ∩ halfspace (intToReal a) (b : ℝ)) ∧
      r.IsProofFor (K ∩ halfspace (intToReal (-a)) ((-b - 1 : ℤ) : ℝ))

/-- Monotonicity of `BranchingTree.IsProofFor` under subset inclusion. -/
lemma IsProofFor.mono {n : ℕ} {K₁ K₂ : Set (Fin n → ℝ)} (hsub : K₁ ⊆ K₂)
    {T : BranchingTree n} (hT : T.IsProofFor K₂) :
    T.IsProofFor K₁ := by
  induction T generalizing K₁ K₂ with
  | leaf => exact Set.eq_empty_of_subset hsub hT
  | branch a b l r ihl ihr =>
      exact ⟨ihl (Set.inter_subset_inter_left _ hsub) hT.1,
        ihr (Set.inter_subset_inter_left _ hsub) hT.2⟩

/-- Bit-size $\langle \mathcal{T} \rangle$ of a branching proof tree: number of nodes plus number
of edges plus sum of edge-label bit-sizes and internal-node disjunction bit-sizes. -/
def bitSize {n : ℕ} : BranchingTree n → ℕ
  | leaf => 1
  | branch a b l r =>
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.bitSize + r.bitSize

/-- Every integer vector $z \in \mathbb{Z}^n$ satisfies all path inequalities of at least one
leaf of any branching tree `T`. -/
lemma exists_leaf_mem {n : ℕ} (K : Set (Fin n → ℝ)) (T : BranchingTree n)
    (z : Fin n → ℤ) (hzK : intToReal z ∈ K) :
    ¬ T.IsProofFor K := by
  induction T generalizing K with
  | leaf =>
      intro hK
      rw [IsProofFor] at hK
      rw [hK] at hzK
      exact hzK
  | branch a b l r ihl ihr =>
      rintro ⟨hl, hr⟩
      have hdot : intToReal a ⬝ᵥ intToReal z = ((a ⬝ᵥ z : ℤ) : ℝ) := by
        simp [dotProduct]
      rcases le_or_gt (a ⬝ᵥ z) b with hle | hgt
      · apply ihl (K ∩ halfspace (intToReal a) (b : ℝ)) ⟨hzK, ?_⟩ hl
        rw [mem_halfspace_iff, hdot]
        exact_mod_cast hle
      · apply ihr (K ∩ halfspace (intToReal (-a)) ((-b - 1 : ℤ) : ℝ)) ⟨hzK, ?_⟩ hr
        rw [mem_halfspace_iff, intToReal_neg, neg_dotProduct, hdot]
        have hneg : ((- (a ⬝ᵥ z) : ℤ) : ℝ) ≤ ((-b - 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : -(a ⬝ᵥ z) ≤ -b - 1)
        exact le_trans (by push_cast; rfl) hneg

/-- Any set `K` admitting a valid branching proof is disjoint from `intPoints (Fin n)`. -/
theorem disjoint_intPoints_of_isProofFor {n : ℕ} {K : Set (Fin n → ℝ)}
    {T : BranchingTree n} (hT : T.IsProofFor K) :
    Disjoint K (intPoints (Fin n)) := by
  rw [Set.disjoint_left]
  rintro x hxK ⟨z, rfl⟩
  exact exists_leaf_mem K T z hxK hT

end BranchingTree

/-- A certified branching proof tree for a rational polyhedron $K = \{x \in \mathbb{R}^n :
C x \le d\}$ ($C \in \mathbb{Q}^{r \times n}$, $d \in \mathbb{Q}^r$), parameterized by the
current path depth `depth : ℕ`: each leaf carries nonnegative rational Farkas multipliers
$\lambda_1 \in \mathbb{Q}^r_{\ge 0}$ and $\lambda_2 \in \mathbb{Q}^{\mathrm{depth}}_{\ge 0}$. -/
inductive CertifiedBranchingTree (n r : ℕ) : ℕ → Type
  | leaf {depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
      CertifiedBranchingTree n r depth
  | branch {depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
      (left right : CertifiedBranchingTree n r (depth + 1)) :
      CertifiedBranchingTree n r depth

namespace CertifiedBranchingTree

/-- Number of nodes $|\mathcal{T}|$ in a certified branching tree. -/
def size {n r depth : ℕ} : CertifiedBranchingTree n r depth → ℕ
  | leaf _ _ => 1
  | branch _ _ l r => 1 + l.size + r.size

/-- Every certified branching tree has at least one node. -/
lemma one_le_size {n r depth : ℕ} (T : CertifiedBranchingTree n r depth) : 1 ≤ T.size := by
  cases T with
  | leaf _ _ => simp [size]
  | branch _ _ _ _ =>
      simp [size]
      omega

/-- Validity of a certified branching tree for $C x \le d$, tracking the accumulated path
inequality matrix `A : Matrix (Fin depth) (Fin n) ℤ` and RHS `rhs : Fin depth → ℤ`. -/
def IsProofForAux {n r : ℕ} (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ) :
    ∀ {depth : ℕ}, Matrix (Fin depth) (Fin n) ℤ → (Fin depth → ℤ) →
      CertifiedBranchingTree n r depth → Prop
  | _, A, rhs, leaf lam₁ lam₂ =>
      (∀ i, 0 ≤ lam₁ i) ∧
      (∀ j, 0 ≤ lam₂ j) ∧
      Cᵀ *ᵥ lam₁ + (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ lam₂ = 0 ∧
      d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ < 0
  | depth, A, rhs, branch a b l r =>
      let A_l : Matrix (Fin (depth + 1)) (Fin n) ℤ := Fin.snoc A a
      let rhs_l : Fin (depth + 1) → ℤ := Fin.snoc rhs b
      let A_r : Matrix (Fin (depth + 1)) (Fin n) ℤ := Fin.snoc A (-a)
      let rhs_r : Fin (depth + 1) → ℤ := Fin.snoc rhs (-b - 1)
      IsProofForAux C d A_l rhs_l l ∧ IsProofForAux C d A_r rhs_r r

/-- Validity of a root certified branching tree for $C x \le d$. -/
def IsProofFor {n r : ℕ} (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (T : CertifiedBranchingTree n r 0) : Prop :=
  IsProofForAux C d (Matrix.of ![]) ![] T

/-- Every certified branching tree yields an underlying `BranchingTree`. -/
def toBranchingTree {n r depth : ℕ} : CertifiedBranchingTree n r depth → BranchingTree n
  | leaf _ _ => .leaf
  | branch a b l r => .branch a b l.toBranchingTree r.toBranchingTree

/-- Active (sparse) bit-size of a leaf's Farkas certificate, summing `ratBitSize` over the
nonzero multipliers of $\lambda_1$ and $\lambda_2$. -/
def activeCertBitSize {r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) : ℕ :=
  (∑ i : Fin r, if lam₁ i = 0 then 0 else ratBitSize (lam₁ i)) +
    (∑ j : Fin depth, if lam₂ j = 0 then 0 else ratBitSize (lam₂ j))

/-- Full dense bit-size of a leaf's Farkas certificate $\langle \lambda_1 \rangle +
\langle \lambda_2 \rangle$. -/
def denseCertBitSize {r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) : ℕ :=
  vecBitSize lam₁ + vecBitSize lam₂

/-- Bit-size of a certified branching tree counting active (nonzero) Farkas multipliers. -/
def sparseBitSize {n r depth : ℕ} : CertifiedBranchingTree n r depth → ℕ
  | leaf lam₁ lam₂ => 1 + activeCertBitSize lam₁ lam₂
  | branch a b l r =>
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.sparseBitSize + r.sparseBitSize

/-- Bit-size of a certified branching tree counting full dense Farkas vectors. -/
def denseBitSize {n r depth : ℕ} : CertifiedBranchingTree n r depth → ℕ
  | leaf lam₁ lam₂ => 1 + denseCertBitSize lam₁ lam₂
  | branch a b l r =>
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.denseBitSize + r.denseBitSize

/-- Sum of leaf depths in a certified branching tree. -/
def leafDepthSum {n r depth : ℕ} : CertifiedBranchingTree n r depth → ℕ
  | leaf _ _ => depth
  | branch _ _ l r => l.leafDepthSum + r.leafDepthSum

/-- Relation between `denseBitSize` and `sparseBitSize`: every zero coordinate adds at most
`3 = 1 + ratBitSize 0` bits. -/
lemma denseBitSize_le_sparseBitSize_add {n r depth : ℕ}
    (T : CertifiedBranchingTree n r depth) :
    T.denseBitSize ≤ T.sparseBitSize + 3 * r * T.size + 3 * T.leafDepthSum := by
  induction T with
  | leaf lam₁ lam₂ =>
      simp only [denseBitSize, sparseBitSize, denseCertBitSize, activeCertBitSize,
        vecBitSize_def, size, leafDepthSum]
      have h0 : ratBitSize 0 = 2 := by decide
      have hvec : ∀ {d : ℕ} (v : Fin d → ℚ), d + ∑ j : Fin d, ratBitSize (v j) ≤
          (∑ j : Fin d, if v j = 0 then 0 else ratBitSize (v j)) + 3 * d := by
        intro d v
        have hterm : ∀ j : Fin d,
            ratBitSize (v j) ≤ (if v j = 0 then 0 else ratBitSize (v j)) + 2 := by
          intro j
          split_ifs with hj
          · rw [hj, h0]
          · omega
        calc d + ∑ j : Fin d, ratBitSize (v j)
            ≤ d + ∑ j : Fin d, ((if v j = 0 then 0 else ratBitSize (v j)) + 2) := by
                gcongr with j
                exact hterm j
          _ = (∑ j : Fin d, if v j = 0 then 0 else ratBitSize (v j)) + 3 * d := by
                rw [Finset.sum_add_distrib]
                simp
                omega
      have h1 := hvec lam₁
      have h2 := hvec lam₂
      omega
  | branch a b left right ih_l ih_r =>
      simp only [denseBitSize, sparseBitSize, size, leafDepthSum] at *
      have hmul : 3 * r * (1 + left.size + right.size) =
          3 * r + 3 * r * left.size + 3 * r * right.size := by
        ring
      omega

end CertifiedBranchingTree

/-- An enumerative branching proof tree in $\mathbb{R}^n$: each node $v$ is labeled with
$(a_v, l_v, u_v) \in \mathbb{Z}^n \times \mathbb{Q} \times \mathbb{Q}$. An `emptyLeaf` terminates
immediately when $K_v = \emptyset$; an internal/interval `node` branches on every integer
$b \in \mathbb{Z} \cap [l_v, u_v]$, indexed by `Fin (⌊u⌋ + 1 - ⌈l⌉).toNat` (which is empty,
making the node a leaf, whenever $\lfloor u_v \rfloor < l_v$). -/
inductive EnumBranchingTree (n : ℕ) : Type
  | emptyLeaf (a : Fin n → ℤ) (l u : ℚ) : EnumBranchingTree n
  | node (a : Fin n → ℤ) (l u : ℚ)
      (children : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat → EnumBranchingTree n) : EnumBranchingTree n

namespace EnumBranchingTree

/-- Number of nodes $|\mathcal{T}|$ in an enumerative branching tree. -/
def size {n : ℕ} : EnumBranchingTree n → ℕ
  | emptyLeaf _ _ _ => 1
  | node _ _ _ children => 1 + ∑ i, (children i).size

/-- Every enumerative branching tree has at least one node. -/
lemma one_le_size {n : ℕ} (T : EnumBranchingTree n) : 1 ≤ T.size := by
  cases T with
  | emptyLeaf _ _ _ => simp [size]
  | node _ _ _ _ => simp [size]

/-- Integer child value associated with index `i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat`. -/
def childVal (l : ℚ) (i : ℕ) : ℤ :=
  ⌈l⌉ + (i : ℤ)

/-- Every integer $b \in \mathbb{Z}$ with $l \le b \le u$ is realized by a unique child index. -/
lemma exists_childIdx_of_between {l u : ℚ} {b : ℤ} (hl : l ≤ (b : ℚ)) (hu : (b : ℚ) ≤ u) :
    ∃ i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, childVal l i.1 = b := by
  have hlo : ⌈l⌉ ≤ b := Int.ceil_le.mpr hl
  have hhi : b ≤ ⌊u⌋ := Int.le_floor.mpr hu
  have hlt : (b - ⌈l⌉).toNat < (⌊u⌋ + 1 - ⌈l⌉).toNat := by
    omega
  refine ⟨⟨(b - ⌈l⌉).toNat, hlt⟩, ?_⟩
  simp [childVal]
  omega

/-- Validity of an enumerative branching tree `T` for `K : Set (Fin n → ℝ)`. -/
def IsProofFor {n : ℕ} (K : Set (Fin n → ℝ)) : EnumBranchingTree n → Prop
  | emptyLeaf a l u =>
      K = ∅ ∧ ∀ x ∈ K, (l : ℝ) ≤ intToReal a ⬝ᵥ x ∧ intToReal a ⬝ᵥ x ≤ (u : ℝ)
  | node a l u children =>
      (∀ x ∈ K, (l : ℝ) ≤ intToReal a ⬝ᵥ x ∧ intToReal a ⬝ᵥ x ≤ (u : ℝ)) ∧
      ∀ i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat,
        (children i).IsProofFor
          (K ∩ hyperplane (intToReal a) ((childVal l i.1 : ℤ) : ℝ))

/-- Monotonicity of `EnumBranchingTree.IsProofFor` under subset inclusion. -/
lemma IsProofFor.mono {n : ℕ} {K₁ K₂ : Set (Fin n → ℝ)} (hsub : K₁ ⊆ K₂)
    {T : EnumBranchingTree n} (hT : T.IsProofFor K₂) :
    T.IsProofFor K₁ := by
  induction T generalizing K₁ K₂ with
  | emptyLeaf a l u =>
      exact ⟨Set.eq_empty_of_subset hsub hT.1, fun x hx ↦ hT.2 x (hsub hx)⟩
  | node a l u children ih =>
      refine ⟨fun x hx ↦ hT.1 x (hsub hx), fun i ↦ ?_⟩
      exact ih i (Set.inter_subset_inter_left _ hsub) (hT.2 i)

/-- Bit-size $\langle \mathcal{T} \rangle$ of an enumerative branching tree: number of nodes plus
number of edges plus sum of node-label bit-sizes $\langle a_v, l_v, u_v \rangle$ and outgoing
edge-label bit-sizes $\langle a_v, b \rangle$ for each child value $b$. -/
def bitSize {n : ℕ} : EnumBranchingTree n → ℕ
  | emptyLeaf a l u => 1 + vecBitSize (fun i ↦ (a i : ℚ)) + ratBitSize l + ratBitSize u
  | node a l u children =>
      1 + (⌊u⌋ + 1 - ⌈l⌉).toNat +
        vecBitSize (fun i ↦ (a i : ℚ)) + ratBitSize l + ratBitSize u +
        (∑ i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, intIneqBitSize a (childVal l i.1)) +
        ∑ i, (children i).bitSize

end EnumBranchingTree

end BranchingProofs

/-! ### Chvátal–Gomory cuts and cut sequences -/

section CGCuts

/-- The elementary Chvátal–Gomory halfspace $H^{\mathrm{cg}}_K(a) =
\{x \in \mathbb{R}^n : a \cdot x \le \lfloor h_K(a) \rfloor\}$ induced by $a \in \mathbb{Z}^n$. -/
noncomputable def cgHalfspace {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) :
    Set (Fin n → ℝ) :=
  halfspace (intToReal a) (⌊supportFun K (intToReal a)⌋ : ℝ)

/-- Definitional unfolding of `cgHalfspace`. -/
lemma cgHalfspace_def {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) :
    cgHalfspace K a = halfspace (intToReal a) (⌊supportFun K (intToReal a)⌋ : ℝ) :=
  rfl

/-- Membership in `cgHalfspace`. -/
@[simp, grind =]
lemma mem_cgHalfspace_iff {n : ℕ} {K : Set (Fin n → ℝ)} {a : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ cgHalfspace K a ↔ intToReal a ⬝ᵥ x ≤ (⌊supportFun K (intToReal a)⌋ : ℝ) :=
  Iff.rfl

/-- Single Chvátal–Gomory cut $\mathrm{CG}(K, a) = K \cap H^{\mathrm{cg}}_K(a)$. -/
noncomputable def cgCut {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) : Set (Fin n → ℝ) :=
  K ∩ cgHalfspace K a

/-- Definitional unfolding of `cgCut`. -/
lemma cgCut_def {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) :
    cgCut K a = K ∩ cgHalfspace K a :=
  rfl

/-- Membership in `cgCut`. -/
@[simp, grind =]
lemma mem_cgCut_iff {n : ℕ} {K : Set (Fin n → ℝ)} {a : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ cgCut K a ↔ x ∈ K ∧ intToReal a ⬝ᵥ x ≤ (⌊supportFun K (intToReal a)⌋ : ℝ) :=
  Iff.rfl

/-- Sequential application $\mathrm{CG}(K, \mathcal{L})$ of a list $\mathcal{L} = (a_1, \dots, a_k)$
of integer cut directions from left to right. -/
noncomputable def cgCutList {n : ℕ} (K : Set (Fin n → ℝ)) :
    List (Fin n → ℤ) → Set (Fin n → ℝ)
  | [] => K
  | a :: rest => cgCutList (cgCut K a) rest

@[simp]
lemma cgCutList_nil {n : ℕ} (K : Set (Fin n → ℝ)) :
    cgCutList K [] = K :=
  rfl

@[simp]
lemma cgCutList_cons {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) (rest : List (Fin n → ℤ)) :
    cgCutList K (a :: rest) = cgCutList (cgCut K a) rest :=
  rfl

/-- Concatenation law $\mathrm{CG}(K, \mathcal{L}_1 \mathbin{+\!+} \mathcal{L}_2) =
\mathrm{CG}(\mathrm{CG}(K, \mathcal{L}_1), \mathcal{L}_2)$. -/
lemma cgCutList_append {n : ℕ} (K : Set (Fin n → ℝ)) (L₁ L₂ : List (Fin n → ℤ)) :
    cgCutList K (L₁ ++ L₂) = cgCutList (cgCutList K L₁) L₂ := by
  induction L₁ generalizing K with
  | nil => rfl
  | cons a rest ih => simp [ih]

/-- Applying `cgCut` to `∅` gives `∅`. -/
@[simp]
lemma cgCut_empty {n : ℕ} (a : Fin n → ℤ) :
    cgCut (∅ : Set (Fin n → ℝ)) a = ∅ := by
  ext x
  simp

/-- Applying `cgCutList` to `∅` gives `∅`. -/
@[simp]
lemma cgCutList_empty {n : ℕ} (L : List (Fin n → ℤ)) :
    cgCutList (∅ : Set (Fin n → ℝ)) L = ∅ := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp [ih]

/-- `cgCut K a` is a subset of `K`. -/
lemma cgCut_subset {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) :
    cgCut K a ⊆ K :=
  Set.inter_subset_left

/-- `cgCutList K L` is a subset of `K`. -/
lemma cgCutList_subset {n : ℕ} (K : Set (Fin n → ℝ)) (L : List (Fin n → ℤ)) :
    cgCutList K L ⊆ K := by
  induction L generalizing K with
  | nil => exact Set.Subset.rfl
  | cons a rest ih => exact (ih (cgCut K a)).trans (cgCut_subset K a)

/-- `cgCut` preserves compactness. -/
lemma isCompact_cgCut {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) (a : Fin n → ℤ) :
    IsCompact (cgCut K a) :=
  hK.inter_right (isClosed_halfspace _ _)

/-- `cgCutList` preserves compactness. -/
lemma isCompact_cgCutList {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) (L : List (Fin n → ℤ)) :
    IsCompact (cgCutList K L) := by
  induction L generalizing K with
  | nil => exact hK
  | cons a rest ih => exact ih (isCompact_cgCut hK a)

/-- `cgCut` preserves convexity. -/
lemma convex_cgCut {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K) (a : Fin n → ℤ) :
    Convex ℝ (cgCut K a) :=
  hK.inter (convex_halfspace _ _)

/-- `cgCutList` preserves convexity. -/
lemma convex_cgCutList {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K) (L : List (Fin n → ℤ)) :
    Convex ℝ (cgCutList K L) := by
  induction L generalizing K with
  | nil => exact hK
  | cons a rest ih => exact ih (convex_cgCut hK a)

/-- Bridge to `elemCGClosure`: for any compact set `K`, `elemCGClosure K ⊆ cgCut K a`. -/
lemma elemCGClosure_subset_cgCut {n : ℕ} {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K)
    (a : Fin n → ℤ) :
    elemCGClosure K ⊆ cgCut K a := by
  intro x hx
  rcases mem_elemCGClosure_iff.mp hx with ⟨hxK, hcuts⟩
  refine mem_cgCut_iff.mpr ⟨hxK, ?_⟩
  exact hcuts a (supportFun K (intToReal a)) fun y hy ↦
    dotProduct_le_supportFun hK_cpt (intToReal a) hy

/-- Bridge to `iteratedCGClosure`: for any compact set `K` and list `L` of length `k`,
`iteratedCGClosure k K ⊆ cgCutList K L`. -/
theorem iteratedCGClosure_subset_cgCutList {n : ℕ} {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K)
    (L : List (Fin n → ℤ)) :
    iteratedCGClosure L.length K ⊆ cgCutList K L := by
  induction L generalizing K with
  | nil => simp
  | cons a rest ih =>
      simp only [List.length_cons, cgCutList_cons]
      have hstep : iteratedCGClosure (rest.length + 1) K ⊆
          iteratedCGClosure rest.length (cgCut K a) := by
        rw [iteratedCGClosure_def, Function.iterate_succ_apply, ← iteratedCGClosure_def]
        exact iteratedCGClosure_mono rest.length (elemCGClosure_subset_cgCut hK_cpt a)
      exact hstep.trans (ih (isCompact_cgCut hK_cpt a))

end CGCuts

/-! ### Non-vacuity benchmark instances on `Fin 2 → ℝ` -/

section BenchmarkWitnesses

/-- The integer-free square $[1/4, 3/4]^2 \subseteq \mathbb{R}^2$. -/
def unitHalfBoxFinTwo : Set (Fin 2 → ℝ) :=
  {x | ∀ i : Fin 2, (1 / 4 : ℝ) ≤ x i ∧ x i ≤ 3 / 4}

/-- A 3-node general branching proof for `unitHalfBoxFinTwo` branching on $x_0 \le 0$ vs
$x_0 \ge 1$. -/
def unitHalfBoxBranchingTree : BranchingTree 2 :=
  .branch ![1, 0] 0 .leaf .leaf

/-- Verification that `unitHalfBoxBranchingTree` is a valid branching proof for
`unitHalfBoxFinTwo`. -/
theorem isProofFor_unitHalfBoxBranchingTree :
    unitHalfBoxBranchingTree.IsProofFor unitHalfBoxFinTwo := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, unitHalfBoxFinTwo, Set.mem_ofPred_eq, mem_halfspace_iff,
      dotProduct, Fin.sum_univ_two, intToReal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hx hle
    linarith [(hx 0).1]
  · ext x
    simp only [Set.mem_inter_iff, unitHalfBoxFinTwo, Set.mem_ofPred_eq, mem_halfspace_iff,
      dotProduct, Fin.sum_univ_two, intToReal_neg, Pi.neg_apply, intToReal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, neg_mul, one_mul, Int.cast_zero,
      neg_zero, zero_mul, add_zero, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hle
    have h0 := (hx 0).2
    norm_num at hle
    linarith

/-- Auxiliary index-count identity for `unitHalfBoxEnumTree`. -/
lemma unitHalfBox_childCount_eq_zero :
    (⌊(3 / 4 : ℚ)⌋ + 1 - ⌈(1 / 4 : ℚ)⌉).toNat = 0 := by
  have hfl : ⌊(3 / 4 : ℚ)⌋ = 0 := by norm_num
  have hcl : ⌈(1 / 4 : ℚ)⌉ = 1 := by norm_num
  rw [hfl, hcl]
  rfl

/-- A 1-node enumerative branching proof for `unitHalfBoxFinTwo` with interval $[1/4, 3/4]$. -/
def unitHalfBoxEnumTree : EnumBranchingTree 2 :=
  .node ![1, 0] (1 / 4) (3 / 4) fun i ↦ Fin.elim0 (i.cast unitHalfBox_childCount_eq_zero)

/-- Verification that `unitHalfBoxEnumTree` is a valid enumerative branching proof for
`unitHalfBoxFinTwo`. -/
theorem isProofFor_unitHalfBoxEnumTree :
    unitHalfBoxEnumTree.IsProofFor unitHalfBoxFinTwo := by
  dsimp only [unitHalfBoxEnumTree]
  rw [EnumBranchingTree.IsProofFor.eq_2]
  refine ⟨fun x hx ↦ ?_, fun i ↦ Fin.elim0 (i.cast unitHalfBox_childCount_eq_zero)⟩
  simpa [dotProduct, Fin.sum_univ_two] using hx 0

end BenchmarkWitnesses

end Papers.arxiv_2006_04124
