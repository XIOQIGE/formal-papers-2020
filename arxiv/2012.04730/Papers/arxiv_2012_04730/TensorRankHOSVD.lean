module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne W. Wheeler, "An Axiomatic Approach to
   Tensor Rank Functions", arXiv:2012.04730, https://arxiv.org/abs/2012.04730. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04730.TensorRank
public import PaperLib.LinearAlgebra.Matrix.HigherOrderSVD.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Minimum Tensor Rank, Mode-Index Permutations, and HOSVD Core Invariance

Formalizes the lattice/minimum structure on tensor rank functions, Proposition 4.4, and HOSVD core
rank invariance from Section 4 (`sec:rank`) of Wayne W. Wheeler, *An Axiomatic Approach to Tensor
Rank Functions* (`arXiv:2012.04730v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `IsTensorRankFunction.min`, `TensorRankLE`, `minTensorRank`, `isTensorRankFunction_minTensorRank`,
  `minTensorRank_le`, `minTensorRank_unique`: pointwise minimum closure and the unique minimum
  tensor rank function.
- `permuteModeIndices`, `IsTensorRankFunction.permuteModeIndices_eq`: Proposition 4.4, invariance
  under mode-wise index permutations.
- `IsTensorRankFunction.tucker_unitary_eq`, `IsTensorRankFunction.eq_of_isHOSVD_same_core`,
  `IsTensorRankFunction.exists_hosvd_core_eq`: HOSVD core rank invariance.
-/

public section

namespace Papers.arxiv_2012_04730

open scoped Matrix

/-! ### 1. Pointwise minimum and the unique minimum tensor rank function -/

/-- The pointwise minimum of two tensor rank functions is a tensor rank function. -/
theorem IsTensorRankFunction.min {r₁ r₂ : RealTensor → ℕ}
    (h₁ : IsTensorRankFunction r₁) (h₂ : IsTensorRankFunction r₂) :
    IsTensorRankFunction (fun X => min (r₁ X) (r₂ X)) where
  one_iff X := by
    refine ⟨fun h => ?_, fun h => by rw [(h₁.one_iff X).mpr h, (h₂.one_iff X).mpr h, min_self]⟩
    rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact (h₁.one_iff X).mp h1
    · exact (h₂.one_iff X).mp h2
  identity_eq hM hN := by
    rw [h₁.identity_eq hM hN, h₂.identity_eq hM hN, min_self]
  matrix_eq hI₁ hI₂ A := by
    rw [h₁.matrix_eq hI₁ hI₂ A, h₂.matrix_eq hI₁ hI₂ A, min_self]
  appendOneDim_eq X := by
    rw [h₁.appendOneDim_eq X, h₂.appendOneDim_eq X]
  permuteModes_eq X π := by
    rw [h₁.permuteModes_eq X π, h₂.permuteModes_eq X π]
  modeMul_le X n {J} hJ A :=
    min_le_min (h₁.modeMul_le X n hJ A) (h₂.modeMul_le X n hJ A)

/-- Partial ordering on tensor rank functions: $r_1(\mathcal{X}) \le r_2(\mathcal{X})$ for every
tensor $\mathcal{X}$. -/
def TensorRankLE (r₁ r₂ : RealTensor → ℕ) : Prop :=
  ∀ X, r₁ X ≤ r₂ X

theorem tensorRankLE_def (r₁ r₂ : RealTensor → ℕ) :
    TensorRankLE r₁ r₂ ↔ ∀ X, r₁ X ≤ r₂ X := Iff.rfl

/-- The minimum tensor rank function
$\mu_{\mathrm{TR}}(\mathcal{X}) = \min \{r(\mathcal{X}) \mid
r \text{ is a tensor rank function}\}$. -/
noncomputable def minTensorRank (X : RealTensor) : ℕ :=
  sInf {k : ℕ | ∃ r, IsTensorRankFunction r ∧ r X = k}

theorem minTensorRank_def (X : RealTensor) :
    minTensorRank X = sInf {k : ℕ | ∃ r, IsTensorRankFunction r ∧ r X = k} := by
  unfold minTensorRank
  rfl

/-- `minTensorRank` is pointwise bounded above by every tensor rank function. -/
theorem minTensorRank_le {r : RealTensor → ℕ} (hr : IsTensorRankFunction r) :
    TensorRankLE minTensorRank r :=
  fun _ => Nat.sInf_le ⟨r, hr, rfl⟩

private theorem exists_isTensorRankFunction_eq_minTensorRank (X : RealTensor) :
    ∃ r, IsTensorRankFunction r ∧ r X = minTensorRank X :=
  Nat.sInf_mem (s := {k : ℕ | ∃ r, IsTensorRankFunction r ∧ r X = k})
    ⟨cpRankTensor X, cpRankTensor, isTensorRankFunction_cpRankTensor, rfl⟩

/-- `minTensorRank` is itself a tensor rank function. -/
theorem isTensorRankFunction_minTensorRank : IsTensorRankFunction minTensorRank where
  one_iff X := by
    obtain ⟨r, hr, hreq⟩ := exists_isTensorRankFunction_eq_minTensorRank X
    rw [← hreq]
    exact hr.one_iff X
  identity_eq hM hN := by
    obtain ⟨r, hr, hreq⟩ := exists_isTensorRankFunction_eq_minTensorRank _
    rw [← hreq, hr.identity_eq hM hN]
  matrix_eq hI₁ hI₂ A := by
    obtain ⟨r, hr, hreq⟩ := exists_isTensorRankFunction_eq_minTensorRank _
    rw [← hreq, hr.matrix_eq hI₁ hI₂ A]
  appendOneDim_eq X := by
    refine le_antisymm ?_ ?_
    · obtain ⟨r, hr, hreq⟩ := exists_isTensorRankFunction_eq_minTensorRank X
      calc
        minTensorRank (appendOneDim X) ≤ r (appendOneDim X) := minTensorRank_le hr _
        _ = r X := hr.appendOneDim_eq X
        _ = minTensorRank X := hreq
    · obtain ⟨r, hr, hreq⟩ := exists_isTensorRankFunction_eq_minTensorRank (appendOneDim X)
      calc
        minTensorRank X ≤ r X := minTensorRank_le hr X
        _ = r (appendOneDim X) := (hr.appendOneDim_eq X).symm
        _ = minTensorRank (appendOneDim X) := hreq
  permuteModes_eq X π := by
    refine le_antisymm ?_ ?_
    · obtain ⟨r, hr, hreq⟩ := exists_isTensorRankFunction_eq_minTensorRank X
      calc
        minTensorRank (permuteModes X π) ≤ r (permuteModes X π) := minTensorRank_le hr _
        _ = r X := hr.permuteModes_eq X π
        _ = minTensorRank X := hreq
    · obtain ⟨r, hr, hreq⟩ := exists_isTensorRankFunction_eq_minTensorRank (permuteModes X π)
      let π' : Equiv.Perm (Fin (permuteModes X π).order) := π⁻¹
      have hback : X = permuteModes (permuteModes X π) π' := by
        change X = permuteModes (permuteModes X π) (π⁻¹ : Equiv.Perm (Fin X.order))
        rw [permuteModes_permuteModes, mul_inv_cancel, permuteModes_one]
      calc
        minTensorRank X = minTensorRank (permuteModes (permuteModes X π) π') := by rw [← hback]
        _ ≤ r (permuteModes (permuteModes X π) π') := minTensorRank_le hr _
        _ = r (permuteModes X π) := hr.permuteModes_eq (permuteModes X π) π'
        _ = minTensorRank (permuteModes X π) := hreq
  modeMul_le X n {J} hJ A := by
    obtain ⟨r, hr, hreq⟩ := exists_isTensorRankFunction_eq_minTensorRank X
    calc
      minTensorRank (modeMul X n hJ A) ≤ r (modeMul X n hJ A) := minTensorRank_le hr _
      _ ≤ r X := hr.modeMul_le X n hJ A
      _ = minTensorRank X := hreq

/-- Uniqueness of the minimum tensor rank function `minTensorRank`. -/
theorem minTensorRank_unique {r : RealTensor → ℕ} (hr : IsTensorRankFunction r)
    (hmin : ∀ r', IsTensorRankFunction r' → TensorRankLE r r') :
    r = minTensorRank := by
  funext X
  exact le_antisymm (hmin minTensorRank isTensorRankFunction_minTensorRank X)
    (minTensorRank_le hr X)

/-! ### 2. Proposition 4.4 and HOSVD core invariance -/

/-- Permute indices within each mode $1 \le n \le N$ according to a family of permutations
$\sigma_n \in \mathfrak{S}_{I_n}$, forming $\mathcal{Y}$ with
$y_{i_1 \cdots i_N} = x_{\sigma_1(i_1) \cdots \sigma_N(i_N)}$. -/
@[expose]
def permuteModeIndices (X : RealTensor)
    (σ : (n : Fin X.order) → Equiv.Perm (Fin (X.dims n))) : RealTensor where
  order := X.order
  order_pos := X.order_pos
  dims := X.dims
  dims_pos := X.dims_pos
  entry := fun idx => X.entry (fun n => σ n (idx n))

theorem permuteModeIndices_def (X : RealTensor)
    (σ : (n : Fin X.order) → Equiv.Perm (Fin (X.dims n))) :
    permuteModeIndices X σ =
      { order := X.order
        order_pos := X.order_pos
        dims := X.dims
        dims_pos := X.dims_pos
        entry := fun idx => X.entry (fun n => σ n (idx n)) } := rfl

@[simp]
theorem permuteModeIndices_order (X : RealTensor)
    (σ : (n : Fin X.order) → Equiv.Perm (Fin (X.dims n))) :
    (permuteModeIndices X σ).order = X.order := rfl

@[simp]
theorem permuteModeIndices_dims (X : RealTensor)
    (σ : (n : Fin X.order) → Equiv.Perm (Fin (X.dims n))) :
    (permuteModeIndices X σ).dims = X.dims := rfl

@[simp]
theorem permuteModeIndices_entry (X : RealTensor)
    (σ : (n : Fin X.order) → Equiv.Perm (Fin (X.dims n)))
    (idx : ∀ n, Fin (X.dims n)) :
    (permuteModeIndices X σ).entry idx = X.entry (fun n => σ n (idx n)) := rfl

/-- Proposition 4.4: Permuting the indices along each mode preserves every tensor rank function.
-/
theorem IsTensorRankFunction.permuteModeIndices_eq {r : RealTensor → ℕ}
    (hr : IsTensorRankFunction r) (X : RealTensor)
    (σ : (n : Fin X.order) → Equiv.Perm (Fin (X.dims n))) :
    r (permuteModeIndices X σ) = r X := by
  let P : (n : Fin X.order) → Matrix (Fin (X.dims n)) (Fin (X.dims n)) ℝ :=
    fun n => Matrix.of fun i j => if j = σ n i then 1 else 0
  let Q : (n : Fin X.order) → Matrix (Fin (X.dims n)) (Fin (X.dims n)) ℝ :=
    fun n => Matrix.of fun i j => if i = σ n j then 1 else 0
  have hQP : ∀ n, Q n * P n = 1 := fun n => by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ((σ n).symm i)]
    · simp only [Q, P, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hik : i = k
      · subst hik; simp
      · have hki : k ≠ i := fun h => hik h.symm
        simp [hik, hki]
    · intro j _ hj
      have hne : i ≠ σ n j := fun h => hj ((σ n).eq_symm_apply.mpr h.symm)
      simp [Q, hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have htucker : permuteModeIndices X σ = tucker X X.dims_pos P := by
    dsimp only [permuteModeIndices]
    rw [tucker_def]
    refine realTensor_ext_same_order rfl ?_
    rw [Matrix.castDimTensor_rfl]
    ext idx
    rw [Matrix.multilinearContract_apply]
    let θ₀ : ∀ n : Fin X.order, Fin (X.dims n) := fun n => σ n (idx n)
    symm
    rw [Finset.sum_eq_single θ₀]
    · have hprod1 : ∏ n : Fin X.order, P n (idx n) (θ₀ n) = 1 :=
        Finset.prod_eq_one fun n _ => by simp [P, θ₀]
      rw [hprod1, one_mul]
    · intro θ _ hne
      have hex : ∃ n : Fin X.order, θ n ≠ θ₀ n := by
        by_contra h
        push Not at h
        exact hne (funext h)
      rcases hex with ⟨n₀, hn₀⟩
      have h0 : P n₀ (idx n₀) (θ n₀) = 0 := by
        simp [P, θ₀, hn₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ n₀) h0, zero_mul]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [htucker]
  exact hr.tucker_eq_of_leftInverse X X.dims_pos P Q hQP

/-- All-mode orthogonal Tucker transformation preserves every tensor rank function. -/
theorem IsTensorRankFunction.tucker_unitary_eq {r : RealTensor → ℕ}
    (hr : IsTensorRankFunction r) (Y : RealTensor)
    (V : (n : Fin Y.order) → Matrix.unitaryGroup (Fin (Y.dims n)) ℝ) :
    r (tucker Y Y.dims_pos
        (fun n => (V n : Matrix (Fin (Y.dims n)) (Fin (Y.dims n)) ℝ))) = r Y := by
  refine hr.tucker_eq_of_leftInverse Y Y.dims_pos
    (fun n => (V n : Matrix (Fin (Y.dims n)) (Fin (Y.dims n)) ℝ))
    (fun n => (V n : Matrix (Fin (Y.dims n)) (Fin (Y.dims n)) ℝ)ᴴ) fun n => ?_
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (V n).2

/-- HOSVD core invariance: every tensor rank function takes the same value on all tensors
admitting a Higher-Order Singular Value Decomposition with the same core tensor $\mathcal{Y}$. -/
theorem IsTensorRankFunction.eq_of_isHOSVD_same_core {r : RealTensor → ℕ}
    (hr : IsTensorRankFunction r) {Y : RealTensor}
    (e₁ e₂ : ((n : Fin Y.order) → Fin (Y.dims n)) → ℝ)
    (V₁ V₂ : (n : Fin Y.order) → Matrix.unitaryGroup (Fin (Y.dims n)) ℝ)
    (h₁ : PaperLib.Matrix.IsHOSVD e₁ V₁ Y.entry) (h₂ : PaperLib.Matrix.IsHOSVD e₂ V₂ Y.entry) :
    r ⟨Y.order, Y.order_pos, Y.dims, Y.dims_pos, e₁⟩ =
      r ⟨Y.order, Y.order_pos, Y.dims, Y.dims_pos, e₂⟩ := by
  have heq : ∀ (e : ((n : Fin Y.order) → Fin (Y.dims n)) → ℝ)
      (V : (n : Fin Y.order) → Matrix.unitaryGroup (Fin (Y.dims n)) ℝ),
      PaperLib.Matrix.IsHOSVD e V Y.entry →
      r ⟨Y.order, Y.order_pos, Y.dims, Y.dims_pos, e⟩ = r Y := by
    intro e V h
    have ht : (⟨Y.order, Y.order_pos, Y.dims, Y.dims_pos, e⟩ : RealTensor) =
        tucker Y Y.dims_pos
          (fun n => (V n : Matrix (Fin (Y.dims n)) (Fin (Y.dims n)) ℝ)) := by
      rw [tucker_def]
      exact realTensor_ext_same_order rfl
        (by rw [Matrix.castDimTensor_rfl]; exact ((PaperLib.Matrix.isHOSVD_def _ _ _).mp h).1)
    rw [ht]
    exact hr.tucker_unitary_eq Y V
  exact (heq e₁ V₁ h₁).trans (heq e₂ V₂ h₂).symm

/-- HOSVD core invariance: every tensor $\mathcal{X}$ admits a Higher-Order Singular Value
Decomposition $(\mathcal{Y}; \mathbf{V}^{(1)}, \dots, \mathbf{V}^{(N)})$ whose core tensor
$\mathcal{Y}$ has the same order and dimensions as $\mathcal{X}$ and satisfies
$r(\mathcal{X}) = r(\mathcal{Y})$ for every tensor rank function $r$. -/
theorem IsTensorRankFunction.exists_hosvd_core_eq {r : RealTensor → ℕ}
    (hr : IsTensorRankFunction r) (X : RealTensor) :
    ∃ (V : (n : Fin X.order) → Matrix.unitaryGroup (Fin (X.dims n)) ℝ)
      (S : ((n : Fin X.order) → Fin (X.dims n)) → ℝ),
      let Y : RealTensor := ⟨X.order, X.order_pos, X.dims, X.dims_pos, S⟩
      PaperLib.Matrix.IsHOSVD X.entry V Y.entry ∧
        X = tucker Y Y.dims_pos
          (fun n => (V n : Matrix (Fin (Y.dims n)) (Fin (Y.dims n)) ℝ)) ∧
        r X = r Y := by
  obtain ⟨V, S, hHOSVD⟩ := PaperLib.Matrix.exists_isHOSVD X.entry
  let Y : RealTensor := ⟨X.order, X.order_pos, X.dims, X.dims_pos, S⟩
  have hX : X = tucker Y Y.dims_pos
      (fun n => (V n : Matrix (Fin (Y.dims n)) (Fin (Y.dims n)) ℝ)) := by
    change (⟨X.order, X.order_pos, X.dims, X.dims_pos, X.entry⟩ : RealTensor) =
      tucker Y Y.dims_pos
        (fun n => (V n : Matrix (Fin (Y.dims n)) (Fin (Y.dims n)) ℝ))
    rw [tucker_def]
    refine realTensor_ext_same_order rfl ?_
    rw [Matrix.castDimTensor_rfl]
    exact ((PaperLib.Matrix.isHOSVD_def _ _ _).mp hHOSVD).1
  refine ⟨V, S, hHOSVD, hX, ?_⟩
  conv_lhs => rw [hX]
  exact hr.tucker_unitary_eq Y V

end Papers.arxiv_2012_04730
