module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Vladimir Belavin, Gleb
   Koshevoy, "Periods of the multiple Berglund–Hübsch–Krawitz mirrors", arXiv:2012.03320
   (arXiv:2012.03320v2), https://arxiv.org/abs/2012.03320, DOI:
   https://doi.org/10.1007/s11005-021-01439-5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03320.LatticeSpan
public import Papers.arxiv_2012_03320.MirrorChiralRing
public import Papers.arxiv_2012_03320.PeriodSeries

/-!
# Loop–Chain Mirror Rational Period Coordinates and Forward Bijection

Transformed rational period coordinates $y_i = \sum_j T_j (B^{\mathsf{T}})_{j, i}$,
mirror chiral exponent finsets `mirrorLoopChiralExponents` and `mirrorChainChiralExponents`,
and the mutually inverse coordinate-preserving maps `loopToChainMirrorExponent` and
`chainToLoopMirrorExponent` establishing $T(1) B(1)^{\mathsf{T}} = T(2) B(2)^{\mathsf{T}}$
(`\eqref{R-B}`) for odd $n \ge 5$, formalized from `arXiv:2012.03320v2`
(`revised_version.tex`, Sections 3--4) under standard Lean axioms.

## Main declarations

- **Transformed rational period coordinates & `\eqref{R-B}`**:
  `mirrorTransformedCoord`, `mirrorTransformedCoord_def`, `mirrorTransformedCoord_apply`,
  `mirrorTransformedCoord_eq_sum_invExponentMatrix`, `mul_mirrorTransformedCoord_eq`,
  `loopExponentMatrix_mul_mirrorTransformedCoord`,
  `chainExponentMatrix_mul_mirrorTransformedCoord_of_lt`,
  `chainExponentMatrix_mul_mirrorTransformedCoord_last`,
  `sum_mirrorTransformedCoord_eq_div_clearedWeightDegree`.
- **Mirror chiral exponent finsets & mutually inverse bijection maps**:
  `mirrorLoopChiralExponents`, `mirrorChainChiralExponents`,
  `loopToChainMirrorExponent`, `chainToLoopMirrorExponent`,
  `mirrorTransformedCoord_loopToChainMirrorExponent`,
  `loopToChainMirrorExponent_mem_mirrorChainChiralExponents`,
  `loopTranspose_calabiYau`, `chainTranspose_calabiYau`.
-/

public section

namespace Papers.arxiv_2012_03320

open Matrix MvPolynomial
section MirrorTransformedCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transformed rational period coordinate
$y_i = \sum_j T_j (B^{\mathsf{T}})_{j, i} = \sum_j T_j B_{i, j} \in \mathbb{Q}$. -/
noncomputable def mirrorTransformedCoord (M : Matrix ι ι ℕ) (T : ι → ℕ) (i : ι) : ℚ :=
  ∑ j : ι, (T j : ℚ) * (invExponentMatrix M)ᵀ j i

/-- Definitional formula for `mirrorTransformedCoord`. -/
theorem mirrorTransformedCoord_def (M : Matrix ι ι ℕ) (T : ι → ℕ) (i : ι) :
    mirrorTransformedCoord M T i = ∑ j : ι, (T j : ℚ) * (invExponentMatrix M)ᵀ j i := by
  rfl

@[simp, grind =]
theorem mirrorTransformedCoord_apply (M : Matrix ι ι ℕ) (T : ι → ℕ) (i : ι) :
    mirrorTransformedCoord M T i = ∑ j : ι, (T j : ℚ) * (invExponentMatrix M)ᵀ j i := by
  rfl

/-- Expansion of `mirrorTransformedCoord` using `invExponentMatrix M i j`. -/
theorem mirrorTransformedCoord_eq_sum_invExponentMatrix (M : Matrix ι ι ℕ) (T : ι → ℕ) (i : ι) :
    mirrorTransformedCoord M T i = ∑ j : ι, (T j : ℚ) * invExponentMatrix M i j := by
  simp only [mirrorTransformedCoord_def, transpose_apply]

/-- Multiplying `mirrorTransformedCoord M T` on the left by a non-singular exponent matrix `M`
recovers `(T i : ℚ)`. -/
theorem mul_mirrorTransformedCoord_eq {M : Matrix ι ι ℕ} (hM : M.IsNonsingularExponent)
    (T : ι → ℕ) (i : ι) :
    ∑ j : ι, (M i j : ℚ) * mirrorTransformedCoord M T j = (T i : ℚ) := by
  simp_rw [mirrorTransformedCoord_eq_sum_invExponentMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, mul_comm (M i _ : ℚ) (T _ : ℚ), mul_assoc, ← Finset.mul_sum,
    sum_mul_invExponentMatrix_eq hM]
  simp

private lemma sum_ite_eq_mul_rat {α : Type*} [Fintype α] [DecidableEq α]
    (i : α) (c : ℚ) (y : α → ℚ) :
    ∑ j : α, (if i = j then c else 0) * y j = c * y i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

/-- Row-wise multiplication of `loopExponentMatrix aL` by a rational vector `y`. -/
theorem loopExponentMatrix_mul_vec_apply {n : ℕ} (hn : 1 ≤ n)
    (aL : Fin n → ℕ) (y : Fin n → ℚ) (i : Fin n) :
    ∑ j : Fin n, (loopExponentMatrix aL i j : ℚ) * y j =
      (aL i : ℚ) * y i + y ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  simp_rw [loopExponentMatrix_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, ((if i = j then aL i else 0 : ℕ) : ℚ) * y j = (aL i : ℚ) * y i := by
    have hcongr : ∀ j : Fin n, ((if i = j then aL i else 0 : ℕ) : ℚ) * y j =
        (if i = j then (aL i : ℚ) else 0) * y j := fun j ↦ by
      by_cases hj : i = j <;> simp [hj]
    simp_rw [hcongr]
    exact sum_ite_eq_mul_rat i (aL i : ℚ) y
  let q : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have h2 : ∑ j : Fin n, ((if (i.1 + 1) % n = j.1 then (1 : ℕ) else 0 : ℕ) : ℚ) * y j =
      1 * y q := by
    have hcongr : ∀ j : Fin n,
        ((if (i.1 + 1) % n = j.1 then (1 : ℕ) else 0 : ℕ) : ℚ) * y j =
          (if q = j then (1 : ℚ) else 0) * y j := fun j ↦ by
      have hiff : (i.1 + 1) % n = j.1 ↔ q = j := ⟨fun e ↦ Fin.ext e, fun e ↦ congrArg Fin.val e⟩
      by_cases hj : q = j
      · simp [hj, hiff.mpr hj]
      · have hne : (i.1 + 1) % n ≠ j.1 := fun e ↦ hj (hiff.mp e)
        simp [hj, hne]
    simp_rw [hcongr]
    exact sum_ite_eq_mul_rat q 1 y
  rw [h1, h2, one_mul]

private lemma chainExponentMatrix_mul_vec_of_lt {n : ℕ}
    (aC : Fin n → ℕ) (y : Fin n → ℚ) {t : ℕ} (ht : t + 1 < n) :
    ∑ j : Fin n, (chainExponentMatrix aC ⟨t, by omega⟩ j : ℚ) * y j =
      (aC ⟨t, by omega⟩ : ℚ) * y ⟨t, by omega⟩ + y ⟨t + 1, ht⟩ := by
  simp_rw [chainExponentMatrix_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  let it : Fin n := ⟨t, by omega⟩
  let it1 : Fin n := ⟨t + 1, ht⟩
  have h1 : ∑ j : Fin n, ((if it = j then aC it else 0 : ℕ) : ℚ) * y j = (aC it : ℚ) * y it := by
    have hcongr : ∀ j : Fin n, ((if it = j then aC it else 0 : ℕ) : ℚ) * y j =
        (if it = j then (aC it : ℚ) else 0) * y j := fun j ↦ by
      by_cases hj : it = j <;> simp [hj]
    simp_rw [hcongr]
    exact sum_ite_eq_mul_rat it (aC it : ℚ) y
  have h2 : ∑ j : Fin n, ((if t + 1 = j.1 then (1 : ℕ) else 0 : ℕ) : ℚ) * y j = 1 * y it1 := by
    have hcongr : ∀ j : Fin n, ((if t + 1 = j.1 then (1 : ℕ) else 0 : ℕ) : ℚ) * y j =
        (if it1 = j then (1 : ℚ) else 0) * y j := fun j ↦ by
      have hiff : t + 1 = j.1 ↔ it1 = j := ⟨fun e ↦ Fin.ext e, fun e ↦ congrArg Fin.val e⟩
      by_cases hj : it1 = j
      · simp [hj, hiff.mpr hj]
      · have hne : t + 1 ≠ j.1 := fun e ↦ hj (hiff.mp e)
        simp [hj, hne]
    simp_rw [hcongr]
    exact sum_ite_eq_mul_rat it1 1 y
  rw [h1, h2, one_mul]

private lemma chainExponentMatrix_mul_vec_last {n : ℕ} (hn : 1 ≤ n)
    (aC : Fin n → ℕ) (y : Fin n → ℚ) :
    ∑ j : Fin n, (chainExponentMatrix aC ⟨n - 1, by omega⟩ j : ℚ) * y j =
      (aC ⟨n - 1, by omega⟩ : ℚ) * y ⟨n - 1, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp [chainExponentMatrix_apply]
  · intro j _ hj
    have h1 : (⟨n - 1, by omega⟩ : Fin n) ≠ j := hj.symm
    have h2 : n - 1 + 1 ≠ j.1 := by have := j.2; omega
    simp [chainExponentMatrix_apply, h1, h2]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Specialization of `mul_mirrorTransformedCoord_eq` to a canonical loop matrix $L(a^L)$. -/
theorem loopExponentMatrix_mul_mirrorTransformedCoord {n : ℕ} (hn : 2 ≤ n)
    {aL : Fin n → ℕ} (haL : ∀ i : Fin n, 2 ≤ aL i) (T : Fin n → ℕ) (i : Fin n) :
    (aL i : ℚ) * mirrorTransformedCoord (loopExponentMatrix aL) T i +
      mirrorTransformedCoord (loopExponentMatrix aL) T ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
      (T i : ℚ) := by
  rw [← loopExponentMatrix_mul_vec_apply (by omega) aL _ i]
  exact mul_mirrorTransformedCoord_eq (isNonsingularExponent_loopExponentMatrix hn haL) T i

/-- Interior row specialization of `mul_mirrorTransformedCoord_eq` to a canonical chain matrix
$C(a^C)$ for $t + 1 < n$. -/
theorem chainExponentMatrix_mul_mirrorTransformedCoord_of_lt {n : ℕ}
    {aC : Fin n → ℕ} (haC : ∀ i : Fin n, 2 ≤ aC i) (T : Fin n → ℕ) {t : ℕ} (ht : t + 1 < n) :
    (aC ⟨t, by omega⟩ : ℚ) * mirrorTransformedCoord (chainExponentMatrix aC) T ⟨t, by omega⟩ +
      mirrorTransformedCoord (chainExponentMatrix aC) T ⟨t + 1, ht⟩ = (T ⟨t, by omega⟩ : ℚ) := by
  rw [← chainExponentMatrix_mul_vec_of_lt aC _ ht]
  exact mul_mirrorTransformedCoord_eq
    ((isNonsingularExponent_chainExponentMatrix_iff aC).mpr fun i ↦ by have := haC i; omega)
    T ⟨t, by omega⟩

/-- Last-row specialization of `mul_mirrorTransformedCoord_eq` to a canonical chain matrix
$C(a^C)$ at index $n - 1$. -/
theorem chainExponentMatrix_mul_mirrorTransformedCoord_last {n : ℕ} (hn : 1 ≤ n)
    {aC : Fin n → ℕ} (haC : ∀ i : Fin n, 2 ≤ aC i) (T : Fin n → ℕ) :
    (aC ⟨n - 1, by omega⟩ : ℚ) *
      mirrorTransformedCoord (chainExponentMatrix aC) T ⟨n - 1, by omega⟩ =
      (T ⟨n - 1, by omega⟩ : ℚ) := by
  rw [← chainExponentMatrix_mul_vec_last hn aC _]
  exact mul_mirrorTransformedCoord_eq
    ((isNonsingularExponent_chainExponentMatrix_iff aC).mpr fun i ↦ by have := haC i; omega)
    T ⟨n - 1, by omega⟩

/-- Mirror degree formula: the sum of transformed rational coordinates $\sum_j y_j$ equals the
dual rational weighted degree $(\sum_i T_i \bar{k}_i) / \bar{d}$. -/
theorem sum_mirrorTransformedCoord_eq_div_clearedWeightDegree {M : Matrix ι ι ℕ}
    (hMt : (Mᵀ).HasPositiveRationalWeights) (T : ι → ℕ) :
    ((∑ i : ι, T i * (Mᵀ).clearedWeight i : ℕ) : ℚ) / ((Mᵀ).clearedWeightDegree : ℚ) =
      ∑ j : ι, mirrorTransformedCoord M T j := by
  calc
    ((∑ i : ι, T i * (Mᵀ).clearedWeight i : ℕ) : ℚ) / ((Mᵀ).clearedWeightDegree : ℚ)
      = ∑ i : ι, (T i : ℚ) * (((Mᵀ).clearedWeight i : ℚ) / ((Mᵀ).clearedWeightDegree : ℚ)) := by
          push_cast; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc (T i : ℚ) _ _
    _ = ∑ i : ι, (T i : ℚ) * ∑ j : ι, invExponentMatrix M j i := by
          simp_rw [← sum_invExponentMatrix_left_clearedWeight_transpose hMt]
    _ = ∑ j : ι, mirrorTransformedCoord M T j := by
          simp_rw [Finset.mul_sum, mirrorTransformedCoord_eq_sum_invExponentMatrix]
          rw [Finset.sum_comm]

end MirrorTransformedCoordinates

section LoopChainMirrorBijection

/-- Mirror loop $\mathrm{SL}(L(a^L)^{\mathsf{T}})$-invariant chiral exponents of degree `deg`. -/
noncomputable def mirrorLoopChiralExponents {n : ℕ} (aL : Fin n → ℕ) (deg : ℕ) :
    Finset (Fin n → ℕ) :=
  invariantExponents (loopExponentMatrix aL)ᵀ
    (slSymmetrySubgroup (loopExponentMatrix aL)ᵀ)
    (loopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeight deg)

/-- Definitional formula for `mirrorLoopChiralExponents`. -/
theorem mirrorLoopChiralExponents_def {n : ℕ} (aL : Fin n → ℕ) (deg : ℕ) :
    mirrorLoopChiralExponents aL deg =
      invariantExponents (loopExponentMatrix aL)ᵀ
        (slSymmetrySubgroup (loopExponentMatrix aL)ᵀ)
        (loopChiralExponents aL (loopExponentMatrix aL)ᵀ.clearedWeight deg) := by
  rfl

@[simp, grind =]
theorem mem_mirrorLoopChiralExponents_iff {n : ℕ} (aL : Fin n → ℕ) (deg : ℕ) (T : Fin n → ℕ) :
    T ∈ mirrorLoopChiralExponents aL deg ↔
      (∀ i : Fin n, T i < aL i) ∧
        (∑ i : Fin n, (loopExponentMatrix aL)ᵀ.clearedWeight i * T i = deg) ∧
        ∀ γ ∈ slSymmetrySubgroup (loopExponentMatrix aL)ᵀ,
          expSymmetryPolyAut (loopExponentMatrix aL)ᵀ γ (monomialProd ℂ T) = monomialProd ℂ T := by
  simp only [mirrorLoopChiralExponents_def, mem_invariantExponents_iff,
    mem_loopChiralExponents_iff, and_assoc]

/-- Mirror chain $\mathrm{SL}(C(a^C)^{\mathsf{T}})$-invariant chiral exponents of degree `deg`. -/
noncomputable def mirrorChainChiralExponents {n : ℕ} (aC : Fin n → ℕ) (deg : ℕ) :
    Finset (Fin n → ℕ) :=
  invariantExponents (chainExponentMatrix aC)ᵀ
    (slSymmetrySubgroup (chainExponentMatrix aC)ᵀ)
    (chainTransposeChiralExponents aC (chainExponentMatrix aC)ᵀ.clearedWeight deg)

/-- Definitional formula for `mirrorChainChiralExponents`. -/
theorem mirrorChainChiralExponents_def {n : ℕ} (aC : Fin n → ℕ) (deg : ℕ) :
    mirrorChainChiralExponents aC deg =
      invariantExponents (chainExponentMatrix aC)ᵀ
        (slSymmetrySubgroup (chainExponentMatrix aC)ᵀ)
        (chainTransposeChiralExponents aC (chainExponentMatrix aC)ᵀ.clearedWeight deg) := by
  rfl

@[simp, grind =]
theorem mem_mirrorChainChiralExponents_iff {n : ℕ} (aC : Fin n → ℕ) (deg : ℕ) (T' : Fin n → ℕ) :
    T' ∈ mirrorChainChiralExponents aC deg ↔
      IsChainMilnorExponent (aC ∘ Fin.rev) (T' ∘ Fin.rev) ∧
        (∑ i : Fin n, (chainExponentMatrix aC)ᵀ.clearedWeight i * T' i = deg) ∧
        ∀ γ ∈ slSymmetrySubgroup (chainExponentMatrix aC)ᵀ,
          expSymmetryPolyAut (chainExponentMatrix aC)ᵀ γ (monomialProd ℂ T') =
            monomialProd ℂ T' := by
  simp only [mirrorChainChiralExponents_def, mem_invariantExponents_iff,
    mem_chainTransposeChiralExponents_iff, and_assoc]

/-- Canonical forward map $T(1) \mapsto T(2)$ sending a mirror loop chiral exponent to the
matching mirror chain chiral exponent with the same transformed rational coordinates $y_i$. -/
noncomputable def loopToChainMirrorExponent {n : ℕ} (aL : Fin n → ℕ) (d : ℕ)
    (T : Fin n → ℕ) (i : Fin n) : ℕ :=
  if h : i.1 + 1 < n then T i
  else Int.toNat
    ⌊(d : ℚ) * mirrorTransformedCoord (loopExponentMatrix aL) T ⟨n - 1, by omega⟩⌋

/-- Definitional formula for `loopToChainMirrorExponent`. -/
theorem loopToChainMirrorExponent_def {n : ℕ} (aL : Fin n → ℕ) (d : ℕ)
    (T : Fin n → ℕ) (i : Fin n) :
    loopToChainMirrorExponent aL d T i =
      if h : i.1 + 1 < n then T i
      else Int.toNat
        ⌊(d : ℚ) * mirrorTransformedCoord (loopExponentMatrix aL) T ⟨n - 1, by omega⟩⌋ := by
  rfl

theorem loopToChainMirrorExponent_of_lt {n : ℕ} (aL : Fin n → ℕ) (d : ℕ)
    (T : Fin n → ℕ) {i : Fin n} (hi : i.1 + 1 < n) :
    loopToChainMirrorExponent aL d T i = T i :=
  dite_eq_left hi

theorem loopToChainMirrorExponent_last {n : ℕ} (hn : 1 ≤ n) (aL : Fin n → ℕ) (d : ℕ)
    (T : Fin n → ℕ) :
    loopToChainMirrorExponent aL d T ⟨n - 1, by omega⟩ =
      Int.toNat
        ⌊(d : ℚ) * mirrorTransformedCoord (loopExponentMatrix aL) T ⟨n - 1, by omega⟩⌋ :=
  dite_eq_right (by dsimp only; omega)

@[simp]
theorem loopToChainMirrorExponent_zero {n : ℕ} (aL : Fin n → ℕ) (d : ℕ) :
    loopToChainMirrorExponent aL d 0 = 0 := by
  ext i
  by_cases hi : i.1 + 1 < n
  · simp [loopToChainMirrorExponent_of_lt aL d 0 hi]
  · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by have := i.2; omega)
    rw [hil, loopToChainMirrorExponent_last (by omega)]
    simp

/-- Canonical backward map $T(2) \mapsto T(1)$ sending a mirror chain chiral exponent to the
matching mirror loop chiral exponent with the same transformed rational coordinates $y_i$. -/
noncomputable def chainToLoopMirrorExponent {n : ℕ} (aL aC : Fin n → ℕ)
    (T' : Fin n → ℕ) (i : Fin n) : ℕ :=
  if h : i.1 + 1 < n then T' i
  else Int.toNat ⌊(aL ⟨n - 1, by omega⟩ : ℚ) *
    mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨n - 1, by omega⟩ +
    mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨0, by omega⟩⌋

/-- Definitional formula for `chainToLoopMirrorExponent`. -/
theorem chainToLoopMirrorExponent_def {n : ℕ} (aL aC : Fin n → ℕ)
    (T' : Fin n → ℕ) (i : Fin n) :
    chainToLoopMirrorExponent aL aC T' i =
      if h : i.1 + 1 < n then T' i
      else Int.toNat ⌊(aL ⟨n - 1, by omega⟩ : ℚ) *
        mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨n - 1, by omega⟩ +
        mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨0, by omega⟩⌋ := by
  rfl

theorem chainToLoopMirrorExponent_of_lt {n : ℕ} (aL aC : Fin n → ℕ)
    (T' : Fin n → ℕ) {i : Fin n} (hi : i.1 + 1 < n) :
    chainToLoopMirrorExponent aL aC T' i = T' i :=
  dite_eq_left hi

theorem chainToLoopMirrorExponent_last {n : ℕ} (hn : 1 ≤ n) (aL aC : Fin n → ℕ)
    (T' : Fin n → ℕ) :
    chainToLoopMirrorExponent aL aC T' ⟨n - 1, by omega⟩ =
      Int.toNat ⌊(aL ⟨n - 1, by omega⟩ : ℚ) *
        mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨n - 1, by omega⟩ +
        mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨0, by omega⟩⌋ :=
  dite_eq_right (by dsimp only; omega)

private lemma loop_row_of_lt {n : ℕ} (aL k : Fin n → ℕ) {d : ℕ}
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    {t : ℕ} (ht : t + 1 < n) :
    aL ⟨t, by omega⟩ * k ⟨t, by omega⟩ + k ⟨t + 1, ht⟩ = d := by
  have h := hL ⟨t, by omega⟩
  simp_rw [loopExponentMatrix_apply, add_mul, Finset.sum_add_distrib] at h
  have h1 : ∑ j : Fin n, (if (⟨t, by omega⟩ : Fin n) = j then aL ⟨t, by omega⟩ else 0) * k j =
      aL ⟨t, by omega⟩ * k ⟨t, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨t, by omega⟩]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hmod : (t + 1) % n = t + 1 := Nat.mod_eq_of_lt ht
  have h2 : ∑ j : Fin n, (if (t + 1) % n = j.1 then (1 : ℕ) else 0) * k j = k ⟨t + 1, ht⟩ := by
    rw [hmod, Finset.sum_eq_single ⟨t + 1, ht⟩]
    · simp
    · intro j _ hj
      have hne : t + 1 ≠ j.1 := fun e ↦ hj (Fin.ext e.symm)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [h1, h2] at h; exact h

private lemma loop_row_last {n : ℕ} (hn : 2 ≤ n) (aL k : Fin n → ℕ) {d : ℕ}
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d) :
    aL ⟨n - 1, by omega⟩ * k ⟨n - 1, by omega⟩ + k ⟨0, by omega⟩ = d := by
  have h := hL ⟨n - 1, by omega⟩
  simp_rw [loopExponentMatrix_apply, add_mul, Finset.sum_add_distrib] at h
  have h1 : ∑ j : Fin n,
      (if (⟨n - 1, by omega⟩ : Fin n) = j then aL ⟨n - 1, by omega⟩ else 0) * k j =
      aL ⟨n - 1, by omega⟩ * k ⟨n - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hmod : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  have h2 : ∑ j : Fin n, (if (n - 1 + 1) % n = j.1 then (1 : ℕ) else 0) * k j =
      k ⟨0, by omega⟩ := by
    rw [hmod, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have hne : (0 : ℕ) ≠ j.1 := fun e ↦ hj (Fin.ext e.symm)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [h1, h2] at h; exact h

/-- Non-final row weight equation for a chain exponent matrix. -/
theorem chain_row_of_lt {n : ℕ} (aC k : Fin n → ℕ) {d : ℕ}
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    {t : ℕ} (ht : t + 1 < n) :
    aC ⟨t, by omega⟩ * k ⟨t, by omega⟩ + k ⟨t + 1, ht⟩ = d := by
  have h := hC ⟨t, by omega⟩
  simp_rw [chainExponentMatrix_apply, add_mul, Finset.sum_add_distrib] at h
  have h1 : ∑ j : Fin n, (if (⟨t, by omega⟩ : Fin n) = j then aC ⟨t, by omega⟩ else 0) * k j =
      aC ⟨t, by omega⟩ * k ⟨t, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨t, by omega⟩]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have h2 : ∑ j : Fin n, (if t + 1 = j.1 then (1 : ℕ) else 0) * k j = k ⟨t + 1, ht⟩ := by
    rw [Finset.sum_eq_single ⟨t + 1, ht⟩]
    · simp
    · intro j _ hj
      have hne : t + 1 ≠ j.1 := fun e ↦ hj (Fin.ext e.symm)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [h1, h2] at h; exact h

private lemma chain_row_last {n : ℕ} (hn : 1 ≤ n) (aC k : Fin n → ℕ) {d : ℕ}
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d) :
    aC ⟨n - 1, by omega⟩ * k ⟨n - 1, by omega⟩ = d := by
  have h := hC ⟨n - 1, by omega⟩
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩] at h
  · simpa [chainExponentMatrix_apply] using h
  · intro j _ hj
    have h1 : (⟨n - 1, by omega⟩ : Fin n) ≠ j := hj.symm
    have h2 : n - 1 + 1 ≠ j.1 := by have := j.2; omega
    simp [chainExponentMatrix_apply, h1, h2]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Shared weights force equal non-final exponents $a_i^L = a_i^C$ ($i < n - 1$). -/
theorem aL_eq_aC_of_lt {n : ℕ} {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    {t : ℕ} (ht : t + 1 < n) :
    aL ⟨t, by omega⟩ = aC ⟨t, by omega⟩ := by
  have h1 := loop_row_of_lt aL k hL ht
  have h2 := chain_row_of_lt aC k hC ht
  have hk := hk_pos ⟨t, by omega⟩
  have hmul : aL ⟨t, by omega⟩ * k ⟨t, by omega⟩ = aC ⟨t, by omega⟩ * k ⟨t, by omega⟩ := by omega
  exact Nat.mul_right_cancel (by omega) hmul

/-- Final chain exponent $a_{n-1}^C = d$ when $k_{n-1} = 1$. -/
theorem aC_last_eq {n : ℕ} (hn : 1 ≤ n) {aC k : Fin n → ℕ} {d : ℕ}
    (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d) :
    aC ⟨n - 1, by omega⟩ = d := by
  have h := chain_row_last hn aC k hC
  rw [hk_last, mul_one] at h; exact h

/-- Final loop weight relation $a_{n-1}^L + k_0 = d$ when $k_{n-1} = 1$. -/
theorem aL_last_add_k_zero_eq {n : ℕ} (hn : 2 ≤ n) {aL k : Fin n → ℕ} {d : ℕ}
    (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d) :
    aL ⟨n - 1, by omega⟩ + k ⟨0, by omega⟩ = d := by
  have h := loop_row_last hn aL k hL
  rw [hk_last, mul_one] at h; exact h

/-- Lower bound $4 \le d$ for $n \ge 4$ positive weights summing to $d$. -/
theorem d_pos_of_four_le {n : ℕ} (hn : 4 ≤ n) {k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hd : d = ∑ i : Fin n, k i) : 4 ≤ d := by
  have h4 : 4 ≤ ∑ _ : Fin n, (1 : ℕ) := by simp; omega
  have hle : ∑ _ : Fin n, (1 : ℕ) ≤ ∑ i : Fin n, k i :=
    Finset.sum_le_sum fun i _ ↦ hk_pos i
  omega

/-- Strict upper bound $k_i < d$ for $n \ge 4$ positive weights summing to $d$. -/
theorem k_lt_d_of_four_le {n : ℕ} (hn : 4 ≤ n) {k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hd : d = ∑ i : Fin n, k i) (i : Fin n) :
    k i < d := by
  let j : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro h
    by_cases h0 : i.1 = 0
    · have hv : i.1 = 1 := by simpa only [j, h0, ↓reduceIte] using congrArg Fin.val h
      omega
    · have hv : i.1 = 0 := by simpa only [j, h0, ↓reduceIte] using congrArg Fin.val h
      omega
  have hle : k i + k j ≤ ∑ l : Fin n, k l := by
    have hsub : ∑ l ∈ ({i, j} : Finset (Fin n)), k l ≤ ∑ l : Fin n, k l :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at hsub
    exact hsub
  have hkj := hk_pos j
  omega

/-- The transposed loop matrix $L(a^L)^{\mathsf{T}}$ has positive rational weights and is strict
Calabi–Yau. -/
theorem loopTranspose_calabiYau {n : ℕ} (hn : 4 ≤ n)
    {aL k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d) :
    (loopExponentMatrix aL)ᵀ.HasPositiveRationalWeights ∧
      (loopExponentMatrix aL)ᵀ.IsStrictCalabiYauExponent := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hns := isNonsingularExponent_loopExponentMatrix (by omega) haL
  have hgcd : (Finset.univ : Finset (Fin n)).gcd k = 1 := by
    have hdvd : (Finset.univ : Finset (Fin n)).gcd k ∣ k ⟨n - 1, by omega⟩ :=
      Finset.gcd_dvd (Finset.mem_univ _)
    rw [hk_last] at hdvd; exact Nat.dvd_one.mp hdvd
  obtain ⟨_, _, _, hcy_fn⟩ := clearedWeight_eq_of_sum_mul_eq_of_gcd_eq_one hns hk_pos hgcd hL
  have hcy := (isStrictCalabiYauExponent_transpose_iff _).mpr (hcy_fn hd)
  have hpos : (loopExponentMatrix aL)ᵀ.HasPositiveRationalWeights := by
    rw [← hasPositiveRationalWeights_reindex_iff Fin.revPerm (loopExponentMatrix aL)ᵀ,
      reindex_revPerm_loopExponentMatrix_transpose]
    exact hasPositiveRationalWeights_loopExponentMatrix (by omega) fun i ↦ haL i.rev
  exact ⟨hpos, hcy⟩

/-- The transposed chain matrix $C(a^C)^{\mathsf{T}}$ has positive rational weights and is strict
Calabi–Yau. -/
theorem chainTranspose_calabiYau {n : ℕ} (hn : 4 ≤ n)
    {aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d) :
    (chainExponentMatrix aC)ᵀ.HasPositiveRationalWeights ∧
      (chainExponentMatrix aC)ᵀ.IsStrictCalabiYauExponent := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hns := (isNonsingularExponent_chainExponentMatrix_iff aC).mpr fun i ↦ by
    have := haC i; omega
  have hgcd : (Finset.univ : Finset (Fin n)).gcd k = 1 := by
    have hdvd : (Finset.univ : Finset (Fin n)).gcd k ∣ k ⟨n - 1, by omega⟩ :=
      Finset.gcd_dvd (Finset.mem_univ _)
    rw [hk_last] at hdvd; exact Nat.dvd_one.mp hdvd
  obtain ⟨_, _, _, hcy_fn⟩ := clearedWeight_eq_of_sum_mul_eq_of_gcd_eq_one hns hk_pos hgcd hC
  have hcy := (isStrictCalabiYauExponent_transpose_iff _).mpr (hcy_fn hd)
  have hpos : (chainExponentMatrix aC)ᵀ.HasPositiveRationalWeights := by
    rw [← hasPositiveRationalWeights_reindex_iff Fin.revPerm (chainExponentMatrix aC)ᵀ,
      reindex_revPerm_chainExponentMatrix_transpose]
    exact hasPositiveRationalWeights_chainExponentMatrix fun i ↦ haC i.rev
  exact ⟨hpos, hcy⟩

/-- Characterization of $\mathrm{SL}(L(a^L)^{\mathsf{T}})$-invariance via integrality on
`weightDivLattice k d`. -/
theorem loop_slInvariant_iff_forall_weightDivLattice {n : ℕ} (hn : 4 ≤ n)
    {aL k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (T : Fin n → ℕ) :
    (∀ γ ∈ slSymmetrySubgroup (loopExponentMatrix aL)ᵀ,
        expSymmetryPolyAut (loopExponentMatrix aL)ᵀ γ (monomialProd ℂ T) =
          monomialProd ℂ T) ↔
      ∀ v ∈ weightDivLattice k d,
        ∃ z : ℤ, ∑ i : Fin n, (v i : ℚ) * mirrorTransformedCoord (loopExponentMatrix aL) T i =
          (z : ℚ) := by
  have hgen := closure_loopChiralExponents_eq_krawitzDual hn hk_pos hk_last hd haL hL
  have hspan := span_loopChiralExponents hn hk_pos hk_last hd haL hL
  rw [← krawitzDualSubgroup_jSymmetrySubgroup (loopExponentMatrix aL),
    forall_mem_krawitzDualSubgroup_monomialProd_iff_exists_int_bhkPairing _ _ _ hgen T]
  refine ⟨fun hs v hv ↦ ?_, fun hv s ↦ ?_⟩
  · have hv' : v ∈ Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (loopChiralExponents aL k d : Set (Fin n → ℕ))) := by
      rwa [hspan]
    have hrange : ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
        (loopChiralExponents aL k d : Set (Fin n → ℕ))) =
        Set.range (fun s : loopChiralExponents aL k d ↦ Int.ofNat ∘ s.1) := by
      ext x; simp
    rw [hrange] at hv'
    obtain ⟨z, hz⟩ := exists_int_bhkPairing_of_mem_span (loopExponentMatrix aL) _
      (Int.ofNat ∘ T) hs hv'
    refine ⟨z, ?_⟩
    rw [bhkPairing_eq_sum_mul_invTranspose] at hz
    simpa only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast,
      mirrorTransformedCoord_def] using hz
  · have hs_mem : (Int.ofNat ∘ s.1) ∈ weightDivLattice k d := by
      rw [← hspan]
      exact Submodule.subset_span ⟨s.1, s.2, rfl⟩
    obtain ⟨z, hz⟩ := hv _ hs_mem
    refine ⟨z, ?_⟩
    rw [bhkPairing_eq_sum_mul_invTranspose]
    simpa only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast,
      mirrorTransformedCoord_def] using hz

/-- Characterization of $\mathrm{SL}(C(a^C)^{\mathsf{T}})$-invariance via integrality on
`weightDivLattice k d`. -/
theorem chain_slInvariant_iff_forall_weightDivLattice {n : ℕ} (hn : 4 ≤ n)
    {aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (T' : Fin n → ℕ) :
    (∀ γ ∈ slSymmetrySubgroup (chainExponentMatrix aC)ᵀ,
        expSymmetryPolyAut (chainExponentMatrix aC)ᵀ γ (monomialProd ℂ T') =
          monomialProd ℂ T') ↔
      ∀ v ∈ weightDivLattice k d,
        ∃ z : ℤ, ∑ i : Fin n, (v i : ℚ) * mirrorTransformedCoord (chainExponentMatrix aC) T' i =
          (z : ℚ) := by
  have hgen := closure_chainChiralExponents_eq_krawitzDual hn hk_pos hk_last hd haC hC
  have hspan := span_chainChiralExponents hn hk_pos hk_last hd haC hC
  rw [← krawitzDualSubgroup_jSymmetrySubgroup (chainExponentMatrix aC),
    forall_mem_krawitzDualSubgroup_monomialProd_iff_exists_int_bhkPairing _ _ _ hgen T']
  refine ⟨fun hs v hv ↦ ?_, fun hv s ↦ ?_⟩
  · have hv' : v ∈ Submodule.span ℤ
        ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
          (chainChiralExponents aC k d : Set (Fin n → ℕ))) := by
      rwa [hspan]
    have hrange : ((fun s : Fin n → ℕ ↦ Int.ofNat ∘ s) ''
        (chainChiralExponents aC k d : Set (Fin n → ℕ))) =
        Set.range (fun s : chainChiralExponents aC k d ↦ Int.ofNat ∘ s.1) := by
      ext x; simp
    rw [hrange] at hv'
    obtain ⟨z, hz⟩ := exists_int_bhkPairing_of_mem_span (chainExponentMatrix aC) _
      (Int.ofNat ∘ T') hs hv'
    refine ⟨z, ?_⟩
    rw [bhkPairing_eq_sum_mul_invTranspose] at hz
    simpa only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast,
      mirrorTransformedCoord_def] using hz
  · have hs_mem : (Int.ofNat ∘ s.1) ∈ weightDivLattice k d := by
      rw [← hspan]
      exact Submodule.subset_span ⟨s.1, s.2, rfl⟩
    obtain ⟨z, hz⟩ := hv _ hs_mem
    refine ⟨z, ?_⟩
    rw [bhkPairing_eq_sum_mul_invTranspose]
    simpa only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast,
      mirrorTransformedCoord_def] using hz

private lemma mirrorTransformedCoord_loop_bounds {n : ℕ} (hn : 4 ≤ n)
    {aL : Fin n → ℕ} (haL : ∀ i : Fin n, 2 ≤ aL i)
    {T : Fin n → ℕ} (hT : ∀ i : Fin n, T i < aL i) (i : Fin n) :
    -1 < mirrorTransformedCoord (loopExponentMatrix aL) T i ∧
      mirrorTransformedCoord (loopExponentMatrix aL) T i < 1 := by
  obtain ⟨y, hy_def⟩ : ∃ y : Fin n → ℚ, y = mirrorTransformedCoord (loopExponentMatrix aL) T :=
    ⟨_, rfl⟩
  rw [← hy_def]
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ y hnonempty
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ y hnonempty
  have hrow_min : (aL imin : ℚ) * y imin + y ⟨(imin.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
      (T imin : ℚ) := by
    rw [hy_def]
    exact loopExponentMatrix_mul_mirrorTransformedCoord (by omega) haL T imin
  have hrow_max : (aL imax : ℚ) * y imax + y ⟨(imax.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
      (T imax : ℚ) := by
    rw [hy_def]
    exact loopExponentMatrix_mul_mirrorTransformedCoord (by omega) haL T imax
  have hTmin : (0 : ℚ) ≤ (T imin : ℚ) := Nat.cast_nonneg _
  have hTmax : (T imax : ℚ) ≤ (aL imax : ℚ) - 1 := by
    have hlt : T imax + 1 ≤ aL imax := hT imax
    have hq : ((T imax + 1 : ℕ) : ℚ) ≤ (aL imax : ℚ) := Nat.cast_le.mpr hlt
    push_cast at hq; linarith
  have hmin_le : y imin ≤ y ⟨(imax.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
    himin _ (Finset.mem_univ _)
  have hmax_ge : y ⟨(imin.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ ≤ y imax :=
    himax _ (Finset.mem_univ _)
  have ha_min : (2 : ℚ) ≤ (aL imin : ℚ) := Nat.cast_le.mpr (haL imin)
  have ha_max : (2 : ℚ) ≤ (aL imax : ℚ) := Nat.cast_le.mpr (haL imax)
  have hsum_min : 0 ≤ (aL imin : ℚ) * y imin + y imax := by linarith
  have hsum_max : (aL imax : ℚ) * y imax + y imin ≤ (aL imax : ℚ) - 1 := by linarith
  have hbounds : -1 < y imin ∧ y imax < 1 := by
    by_cases hle0 : y imax ≤ 0
    · have hymin_nonneg : 0 ≤ y imin := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · push Not at hle0
      by_cases hymin0 : 0 ≤ y imin
      · exact ⟨by linarith, by nlinarith⟩
      · push Not at hymin0
        have h2min : -(y imax) ≤ 2 * y imin := by nlinarith
        have hmax_lt : y imax < 1 := by nlinarith
        exact ⟨by linarith, hmax_lt⟩
  exact ⟨lt_of_lt_of_le hbounds.1 (himin i (Finset.mem_univ i)),
    lt_of_le_of_lt (himax i (Finset.mem_univ i)) hbounds.2⟩

private lemma false_of_odd_loop_mod_neg_k_div_d {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hd : d = ∑ i : Fin n, k i)
    (haL : ∀ i : Fin n, 2 ≤ aL i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    {T : Fin n → ℕ} (hT : ∀ i : Fin n, T i < aL i)
    (hmod : ∀ i : Fin n, ∃ w : ℤ,
      mirrorTransformedCoord (loopExponentMatrix aL) T i = (w : ℚ) - (k i : ℚ) / (d : ℚ)) :
    False := by
  let y := mirrorTransformedCoord (loopExponentMatrix aL) T
  have hd_ge := d_pos_of_four_le hn hk_pos hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  choose w hw using hmod
  have hw01 : ∀ i : Fin n, w i = 0 ∨ w i = 1 := fun i ↦ by
    have hbd := mirrorTransformedCoord_loop_bounds hn haL hT i
    have hk_p : (0 : ℚ) < (k i : ℚ) := Nat.cast_pos.mpr (hk_pos i)
    have hk_l : (k i : ℚ) < (d : ℚ) := Nat.cast_lt.mpr (k_lt_d_of_four_le hn hk_pos hd i)
    have hdiv_p : 0 < (k i : ℚ) / (d : ℚ) := div_pos hk_p hd_pos
    have hdiv_l : (k i : ℚ) / (d : ℚ) < 1 := (div_lt_one hd_pos).mpr hk_l
    have hwi := hw i
    have hgt_q : ((-1 : ℤ) : ℚ) < (w i : ℚ) := by push_cast; linarith [hwi, hbd.1]
    have hlt_q : (w i : ℚ) < ((2 : ℤ) : ℚ) := by push_cast; linarith [hwi, hbd.2]
    have hgt : (-1 : ℤ) < w i := Int.cast_lt.mp hgt_q
    have hlt : w i < 2 := Int.cast_lt.mp hlt_q
    omega
  have hstep : ∀ i : Fin n, w ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = 1 - w i := by
    intro i
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hrow : (aL i : ℚ) * y i + y j = (T i : ℚ) :=
      loopExponentMatrix_mul_mirrorTransformedCoord (by omega) haL T i
    have hLk : ((aL i * k i + k j : ℕ) : ℚ) = (d : ℚ) := by
      have hq : ∑ l : Fin n, (loopExponentMatrix aL i l : ℚ) * (k l : ℚ) = (d : ℚ) := by
        exact_mod_cast hL i
      rw [loopExponentMatrix_mul_vec_apply (by omega) aL (fun l ↦ (k l : ℚ)) i] at hq
      simpa only [Nat.cast_add, Nat.cast_mul] using hq
    have hTq : (T i : ℚ) = (aL i : ℚ) * (w i : ℚ) + (w j : ℚ) - 1 := by
      dsimp only [y] at hrow
      rw [hw i, hw j] at hrow
      have hcalc : (aL i : ℚ) * ((w i : ℚ) - (k i : ℚ) / (d : ℚ)) +
          ((w j : ℚ) - (k j : ℚ) / (d : ℚ)) =
          (aL i : ℚ) * (w i : ℚ) + (w j : ℚ) -
            ((aL i * k i + k j : ℕ) : ℚ) / (d : ℚ) := by push_cast; ring
      rw [hcalc, hLk, div_self hd_pos.ne'] at hrow
      linarith
    change w j = 1 - w i
    rcases hw01 i with hi0 | hi1 <;> rcases hw01 j with hj0 | hj1
    · rw [hi0, hj0, Int.cast_zero, mul_zero, zero_add, zero_sub] at hTq
      have : (0 : ℚ) ≤ (T i : ℚ) := Nat.cast_nonneg _
      linarith
    · omega
    · omega
    · rw [hi1, hj1, Int.cast_one, mul_one, add_sub_cancel_right] at hTq
      have hnat : T i = aL i := Nat.cast_injective hTq
      have := hT i
      omega
  have halt : ∀ s : ℕ, w ⟨s % n, Nat.mod_lt _ (by omega)⟩ =
      if s % 2 = 0 then w ⟨0, by omega⟩ else 1 - w ⟨0, by omega⟩ := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hmod_eq : (⟨(s + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨((⟨s % n, Nat.mod_lt _ (by omega)⟩ : Fin n).1 + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp [Nat.add_mod])
      rw [hmod_eq, hstep, ih]
      split_ifs <;> omega
  have hfull := halt n
  have hn0 : (⟨n % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
    Fin.ext (Nat.mod_self n)
  rw [hn0] at hfull
  obtain ⟨m, hm⟩ := hn_odd
  have hodd : n % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceIte] at hfull
  omega

/-- Integrality of $d y_{n-1}$ and $y_a - k_a y_{n-1}$ from integrality on
`weightDivLattice k d`. -/
theorem forall_weightDivLattice_integrality_props {n : ℕ} (hn : 4 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℕ} {k : Fin n → ℕ} {d : ℕ}
    (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (T : Fin n → ℕ)
    (hint : ∀ v ∈ weightDivLattice k d,
      ∃ z : ℤ, ∑ i : Fin n, (v i : ℚ) * mirrorTransformedCoord M T i = (z : ℚ)) :
    (∃ z : ℤ, (d : ℚ) * mirrorTransformedCoord M T ⟨n - 1, by omega⟩ = (z : ℚ)) ∧
      ∀ a : Fin (n - 1),
        ∃ z : ℤ, mirrorTransformedCoord M T ⟨a.1, by omega⟩ -
          (k ⟨a.1, by omega⟩ : ℚ) * mirrorTransformedCoord M T ⟨n - 1, by omega⟩ = (z : ℚ) := by
  let y := mirrorTransformedCoord M T
  refine ⟨?_, fun a ↦ ?_⟩
  · let vd : Fin n → ℤ := fun j ↦ if j = ⟨n - 1, by omega⟩ then (d : ℤ) else 0
    have hvd_mem : vd ∈ weightDivLattice k d := by
      rw [mem_weightDivLattice_iff]
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp [vd, hk_last]
      · intro j _ hj; simp [vd, hj]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    obtain ⟨z, hz⟩ := hint vd hvd_mem
    refine ⟨z, ?_⟩
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩] at hz
    · simpa [vd, y, mul_comm] using hz
    · intro j _ hj; simp [vd, hj]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · have hva_mem : latticeBasisVec k a ∈ weightDivLattice k d :=
      weightKernelLattice_le_weightDivLattice k d
        (latticeBasisVec_mem_weightKernelLattice (by omega) hk_last a)
    obtain ⟨z, hz⟩ := hint (latticeBasisVec k a) hva_mem
    refine ⟨-z, ?_⟩
    let ia : Fin n := ⟨a.1, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    have hne : ia ≠ il := Fin.ne_of_val_ne (by dsimp [ia, il]; omega)
    rw [Finset.sum_eq_add ia il hne] at hz
    · dsimp only [ia, il] at hz
      rw [latticeBasisVec_self, latticeBasisVec_last] at hz
      push_cast at hz ⊢
      linarith
    · intro j _ ⟨hja, hjl⟩
      have h1 : j.1 ≠ a.1 := fun e ↦ hja (Fin.ext e)
      have h2 : j.1 ≠ n - 1 := fun e ↦ hjl (Fin.ext e)
      rw [latticeBasisVec_of_ne k a h1 h2, Int.cast_zero, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma mirrorTransformedCoord_loop_last_nonneg {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    {T : Fin n → ℕ} (hT : ∀ i : Fin n, T i < aL i)
    (hint : ∀ v ∈ weightDivLattice k d,
      ∃ z : ℤ, ∑ i : Fin n, (v i : ℚ) * mirrorTransformedCoord (loopExponentMatrix aL) T i =
        (z : ℚ)) :
    0 ≤ mirrorTransformedCoord (loopExponentMatrix aL) T ⟨n - 1, by omega⟩ := by
  let y := mirrorTransformedCoord (loopExponentMatrix aL) T
  obtain ⟨⟨zd, hzd⟩, hka⟩ := forall_weightDivLattice_integrality_props hn hk_last T hint
  have hd_ge := d_pos_of_four_le hn hk_pos hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  by_contra hneg
  push Not at hneg
  have hzd_q : (zd : ℚ) < ((0 : ℤ) : ℚ) := by
    rw [Int.cast_zero, ← hzd]
    exact mul_neg_of_pos_of_neg hd_pos hneg
  have hzd_neg : zd < 0 := Int.cast_lt.mp hzd_q
  let r : ℕ := (-zd).toNat
  have hr_pos : 1 ≤ r := by omega
  have hy_last_r : y ⟨n - 1, by omega⟩ = -(r : ℚ) / (d : ℚ) := by
    have hzd_eq : (zd : ℚ) = -(r : ℚ) := by
      have : zd = -(r : ℤ) := by dsimp [r]; omega
      exact_mod_cast this
    rw [hzd_eq] at hzd
    field_simp [hd_pos.ne'] at hzd ⊢
    linarith
  have hrow_last : (aL ⟨n - 1, by omega⟩ : ℚ) * y ⟨n - 1, by omega⟩ + y ⟨0, by omega⟩ =
      (T ⟨n - 1, by omega⟩ : ℚ) := by
    have h := loopExponentMatrix_mul_mirrorTransformedCoord (by omega) haL T ⟨n - 1, by omega⟩
    have hmod : ((⟨n - 1, by omega⟩ : Fin n).1 + 1) % n = 0 := by
      dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    have hidx : (⟨((⟨n - 1, by omega⟩ : Fin n).1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨0, by omega⟩ := Fin.ext hmod
    simpa only [hidx] using h
  have hr_eq_one : r = 1 := by
    have hL0 := loop_row_of_lt aL k hL (t := 0) (by omega)
    have hkn : aL ⟨n - 1, by omega⟩ + k ⟨0, by omega⟩ = d :=
      aL_last_add_k_zero_eq (by omega) hk_last hL
    have hk01 : (⟨0 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext rfl
    rw [hk01] at hL0
    have h2k0 : 2 * k ⟨0, by omega⟩ + 1 ≤ d := by
      have ha0 := haL ⟨0, by omega⟩
      have hk1 := hk_pos ⟨1, by omega⟩
      have hmul : 2 * k ⟨0, by omega⟩ ≤ aL ⟨0, by omega⟩ * k ⟨0, by omega⟩ :=
        Nat.mul_le_mul_right _ ha0
      omega
    have h2aL : d < 2 * aL ⟨n - 1, by omega⟩ := by omega
    have hy0_lt : y ⟨0, by omega⟩ < 1 :=
      (mirrorTransformedCoord_loop_bounds hn haL hT ⟨0, by omega⟩).2
    have hT_nonneg : (0 : ℚ) ≤ (T ⟨n - 1, by omega⟩ : ℚ) := Nat.cast_nonneg _
    rw [hy_last_r] at hrow_last
    have hmul_q : (r : ℚ) * (aL ⟨n - 1, by omega⟩ : ℚ) < (d : ℚ) := by
      have hlt1 : (aL ⟨n - 1, by omega⟩ : ℚ) * ((r : ℚ) / (d : ℚ)) < 1 := by
        have : (aL ⟨n - 1, by omega⟩ : ℚ) * (-(r : ℚ) / (d : ℚ)) =
            -((aL ⟨n - 1, by omega⟩ : ℚ) * ((r : ℚ) / (d : ℚ))) := by ring
        linarith
      field_simp [hd_pos.ne'] at hlt1
      linarith
    have hmul_nat : r * aL ⟨n - 1, by omega⟩ < d := by exact_mod_cast hmul_q
    by_contra hr1
    have hr2 : 2 ≤ r := by omega
    have hge : 2 * aL ⟨n - 1, by omega⟩ ≤ r * aL ⟨n - 1, by omega⟩ := Nat.mul_le_mul_right _ hr2
    omega
  have hy_last_one : y ⟨n - 1, by omega⟩ = -(1 : ℚ) / (d : ℚ) := by
    rw [hy_last_r, hr_eq_one, Nat.cast_one]
  refine false_of_odd_loop_mod_neg_k_div_d hn hn_odd hk_pos hd haL hL hT fun i ↦ ?_
  by_cases hi : i.1 < n - 1
  · obtain ⟨za, hza⟩ := hka ⟨i.1, hi⟩
    refine ⟨za, ?_⟩
    have hi_eq : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
    change y ⟨i.1, by omega⟩ - (k ⟨i.1, by omega⟩ : ℚ) * y ⟨n - 1, by omega⟩ = (za : ℚ) at hza
    rw [hi_eq, hy_last_one] at hza
    change y i = (za : ℚ) - (k i : ℚ) / (d : ℚ)
    have : (k i : ℚ) * (-(1 : ℚ) / (d : ℚ)) = -((k i : ℚ) / (d : ℚ)) := by ring
    linarith
  · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by have := i.2; omega)
    refine ⟨0, ?_⟩
    rw [hil, hk_last, Nat.cast_one, Int.cast_zero, zero_sub]
    simpa only [neg_div] using hy_last_one

/-- Equality of transformed period coordinates from left multiplication by a nonsingular matrix. -/
theorem mirrorTransformedCoord_eq_of_mul_eq {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ} (hM₂ : M₂.IsNonsingularExponent)
    {T₁ T₂ : Fin n → ℕ}
    (hmul : ∀ i : Fin n, ∑ j : Fin n, (M₂ i j : ℚ) * mirrorTransformedCoord M₁ T₁ j = (T₂ i : ℚ)) :
    mirrorTransformedCoord M₂ T₂ = mirrorTransformedCoord M₁ T₁ := by
  ext j
  calc
    mirrorTransformedCoord M₂ T₂ j
      = ∑ i : Fin n, (T₂ i : ℚ) * invExponentMatrix M₂ j i :=
          mirrorTransformedCoord_eq_sum_invExponentMatrix _ _ _
    _ = ∑ i : Fin n, (∑ l : Fin n, (M₂ i l : ℚ) * mirrorTransformedCoord M₁ T₁ l) *
          invExponentMatrix M₂ j i := by
          simp_rw [hmul]
    _ = ∑ l : Fin n, mirrorTransformedCoord M₁ T₁ l *
          ∑ i : Fin n, invExponentMatrix M₂ j i * (M₂ i l : ℚ) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = mirrorTransformedCoord M₁ T₁ j := by
          simp_rw [sum_invExponentMatrix_mul_eq hM₂]; simp

/-- **Equation `\eqref{R-B}` (`revised_version.tex:532-534`)**: for odd $n \ge 5$, the forward
mirror map $T(2) = \mathrm{loopToChainMirrorExponent}(a^L, d, T(1))$ preserves the transformed
rational period coordinates $y_i = \sum_j T_j (B^{\mathsf{T}})_{j, i}$. -/
theorem mirrorTransformedCoord_loopToChainMirrorExponent {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    {deg : ℕ} {T : Fin n → ℕ} (hT : T ∈ mirrorLoopChiralExponents aL deg) :
    mirrorTransformedCoord (chainExponentMatrix aC) (loopToChainMirrorExponent aL d T) =
      mirrorTransformedCoord (loopExponentMatrix aL) T := by
  rw [mem_mirrorLoopChiralExponents_iff] at hT
  let y := mirrorTransformedCoord (loopExponentMatrix aL) T
  let T' := loopToChainMirrorExponent aL d T
  have hint :=
    (loop_slInvariant_iff_forall_weightDivLattice hn hk_pos hk_last hd haL hL T).mp hT.2.2
  have hy_nonneg :=
    mirrorTransformedCoord_loop_last_nonneg hn hn_odd hk_pos hk_last hd haL hL hT.1 hint
  obtain ⟨⟨zd, hzd⟩, _⟩ := forall_weightDivLattice_integrality_props hn hk_last T hint
  have hd_ge := d_pos_of_four_le hn hk_pos hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hzd_nonneg : 0 ≤ zd := by
    have hq : (0 : ℚ) ≤ (zd : ℚ) := hzd ▸ mul_nonneg hd_pos.le hy_nonneg
    exact Int.cast_nonneg_iff.mp hq
  have hT'_last_cast : (T' ⟨n - 1, by omega⟩ : ℚ) = (d : ℚ) * y ⟨n - 1, by omega⟩ := by
    dsimp only [T']
    rw [loopToChainMirrorExponent_last (by omega), hzd, Int.floor_intCast]
    exact_mod_cast Int.toNat_of_nonneg hzd_nonneg
  have hMC := (isNonsingularExponent_chainExponentMatrix_iff aC).mpr fun l ↦ by
    have := haC l; omega
  refine mirrorTransformedCoord_eq_of_mul_eq hMC fun i ↦ ?_
  by_cases hi : i.1 + 1 < n
  · have hi_eq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
    have hT'_lt : T' ⟨i.1, by omega⟩ = T ⟨i.1, by omega⟩ :=
      loopToChainMirrorExponent_of_lt aL d T (i := ⟨i.1, by omega⟩) hi
    have ha_eq : aC ⟨i.1, by omega⟩ = aL ⟨i.1, by omega⟩ :=
      (aL_eq_aC_of_lt hk_pos hL hC hi).symm
    have hrowL := loopExponentMatrix_mul_mirrorTransformedCoord (by omega) haL T ⟨i.1, by omega⟩
    have hmod : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt hi
    have hidx : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.1 + 1, hi⟩ :=
      Fin.ext hmod
    have hchain_row := chainExponentMatrix_mul_vec_of_lt aC y hi
    have hL' : (aL ⟨i.1, by omega⟩ : ℚ) * y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, hi⟩ =
        (T ⟨i.1, by omega⟩ : ℚ) := by
      dsimp only [y]
      rw [← hidx]
      exact hrowL
    rw [hi_eq, hchain_row, ha_eq, hL']
    exact congrArg Nat.cast hT'_lt.symm
  · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by have := i.2; omega)
    rw [hil, chainExponentMatrix_mul_vec_last (by omega) aC y,
      aC_last_eq (by omega) hk_last hC, hT'_last_cast]

/-- Conservation of degree multiple $m \bar{d}$ under equality of transformed period coordinates. -/
theorem degree_mul_eq_of_mirrorTransformedCoord_eq {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hMt₁ : (M₁ᵀ).HasPositiveRationalWeights) (hMt₂ : (M₂ᵀ).HasPositiveRationalWeights)
    {T₁ T₂ : Fin n → ℕ} (hcoord : mirrorTransformedCoord M₁ T₁ = mirrorTransformedCoord M₂ T₂)
    {m : ℕ} (hdeg₁ : ∑ i : Fin n, (M₁ᵀ).clearedWeight i * T₁ i = m * (M₁ᵀ).clearedWeightDegree) :
    ∑ i : Fin n, (M₂ᵀ).clearedWeight i * T₂ i = m * (M₂ᵀ).clearedWeightDegree := by
  have hd₁ : ((M₁ᵀ).clearedWeightDegree : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (clearedWeightDegree_pos M₁ᵀ).ne'
  have hd₂ : ((M₂ᵀ).clearedWeightDegree : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (clearedWeightDegree_pos M₂ᵀ).ne'
  have h1 := sum_mirrorTransformedCoord_eq_div_clearedWeightDegree hMt₁ T₁
  have h2 := sum_mirrorTransformedCoord_eq_div_clearedWeightDegree hMt₂ T₂
  have hsum₁ : ∑ i : Fin n, T₁ i * (M₁ᵀ).clearedWeight i = m * (M₁ᵀ).clearedWeightDegree := by
    simpa only [mul_comm] using hdeg₁
  rw [hsum₁, Nat.cast_mul, mul_div_cancel_right₀ _ hd₁] at h1
  have h3 : (m : ℚ) = ((∑ i : Fin n, T₂ i * (M₂ᵀ).clearedWeight i : ℕ) : ℚ) /
      ((M₂ᵀ).clearedWeightDegree : ℚ) := by
    calc
      (m : ℚ) = ∑ j : Fin n, mirrorTransformedCoord M₁ T₁ j := h1
      _ = ∑ j : Fin n, mirrorTransformedCoord M₂ T₂ j := by rw [hcoord]
      _ = ((∑ i : Fin n, T₂ i * (M₂ᵀ).clearedWeight i : ℕ) : ℚ) /
            ((M₂ᵀ).clearedWeightDegree : ℚ) := h2.symm
  have h4 : (m : ℚ) * ((M₂ᵀ).clearedWeightDegree : ℚ) =
      ((∑ i : Fin n, T₂ i * (M₂ᵀ).clearedWeight i : ℕ) : ℚ) := (eq_div_iff hd₂).mp h3
  have hnat : m * (M₂ᵀ).clearedWeightDegree = ∑ i : Fin n, T₂ i * (M₂ᵀ).clearedWeight i := by
    exact_mod_cast h4
  simpa only [mul_comm] using hnat.symm

/-- Forward bijection containment: for odd $n \ge 5$, `loopToChainMirrorExponent aL d` maps
`mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree)` into
`mirrorChainChiralExponents aC (m * (chainExponentMatrix aC)ᵀ.clearedWeightDegree)`. -/
theorem loopToChainMirrorExponent_mem_mirrorChainChiralExponents {n : ℕ} (hn : 4 ≤ n)
    (hn_odd : Odd n) {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (m : ℕ) {T : Fin n → ℕ}
    (hT : T ∈ mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree)) :
    loopToChainMirrorExponent aL d T ∈
      mirrorChainChiralExponents aC (m * (chainExponentMatrix aC)ᵀ.clearedWeightDegree) := by
  have hcoord :=
    mirrorTransformedCoord_loopToChainMirrorExponent hn hn_odd hk_pos hk_last hd haL haC hL hC hT
  rw [mem_mirrorLoopChiralExponents_iff] at hT
  rw [mem_mirrorChainChiralExponents_iff]
  let y := mirrorTransformedCoord (loopExponentMatrix aL) T
  let T' := loopToChainMirrorExponent aL d T
  have hy_bounds := mirrorTransformedCoord_loop_bounds hn haL hT.1
  have hint :=
    (loop_slInvariant_iff_forall_weightDivLattice hn hk_pos hk_last hd haL hL T).mp hT.2.2
  obtain ⟨_, hka⟩ := forall_weightDivLattice_integrality_props hn hk_last T hint
  have hd_ge := d_pos_of_four_le hn hk_pos hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hT'_last_eq : (T' ⟨n - 1, by omega⟩ : ℚ) = (d : ℚ) * y ⟨n - 1, by omega⟩ := by
    have hlast := chainExponentMatrix_mul_mirrorTransformedCoord_last (by omega) haC T'
    rw [hcoord, aC_last_eq (by omega) hk_last hC] at hlast
    exact hlast.symm
  have hT'_last_lt : T' ⟨n - 1, by omega⟩ + 1 < aC ⟨n - 1, by omega⟩ := by
    have hlt_d : T' ⟨n - 1, by omega⟩ < d := by
      have : (T' ⟨n - 1, by omega⟩ : ℚ) < (d : ℚ) := by
        nlinarith [(hy_bounds ⟨n - 1, by omega⟩).2]
      exact Nat.cast_lt.mp this
    rw [aC_last_eq (by omega) hk_last hC]
    by_contra hnot
    have heq_last : T' ⟨n - 1, by omega⟩ = d - 1 := by omega
    have hy_last : y ⟨n - 1, by omega⟩ = 1 - 1 / (d : ℚ) := by
      have h1 : (T' ⟨n - 1, by omega⟩ : ℚ) = (d : ℚ) - 1 := by
        rw [heq_last]; exact Nat.cast_sub (by omega)
      rw [h1] at hT'_last_eq
      have : (d : ℚ) * y ⟨n - 1, by omega⟩ = (d : ℚ) - 1 := hT'_last_eq.symm
      field_simp [hd_pos.ne'] at this ⊢
      linarith
    refine false_of_odd_loop_mod_neg_k_div_d hn hn_odd hk_pos hd haL hL hT.1 fun i ↦ ?_
    by_cases hi : i.1 < n - 1
    · obtain ⟨za, hza⟩ := hka ⟨i.1, hi⟩
      refine ⟨za + (k i : ℤ), ?_⟩
      have hi_eq : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
      change y ⟨i.1, by omega⟩ - (k ⟨i.1, by omega⟩ : ℚ) * y ⟨n - 1, by omega⟩ = (za : ℚ) at hza
      rw [hi_eq, hy_last] at hza
      change y i = ((za + (k i : ℤ) : ℤ) : ℚ) - (k i : ℚ) / (d : ℚ)
      push_cast
      have : (k i : ℚ) * (1 - 1 / (d : ℚ)) = (k i : ℚ) - (k i : ℚ) / (d : ℚ) := by ring
      linarith
    · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by have := i.2; omega)
      refine ⟨1, ?_⟩
      rw [hil, hk_last, Nat.cast_one, Int.cast_one]
      exact hy_last
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k', hk'⟩ : ∃ k', n = k' + 2 := ⟨n - 2, by omega⟩
    subst hk'
    rw [isChainMilnorExponent_add_two]
    refine ⟨fun i ↦ ?_, Or.inl ?_⟩
    · dsimp only [Function.comp_apply, T']
      by_cases hi : i.rev.1 + 1 < k' + 2
      · have hir : i.rev = ⟨i.rev.1, by omega⟩ := Fin.ext rfl
        rw [loopToChainMirrorExponent_of_lt aL d T hi, hir, ← aL_eq_aC_of_lt hk_pos hL hC hi]
        exact hT.1 ⟨i.rev.1, by omega⟩
      · have hrev : i.rev = ⟨k' + 2 - 1, by omega⟩ :=
          Fin.ext (show i.rev.1 = k' + 2 - 1 by have := i.rev.2; omega)
        rw [hrev]
        exact Nat.lt_of_succ_lt hT'_last_lt
    · have hrev0 : (0 : Fin (k' + 2)).rev = ⟨k' + 2 - 1, by omega⟩ := Fin.ext (by simp)
      dsimp only [Function.comp_apply, T']
      rw [hrev0]
      exact hT'_last_lt
  · exact degree_mul_eq_of_mirrorTransformedCoord_eq
      (loopTranspose_calabiYau hn hk_pos hk_last hd haL hL).1
      (chainTranspose_calabiYau hn hk_pos hk_last hd haC hC).1
      hcoord.symm hT.2.1
  · rw [chain_slInvariant_iff_forall_weightDivLattice hn hk_pos hk_last hd haC hC]
    intro v hv
    simpa only [hcoord] using hint v hv

end LoopChainMirrorBijection

end Papers.arxiv_2012_03320
