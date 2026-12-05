module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dutta, S. Singh, "On Some Fractional
   order Binomial sequence spaces with infinite Matrices", arXiv:2012.07364 (v1),
   https://arxiv.org/abs/2012.07364. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.MatrixClass
public import Papers.arxiv_2012_07364.SpacesAndBasis

/-!
# Stieglitz–Tietz Matrix Classes and $\alpha$-, $\beta$-, $\gamma$-Duals

Formalizes multiplier sequence spaces, $\alpha$-, $\beta$-, and $\gamma$-duals, the five
Stieglitz–Tietz matrix-class characterizations (Lemma 4.1), and the $\alpha$-, $\beta$-, and
$\gamma$-duals of $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_0$,
$(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_c$, and
$(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty$, together with an intended-domain joint
inhabitation witness, from Section 4 of S. Dutta and S. Singh, *On Some Fractional order
Binomial sequence spaces with infinite Matrices* (`arXiv:2012.07364v1`).

## Main declarations

* `MemBSSeq`, `multiplierSpace`, `alphaDual`, `gammaDual`, `multiplierSpace_cs_eq_betaDual`:
  the bounded-series space $bs$, multiplier spaces $M(X, Y)$, and $\alpha$-, $\beta$-, and
  $\gamma$-duals.
* `stieglitzTietz_part1`, `stieglitzTietz_part2`, `stieglitzTietz_part3`,
  `stieglitzTietz_part4`, `stieglitzTietz_part5`: the five Stieglitz–Tietz matrix-class
  characterizations (Lemma 4.1).
* `alphaDualMatrix`, `D1Set`, `alphaDual_fracBinomC0_eq`, `alphaDual_fracBinomC_eq`,
  `alphaDual_fracBinomLInfty_eq`: characterization of the $\alpha$-duals (Theorem 4.2).
* `betaDualMatrix`, `D2Set`, `D3Set`, `D4Set`, `D5SchurSet`, `betaDual_fracBinomC0_eq`,
  `betaDual_fracBinomC_eq`, `betaDual_fracBinomLInfty_eq`: characterization of the $\beta$-duals
  (Theorem 4.3).
* `gammaDual_fracBinomC0_eq`, `gammaDual_fracBinomC_eq`, `gammaDual_fracBinomLInfty_eq`:
  characterization of the $\gamma$-duals (Theorem 4.4).
* `intended_domain_joint_witness`: joint inhabitation of all standing parameter hypotheses and
  dual spaces on $\lambda_k = k + 1$, $r = 1/2$, $s = 1/2$, $\tilde{\alpha} = 1/2$.

## Source correspondence

* `main.tex` (`arXiv:2012.07364v1`):
  - Section 4 (lines 299–304): `MemBSSeq`, `multiplierSpace`, `alphaDual`, `gammaDual`,
    `multiplierSpace_cs_eq_betaDual`.
  - Section 4 (Lemma 4.1, Equations (4.1)–(4.5)): `stieglitzTietz_part1`,
    `stieglitzTietz_part2`, `stieglitzTietz_part3`, `stieglitzTietz_part4`,
    `stieglitzTietz_part5`.
  - Section 4 (lines 339–366, Theorem 4.2): `alphaDualMatrix`, `D1Set`,
    `alphaDual_fracBinomC0_eq`, `alphaDual_fracBinomC_eq`, `alphaDual_fracBinomLInfty_eq`.
  - Section 4 (lines 367–386, Theorem 4.3): `betaDualMatrix`, `D2Set`, `D3Set`, `D4Set`,
    `D5SchurSet`, `betaDual_fracBinomC0_eq`, `betaDual_fracBinomC_eq`,
    `betaDual_fracBinomLInfty_eq`.
  - Section 4 (lines 387–394, Theorem 4.4): `gammaDual_fracBinomC0_eq`,
    `gammaDual_fracBinomC_eq`, `gammaDual_fracBinomLInfty_eq`.

## Formalization notes

* In Section 4, the paper defines the auxiliary matrices $D^{r,s}$ and $T^{r,s}$ using its
  erroneous Theorem 2.4 inverse matrix formula (and writes $\lambda_i - \lambda_{i-1}$ instead
  of $\lambda_k - \lambda_{k-1}$ in line 355 and $z_j$ instead of $d_i$ in line 371), and in
  Theorem 4.3(iii) (line 373) writes $D_3^{r,s} \cap D_4^{r,s}$ instead of Schur's
  $(\ell_\infty : c)$ condition $D_3^{r,s} \cap D_5^{r,s}$. Here `alphaDualMatrix` and
  `betaDualMatrix` are defined via the exact inverse `prodInvMatrix`, and
  `betaDual_fracBinomLInfty_eq` establishes the sharp characterization `D3Set ∩ D5SchurSet`.
-/

public section

open Filter Topology Finset SequenceSpace DiscreteFractional
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2012_07364

/-! ### Section 1: Bounded-Series Space $bs$, Multiplier Spaces, and Duals -/

/-- Membership in `bs`: sequences whose partial sums are uniformly bounded. -/
def MemBSSeq (x : ℕ → ℝ) : Prop :=
  BddAbove (Set.range fun n ↦ ‖∑ k ∈ range (n + 1), x k‖)

theorem memBSSeq_def (x : ℕ → ℝ) :
    MemBSSeq x ↔ BddAbove (Set.range fun n ↦ ‖∑ k ∈ range (n + 1), x k‖) := Iff.rfl

/-- The multiplier sequence space `M(X, Y) = {u : ℕ → ℝ | ∀ x ∈ X, (k ↦ u k * x k) ∈ Y}`. -/
def multiplierSpace (X Y : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  {u | ∀ x ∈ X, (fun k ↦ u k * x k) ∈ Y}

theorem mem_multiplierSpace_iff {X Y : Set (ℕ → ℝ)} {u : ℕ → ℝ} :
    u ∈ multiplierSpace X Y ↔ ∀ x ∈ X, (fun k ↦ u k * x k) ∈ Y := Iff.rfl

/-- The $\alpha$-dual `X^α = M(X, ℓ_1)`. -/
def alphaDual (X : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  multiplierSpace X {x | MemL1Seq x}

theorem mem_alphaDual_iff {X : Set (ℕ → ℝ)} {u : ℕ → ℝ} :
    u ∈ alphaDual X ↔ ∀ x ∈ X, MemL1Seq fun k ↦ u k * x k := Iff.rfl

/-- The $\gamma$-dual `X^γ = M(X, bs)`. -/
def gammaDual (X : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  multiplierSpace X {x | MemBSSeq x}

theorem mem_gammaDual_iff {X : Set (ℕ → ℝ)} {u : ℕ → ℝ} :
    u ∈ gammaDual X ↔ ∀ x ∈ X, MemBSSeq fun k ↦ u k * x k := Iff.rfl

/-- `multiplierSpace X {x | MemCSSeq x}` coincides with `SequenceSpace.betaDual X`. -/
theorem multiplierSpace_cs_eq_betaDual (X : Set (ℕ → ℝ)) :
    multiplierSpace X {x | MemCSSeq x} = betaDual X := by
  ext u
  rw [mem_multiplierSpace_iff, mem_betaDual_iff]
  simp only [Set.mem_ofPred_eq]

/-! ### Section 2: Lemma 4.1 (Stieglitz–Tietz Matrix-Class Characterizations) -/

/-- **Lemma 4.1(i)** (Stieglitz–Tietz 1977): `(c₀ : ℓ₁) = (c : ℓ₁) = (ℓ_∞ : ℓ₁)`, characterized by
uniformly bounded $\ell^1$-norms of finite column sums (Equation 4.1). -/
theorem stieglitzTietz_part1 (A : ℕ → ℕ → ℝ) :
    (MemMatrixClass A {x | MemC0Seq x} {x | MemL1Seq x} ↔
      MemMatrixClass A {x | MemConvergentSeq x} {x | MemL1Seq x}) ∧
    (MemMatrixClass A {x | MemConvergentSeq x} {x | MemL1Seq x} ↔
      MemMatrixClass A {x | MemLInftySeq x} {x | MemL1Seq x}) ∧
    (MemMatrixClass A {x | MemC0Seq x} {x | MemL1Seq x} ↔
      ∃ M : ℝ, ∀ K : Finset ℕ,
        (Summable fun n ↦ ‖∑ k ∈ K, A n k‖) ∧ ∑' n, ‖∑ k ∈ K, A n k‖ ≤ M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [memMatrixClass_c0_l1_iff, memMatrixClass_c_l1_iff]
  · rw [memMatrixClass_c_l1_iff, memMatrixClass_lInfty_l1_iff]
  · rw [memMatrixClass_c0_l1_iff_tsum]
    exact ⟨fun ⟨h1, M, h2⟩ ↦ ⟨M, fun K ↦ ⟨h1 K, h2 K⟩⟩,
      fun ⟨M, h⟩ ↦ ⟨fun K ↦ (h K).1, M, fun K ↦ (h K).2⟩⟩

/-- **Lemma 4.1(ii)** (Stieglitz–Tietz 1977): `A ∈ (c₀ : c)` iff Equations (4.2) and (4.3) hold.
-/
theorem stieglitzTietz_part2 (A : ℕ → ℕ → ℝ) :
    MemMatrixClass A {x | MemC0Seq x} {x | MemConvergentSeq x} ↔
      HasBoundedRowL1 A ∧ ∀ k, MemConvergentSeq fun n ↦ A n k :=
  memMatrixClass_c0_c_iff A

/-- **Lemma 4.1(iii)** (Stieglitz–Tietz 1977): `A ∈ (c : c)` iff Equations (4.2), (4.3), and
(4.4) hold. -/
theorem stieglitzTietz_part3 (A : ℕ → ℕ → ℝ) :
    MemMatrixClass A {x | MemConvergentSeq x} {x | MemConvergentSeq x} ↔
      HasBoundedRowL1 A ∧ (∀ k, MemConvergentSeq fun n ↦ A n k) ∧
        MemConvergentSeq fun n ↦ ∑' k, A n k :=
  memMatrixClass_c_c_iff A

/-- **Lemma 4.1(iv)** (Stieglitz–Tietz 1977 / Schur): `A ∈ (ℓ_∞ : c)` iff each row is in `ℓ_1`,
each column converges to `a_k = lim_n A_{n,k}` (Equation 4.3), `(a_k) ∈ ℓ_1`, and
`∑_k |A_{n,k}| → ∑_k |a_k|` (Equation 4.5). -/
theorem stieglitzTietz_part4 (A : ℕ → ℕ → ℝ) :
    MemMatrixClass A {x | MemLInftySeq x} {x | MemConvergentSeq x} ↔
      (∀ n, Summable fun k ↦ ‖A n k‖) ∧
        (∀ k, MemConvergentSeq fun n ↦ A n k) ∧
        Summable (fun k ↦ ‖limUnder atTop fun n ↦ A n k‖) ∧
        Tendsto (fun n ↦ ∑' k, ‖A n k‖) atTop
          (𝓝 (∑' k, ‖limUnder atTop fun n ↦ A n k‖)) := by
  rw [memMatrixClass_lInfty_c_iff]
  constructor
  · rintro ⟨hsum, l, hl, h0⟩
    have hcol (k : ℕ) : Tendsto (fun n ↦ A n k) atTop (𝓝 (l k)) := by
      refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ ?_) h0)
      have hdiff : Summable fun j ↦ ‖A n j - l j‖ :=
        ((hsum n).add hl).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
      exact hdiff.le_tsum k fun _ _ ↦ norm_nonneg _
    have hlim_eq (k : ℕ) : (limUnder atTop fun n ↦ A n k) = l k := (hcol k).limUnder_eq
    simp_rw [hlim_eq]
    exact ⟨hsum, fun k ↦ (memConvergentSeq_def _).2 ⟨l k, hcol k⟩, hl,
      (tendsto_tsum_norm_sub_zero_iff hsum hl hcol).1 h0⟩
  · rintro ⟨hsum, hcol, hl, hnorm⟩
    let l : ℕ → ℝ := fun k ↦ limUnder atTop fun n ↦ A n k
    have hcol' (k : ℕ) : Tendsto (fun n ↦ A n k) atTop (𝓝 (l k)) :=
      tendsto_nhds_limUnder ((memConvergentSeq_def _).1 (hcol k))
    exact ⟨hsum, l, hl, (tendsto_tsum_norm_sub_zero_iff hsum hl hcol').2 hnorm⟩

/-- **Lemma 4.1(v)** (Stieglitz–Tietz 1977): `(c₀ : ℓ_∞) = (c : ℓ_∞) = (ℓ_∞ : ℓ_∞)`,
characterized by Equation (4.2). -/
theorem stieglitzTietz_part5 (A : ℕ → ℕ → ℝ) :
    (MemMatrixClass A {x | MemC0Seq x} {x | MemLInftySeq x} ↔
      MemMatrixClass A {x | MemConvergentSeq x} {x | MemLInftySeq x}) ∧
    (MemMatrixClass A {x | MemConvergentSeq x} {x | MemLInftySeq x} ↔
      MemMatrixClass A {x | MemLInftySeq x} {x | MemLInftySeq x}) ∧
    (MemMatrixClass A {x | MemC0Seq x} {x | MemLInftySeq x} ↔ HasBoundedRowL1 A) := by
  refine ⟨?_, ?_, memMatrixClass_c0_lInfty_iff A⟩
  · rw [memMatrixClass_c0_lInfty_iff, memMatrixClass_c_lInfty_iff]
  · rw [memMatrixClass_c_lInfty_iff, memMatrixClass_lInfty_lInfty_iff]

/-! ### Section 3: $\alpha$-, $\beta$-, and $\gamma$-Duals of the Fractional Binomial Spaces -/

private lemma mem_matrixDomain_prodMatrix_iff {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0)
    (α : ℝ) (Y : Set (ℕ → ℝ)) (x : ℕ → ℝ) :
    x ∈ matrixDomain (prodMatrix lam r s α) Y ↔
      ∃ y ∈ Y, x = matrixTransform (prodInvMatrix lam r s α) y := by
  have hT := isTriangleMatrix_prodMatrix hlam hr hrs α
  have hlt := isLowerTriangularMatrix_prodMatrix lam r s α
  rw [mem_matrixDomain_iff]
  constructor
  · rintro ⟨_, hy⟩
    refine ⟨matrixTransform (prodMatrix lam r s α) x, hy, ?_⟩
    rw [← triMatrixInv_prodMatrix hlam hr hrs α, hT.matrixTransform_triMatrixInv_left]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hlt.memCSSeq_mul _, ?_⟩
    rwa [← triMatrixInv_prodMatrix hlam hr hrs α, hT.matrixTransform_triMatrixInv_right]

/-- The matrix `D^{r,s}_{n,k} = d_n * (Λ B^{r,s} Δ^{\tilde{\alpha}})^{-1}_{n,k}` governing the
$\alpha$-dual (Section 4, Equation 355). -/
noncomputable def alphaDualMatrix (d : ℕ → ℝ) (lam : ℕ → ℝ) (r s α : ℝ) (n k : ℕ) : ℝ :=
  d n * prodInvMatrix lam r s α n k

private lemma isLowerTriangularMatrix_alphaDualMatrix (d : ℕ → ℝ) (lam : ℕ → ℝ) (r s α : ℝ) :
    IsLowerTriangularMatrix (alphaDualMatrix d lam r s α) :=
  (isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by
    rw [alphaDualMatrix,
      (isLowerTriangularMatrix_def _).1 (isLowerTriangularMatrix_prodInvMatrix lam r s α) n k hnk,
      mul_zero]

private lemma alphaDualMatrix_transform_eq (d : ℕ → ℝ) (lam : ℕ → ℝ) (r s α : ℝ) (y : ℕ → ℝ) :
    (fun n ↦ d n * matrixTransform (prodInvMatrix lam r s α) y n) =
      matrixTransform (alphaDualMatrix d lam r s α) y := by
  ext n
  rw [(isLowerTriangularMatrix_prodInvMatrix lam r s α).matrixTransform_apply,
    (isLowerTriangularMatrix_alphaDualMatrix d lam r s α).matrixTransform_apply, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [alphaDualMatrix, mul_assoc]

/-- The characterizing set `D_1^{r,s}` for the $\alpha$-dual (Section 4, line 342). -/
noncomputable def D1Set (lam : ℕ → ℝ) (r s α : ℝ) : Set (ℕ → ℝ) :=
  {d | ∃ M : ℝ, ∀ K : Finset ℕ,
    (Summable fun n ↦ ‖∑ k ∈ K, alphaDualMatrix d lam r s α n k‖) ∧
      ∑' n, ‖∑ k ∈ K, alphaDualMatrix d lam r s α n k‖ ≤ M}

private lemma mem_alphaDual_matrixDomain_iff {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0)
    (α : ℝ) (Y : Set (ℕ → ℝ)) (d : ℕ → ℝ) :
    d ∈ alphaDual (matrixDomain (prodMatrix lam r s α) Y) ↔
      MemMatrixClass (alphaDualMatrix d lam r s α) Y {z | MemL1Seq z} := by
  rw [mem_alphaDual_iff, memMatrixClass_iff]
  have hlt := isLowerTriangularMatrix_alphaDualMatrix d lam r s α
  simp only [hlt.memCSSeq_mul, mem_betaDual_iff, forall_const]
  constructor
  · intro hd
    refine ⟨fun _ _ ↦ trivial, fun y hy ↦ ?_⟩
    rw [← alphaDualMatrix_transform_eq]
    exact hd _ ((mem_matrixDomain_prodMatrix_iff hlam hr hrs α Y _).2 ⟨y, hy, rfl⟩)
  · rintro ⟨_, hM⟩ x hx
    obtain ⟨y, hy, rfl⟩ := (mem_matrixDomain_prodMatrix_iff hlam hr hrs α Y x).1 hx
    rw [alphaDualMatrix_transform_eq]
    exact hM y hy

/-- **Theorem 4.2(i)**: `(Λ B^{r,s} Δ^{\tilde{\alpha}})_0^α = D_1^{r,s}`. -/
theorem alphaDual_fracBinomC0_eq {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    alphaDual (fracBinomC0Set lam r s α) = D1Set lam r s α := by
  ext d
  rw [fracBinomC0Set_def, mem_alphaDual_matrixDomain_iff hlam hr hrs α,
    (stieglitzTietz_part1 _).2.2, D1Set, Set.mem_ofPred_eq]

/-- **Theorem 4.2(ii)**: `(Λ B^{r,s} Δ^{\tilde{\alpha}})_c^α = D_1^{r,s}`. -/
theorem alphaDual_fracBinomC_eq {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    alphaDual (fracBinomCSet lam r s α) = D1Set lam r s α := by
  ext d
  rw [fracBinomCSet_def, mem_alphaDual_matrixDomain_iff hlam hr hrs α,
    ← (stieglitzTietz_part1 _).1, (stieglitzTietz_part1 _).2.2, D1Set, Set.mem_ofPred_eq]

/-- **Theorem 4.2(iii)**: `(Λ B^{r,s} Δ^{\tilde{\alpha}})_∞^α = D_1^{r,s}`. -/
theorem alphaDual_fracBinomLInfty_eq {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    alphaDual (fracBinomLInftySet lam r s α) = D1Set lam r s α := by
  ext d
  rw [fracBinomLInftySet_def, mem_alphaDual_matrixDomain_iff hlam hr hrs α,
    ← (stieglitzTietz_part1 _).2.1, ← (stieglitzTietz_part1 _).1,
    (stieglitzTietz_part1 _).2.2, D1Set, Set.mem_ofPred_eq]

/-- The triangle matrix `T^{r,s} = (t_{n,k}^{r,s})` governing the $\beta$- and $\gamma$-duals:
`t_{n,k}^{r,s} = ∑_{i=k}^n d_i (Λ B^{r,s} Δ^{\tilde{\alpha}})^{-1}_{i,k}` for `k ≤ n` and `0`
otherwise (Section 4, Equation 371). -/
noncomputable def betaDualMatrix (d : ℕ → ℝ) (lam : ℕ → ℝ) (r s α : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then ∑ i ∈ Icc k n, d i * prodInvMatrix lam r s α i k else 0

theorem betaDualMatrix_def (d : ℕ → ℝ) (lam : ℕ → ℝ) (r s α : ℝ) (n k : ℕ) :
    betaDualMatrix d lam r s α n k =
      if k ≤ n then ∑ i ∈ Icc k n, d i * prodInvMatrix lam r s α i k else 0 := (rfl)

private lemma isLowerTriangularMatrix_betaDualMatrix (d : ℕ → ℝ) (lam : ℕ → ℝ) (r s α : ℝ) :
    IsLowerTriangularMatrix (betaDualMatrix d lam r s α) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ hnk ↦ by simp [betaDualMatrix, not_le.mpr hnk]

private lemma sum_mul_prodInvMatrix_eq_betaDualMatrix (d : ℕ → ℝ) (lam : ℕ → ℝ) (r s α : ℝ)
    (y : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), d i * matrixTransform (prodInvMatrix lam r s α) y i =
      matrixTransform (betaDualMatrix d lam r s α) y n := by
  rw [(isLowerTriangularMatrix_betaDualMatrix d lam r s α).matrixTransform_apply]
  have hrow : ∀ i ∈ range (n + 1),
      d i * matrixTransform (prodInvMatrix lam r s α) y i =
        ∑ k ∈ range (n + 1),
          (if k ≤ i then d i * prodInvMatrix lam r s α i k * y k else 0) := by
    intro i hi
    have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [(isLowerTriangularMatrix_prodInvMatrix lam r s α).matrixTransform_apply, mul_sum]
    have hzero : ∀ k ∈ range (n + 1), k ∉ range (i + 1) →
        (if k ≤ i then d i * prodInvMatrix lam r s α i k * y k else 0) = 0 := by
      intro k _ hk
      simp only [mem_range, not_lt] at hk
      exact ite_eq_right (by omega)
    rw [← sum_subset (range_mono (Nat.add_le_add_right hin 1)) hzero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [ite_eq_left hki, mul_assoc]
  rw [sum_congr rfl hrow, sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [betaDualMatrix, hkn, ↓reduceIte, sum_mul]
  have hzero : ∀ i ∈ range (n + 1), i ∉ Icc k n →
      (if k ≤ i then d i * prodInvMatrix lam r s α i k * y k else 0) = 0 := by
    intro i hi hiIcc
    have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [mem_Icc, hin, and_true, not_le] at hiIcc
    exact ite_eq_right (by omega)
  rw [← sum_subset (fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)) hzero]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [ite_eq_left (mem_Icc.mp hi).1]

/-- The characterizing set `D_2^{r,s}`: uniform row $\ell^1$-boundedness of `T^{r,s}`. -/
noncomputable def D2Set (lam : ℕ → ℝ) (r s α : ℝ) : Set (ℕ → ℝ) :=
  {d | HasBoundedRowL1 (betaDualMatrix d lam r s α)}

/-- The characterizing set `D_3^{r,s}`: columnwise convergence of `T^{r,s}`. -/
noncomputable def D3Set (lam : ℕ → ℝ) (r s α : ℝ) : Set (ℕ → ℝ) :=
  {d | ∀ k, MemConvergentSeq fun n ↦ betaDualMatrix d lam r s α n k}

theorem mem_D3Set_iff {lam : ℕ → ℝ} {r s α : ℝ} {d : ℕ → ℝ} :
    d ∈ D3Set lam r s α ↔ ∀ k, MemConvergentSeq fun n ↦ betaDualMatrix d lam r s α n k :=
  Iff.rfl

/-- The characterizing set `D_4^{r,s}`: convergence of row sums of `T^{r,s}`. -/
noncomputable def D4Set (lam : ℕ → ℝ) (r s α : ℝ) : Set (ℕ → ℝ) :=
  {d | MemConvergentSeq fun n ↦ ∑' k, betaDualMatrix d lam r s α n k}

theorem mem_D4Set_iff {lam : ℕ → ℝ} {r s α : ℝ} {d : ℕ → ℝ} :
    d ∈ D4Set lam r s α ↔ MemConvergentSeq fun n ↦ ∑' k, betaDualMatrix d lam r s α n k :=
  Iff.rfl

/-- Schur's characterizing set `D_5^{r,s}` for `(ℓ_∞ : c)` on `T^{r,s}` (Equation 4.5). -/
noncomputable def D5SchurSet (lam : ℕ → ℝ) (r s α : ℝ) : Set (ℕ → ℝ) :=
  {d | (∀ n, Summable fun k ↦ ‖betaDualMatrix d lam r s α n k‖) ∧
    Summable (fun k ↦ ‖limUnder atTop fun n ↦ betaDualMatrix d lam r s α n k‖) ∧
    Tendsto (fun n ↦ ∑' k, ‖betaDualMatrix d lam r s α n k‖) atTop
      (𝓝 (∑' k, ‖limUnder atTop fun n ↦ betaDualMatrix d lam r s α n k‖))}

private lemma mem_betaDual_matrixDomain_iff {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0)
    (α : ℝ) (Y : Set (ℕ → ℝ)) (d : ℕ → ℝ) :
    d ∈ betaDual (matrixDomain (prodMatrix lam r s α) Y) ↔
      MemMatrixClass (betaDualMatrix d lam r s α) Y {z | MemConvergentSeq z} := by
  rw [mem_betaDual_iff, memMatrixClass_iff]
  have hlt := isLowerTriangularMatrix_betaDualMatrix d lam r s α
  simp only [hlt.memCSSeq_mul, mem_betaDual_iff, forall_const]
  constructor
  · intro hd
    refine ⟨fun _ _ ↦ trivial, fun y hy ↦ ?_⟩
    obtain ⟨l, hl⟩ := (memCSSeq_def _).1
      (hd _ ((mem_matrixDomain_prodMatrix_iff hlam hr hrs α Y _).2 ⟨y, hy, rfl⟩))
    refine (memConvergentSeq_def _).2 ⟨l, hl.congr fun n ↦ ?_⟩
    exact sum_mul_prodInvMatrix_eq_betaDualMatrix d lam r s α y n
  · rintro ⟨_, hM⟩ x hx
    obtain ⟨y, hy, rfl⟩ := (mem_matrixDomain_prodMatrix_iff hlam hr hrs α Y x).1 hx
    obtain ⟨l, hl⟩ := (memConvergentSeq_def _).1 (hM y hy)
    refine (memCSSeq_def _).2 ⟨l, hl.congr fun n ↦ ?_⟩
    exact (sum_mul_prodInvMatrix_eq_betaDualMatrix d lam r s α y n).symm

/-- **Theorem 4.3(i)**: `(Λ B^{r,s} Δ^{\tilde{\alpha}})_0^β = D_2^{r,s} ∩ D_3^{r,s}`. -/
theorem betaDual_fracBinomC0_eq {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    betaDual (fracBinomC0Set lam r s α) = D2Set lam r s α ∩ D3Set lam r s α := by
  ext d
  rw [fracBinomC0Set_def, mem_betaDual_matrixDomain_iff hlam hr hrs α, stieglitzTietz_part2,
    Set.mem_inter_iff, D2Set, D3Set, Set.mem_ofPred_eq, Set.mem_ofPred_eq]

/-- **Theorem 4.3(ii)**:
`(Λ B^{r,s} Δ^{\tilde{\alpha}})_c^β = D_2^{r,s} ∩ D_3^{r,s} ∩ D_4^{r,s}`. -/
theorem betaDual_fracBinomC_eq {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    betaDual (fracBinomCSet lam r s α) =
      D2Set lam r s α ∩ D3Set lam r s α ∩ D4Set lam r s α := by
  ext d
  rw [fracBinomCSet_def, mem_betaDual_matrixDomain_iff hlam hr hrs α, stieglitzTietz_part3,
    Set.mem_inter_iff, Set.mem_inter_iff, D2Set, D3Set, D4Set,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  tauto

/-- **Theorem 4.3(iii) (repaired)**:
`(Λ B^{r,s} Δ^{\tilde{\alpha}})_∞^β = D_3^{r,s} ∩ D_5^{r,s}`. -/
theorem betaDual_fracBinomLInfty_eq {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    betaDual (fracBinomLInftySet lam r s α) = D3Set lam r s α ∩ D5SchurSet lam r s α := by
  ext d
  rw [fracBinomLInftySet_def, mem_betaDual_matrixDomain_iff hlam hr hrs α, stieglitzTietz_part4,
    Set.mem_inter_iff, D3Set, D5SchurSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  tauto

private lemma mem_gammaDual_matrixDomain_iff {lam : ℕ → ℝ}
    (hlam : IsStrictlyIncreasingPosSeq lam) {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0)
    (α : ℝ) (Y : Set (ℕ → ℝ)) (d : ℕ → ℝ) :
    d ∈ gammaDual (matrixDomain (prodMatrix lam r s α) Y) ↔
      MemMatrixClass (betaDualMatrix d lam r s α) Y {z | MemLInftySeq z} := by
  rw [mem_gammaDual_iff, memMatrixClass_iff]
  have hlt := isLowerTriangularMatrix_betaDualMatrix d lam r s α
  simp only [hlt.memCSSeq_mul, mem_betaDual_iff, forall_const]
  constructor
  · intro hd
    refine ⟨fun _ _ ↦ trivial, fun y hy ↦ ?_⟩
    obtain ⟨M, hM⟩ := (memBSSeq_def _).1
      (hd _ ((mem_matrixDomain_prodMatrix_iff hlam hr hrs α Y _).2 ⟨y, hy, rfl⟩))
    refine (memLInftySeq_def _).2 ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [← sum_mul_prodInvMatrix_eq_betaDualMatrix d lam r s α y n]
    exact hM ⟨n, rfl⟩
  · rintro ⟨_, hM⟩ x hx
    obtain ⟨y, hy, rfl⟩ := (mem_matrixDomain_prodMatrix_iff hlam hr hrs α Y x).1 hx
    obtain ⟨M, hM'⟩ := (memLInftySeq_def _).1 (hM y hy)
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [sum_mul_prodInvMatrix_eq_betaDualMatrix d lam r s α y n]
    exact hM' ⟨n, rfl⟩

/-- **Theorem 4.4(i)**: `(Λ B^{r,s} Δ^{\tilde{\alpha}})_0^γ = D_2^{r,s}`. -/
theorem gammaDual_fracBinomC0_eq {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    gammaDual (fracBinomC0Set lam r s α) = D2Set lam r s α := by
  ext d
  rw [fracBinomC0Set_def, mem_gammaDual_matrixDomain_iff hlam hr hrs α,
    (stieglitzTietz_part5 _).2.2, D2Set, Set.mem_ofPred_eq]

/-- **Theorem 4.4(ii)**: `(Λ B^{r,s} Δ^{\tilde{\alpha}})_c^γ = D_2^{r,s}`. -/
theorem gammaDual_fracBinomC_eq {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    gammaDual (fracBinomCSet lam r s α) = D2Set lam r s α := by
  ext d
  rw [fracBinomCSet_def, mem_gammaDual_matrixDomain_iff hlam hr hrs α,
    ← (stieglitzTietz_part5 _).1, (stieglitzTietz_part5 _).2.2, D2Set, Set.mem_ofPred_eq]

/-- **Theorem 4.4(iii)**: `(Λ B^{r,s} Δ^{\tilde{\alpha}})_∞^γ = D_2^{r,s}`. -/
theorem gammaDual_fracBinomLInfty_eq {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    gammaDual (fracBinomLInftySet lam r s α) = D2Set lam r s α := by
  ext d
  rw [fracBinomLInftySet_def, mem_gammaDual_matrixDomain_iff hlam hr hrs α,
    ← (stieglitzTietz_part5 _).2.1, ← (stieglitzTietz_part5 _).1,
    (stieglitzTietz_part5 _).2.2, D2Set, Set.mem_ofPred_eq]

/-! ### Section 4: Intended-Domain Joint Inhabitation Witness -/

/-- Non-degenerate intended-domain witness: for `λ_k = k + 1`, `r = 1/2`, `s = 1/2`, and
fractional order `α = 1/2`, all standing parameter conditions hold jointly, `thetaC0Vec ... 0`
is a unit-norm basis vector in `FracBinomC0Space`, `etaCVec` separates `FracBinomCSpace` from
`FracBinomC0Space`, and the unit sequence `unitSeq 0` belongs to the $\alpha$-, $\beta$-, and
$\gamma$-duals. -/
theorem intended_domain_joint_witness :
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let r : ℝ := 1 / 2
    let s : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    IsMursaleenNomanSeq lam ∧ r ≠ 0 ∧ r + s ≠ 0 ∧
      ∃ (hlam : IsStrictlyIncreasingPosSeq lam) (hr : r ≠ 0) (hrs : r + s ≠ 0),
        ‖thetaC0Vec hlam hr hrs α 0‖ = 1 ∧
        fracBinomCToSeqLM hlam hr hrs α (etaCVec hlam hr hrs α) ∉ fracBinomC0Set lam r s α ∧
        unitSeq 0 ∈ alphaDual (fracBinomLInftySet lam r s α) ∧
        unitSeq 0 ∈ betaDual (fracBinomLInftySet lam r s α) ∧
        unitSeq 0 ∈ gammaDual (fracBinomLInftySet lam r s α) := by
  intro lam r s α
  have hlam : IsStrictlyIncreasingPosSeq lam :=
    (isStrictlyIncreasingPosSeq_def lam).2
      ⟨by simp [lam], fun a b hab ↦ by dsimp [lam]; exact_mod_cast Nat.add_lt_add_right hab 1⟩
  have htend : Tendsto lam atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hr : r ≠ 0 := by norm_num [r]
  have hrs : r + s ≠ 0 := by norm_num [r, s]
  have h1 : ‖thetaC0Vec hlam hr hrs α 0‖ = 1 := by
    rw [MatrixDomain.norm_def, thetaC0Vec_toTarget]
    exact ZeroAtInftyContinuousMap.norm_single (0 : ℕ) (1 : ℝ) |>.trans norm_one
  have h2 :
      fracBinomCToSeqLM hlam hr hrs α (etaCVec hlam hr hrs α) ∉ fracBinomC0Set lam r s α := by
    rw [fracBinomCToSeqLM_etaCVec, fracBinomC0Set_def, mem_matrixDomain_iff,
      prodMatrix_etaSeq hlam hr hrs α]
    rintro ⟨_, h0⟩
    exact not_memC0Seq_constOneSeq h0
  have h3 : unitSeq 0 ∈ alphaDual (fracBinomLInftySet lam r s α) := by
    rw [mem_alphaDual_iff]
    intro x _
    rw [memL1Seq_def]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
    simp [unitSeq_ne hk0]
  have h4 : unitSeq 0 ∈ betaDual (fracBinomLInftySet lam r s α) := by
    rw [mem_betaDual_iff]
    intro x _
    refine memCSSeq_of_eventually_zero (N := 0) fun k hk ↦ ?_
    simp [unitSeq_ne hk.ne']
  have h5 : unitSeq 0 ∈ gammaDual (fracBinomLInftySet lam r s α) := by
    rw [mem_gammaDual_iff]
    intro x _
    refine ⟨‖(unitSeq 0 0) * x 0‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro k _
      simp
  exact ⟨(isMursaleenNomanSeq_def lam).2 ⟨hlam, htend⟩, hr, hrs,
    ⟨hlam, ⟨hr, ⟨hrs, h1, h2, h3, h4, h5⟩⟩⟩⟩

end Papers.arxiv_2012_07364
