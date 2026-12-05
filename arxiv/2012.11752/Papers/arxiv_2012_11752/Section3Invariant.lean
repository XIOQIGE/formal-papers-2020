module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_11752.Section3Commutator

/-!
# Adjacency-Invariant Spaces and Tridiagonal Level Matrices on $\mathcal{C}_3^N$

This module formalizes the second half of Section 3 of Hogan–Lakey (`arXiv:2012.11752`),
establishing the iterated commutator lowering formula on powers of $A_+$ and constructing the
adjacency-invariant spaces $\mathcal{V}_{r,\lambda}$ together with their tridiagonal level-matrix
representation on $\mathcal{C}_3^N$:

1. **Lowering of powers $A_+^{k+1} f$ by $A_-$**:
   - Inductive multiplier $m(r, k, \lambda)$ with $m(r, 0, \lambda) = 2N - 3r - \lambda$,
     $m(r, k + 1, \lambda) = m(r, k, \lambda) + (2N - 3r - 4(k + 1)) - \lambda$, closed form
     $m(r, k, \lambda) = (k + 1)(2N - 3r - 2k - \lambda)$, and
     $A_- (A_+^{k+1} f) = m(r, k, \lambda) A_+^k f$.
2. **Base spaces $\mathcal{W}_{r,\lambda}$, level orthogonality, and tridiagonal level matrices**:
   - Subspace `baseSpace N r lam` ($\mathcal{W}_{r,\lambda}$), pairwise $\ell^2$-orthogonality of
     $A_+^k f$, and the $(N + 1 - r) \times (N + 1 - r)$ tridiagonal `levelMatrix N r lam`
     governing both `adjOp 3 N` and all powers `adjOp 3 N ^ m` on cyclic combinations
     $\sum_{k=0}^{N-r} c_k A_+^k f$.
3. **Adjacency invariance of $\mathcal{V}_{r,\lambda}$**:
   - Both the cyclic generator set `cyclicSet N r lam` and its linear span
     `invariantSpace N r lam` are invariant under $A_+$, $A_0$, $A_-$, the full adjacency operator
     $A$, powers $A^m$, and the combinatorial Laplacian $L$.

## Main declarations

- `Papers.arxiv_2012_11752.C3.outerMultiplier`, `outerMultiplier_zero`,
  `outerMultiplier_succ`, `outerMultiplier_eq_closed`,
  `outerAdjOp_pow_succ_eq_zero_of_eq_zero`, `innerAdjOp_outerAdjOp_pow`.
- `Papers.arxiv_2012_11752.C3.baseSpace`, `mem_baseSpace_iff`, `cyclicSet`,
  `invariantSpace`, `levelMatrix`, `adjOp_linearCombination_eq_levelMatrix`,
  `adjOp_pow_linearCombination_eq_levelMatrix_pow`.
- `Papers.arxiv_2012_11752.C3.outerAdjOp_mem_invariantSpace`,
  `neutralAdjOp_mem_invariantSpace`, `innerAdjOp_mem_invariantSpace`,
  `adjOp_mem_cyclicSet`, `adjOp_mem_invariantSpace`, `lapOp_mem_invariantSpace`.

## Source correspondence

All references are to `hl_jfaa_2020.tex` (`arXiv:2012.11752`),
Section 3 (lines 293–329):
- Lemma 5 (, lines 293–308): `outerMultiplier`,
  `outerMultiplier_zero`, `outerMultiplier_succ`, `outerMultiplier_eq_closed`,
  `outerAdjOp_pow_succ_eq_zero_of_eq_zero`, `innerAdjOp_outerAdjOp_pow`.
- Theorem 6 and level-matrix representation (, lines 310–328):
  `baseSpace`, `levelMatrix`, `adjOp_linearCombination_eq_levelMatrix`,
  `adjOp_pow_linearCombination_eq_levelMatrix_pow`, `cyclicSet`, `adjOp_mem_cyclicSet`,
  `invariantSpace`, `adjOp_mem_invariantSpace`, `lapOp_mem_invariantSpace`.

## Formalization Notes

Line 323 states $\mathcal{V}_{r,\lambda} \simeq \mathcal{W}_{r,\lambda} \times \mathbb{C}^{N+1-r}$;
when $m(r, 0, \lambda) = 0$, $A_+ f$ can vanish for nonzero $f \in \mathcal{W}_{r,\lambda}$
(`Errata.c3SymmWitness_outerAdjOp_eq_zero`), so `Section3Invariant.lean` avoids that remark and
proves `adjOp_linearCombination_eq_levelMatrix` and `adjOp_mem_invariantSpace` directly.
-/

public section

namespace Papers.arxiv_2012_11752.C3

open Finset

/-! ### 1. Lowering of `A_+^{k+1} f` by `A_-` -/

/-- Iterated eigenvalue shift: if `A_0 f = λ f`, then `A_0 (A_+^k f) = (λ + k) A_+^k f`. -/
theorem neutralAdjOp_outerAdjOp_pow_eigen {N : ℕ} {lam : ℂ}
    {f : (Fin N → ZMod 3) → ℂ} (heig : neutralAdjOp 3 N f = lam • f) (k : ℕ) :
    neutralAdjOp 3 N ((outerAdjOp 3 N ^ k) f) = (lam + (k : ℂ)) • (outerAdjOp 3 N ^ k) f := by
  induction k with
  | zero => simpa using heig
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, neutralAdjOp_outerAdjOp_eigen ih]
    push_cast; ring_nf

/-- If `A_+^k f = 0`, then `A_+^{k+1} f = 0`. -/
theorem outerAdjOp_pow_succ_eq_zero_of_eq_zero {N k : ℕ} {f : (Fin N → ZMod 3) → ℂ}
    (h0 : (outerAdjOp 3 N ^ k) f = 0) :
    (outerAdjOp 3 N ^ (k + 1)) f = 0 := by
  rw [pow_succ', mul_apply_eq_comp, h0, map_zero]

/-- Inductive multiplier `m(r, k, λ)` governing `A_- A_+^{k+1} f = m(r, k, λ) A_+^k f`
on `(ZMod 3)^N`. -/
def outerMultiplier (N r : ℕ) (lam : ℂ) : ℕ → ℂ
  | 0 => (((2 * (N : ℤ) - 3 * (r : ℤ) : ℤ) : ℂ) - lam)
  | k + 1 => outerMultiplier N r lam k +
      (((2 * (N : ℤ) - 3 * (r : ℤ) - 4 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) - lam)

@[simp]
theorem outerMultiplier_zero (N r : ℕ) (lam : ℂ) :
    outerMultiplier N r lam 0 = (((2 * (N : ℤ) - 3 * (r : ℤ) : ℤ) : ℂ) - lam) := by rfl

@[simp]
theorem outerMultiplier_succ (N r : ℕ) (lam : ℂ) (k : ℕ) :
    outerMultiplier N r lam (k + 1) = outerMultiplier N r lam k +
      (((2 * (N : ℤ) - 3 * (r : ℤ) - 4 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) - lam) := by rfl

/-- Closed-form quadratic expression `m(r, k, λ) = (k + 1) * (2N - 3r - 2k - λ)`. -/
theorem outerMultiplier_eq_closed (N r : ℕ) (lam : ℂ) (k : ℕ) :
    outerMultiplier N r lam k =
      ((k + 1 : ℕ) : ℂ) * (((2 * (N : ℤ) - 3 * (r : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) - lam) := by
  induction k with
  | zero => rw [outerMultiplier_zero]; push_cast; ring
  | succ k ih => rw [outerMultiplier_succ, ih]; push_cast; ring

/-- If `f` is supported in `Σ_r`, satisfies `A_0 f = λ f`, and lies in `ker A_-`, then
`A_- (A_+^{k+1} f) = m(r, k, λ) A_+^k f` for every `k : ℕ`. -/
theorem innerAdjOp_outerAdjOp_pow {N r : ℕ} {lam : ℂ} {f : (Fin N → ZMod 3) → ℂ}
    (hsupp : f ∈ supportedOn (distLevelSet 3 N r))
    (heig : neutralAdjOp 3 N f = lam • f)
    (hker : innerAdjOp 3 N f = 0) :
    ∀ k : ℕ, innerAdjOp 3 N ((outerAdjOp 3 N ^ (k + 1)) f) =
      outerMultiplier N r lam k • (outerAdjOp 3 N ^ k) f := by
  intro k
  induction k with
  | zero =>
    have hcomm := commOp_eq_of_supportedOn hsupp
    have hid : innerAdjOp 3 N (outerAdjOp 3 N f) =
        commOp 3 N f + outerAdjOp 3 N (innerAdjOp 3 N f) := by
      ext v; simp [commOp_apply]
    rw [pow_one, pow_zero, one_apply_eq_self, hid, hker, map_zero, add_zero, hcomm, heig,
      outerMultiplier_zero]
    ext v; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | succ k ih =>
    have hpow_supp : (outerAdjOp 3 N ^ (k + 1)) f ∈ supportedOn (distLevelSet 3 N (r + (k + 1))) :=
      outerAdjOp_pow_maps_distLevelSet hsupp
    have hcomm := commOp_eq_of_supportedOn hpow_supp
    have hsplit : innerAdjOp 3 N ((outerAdjOp 3 N ^ (k + 2)) f) =
        commOp 3 N ((outerAdjOp 3 N ^ (k + 1)) f) +
        outerAdjOp 3 N (innerAdjOp 3 N ((outerAdjOp 3 N ^ (k + 1)) f)) := by
      ext v
      have hpow : (outerAdjOp 3 N ^ (k + 2)) f =
          outerAdjOp 3 N ((outerAdjOp 3 N ^ (k + 1)) f) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hpow]; simp [commOp_apply]
    rw [hsplit, hcomm, neutralAdjOp_outerAdjOp_pow_eigen heig (k + 1), ih, map_smul,
      show (outerAdjOp 3 N ^ (k + 1)) f = outerAdjOp 3 N ((outerAdjOp 3 N ^ k) f) by
        rw [pow_succ', mul_apply_eq_comp]]
    ext v
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, outerMultiplier_succ]
    push_cast; ring

/-! ### 2. Base Subspace `W_{r,λ}`, Level Orthogonality, and Tridiagonal Level Matrix -/

/-- The base subspace `W_{r,λ}` on `(ZMod 3)^N`: vertex functions supported in `Σ_r`, in
`ker A_-`, and `λ`-eigenvectors of `A_0`. -/
def baseSpace (N r : ℕ) (lam : ℂ) : Submodule ℂ ((Fin N → ZMod 3) → ℂ) where
  carrier := {f | f ∈ supportedOn (distLevelSet 3 N r) ∧
    innerAdjOp 3 N f = 0 ∧ neutralAdjOp 3 N f = lam • f}
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    exact ⟨Submodule.add_mem _ hf1 hg1, by simp [map_add, hf2, hg2],
      by simp [map_add, hf3, hg3, smul_add]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c f ⟨hf1, hf2, hf3⟩
    exact ⟨Submodule.smul_mem _ c hf1, by simp [map_smul, hf2],
      by rw [map_smul, hf3, smul_comm]⟩

@[simp]
theorem mem_baseSpace_iff {N r : ℕ} {lam : ℂ} {f : (Fin N → ZMod 3) → ℂ} :
    f ∈ baseSpace N r lam ↔
      f ∈ supportedOn (distLevelSet 3 N r) ∧
      innerAdjOp 3 N f = 0 ∧
      neutralAdjOp 3 N f = lam • f := by rfl

/-- When `r > N`, `Σ_r` is empty on `(ZMod 3)^N`, so every `f ∈ baseSpace N r lam` vanishes. -/
theorem eq_zero_of_mem_baseSpace_of_lt {N r : ℕ} {lam : ℂ} {f : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ baseSpace N r lam) (hr : N < r) :
    f = 0 := by
  have hsupp := mem_supportedOn_iff.mp (mem_baseSpace_iff.mp hf).1
  ext v; apply hsupp v; rw [mem_distLevelSet_iff]
  have hle := pathDist_le_dim N v; omega

/-- Every nonzero vector in `baseSpace N r lam` has `λ = 2s - r` for some `0 ≤ s ≤ r`. -/
theorem exists_eigenvalue_of_mem_baseSpace {N r : ℕ} {lam : ℂ} {f : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ baseSpace N r lam) (hne : f ≠ 0) :
    ∃ s ≤ r, lam = ((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) :=
  exists_eigenvalue_eq_two_mul_sub (mem_baseSpace_iff.mp hf).1 hne
    (mem_baseSpace_iff.mp hf).2.2

/-- Distinct powers `A_+^j f` and `A_+^k g` of functions supported in `Σ_r` are mutually
orthogonal in `ℓ²((ZMod 3)^N)`. -/
theorem outerAdjOp_pow_inner_eq_zero_of_ne {N r j k : ℕ} (hjk : j ≠ k)
    {f g : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ supportedOn (distLevelSet 3 N r))
    (hg : g ∈ supportedOn (distLevelSet 3 N r)) :
    (∑ v : Fin N → ZMod 3,
      star ((outerAdjOp 3 N ^ j) f v) * (outerAdjOp 3 N ^ k) g v) = 0 := by
  have hfsupp := mem_supportedOn_iff.mp (outerAdjOp_pow_maps_distLevelSet (k := j) hf)
  have hgsupp := mem_supportedOn_iff.mp (outerAdjOp_pow_maps_distLevelSet (k := k) hg)
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hv : pathDist 3 N v = r + j
  · rw [hgsupp v (by rw [mem_distLevelSet_iff]; omega), mul_zero]
  · rw [hfsupp v (by rw [mem_distLevelSet_iff]; exact hv), star_zero, zero_mul]

/-- The `(N + 1 - r) × (N + 1 - r)` tridiagonal level matrix representing the action of `A` on
`V_{r,λ}`: subdiagonal `1`, main diagonal `λ + i`, and superdiagonal `m(r, i, λ)`. -/
def levelMatrix (N r : ℕ) (lam : ℂ) : Matrix (Fin (N + 1 - r)) (Fin (N + 1 - r)) ℂ :=
  Matrix.of fun i j ↦
    if i.val = j.val + 1 then 1
    else if i.val = j.val then lam + (i.val : ℂ)
    else if j.val = i.val + 1 then outerMultiplier N r lam i.val
    else 0

theorem levelMatrix_def (N r : ℕ) (lam : ℂ) :
    levelMatrix N r lam = Matrix.of fun i j ↦
      if i.val = j.val + 1 then 1
      else if i.val = j.val then lam + (i.val : ℂ)
      else if j.val = i.val + 1 then outerMultiplier N r lam i.val
      else 0 := by rfl

@[simp]
theorem levelMatrix_apply (N r : ℕ) (lam : ℂ) (i j : Fin (N + 1 - r)) :
    levelMatrix N r lam i j =
      if i.val = j.val + 1 then 1
      else if i.val = j.val then lam + (i.val : ℂ)
      else if j.val = i.val + 1 then outerMultiplier N r lam i.val
      else 0 := by rfl

/-- Subdiagonal entries of `levelMatrix N r lam` equal `1`. -/
theorem levelMatrix_subdiag {N r : ℕ} {lam : ℂ} {i j : Fin (N + 1 - r)}
    (h : i.val = j.val + 1) : levelMatrix N r lam i j = 1 := by simp [h]

/-- Diagonal entries of `levelMatrix N r lam` equal `λ + i`. -/
theorem levelMatrix_diag (N r : ℕ) (lam : ℂ) (i : Fin (N + 1 - r)) :
    levelMatrix N r lam i i = lam + (i.val : ℂ) := by simp

/-- Superdiagonal entries of `levelMatrix N r lam` equal `outerMultiplier N r lam i`. -/
theorem levelMatrix_superdiag {N r : ℕ} {lam : ℂ} {i j : Fin (N + 1 - r)}
    (h : j.val = i.val + 1) :
    levelMatrix N r lam i j = outerMultiplier N r lam i.val := by
  rw [levelMatrix_apply]; split_ifs <;> first | omega | rfl

/-- Off-tridiagonal entries of `levelMatrix N r lam` vanish. -/
theorem levelMatrix_eq_zero_of_off_tridiag {N r : ℕ} {lam : ℂ} {i j : Fin (N + 1 - r)}
    (hsub : i.val ≠ j.val + 1) (hdiag : i.val ≠ j.val) (hsup : j.val ≠ i.val + 1) :
    levelMatrix N r lam i j = 0 := by simp [hsub, hdiag, hsup]

/-- Explicit tridiagonal level-matrix action of `A` on cyclic combinations over `W_{r,λ}`:
`A (∑ k, c_k A_+^k f) = ∑ i, (levelMatrix N r lam *ᵥ c)_i A_+^i f`. -/
theorem adjOp_linearCombination_eq_levelMatrix {N r : ℕ} {lam : ℂ}
    {f : (Fin N → ZMod 3) → ℂ} (hf : f ∈ baseSpace N r lam) (c : Fin (N + 1 - r) → ℂ) :
    adjOp 3 N (∑ k : Fin (N + 1 - r), c k • (outerAdjOp 3 N ^ k.val) f) =
      ∑ i : Fin (N + 1 - r), (Matrix.mulVec (levelMatrix N r lam) c) i •
        (outerAdjOp 3 N ^ i.val) f := by
  by_cases hr : r ≤ N
  · rcases mem_baseSpace_iff.mp hf with ⟨hf_supp, hf_ker, hf_eig⟩
    have houter :
        outerAdjOp 3 N (∑ k : Fin (N + 1 - r), c k • (outerAdjOp 3 N ^ k.val) f) =
          ∑ i : Fin (N + 1 - r),
            (∑ j : Fin (N + 1 - r), (if i.val = j.val + 1 then 1 else 0) * c j) •
              (outerAdjOp 3 N ^ i.val) f := by
      rw [map_sum]
      have hkill : (outerAdjOp 3 N ^ (N + 1 - r)) f = 0 :=
        outerAdjOp_pow_eq_zero_of_lt hf_supp (by omega)
      have hstep : ∀ k : Fin (N + 1 - r),
          outerAdjOp 3 N (c k • (outerAdjOp 3 N ^ k.val) f) =
            ∑ i : Fin (N + 1 - r),
              ((if i.val = k.val + 1 then (1 : ℂ) else 0) * c k) • (outerAdjOp 3 N ^ i.val) f := by
        intro k
        rw [map_smul, show outerAdjOp 3 N ((outerAdjOp 3 N ^ k.val) f) =
          (outerAdjOp 3 N ^ (k.val + 1)) f by rw [pow_succ', mul_apply_eq_comp]]
        by_cases hlt : k.val + 1 < N + 1 - r
        · let i0 : Fin (N + 1 - r) := ⟨k.val + 1, hlt⟩
          rw [Finset.sum_eq_single i0]
          · simp [i0]
          · intro i _ hi; simp [show i.val ≠ k.val + 1 from fun heq ↦ hi (Fin.ext heq)]
          · intro hi; exact (hi (Finset.mem_univ i0)).elim
        · rw [show k.val + 1 = N + 1 - r by omega, hkill, smul_zero]
          symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul, zero_smul]
      simp_rw [hstep]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul).symm
    have hneut :
        neutralAdjOp 3 N (∑ k : Fin (N + 1 - r), c k • (outerAdjOp 3 N ^ k.val) f) =
          ∑ i : Fin (N + 1 - r),
            (∑ j : Fin (N + 1 - r),
              (if i.val = j.val then lam + (i.val : ℂ) else 0) * c j) •
                (outerAdjOp 3 N ^ i.val) f := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, neutralAdjOp_outerAdjOp_pow_eigen hf_eig i.val, smul_comm, ← smul_assoc,
        smul_eq_mul]
      congr 1; rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj; simp [show i.val ≠ j.val from fun h ↦ hj (Fin.ext h).symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hinner :
        innerAdjOp 3 N (∑ k : Fin (N + 1 - r), c k • (outerAdjOp 3 N ^ k.val) f) =
          ∑ i : Fin (N + 1 - r),
            (∑ j : Fin (N + 1 - r),
              (if j.val = i.val + 1 then outerMultiplier N r lam i.val else 0) * c j) •
                (outerAdjOp 3 N ^ i.val) f := by
      rw [map_sum]
      have hstep : ∀ k : Fin (N + 1 - r),
          innerAdjOp 3 N (c k • (outerAdjOp 3 N ^ k.val) f) =
            ∑ i : Fin (N + 1 - r),
              ((if k.val = i.val + 1 then outerMultiplier N r lam i.val else 0) * c k) •
                (outerAdjOp 3 N ^ i.val) f := by
        intro k; rw [map_smul]
        rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
        · simp only [hk0, pow_zero, one_apply_eq_self, hf_ker, smul_zero]
          symm; refine Finset.sum_eq_zero fun i _ ↦ by simp
        · let i0 : Fin (N + 1 - r) := ⟨k.val - 1, by omega⟩
          have hksucc : k.val = i0.val + 1 := by dsimp only [i0]; omega
          rw [hksucc, innerAdjOp_outerAdjOp_pow hf_supp hf_eig hf_ker i0.val, ← smul_assoc,
            smul_eq_mul, mul_comm]
          symm; rw [Finset.sum_eq_single i0]
          · simp [i0]
          · intro i _ hi
            rw [ite_eq_right_iff.mpr fun h ↦ (hi (Fin.ext (by omega))).elim, zero_mul, zero_smul]
          · intro hi; exact (hi (Finset.mem_univ i0)).elim
      simp_rw [hstep]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul).symm
    rw [adjOp_eq_sum, LinearMap.add_apply, LinearMap.add_apply, houter, hinner, hneut,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, ← add_smul]; congr 1
    simp only [Matrix.mulVec, dotProduct, levelMatrix_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> first | omega | ring
  · rw [eq_zero_of_mem_baseSpace_of_lt hf (by omega)]; simp

/-- Powers `A^m` act on cyclic combinations over `W_{r,λ}` via matrix powers
`(levelMatrix N r lam ^ m) *ᵥ c`. -/
theorem adjOp_pow_linearCombination_eq_levelMatrix_pow {N r : ℕ} {lam : ℂ}
    {f : (Fin N → ZMod 3) → ℂ} (hf : f ∈ baseSpace N r lam)
    (c : Fin (N + 1 - r) → ℂ) (m : ℕ) :
    (adjOp 3 N ^ m) (∑ k : Fin (N + 1 - r), c k • (outerAdjOp 3 N ^ k.val) f) =
      ∑ i : Fin (N + 1 - r), (Matrix.mulVec (levelMatrix N r lam ^ m) c) i •
        (outerAdjOp 3 N ^ i.val) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, adjOp_linearCombination_eq_levelMatrix hf,
      pow_succ', Matrix.mulVec_mulVec]

/-! ### 3. Adjacency-Invariant Spaces `V_{r,λ}` -/

/-- The set of single-generator cyclic combinations
`{ ∑_{k=0}^{N-r} c_k A_+^k f | f ∈ W_{r,λ}, c : Fin (N + 1 - r) → ℂ }`. -/
def cyclicSet (N r : ℕ) (lam : ℂ) : Set ((Fin N → ZMod 3) → ℂ) :=
  {g | ∃ f ∈ baseSpace N r lam, ∃ c : Fin (N + 1 - r) → ℂ,
    g = ∑ k : Fin (N + 1 - r), c k • (outerAdjOp 3 N ^ k.val) f}

theorem cyclicSet_def (N r : ℕ) (lam : ℂ) :
    cyclicSet N r lam =
      {g | ∃ f ∈ baseSpace N r lam, ∃ c : Fin (N + 1 - r) → ℂ,
        g = ∑ k : Fin (N + 1 - r), c k • (outerAdjOp 3 N ^ k.val) f} := by rfl

@[simp]
theorem mem_cyclicSet_iff {N r : ℕ} {lam : ℂ} {g : (Fin N → ZMod 3) → ℂ} :
    g ∈ cyclicSet N r lam ↔
      ∃ f ∈ baseSpace N r lam, ∃ c : Fin (N + 1 - r) → ℂ,
        g = ∑ k : Fin (N + 1 - r), c k • (outerAdjOp 3 N ^ k.val) f := by rfl

/-- `cyclicSet N r lam` is closed under the full adjacency operator `A` on `(ZMod 3)^N`. -/
theorem adjOp_mem_cyclicSet {N r : ℕ} {lam : ℂ} {g : (Fin N → ZMod 3) → ℂ}
    (hg : g ∈ cyclicSet N r lam) :
    adjOp 3 N g ∈ cyclicSet N r lam := by
  rcases mem_cyclicSet_iff.mp hg with ⟨f, hf, c, rfl⟩
  exact mem_cyclicSet_iff.mpr ⟨f, hf, Matrix.mulVec (levelMatrix N r lam) c,
    adjOp_linearCombination_eq_levelMatrix hf c⟩

/-- `cyclicSet N r lam` is closed under every power `A^m` of the adjacency operator. -/
theorem adjOp_pow_mem_cyclicSet {N r : ℕ} {lam : ℂ} {g : (Fin N → ZMod 3) → ℂ}
    (hg : g ∈ cyclicSet N r lam) (m : ℕ) :
    (adjOp 3 N ^ m) g ∈ cyclicSet N r lam := by
  rcases mem_cyclicSet_iff.mp hg with ⟨f, hf, c, rfl⟩
  exact mem_cyclicSet_iff.mpr ⟨f, hf, Matrix.mulVec (levelMatrix N r lam ^ m) c,
    adjOp_pow_linearCombination_eq_levelMatrix_pow hf c m⟩

/-- The adjacency-invariant subspace `V_{r,λ}` spanned by `cyclicSet N r lam`. -/
def invariantSpace (N r : ℕ) (lam : ℂ) : Submodule ℂ ((Fin N → ZMod 3) → ℂ) :=
  Submodule.span ℂ (cyclicSet N r lam)

theorem invariantSpace_def (N r : ℕ) (lam : ℂ) :
    invariantSpace N r lam = Submodule.span ℂ (cyclicSet N r lam) := by rfl

/-- Every element of `cyclicSet N r lam` belongs to `invariantSpace N r lam`. -/
theorem subset_invariantSpace {N r : ℕ} {lam : ℂ} :
    cyclicSet N r lam ⊆ invariantSpace N r lam := by
  rw [invariantSpace_def]; exact Submodule.subset_span

/-- Every cyclic linear combination `∑_{k=0}^{N-r} c_k A_+^k f` with `f ∈ W_{r,λ}` belongs to
`invariantSpace N r lam`. -/
theorem linearCombination_mem_invariantSpace {N r : ℕ} {lam : ℂ}
    {f : (Fin N → ZMod 3) → ℂ} (hf : f ∈ baseSpace N r lam)
    (c : Fin (N + 1 - r) → ℂ) :
    (∑ k : Fin (N + 1 - r), c k • (outerAdjOp 3 N ^ k.val) f) ∈ invariantSpace N r lam :=
  subset_invariantSpace (mem_cyclicSet_iff.mpr ⟨f, hf, c, rfl⟩)

/-- Every power `A_+^k f` (`k : ℕ`) of `f ∈ W_{r,λ}` belongs to `invariantSpace N r lam`. -/
theorem outerAdjOp_pow_mem_invariantSpace {N r : ℕ} {lam : ℂ}
    {f : (Fin N → ZMod 3) → ℂ} (hf : f ∈ baseSpace N r lam) (k : ℕ) :
    (outerAdjOp 3 N ^ k) f ∈ invariantSpace N r lam := by
  by_cases hk : k < N + 1 - r
  · let k' : Fin (N + 1 - r) := ⟨k, hk⟩
    have heq : (outerAdjOp 3 N ^ k) f =
        ∑ j : Fin (N + 1 - r), (if j = k' then (1 : ℂ) else 0) • (outerAdjOp 3 N ^ j.val) f := by
      simp [k']
    rw [heq]; exact linearCombination_mem_invariantSpace hf _
  · by_cases hr : r ≤ N
    · rw [outerAdjOp_pow_eq_zero_of_lt (mem_baseSpace_iff.mp hf).1 (by omega)]
      exact (invariantSpace N r lam).zero_mem
    · rw [eq_zero_of_mem_baseSpace_of_lt hf (by omega), map_zero]
      exact (invariantSpace N r lam).zero_mem

private theorem maps_invariantSpace_of_cyclicSet {N r : ℕ} {lam : ℂ}
    (T : ((Fin N → ZMod 3) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 3) → ℂ))
    (hT : ∀ x ∈ cyclicSet N r lam, T x ∈ invariantSpace N r lam)
    {g : (Fin N → ZMod 3) → ℂ} (hg : g ∈ invariantSpace N r lam) :
    T g ∈ invariantSpace N r lam := by
  rw [invariantSpace_def] at hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [map_add] using (invariantSpace N r lam).add_mem hx hy
  | smul a _ _ hx => simpa only [map_smul] using (invariantSpace N r lam).smul_mem a hx

/-- `invariantSpace N r lam` is invariant under `outerAdjOp 3 N`. -/
theorem outerAdjOp_mem_invariantSpace {N r : ℕ} {lam : ℂ} {g : (Fin N → ZMod 3) → ℂ}
    (hg : g ∈ invariantSpace N r lam) :
    outerAdjOp 3 N g ∈ invariantSpace N r lam :=
  maps_invariantSpace_of_cyclicSet (outerAdjOp 3 N) (fun _ hx ↦ by
    rcases mem_cyclicSet_iff.mp hx with ⟨f, hf, c, rfl⟩
    rw [map_sum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul, show outerAdjOp 3 N ((outerAdjOp 3 N ^ k.val) f) =
      (outerAdjOp 3 N ^ (k.val + 1)) f by rw [pow_succ', mul_apply_eq_comp]]
    exact Submodule.smul_mem _ _ (outerAdjOp_pow_mem_invariantSpace hf (k.val + 1))) hg

/-- `invariantSpace N r lam` is invariant under `neutralAdjOp 3 N`. -/
theorem neutralAdjOp_mem_invariantSpace {N r : ℕ} {lam : ℂ} {g : (Fin N → ZMod 3) → ℂ}
    (hg : g ∈ invariantSpace N r lam) :
    neutralAdjOp 3 N g ∈ invariantSpace N r lam :=
  maps_invariantSpace_of_cyclicSet (neutralAdjOp 3 N) (fun _ hx ↦ by
    rcases mem_cyclicSet_iff.mp hx with ⟨f, hf, c, rfl⟩
    rw [map_sum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul, neutralAdjOp_outerAdjOp_pow_eigen (mem_baseSpace_iff.mp hf).2.2 k.val]
    exact Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (outerAdjOp_pow_mem_invariantSpace hf k.val))) hg

/-- `invariantSpace N r lam` is invariant under `innerAdjOp 3 N`. -/
theorem innerAdjOp_mem_invariantSpace {N r : ℕ} {lam : ℂ} {g : (Fin N → ZMod 3) → ℂ}
    (hg : g ∈ invariantSpace N r lam) :
    innerAdjOp 3 N g ∈ invariantSpace N r lam :=
  maps_invariantSpace_of_cyclicSet (innerAdjOp 3 N) (fun _ hx ↦ by
    rcases mem_cyclicSet_iff.mp hx with ⟨f, hf, c, rfl⟩
    rcases mem_baseSpace_iff.mp hf with ⟨hf_supp, hf_ker, hf_eig⟩
    rw [map_sum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · simp [hk0, hf_ker]
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hkpos)
      rw [hk', innerAdjOp_outerAdjOp_pow hf_supp hf_eig hf_ker k']
      exact Submodule.smul_mem _ _ (outerAdjOp_pow_mem_invariantSpace hf k')) hg

/-- `V_{r,λ}` (`invariantSpace N r lam`) is invariant under the full adjacency operator `A` on
`(ZMod 3)^N`. -/
theorem adjOp_mem_invariantSpace {N r : ℕ} {lam : ℂ} {g : (Fin N → ZMod 3) → ℂ}
    (hg : g ∈ invariantSpace N r lam) :
    adjOp 3 N g ∈ invariantSpace N r lam :=
  maps_invariantSpace_of_cyclicSet (adjOp 3 N)
    (fun _ hx ↦ subset_invariantSpace (adjOp_mem_cyclicSet hx)) hg

/-- `V_{r,λ}` (`invariantSpace N r lam`) is invariant under the combinatorial Laplacian `L` on
`(ZMod 3)^N`. -/
theorem lapOp_mem_invariantSpace {N r : ℕ} {lam : ℂ} {g : (Fin N → ZMod 3) → ℂ}
    (hg : g ∈ invariantSpace N r lam) :
    lapOp 3 N g ∈ invariantSpace N r lam := by
  rw [lapOp_eq_two_mul_sub_adjOp (by omega : 3 ≤ 3), LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hg) (adjOp_mem_invariantSpace hg)

end Papers.arxiv_2012_11752.C3
