module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Sum, "A note on the action of the
   primitive Milnor operations on the Dickson invariants", arXiv:2001.02138 (v5),
   https://arxiv.org/abs/2001.02138. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Invariant.Dickson

import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Dickson Bracket Determinants, Recurrence Relations, and Auxiliary Modular Invariants

For a prime $p$ and a tuple of non-negative exponents $(e_0, \dots, e_{n-1})$, L. E. Dickson's
generalized Frobenius-Moore bracket determinant in $\mathbb{F}_p[X_0, \dots, X_{n-1}]$ is
$$[e_0, \dots, e_{n-1}] = \det\bigl(X_j^{p^{e_r}}\bigr)_{0 \le r, j < n}.$$
Writing $L_{n, s} = [0, 1, \dots, \hat{s}, \dots, n]$ ($0 \le s \le n$) and
$L_n = L_{n, n} = [0, 1, \dots, n - 1]$, every bracket determinant $[e_0, \dots, e_{n-1}]$ is
divisible by $L_n$, and the quotient $[e_0, \dots, e_{n-1}] / L_n$ is invariant under the linear
substitution action of $\mathrm{GL}_n(\mathbb{F}_p)$. In particular, the Dickson invariants
$Q_{n, s} = L_{n, s} / L_n$ ($0 \le s < n$, with $Q_{n, s} = 0$ outside $0 \le s < n$) generate the
polynomial invariant algebra $\mathbb{F}_p[X_0, \dots, X_{n-1}]^{\mathrm{GL}_n(\mathbb{F}_p)}$.

This module formalizes under standard Lean axioms the bracket-determinant infrastructure and
polynomial recurrences from Section 2 of Nguyen Sum, *A note on the action of the primitive
Milnor operations on the Dickson invariants* (`arXiv:2001.02138v5`):

## Main declarations

* `Papers.arxiv_2001_02138.dicksonMatrix`, `Papers.arxiv_2001_02138.dicksonBracket`:
  generalized Frobenius-Moore matrices and bracket determinants $[e_0, \dots, e_{n-1}]$, together
  with alternating row-permutation laws, Frobenius power shifts, and $\mathrm{GL}_n(\mathbb{F}_p)$
  determinant semi-invariance.
* `Papers.arxiv_2001_02138.dicksonLSub`, `Papers.arxiv_2001_02138.dicksonL`,
  `Papers.arxiv_2001_02138.dicksonL_dvd_dicksonBracket`,
  `Papers.arxiv_2001_02138.dicksonQuot`: the determinants $L_{n, s}$ and $L_n$, universal
  divisibility $L_n \mid [e_0, \dots, e_{n-1}]$, and the $\mathrm{GL}_n(\mathbb{F}_p)$-invariant
  quotient $[e_0, \dots, e_{n-1}] / L_n$.
* `Papers.arxiv_2001_02138.dicksonQ`,
  `Papers.arxiv_2001_02138.dicksonQ_eq_dicksonInvariant`,
  `Papers.arxiv_2001_02138.generalLinear_fixedPoints_eq_adjoin_dicksonQ`,
  `Papers.arxiv_2001_02138.algebraicIndependent_dicksonQ`,
  `Papers.arxiv_2001_02138.dicksonInvariantAlgEquiv`: Dickson invariants $Q_{n, s}$ indexed by
  $s \in \mathbb{Z}$, equivalence with `MvPolynomial.dicksonInvariant`, and Dickson's modular
  invariant theorem.
* `Papers.arxiv_2001_02138.dicksonBracket_update_add`,
  `Papers.arxiv_2001_02138.dicksonBracket_snoc_add_succ`,
  `Papers.arxiv_2001_02138.dicksonBracket_update_last_add`,
  `Papers.arxiv_2001_02138.dicksonQuot_snoc_add_succ`: Sum's linear recurrence for bracket
  determinants and invariant quotients.
* `Papers.arxiv_2001_02138.omitAppendSeq`, `Papers.arxiv_2001_02138.dicksonP`,
  `Papers.arxiv_2001_02138.dicksonR`,
  `Papers.arxiv_2001_02138.dicksonP_succ_pow_eq_sum`,
  `Papers.arxiv_2001_02138.dicksonR_succ_pow_eq_sum`,
  `Papers.arxiv_2001_02138.dicksonP_add_one`, `Papers.arxiv_2001_02138.dicksonR_add_one`,
  `Papers.arxiv_2001_02138.dicksonP_add_two`, `Papers.arxiv_2001_02138.dicksonR_add_two`,
  `Papers.arxiv_2001_02138.dicksonP_add_three`,
  `Papers.arxiv_2001_02138.dicksonR_add_three`: the auxiliary modular invariants $P_{n, i, s}$
  and $R_{n, i}$, their low-index values, inductive Frobenius recurrences, and closed-form
  expressions in the Dickson generators at $i = n + 1, n + 2, n + 3$.

## Source correspondence

* `main.tex` (`arXiv:2001.02138v5`), Section 2, lines 66–82:
  `dicksonMatrix`, `dicksonBracket`, `dicksonLSub`, `dicksonL`, `dicksonL_dvd_dicksonBracket`,
  `dicksonQuot`, `dicksonQ`, `dicksonQ_zero`, `generalLinear_fixedPoints_eq_adjoin_dicksonQ`,
  `algebraicIndependent_dicksonQ`, `dicksonInvariantAlgEquiv` (Theorem 2.1).
* `main.tex` (`arXiv:2001.02138v5`), Section 2, lines 105–108:
  `dicksonBracket_snoc_add_succ`, `dicksonBracket_update_last_add`, `dicksonQuot_snoc_add_succ`
  (Proposition 2.4).
* `main.tex` (`arXiv:2001.02138v5`), Section 2, lines 89–90, 170–200:
  `omitAppendSeq`, `dicksonP`, `dicksonR`, `dicksonP_succ_pow_eq_sum`,
  `dicksonR_succ_pow_eq_sum`, `dicksonP_add_one`, `dicksonR_add_one`, `dicksonP_add_two`,
  `dicksonR_add_two`, `dicksonP_add_three`, `dicksonR_add_three` (Corollary 2.6 and Corollary 2.7
  invariant identities).
-/

@[expose] public section

namespace Papers.arxiv_2001_02138

/-! ### 1. Generalized Frobenius-Moore Matrices and Bracket Determinants -/

section Bracket

/-- The generalized Frobenius-Moore matrix $(X_j^{p^{e_r}})_{0 \le r, j < n}$ over
$\mathbb{F}_p[X_0, \dots, X_{n-1}]$. -/
noncomputable def dicksonMatrix (p : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (ZMod p)) :=
  Matrix.of fun r j ↦ MvPolynomial.X j ^ (p ^ e r)

/-- Explicit unfolding of `dicksonMatrix`. -/
theorem dicksonMatrix_def (p : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    dicksonMatrix p e = Matrix.of fun r j ↦ MvPolynomial.X j ^ (p ^ e r) := rfl

/-- Entry formula `(dicksonMatrix p e) r j = X j ^ (p ^ e r)`. -/
@[simp, grind =] theorem dicksonMatrix_apply (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (r j : Fin n) :
    dicksonMatrix p e r j = MvPolynomial.X j ^ (p ^ e r) := rfl

/-- Dickson's bracket determinant $[e_0, \dots, e_{n-1}] = \det(X_j^{p^{e_r}})_{0 \le r, j < n}$
in $\mathbb{F}_p[X_0, \dots, X_{n-1}]$. -/
noncomputable def dicksonBracket (p : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    MvPolynomial (Fin n) (ZMod p) :=
  (dicksonMatrix p e).det

/-- Explicit unfolding of `dicksonBracket`. -/
theorem dicksonBracket_def (p : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    dicksonBracket p e = (dicksonMatrix p e).det := rfl

/-- A bracket determinant vanishes whenever two distinct indices carry equal exponents. -/
theorem dicksonBracket_eq_zero_of_eq {p n : ℕ} {e : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j)
    (he : e i = e j) : dicksonBracket p e = 0 := by
  rw [dicksonBracket_def]
  exact Matrix.det_zero_of_row_eq hij (funext fun k ↦ by simp [he])

/-- Permuting the exponent tuple scales `dicksonBracket` by the sign of the permutation. -/
theorem dicksonBracket_comp_equiv (p : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n → ℕ) :
    dicksonBracket p (e ∘ σ) = Equiv.Perm.sign σ • dicksonBracket p e := by
  rw [dicksonBracket_def, dicksonBracket_def]
  have hsub : dicksonMatrix p (e ∘ σ) = (dicksonMatrix p e).submatrix σ id :=
    Matrix.ext fun _ _ ↦ rfl
  rw [hsub, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

private lemma algHom_map_det {R A B : Type*} [CommSemiring R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {n : ℕ} (φ : A →ₐ[R] B) (M : Matrix (Fin n) (Fin n) A) :
    φ M.det = (M.map φ).det :=
  RingHom.map_det φ.toRingHom M

private lemma frobenius_pow_apply_zmod (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] (c : ℕ) (x : A) :
    (FiniteField.frobeniusAlgHom (ZMod p) A ^ c) x = x ^ (p ^ c) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_zmod]

/-- Raising a bracket determinant to the $p^c$-th power shifts every exponent by $c$. -/
theorem dicksonBracket_pow_prime_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) (c : ℕ) :
    dicksonBracket p e ^ (p ^ c) = dicksonBracket p (fun r ↦ e r + c) := by
  rw [← frobenius_pow_apply_zmod p c, dicksonBracket_def, dicksonBracket_def, algHom_map_det]
  congr 1; refine Matrix.ext fun r j ↦ ?_
  simp only [Matrix.map_apply, dicksonMatrix_apply, frobenius_pow_apply_zmod, ← pow_mul, ← pow_add]

/-- Raising a bracket determinant to the $p$-th power increments every exponent by $1$. -/
theorem dicksonBracket_pow_prime (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) :
    dicksonBracket p e ^ p = dicksonBracket p (fun r ↦ e r + 1) := by
  simpa only [pow_one] using dicksonBracket_pow_prime_pow p e 1

/-- Under linear column substitution by $\sigma \in \mathrm{GL}_n(\mathbb{F}_p)$, every bracket
determinant scales by $\det(\sigma)$. -/
theorem generalLinearGroup_smul_dicksonBracket {p : ℕ} [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (e : Fin n → ℕ) :
    σ • dicksonBracket p e = (Matrix.GeneralLinearGroup.det σ : ZMod p) • dicksonBracket p e := by
  rw [MvPolynomial.generalLinearGroup_smul_def, dicksonBracket_def, algHom_map_det]
  have hmul : (dicksonMatrix p e).map (MvPolynomial.generalLinearAlgHom σ) =
      dicksonMatrix p e *
        (σ : Matrix (Fin n) (Fin n) (ZMod p)).map
          (algebraMap (ZMod p) (MvPolynomial (Fin n) (ZMod p))) := by
    refine Matrix.ext fun r j ↦ ?_
    simp only [Matrix.map_apply, dicksonMatrix_apply, map_pow, MvPolynomial.generalLinearAlgHom_X,
      Matrix.mul_apply]
    rw [← frobenius_pow_apply_zmod p (e r), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, frobenius_pow_apply_zmod, Algebra.smul_def, mul_comm]
  rw [hmul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Matrix.GeneralLinearGroup.val_det_apply, Algebra.smul_def, mul_comm]

end Bracket

/-! ### 2. $L_{n,s}$, $L_n$, Universal Divisibility, and $\mathrm{GL}_n$-Invariant Quotients -/

section DivisibilityAndQuotient

/-- The Dickson numerator determinant $L_{n, s} = [0, 1, \dots, \hat{s}, \dots, n]$ for
$0 \le s \le n$, extended by $0$ for $s > n$. -/
noncomputable def dicksonLSub (p n s : ℕ) : MvPolynomial (Fin n) (ZMod p) :=
  if h : s ≤ n then
    dicksonBracket p (fun r : Fin n ↦ ((⟨s, Nat.lt_succ_of_le h⟩ : Fin (n + 1)).succAbove r : ℕ))
  else 0

/-- Explicit unfolding of `dicksonLSub`. -/
theorem dicksonLSub_def (p n s : ℕ) :
    dicksonLSub p n s =
      if h : s ≤ n then
        dicksonBracket p
          (fun r : Fin n ↦ ((⟨s, Nat.lt_succ_of_le h⟩ : Fin (n + 1)).succAbove r : ℕ))
      else 0 := rfl

/-- Formula for `dicksonLSub p n s` when `s ≤ n`. -/
theorem dicksonLSub_of_le (p : ℕ) {n s : ℕ} (hs : s ≤ n) :
    dicksonLSub p n s =
      dicksonBracket p
        (fun r : Fin n ↦ ((⟨s, Nat.lt_succ_of_le hs⟩ : Fin (n + 1)).succAbove r : ℕ)) :=
  dite_eq_left hs

/-- `dicksonLSub p n s` vanishes for `n < s`. -/
theorem dicksonLSub_of_gt (p : ℕ) {n s : ℕ} (hs : n < s) : dicksonLSub p n s = 0 :=
  dite_eq_right (not_le_of_gt hs)

/-- The Moore determinant $L_n = [0, 1, \dots, n - 1] \in \mathbb{F}_p[X_0, \dots, X_{n-1}]$. -/
noncomputable def dicksonL (p n : ℕ) : MvPolynomial (Fin n) (ZMod p) :=
  dicksonBracket p (fun r : Fin n ↦ (r : ℕ))

/-- Explicit unfolding of `dicksonL`. -/
theorem dicksonL_def (p n : ℕ) :
    dicksonL p n = dicksonBracket p (fun r : Fin n ↦ (r : ℕ)) := rfl

/-- In zero variables, $L_0 = 1$. -/
@[simp] theorem dicksonL_zero_vars (p : ℕ) : dicksonL p 0 = 1 := by
  rw [dicksonL_def, dicksonBracket_def]; simp

/-- Identity $L_n = L_{n, n}$. -/
theorem dicksonL_eq_dicksonLSub_self (p n : ℕ) : dicksonL p n = dicksonLSub p n n := by
  rw [dicksonL_def, dicksonLSub_of_le p le_rfl]
  congr 1; ext r
  change (r : ℕ) = ((Fin.last n).succAbove r : ℕ)
  rw [Fin.succAbove_last, Fin.val_castSucc]

/-- Equivalence between `dicksonL p n` and `MvPolynomial.mooreDetPoly (ZMod p) n`. -/
theorem dicksonL_eq_mooreDetPoly (p : ℕ) [Fact p.Prime] (n : ℕ) :
    dicksonL p n = MvPolynomial.mooreDetPoly (ZMod p) n := by
  rw [dicksonL_def, dicksonBracket_def, MvPolynomial.mooreDetPoly_def,
    Matrix.frobeniusMooreDet_def]
  congr 1; refine Matrix.ext fun r j ↦ ?_
  simp [ZMod.card]

/-- Nonvanishing $L_n \neq 0$ in $\mathbb{F}_p[X_0, \dots, X_{n-1}]$. -/
theorem dicksonL_ne_zero (p : ℕ) [Fact p.Prime] (n : ℕ) : dicksonL p n ≠ 0 := by
  rw [dicksonL_eq_mooreDetPoly]
  exact MvPolynomial.mooreDetPoly_ne_zero (ZMod p) n

/-- Determinant semi-invariance $\sigma \cdot L_n = \det(\sigma) L_n$ for
$\sigma \in \mathrm{GL}_n(\mathbb{F}_p)$. -/
theorem generalLinearGroup_smul_dicksonL {p : ℕ} [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    σ • dicksonL p n = (Matrix.GeneralLinearGroup.det σ : ZMod p) • dicksonL p n :=
  generalLinearGroup_smul_dicksonBracket σ _

/-- Identity $L_{n, 0} = [1, \dots, n] = L_n^p$. -/
theorem dicksonL_zero (p n : ℕ) [Fact p.Prime] : dicksonLSub p n 0 = dicksonL p n ^ p := by
  rw [dicksonL_def, dicksonBracket_pow_prime, dicksonLSub_of_le p (Nat.zero_le n)]
  rfl

private noncomputable def finLastPolyEquivZMod (p m : ℕ) [Fact p.Prime] :
    MvPolynomial (Fin (m + 1)) (ZMod p) ≃ₐ[ZMod p] Polynomial (MvPolynomial (Fin m) (ZMod p)) :=
  (MvPolynomial.renameEquiv (ZMod p) finSuccEquivLast).trans
    (MvPolynomial.optionEquivLeft (ZMod p) (Fin m))

private lemma finLastPolyEquivZMod_X_castSucc (p m : ℕ) [Fact p.Prime] (j : Fin m) :
    finLastPolyEquivZMod p m (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
  simp [finLastPolyEquivZMod]

private lemma finLastPolyEquivZMod_X_last (p m : ℕ) [Fact p.Prime] :
    finLastPolyEquivZMod p m (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
  simp [finLastPolyEquivZMod]

private lemma finLastPolyEquivZMod_dicksonL_succ (p m : ℕ) [Fact p.Prime] :
    finLastPolyEquivZMod p m (dicksonL p (m + 1)) =
      Polynomial.C (dicksonL p m) *
        ∏ v : Fin m → ZMod p,
          (Polynomial.X - Polynomial.C (-∑ j : Fin m, v j • MvPolynomial.X j)) := by
  rw [dicksonL_eq_mooreDetPoly p (m + 1), dicksonL_eq_mooreDetPoly p m,
    MvPolynomial.mooreDetPoly_succ_eq m, map_mul, map_prod]
  congr 1
  · have hren : (finLastPolyEquivZMod p m).toAlgHom.comp (MvPolynomial.rename Fin.castSucc) =
        IsScalarTower.toAlgHom (ZMod p) (MvPolynomial (Fin m) (ZMod p)) _ := by
      apply MvPolynomial.algHom_ext; intro j
      simp [finLastPolyEquivZMod_X_castSucc, Polynomial.algebraMap_eq]
    exact DFunLike.congr_fun hren (MvPolynomial.mooreDetPoly (ZMod p) m)
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [map_add, finLastPolyEquivZMod_X_last, map_sum, Polynomial.C_neg, sub_neg_eq_add, map_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, finLastPolyEquivZMod_X_castSucc, Polynomial.smul_C]

private noncomputable def hyperplaneEvalAlgHom (p : ℕ) [Fact p.Prime] {m k : ℕ} (hk : k < m)
    (v : Fin k → ZMod p) :
    MvPolynomial (Fin m) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin m) (ZMod p) :=
  MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin m → MvPolynomial (Fin m) (ZMod p))
    ⟨k, hk⟩ (-∑ j : Fin k, v j • MvPolynomial.X (j.castLT (j.is_lt.trans hk))))

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) {c : ι → R} (hc : Set.InjOn c s) {f : Polynomial R}
    (hf : ∀ i ∈ s, f.eval (c i) = 0) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (c i))) ∣ f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨g, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (hf a (Finset.mem_insert_self a s))
    refine mul_dvd_mul_left _ (ih (hc.mono (Finset.subset_insert a s)) fun i hi ↦ ?_)
    have h0 := hf i (Finset.mem_insert_of_mem hi)
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero] at h0
    refine h0.resolve_left (sub_ne_zero.mpr fun heq ↦ ha ?_)
    exact hc (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) heq ▸ hi

private lemma dicksonL_dvd_of_vanish_hyperplanes (p : ℕ) [Fact p.Prime] {m : ℕ} :
    ∀ (P : MvPolynomial (Fin m) (ZMod p)),
      (∀ {k : ℕ} (hk : k < m) (v : Fin k → ZMod p), hyperplaneEvalAlgHom p hk v P = 0) →
      dicksonL p m ∣ P := by
  induction m with
  | zero => intro P _; rw [dicksonL_zero_vars]; exact one_dvd P
  | succ m ih =>
    classical
    intro P hP
    let c : (Fin m → ZMod p) → MvPolynomial (Fin m) (ZMod p) :=
      fun v ↦ -∑ j : Fin m, v j • MvPolynomial.X j
    let H : Polynomial (MvPolynomial (Fin m) (ZMod p)) :=
      ∏ v : Fin m → ZMod p, (Polynomial.X - Polynomial.C (c v))
    have hc_inj : Set.InjOn c (Finset.univ : Finset (Fin m → ZMod p)) :=
      fun v₁ _ v₂ _ hv ↦ funext fun j ↦ sub_eq_zero.mp <|
        Fintype.linearIndependent_iff.mp (MvPolynomial.linearIndependent_fin_X (F := ZMod p) m)
          (v₁ - v₂) (by
            simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
            exact sub_eq_zero.mpr (neg_inj.mp hv)) j
    have heval_zero : ∀ v : Fin m → ZMod p, (finLastPolyEquivZMod p m P).eval (c v) = 0 :=
        fun v ↦ by
      let ev_c : Polynomial (MvPolynomial (Fin m) (ZMod p)) →ₐ[ZMod p]
          MvPolynomial (Fin m) (ZMod p) := (Polynomial.aeval (c v)).restrictScalars (ZMod p)
      let proj : MvPolynomial (Fin (m + 1)) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin m) (ZMod p) :=
        MvPolynomial.aeval (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin m) (ZMod p))
          MvPolynomial.X 0)
      have hcomp : ev_c.comp (finLastPolyEquivZMod p m).toAlgHom =
          proj.comp (hyperplaneEvalAlgHom p (Nat.lt_succ_self m) v) := by
        apply MvPolynomial.algHom_ext; intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, finLastPolyEquivZMod_X_last,
            ev_c, AlgHom.coe_restrictScalars', Polynomial.aeval_X]
          have hlast : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
          rw [hlast, hyperplaneEvalAlgHom, MvPolynomial.aeval_X, Function.update_self,
            map_neg, map_sum]
          dsimp only [c]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : j.castLT (j.is_lt.trans (Nat.lt_succ_self m)) = j.castSucc := Fin.ext rfl
          rw [hj, map_smul, MvPolynomial.aeval_X, Fin.snoc_castSucc]
        · have hne : j.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := Fin.castSucc_ne_last j
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, finLastPolyEquivZMod_X_castSucc,
            ev_c, AlgHom.coe_restrictScalars', Polynomial.aeval_C, hyperplaneEvalAlgHom,
            MvPolynomial.aeval_X, Function.update_of_ne hne, proj, Fin.snoc_castSucc]
          rfl
      change (ev_c.comp (finLastPolyEquivZMod p m).toAlgHom) P = 0
      rw [hcomp, AlgHom.comp_apply, hP (Nat.lt_succ_self m) v, map_zero]
    obtain ⟨Q, hQ⟩ :=
      prod_X_sub_C_dvd_of_eval_eq_zero Finset.univ hc_inj fun v _ ↦ heval_zero v
    have hH_mon : H.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hQ_vanish : ∀ (d : ℕ) {k : ℕ} (hk : k < m) (w : Fin k → ZMod p),
        hyperplaneEvalAlgHom p hk w (Q.coeff d) = 0 := fun d {k} hk w ↦ by
      let ev_m := hyperplaneEvalAlgHom p hk w
      have hk' : k < m + 1 := Nat.lt_succ_of_lt hk
      have hmap_comp :
          (Polynomial.mapRingHom ev_m.toRingHom).comp
            (finLastPolyEquivZMod p m).toAlgHom.toRingHom =
          (finLastPolyEquivZMod p m).toAlgHom.toRingHom.comp
            (hyperplaneEvalAlgHom p hk' w).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r
          change ((finLastPolyEquivZMod p m) (MvPolynomial.C r)).map ev_m.toRingHom =
            finLastPolyEquivZMod p m (hyperplaneEvalAlgHom p hk' w (MvPolynomial.C r))
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes,
            AlgEquiv.commutes,
            IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial (Fin m) (ZMod p)) _,
            ← Polynomial.C_eq_algebraMap, Polynomial.map_C]
          exact congrArg Polynomial.C (ev_m.commutes r)
        · intro i
          refine Fin.lastCases ?_ (fun l ↦ ?_) i
          · have hne : (Fin.last m : Fin (m + 1)) ≠ ⟨k, hk'⟩ := fun hc ↦
              hk.ne (congrArg Fin.val hc).symm
            change (finLastPolyEquivZMod p m (MvPolynomial.X (Fin.last m))).map ev_m.toRingHom =
              finLastPolyEquivZMod p m (hyperplaneEvalAlgHom p hk' w (MvPolynomial.X (Fin.last m)))
            rw [finLastPolyEquivZMod_X_last, Polynomial.map_X, hyperplaneEvalAlgHom,
              MvPolynomial.aeval_X, Function.update_of_ne hne, finLastPolyEquivZMod_X_last]
          · change (finLastPolyEquivZMod p m (MvPolynomial.X l.castSucc)).map ev_m.toRingHom =
              finLastPolyEquivZMod p m (hyperplaneEvalAlgHom p hk' w (MvPolynomial.X l.castSucc))
            rw [finLastPolyEquivZMod_X_castSucc, Polynomial.map_C]
            by_cases hlk : l = ⟨k, hk⟩
            · subst hlk
              have hlk' : (⟨k, hk⟩ : Fin m).castSucc = ⟨k, hk'⟩ := rfl
              rw [hlk']
              change Polynomial.C (ev_m (MvPolynomial.X ⟨k, hk⟩)) =
                finLastPolyEquivZMod p m (hyperplaneEvalAlgHom p hk' w (MvPolynomial.X ⟨k, hk'⟩))
              dsimp only [ev_m, hyperplaneEvalAlgHom]
              rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Function.update_self,
                Function.update_self, map_neg, map_sum, map_neg, map_sum]
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj : j.castLT (j.is_lt.trans hk') = (j.castLT (j.is_lt.trans hk)).castSucc :=
                Fin.ext rfl
              rw [hj, ← Polynomial.smul_C, map_smul, finLastPolyEquivZMod_X_castSucc]
            · have hne' : l.castSucc ≠ ⟨k, hk'⟩ := fun hc ↦
                hlk (Fin.ext (by simpa using congrArg Fin.val hc))
              change Polynomial.C (ev_m (MvPolynomial.X l)) =
                finLastPolyEquivZMod p m (hyperplaneEvalAlgHom p hk' w (MvPolynomial.X l.castSucc))
              dsimp only [ev_m, hyperplaneEvalAlgHom]
              rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Function.update_of_ne hlk,
                Function.update_of_ne hne', finLastPolyEquivZMod_X_castSucc]
      have hmap_P : (finLastPolyEquivZMod p m P).map ev_m.toRingHom = 0 := by
        have happ := DFunLike.congr_fun hmap_comp P
        change (finLastPolyEquivZMod p m P).map ev_m.toRingHom =
          finLastPolyEquivZMod p m (hyperplaneEvalAlgHom p hk' w P) at happ
        rw [happ, hP hk' w, map_zero]
      rw [hQ, Polynomial.map_mul, mul_eq_zero] at hmap_P
      have hQ_map_zero : Q.map ev_m.toRingHom = 0 :=
        hmap_P.resolve_left (hH_mon.map ev_m.toRingHom).ne_zero
      simpa using congrArg (fun f : Polynomial _ ↦ f.coeff d) hQ_map_zero
    have hC_dvd : Polynomial.C (dicksonL p m) ∣ Q :=
      (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun d ↦ ih (Q.coeff d) (hQ_vanish d)
    have hprod_dvd : Polynomial.C (dicksonL p m) * H ∣ finLastPolyEquivZMod p m P := by
      rw [hQ, mul_comm H Q]; exact mul_dvd_mul_right hC_dvd H
    rw [← finLastPolyEquivZMod_dicksonL_succ p m] at hprod_dvd
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd (finLastPolyEquivZMod p m).symm hprod_dvd

/-- Every bracket determinant $[e_0, \dots, e_{n-1}]$ is divisible by the Moore determinant
$L_n$. -/
theorem dicksonL_dvd_dicksonBracket (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) :
    dicksonL p n ∣ dicksonBracket p e := by
  classical
  refine dicksonL_dvd_of_vanish_hyperplanes p (dicksonBracket p e) fun {k} hk v ↦ ?_
  rw [dicksonBracket_def, algHom_map_det]
  let kFin : Fin n := ⟨k, hk⟩
  let M := (dicksonMatrix p e).map (hyperplaneEvalAlgHom p hk v)
  refine Matrix.det_eq_zero_of_not_linearIndependent_cols
    (Fintype.not_linearIndependent_iff.mpr ?_)
  let g : Fin n → MvPolynomial (Fin n) (ZMod p) := fun l ↦
    if h : (l : ℕ) < k then algebraMap (ZMod p) _ (v ⟨l, h⟩)
    else if l = kFin then 1 else 0
  have hgk : g kFin = 1 := by simp [g, kFin]
  refine ⟨g, funext fun r ↦ ?_, ⟨kFin, by rw [hgk]; exact one_ne_zero⟩⟩
  rw [Pi.zero_apply, Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
  have hterm_k : (g kFin • M.col kFin) r =
      (-∑ j : Fin k, v j • MvPolynomial.X (j.castLT (j.is_lt.trans hk))) ^ (p ^ e r) := by
    simp [g, kFin, M, hyperplaneEvalAlgHom]
  have hsum_rest : (∑ l ∈ (Finset.univ : Finset (Fin n)).erase kFin, (g l • M.col l) r) =
      ∑ j : Fin k, v j • (MvPolynomial.X (j.castLT (j.is_lt.trans hk)) ^ (p ^ e r)) := by
    have hsub : ∑ l ∈ (Finset.univ : Finset (Fin n)).erase kFin, (g l • M.col l) r =
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ (l : ℕ) < k),
          (g l • M.col l) r := by
      refine (Finset.sum_subset (fun l hl ↦ ?_) (fun l hl hnot ↦ ?_)).symm
      · rw [Finset.mem_filter] at hl
        exact Finset.mem_erase.mpr ⟨fun h ↦ hl.2.ne (congrArg Fin.val h), Finset.mem_univ l⟩
      · rw [Finset.mem_filter, not_and] at hnot
        rw [Finset.mem_erase] at hl
        simp [g, hnot (Finset.mem_univ l), hl.1]
    rw [hsub]
    refine Finset.sum_bij (fun l hl ↦ ⟨(l : ℕ), (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun j _ ↦ ⟨j.castLT (j.is_lt.trans hk),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.is_lt⟩, rfl⟩)
      (fun l hl ↦ ?_)
    have hlt : (l : ℕ) < k := (Finset.mem_filter.mp hl).2
    have hne : l ≠ kFin := fun h ↦ hlt.ne (congrArg Fin.val h)
    simp [g, hlt, M, hyperplaneEvalAlgHom, hne, kFin, Algebra.smul_def]
  rw [hterm_k, hsum_rest, ← frobenius_pow_apply_zmod p (e r), map_neg, map_sum]
  have hsum_frob : (∑ x : Fin k,
      (FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin n) (ZMod p)) ^ e r)
      (v x • MvPolynomial.X (x.castLT (x.is_lt.trans hk)))) =
      ∑ j : Fin k, v j • (MvPolynomial.X (j.castLT (j.is_lt.trans hk)) ^ (p ^ e r)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, frobenius_pow_apply_zmod]
  rw [hsum_frob, neg_add_cancel]

/-- The $\mathrm{GL}_n(\mathbb{F}_p)$-invariant quotient $[e_0, \dots, e_{n-1}] / L_n$ in
$\mathbb{F}_p[X_0, \dots, X_{n-1}]$. -/
noncomputable def dicksonQuot (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) :
    MvPolynomial (Fin n) (ZMod p) :=
  (dicksonL_dvd_dicksonBracket p e).choose

/-- Explicit unfolding of `dicksonQuot`. -/
theorem dicksonQuot_def (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) :
    dicksonQuot p e = (dicksonL_dvd_dicksonBracket p e).choose := rfl

/-- Left multiplication of `dicksonQuot p e` by `dicksonL p n` recovers `dicksonBracket p e`. -/
@[simp, grind =] theorem dicksonL_mul_dicksonQuot (p : ℕ) [Fact p.Prime] {n : ℕ}
    (e : Fin n → ℕ) : dicksonL p n * dicksonQuot p e = dicksonBracket p e :=
  (dicksonL_dvd_dicksonBracket p e).choose_spec.symm

/-- Right multiplication of `dicksonQuot p e` by `dicksonL p n` recovers `dicksonBracket p e`. -/
@[simp, grind =] theorem dicksonQuot_mul_dicksonL (p : ℕ) [Fact p.Prime] {n : ℕ}
    (e : Fin n → ℕ) : dicksonQuot p e * dicksonL p n = dicksonBracket p e := by
  rw [mul_comm, dicksonL_mul_dicksonQuot]

/-- Unique characterization `q = dicksonQuot p e ↔ q * dicksonL p n = dicksonBracket p e`. -/
theorem eq_dicksonQuot_iff {p : ℕ} [Fact p.Prime] {n : ℕ} {e : Fin n → ℕ}
    {q : MvPolynomial (Fin n) (ZMod p)} :
    q = dicksonQuot p e ↔ q * dicksonL p n = dicksonBracket p e := by
  rw [← dicksonQuot_mul_dicksonL p e, mul_left_inj' (dicksonL_ne_zero p n)]

/-- Unique characterization `dicksonQuot p e = q ↔ dicksonBracket p e = q * dicksonL p n`. -/
theorem dicksonQuot_eq_iff {p : ℕ} [Fact p.Prime] {n : ℕ} {e : Fin n → ℕ}
    {q : MvPolynomial (Fin n) (ZMod p)} :
    dicksonQuot p e = q ↔ dicksonBracket p e = q * dicksonL p n := by
  rw [eq_comm, eq_dicksonQuot_iff, eq_comm]

/-- `dicksonQuot` vanishes whenever two distinct indices carry equal exponents. -/
theorem dicksonQuot_eq_zero_of_eq {p : ℕ} [Fact p.Prime] {n : ℕ} {e : Fin n → ℕ}
    {i j : Fin n} (hij : i ≠ j) (he : e i = e j) : dicksonQuot p e = 0 := by
  rw [dicksonQuot_eq_iff, zero_mul]
  exact dicksonBracket_eq_zero_of_eq hij he

/-- Permuting the exponent tuple scales `dicksonQuot` by the sign of the permutation. -/
theorem dicksonQuot_comp_equiv (p : ℕ) [Fact p.Prime] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ℕ) : dicksonQuot p (e ∘ σ) = Equiv.Perm.sign σ • dicksonQuot p e := by
  rw [dicksonQuot_eq_iff, dicksonBracket_comp_equiv, Units.smul_def, Units.smul_def,
    zsmul_eq_mul, zsmul_eq_mul, mul_assoc, dicksonQuot_mul_dicksonL]

/-- The quotient $[0, 1, \dots, n - 1] / L_n$ equals $1$. -/
@[simp] theorem dicksonQuot_id (p : ℕ) [Fact p.Prime] (n : ℕ) :
    dicksonQuot p (fun r : Fin n ↦ (r : ℕ)) = 1 := by
  rw [dicksonQuot_eq_iff, one_mul, ← dicksonL_def]

/-- Raising `dicksonQuot` to the $p$-th power equals dividing the shifted bracket by $L_n^p$. -/
theorem dicksonQuot_pow_prime_mul_dicksonL_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) :
    dicksonQuot p e ^ p * dicksonL p n ^ p = dicksonBracket p (fun r ↦ e r + 1) := by
  rw [← mul_pow, dicksonQuot_mul_dicksonL, dicksonBracket_pow_prime]

/-- Every quotient $[e_0, \dots, e_{n-1}] / L_n$ is invariant under $\mathrm{GL}_n(\mathbb{F}_p)$.
-/
theorem generalLinearGroup_smul_dicksonQuot {p : ℕ} [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (e : Fin n → ℕ) :
    σ • dicksonQuot p e = dicksonQuot p e := by
  apply mul_right_cancel₀ (dicksonL_ne_zero p n)
  have hsmul : σ • (dicksonQuot p e * dicksonL p n) =
      (Matrix.GeneralLinearGroup.det σ : ZMod p) • (dicksonQuot p e * dicksonL p n) := by
    rw [dicksonQuot_mul_dicksonL, generalLinearGroup_smul_dicksonBracket]
  rw [smul_mul', generalLinearGroup_smul_dicksonL, mul_smul_comm] at hsmul
  exact (Ne.isUnit (Units.ne_zero (Matrix.GeneralLinearGroup.det σ))).smul_left_cancel.mp hsmul

/-- Membership of `dicksonQuot p e` in the $\mathrm{GL}_n(\mathbb{F}_p)$-invariant subalgebra. -/
theorem dicksonQuot_mem_generalLinear_fixedPoints (p : ℕ) [Fact p.Prime] {n : ℕ}
    (e : Fin n → ℕ) :
    dicksonQuot p e ∈
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  fun σ ↦ generalLinearGroup_smul_dicksonQuot σ e

end DivisibilityAndQuotient

/-! ### 3. Dickson Invariants $Q_{n, s}$ and Dickson's Modular Invariant Theorem -/

section DicksonInvariants

/-- The Dickson invariant $Q_{n, s} = L_{n, s} / L_n$ for $0 \le s < n$, extended by zero for
$s < 0$ and $s \ge n$. -/
noncomputable def dicksonQ (p n : ℕ) [Fact p.Prime] (s : ℤ) :
    MvPolynomial (Fin n) (ZMod p) :=
  if h : 0 ≤ s ∧ s < (n : ℤ) then
    dicksonQuot p (fun r : Fin n ↦ ((⟨s.toNat, by omega⟩ : Fin (n + 1)).succAbove r : ℕ))
  else 0

/-- Explicit unfolding of `dicksonQ`. -/
theorem dicksonQ_def (p n : ℕ) [Fact p.Prime] (s : ℤ) :
    dicksonQ p n s =
      if h : 0 ≤ s ∧ s < (n : ℤ) then
        dicksonQuot p (fun r : Fin n ↦ ((⟨s.toNat, by omega⟩ : Fin (n + 1)).succAbove r : ℕ))
      else 0 := rfl

/-- Convention $Q_{n, s} = 0$ for $s < 0$. -/
@[simp, grind =] theorem dicksonQ_of_neg (p n : ℕ) [Fact p.Prime] {s : ℤ} (hs : s < 0) :
    dicksonQ p n s = 0 := by
  rw [dicksonQ_def, dite_eq_right]; omega

/-- Convention $Q_{n, s} = 0$ for $s \ge n$. -/
@[simp, grind =] theorem dicksonQ_of_ge (p n : ℕ) [Fact p.Prime] {s : ℤ} (hs : (n : ℤ) ≤ s) :
    dicksonQ p n s = 0 := by
  rw [dicksonQ_def, dite_eq_right]; omega

/-- Expression for $Q_{n, s}$ as an invariant quotient when $0 \le s < n$. -/
theorem dicksonQ_natCast_of_lt (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n) :
    dicksonQ p n (s : ℤ) =
      dicksonQuot p
        (fun r : Fin n ↦ ((⟨s, Nat.lt_succ_of_lt hs⟩ : Fin (n + 1)).succAbove r : ℕ)) := by
  have hb : 0 ≤ (s : ℤ) ∧ (s : ℤ) < (n : ℤ) := ⟨Int.natCast_nonneg s, Int.ofNat_lt.mpr hs⟩
  rw [dicksonQ_def, dite_eq_left hb]
  congr 1

/-- Defining quotient relation $Q_{n, s} L_n = L_{n, s}$ for $0 \le s < n$. -/
theorem dicksonQ_natCast_mul_dicksonL (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n) :
    dicksonQ p n (s : ℤ) * dicksonL p n = dicksonLSub p n s := by
  rw [dicksonQ_natCast_of_lt p hs, dicksonQuot_mul_dicksonL, dicksonLSub_of_le p hs.le]

/-- Identity $Q_{n, 0} = L_n^{p - 1}$ for $n > 0$. -/
theorem dicksonQ_zero (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    dicksonQ p n 0 = dicksonL p n ^ (p - 1) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  apply mul_right_cancel₀ (dicksonL_ne_zero p n)
  have h0 : dicksonQ p n ((0 : ℕ) : ℤ) * dicksonL p n = dicksonLSub p n 0 :=
    dicksonQ_natCast_mul_dicksonL p hn
  simpa only [Nat.cast_zero, dicksonL_zero p n, ← pow_succ, Nat.sub_add_cancel hp] using h0

/-- Equivalence between the determinant-quotient definition `dicksonQ p n (s : ℤ)` and the
subspace-polynomial coefficient `MvPolynomial.dicksonInvariant (ZMod p) n s`. -/
theorem dicksonQ_eq_dicksonInvariant (p : ℕ) [Fact p.Prime] {n : ℕ} (s : Fin n) :
    dicksonQ p n (s : ℤ) = MvPolynomial.dicksonInvariant (ZMod p) n s := by
  classical
  let Φ := finLastPolyEquivZMod p n
  have hprod : Φ (dicksonL p (n + 1)) =
      Polynomial.C (dicksonL p n) * MvPolynomial.dicksonSubspacePoly (ZMod p) n := by
    rw [finLastPolyEquivZMod_dicksonL_succ, MvPolynomial.dicksonSubspacePoly_def]
    congr 1
    refine Fintype.prod_equiv (Equiv.neg (Fin n → ZMod p)) _ _ fun v ↦ ?_
    simp [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  have hlap : Φ (dicksonL p (n + 1)) =
      ∑ i : Fin (n + 1),
        Polynomial.C ((-1) ^ ((i : ℕ) + n) * dicksonLSub p n (i : ℕ)) *
          Polynomial.X ^ (p ^ (i : ℕ)) := by
    rw [dicksonL_def, dicksonBracket_def, Matrix.det_succ_column _ (Fin.last n), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, dicksonMatrix_apply, map_pow, map_pow, finLastPolyEquivZMod_X_last]
    have hsign : Φ (-1) ^ (i + Fin.last n : ℕ) =
        Polynomial.C ((-1 : MvPolynomial (Fin n) (ZMod p)) ^ ((i : ℕ) + n)) := by
      simp [Fin.val_last]
    have hminor : Φ (((dicksonMatrix p (fun r : Fin (n + 1) ↦ (r : ℕ))).submatrix
          i.succAbove (Fin.last n).succAbove).det) =
        Polynomial.C (dicksonLSub p n (i : ℕ)) := by
      rw [dicksonLSub_of_le p (Fin.is_le i), dicksonBracket_def]
      refine (RingHom.map_det Φ.toRingEquiv.toRingHom _).trans
        ((congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)).trans
          (RingHom.map_det (Polynomial.C : MvPolynomial (Fin n) (ZMod p) →+* _) _).symm)
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        dicksonMatrix_apply, Fin.succAbove_last]
      change Φ (MvPolynomial.X c.castSucc ^ (p ^ (i.succAbove r : ℕ))) =
        Polynomial.C (MvPolynomial.X c ^ (p ^ ((⟨(i : ℕ), _⟩ : Fin (n + 1)).succAbove r : ℕ)))
      have hi_eq : (⟨(i : ℕ), Nat.lt_succ_of_le (Fin.is_le i)⟩ : Fin (n + 1)) = i := rfl
      rw [hi_eq, map_pow, finLastPolyEquivZMod_X_castSucc, Polynomial.C_pow]
    rw [hsign, hminor, Polynomial.C_mul]; ring
  have hcoeff := congrArg (fun f : Polynomial _ ↦ f.coeff (p ^ (s : ℕ))) (hlap.symm.trans hprod)
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single s.castSucc] at hcoeff
  · simp only [Fin.val_castSucc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
      mul_one] at hcoeff
    have hmul := congrArg (((-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n - (s : ℕ))) * ·) hcoeff
    have hsign_one : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n - (s : ℕ)) *
        ((-1) ^ ((s : ℕ) + n) * dicksonLSub p n (s : ℕ)) = dicksonLSub p n (s : ℕ) := by
      rw [← mul_assoc, ← pow_add, show n - (s : ℕ) + ((s : ℕ) + n) = 2 * n by omega,
        pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hsign_one, ← dicksonQ_natCast_mul_dicksonL p s.is_lt, mul_comm (dicksonQ p n _)] at hmul
    rw [MvPolynomial.dicksonInvariant_def, ZMod.card]
    refine mul_left_cancel₀ (dicksonL_ne_zero p n) (hmul.trans ?_)
    ring
  · intro i _ hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
    intro heq
    exact hne (Fin.ext ((Nat.pow_right_injective (Fact.out : p.Prime).one_lt) heq.symm))
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))

/-- Every `dicksonQ p n s` is fixed by $\mathrm{GL}_n(\mathbb{F}_p)$. -/
theorem generalLinearGroup_smul_dicksonQ {p : ℕ} [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (s : ℤ) :
    σ • dicksonQ p n s = dicksonQ p n s := by
  rw [dicksonQ_def]; split_ifs
  · exact generalLinearGroup_smul_dicksonQuot σ _
  · exact smul_zero σ

/-- Membership of `dicksonQ p n s` in the $\mathrm{GL}_n(\mathbb{F}_p)$-invariant subalgebra. -/
theorem dicksonQ_mem_generalLinear_fixedPoints (p n : ℕ) [Fact p.Prime] (s : ℤ) :
    dicksonQ p n s ∈
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  fun σ ↦ generalLinearGroup_smul_dicksonQ σ s

/-- **Dickson's modular invariant theorem** in terms of $Q_{n, 0}, \dots, Q_{n, n - 1}$:
$\mathbb{F}_p[X_0, \dots, X_{n-1}]^{\mathrm{GL}_n(\mathbb{F}_p)} =
\mathbb{F}_p[Q_{n, 0}, \dots, Q_{n, n-1}]$. -/
theorem generalLinear_fixedPoints_eq_adjoin_dicksonQ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) =
      Algebra.adjoin (ZMod p) (Set.range fun s : Fin n ↦ dicksonQ p n (s : ℤ)) := by
  simp_rw [dicksonQ_eq_dicksonInvariant]
  exact MvPolynomial.generalLinear_fixedPoints_eq_adjoin_dicksonInvariant (ZMod p) n

/-- Algebraic independence of the Dickson invariants $Q_{n, 0}, \dots, Q_{n, n - 1}$ over
$\mathbb{F}_p$. -/
theorem algebraicIndependent_dicksonQ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    AlgebraicIndependent (ZMod p) (fun s : Fin n ↦ dicksonQ p n (s : ℤ)) := by
  simp_rw [dicksonQ_eq_dicksonInvariant]
  exact MvPolynomial.algebraicIndependent_dicksonInvariant (ZMod p) n

/-- Polynomial $\mathbb{F}_p$-algebra isomorphism from $\mathbb{F}_p[Y_0, \dots, Y_{n-1}]$ onto
$\mathbb{F}_p[X_0, \dots, X_{n-1}]^{\mathrm{GL}_n(\mathbb{F}_p)}$ sending $Y_s \mapsto Q_{n, s}$.
-/
noncomputable def dicksonInvariantAlgEquiv (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MvPolynomial (Fin n) (ZMod p) ≃ₐ[ZMod p]
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  AlgEquiv.ofBijective
    ((MvPolynomial.aeval (fun s : Fin n ↦ dicksonQ p n (s : ℤ))).codRestrict
      (FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)))
      fun P ↦ by
        rw [generalLinear_fixedPoints_eq_adjoin_dicksonQ, ← MvPolynomial.aeval_range]
        exact ⟨P, rfl⟩)
    ⟨fun _ _ h ↦
      algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_dicksonQ p n)
        (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
      rw [generalLinear_fixedPoints_eq_adjoin_dicksonQ, ← MvPolynomial.aeval_range] at hy
      obtain ⟨P, rfl⟩ := hy; exact ⟨P, rfl⟩⟩

/-- Explicit unfolding of `dicksonInvariantAlgEquiv`. -/
theorem dicksonInvariantAlgEquiv_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (dicksonInvariantAlgEquiv p n : MvPolynomial (Fin n) (ZMod p) →
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) =
      fun P ↦ ⟨MvPolynomial.aeval (fun s : Fin n ↦ dicksonQ p n (s : ℤ)) P, by
        rw [generalLinear_fixedPoints_eq_adjoin_dicksonQ, ← MvPolynomial.aeval_range]
        exact ⟨P, rfl⟩⟩ := rfl

/-- Underlying polynomial of `dicksonInvariantAlgEquiv p n P`. -/
@[simp, grind =] theorem coe_dicksonInvariantAlgEquiv_apply (p : ℕ) [Fact p.Prime] (n : ℕ)
    (P : MvPolynomial (Fin n) (ZMod p)) :
    (dicksonInvariantAlgEquiv p n P : MvPolynomial (Fin n) (ZMod p)) =
      MvPolynomial.aeval (fun s : Fin n ↦ dicksonQ p n (s : ℤ)) P := rfl

/-- `dicksonInvariantAlgEquiv p n` sends `X s` to `dicksonQ p n (s : ℤ)`. -/
@[simp, grind =] theorem dicksonInvariantAlgEquiv_X (p : ℕ) [Fact p.Prime] (n : ℕ) (s : Fin n) :
    dicksonInvariantAlgEquiv p n (MvPolynomial.X s) =
      ⟨dicksonQ p n (s : ℤ), dicksonQ_mem_generalLinear_fixedPoints p n (s : ℤ)⟩ := by
  ext; simp

end DicksonInvariants

/-! ### 4. Sum's Linear Recurrence for Bracket Determinants -/

section BracketRecurrence

private lemma neg_neg_one_pow_sub_eq {R : Type*} [CommRing R] {n s : ℕ} (hs : s < n) :
    -((-1 : R) ^ (n - s)) = (-1 : R) ^ (n + s - 1) := by
  have h1 : n - s = (n - 1 - s) + 1 := by omega
  have h2 : n + s - 1 = (n - 1 - s) + 2 * s := by omega
  rw [h1, h2, pow_succ, mul_neg_one, neg_neg, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Fundamental root relation expressing $X_j^{p^n}$ as a linear combination of $X_j^{p^s}$
($0 \le s < n$) with coefficients $(-1)^{n + s - 1} Q_{n, s}$. -/
theorem X_pow_prime_pow_eq_sum_dicksonQ (p : ℕ) [Fact p.Prime] {n : ℕ} (j : Fin n) :
    (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ n) =
      ∑ s ∈ Finset.range n,
        (-1) ^ (n + s - 1) * MvPolynomial.X j ^ (p ^ s) * dicksonQ p n (s : ℤ) := by
  classical
  have heval0 : (MvPolynomial.dicksonSubspacePoly (ZMod p) n).eval (MvPolynomial.X j) = 0 := by
    rw [MvPolynomial.dicksonSubspacePoly_def, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (Pi.single j (1 : ZMod p))) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.sum_eq_single j]
    · simp
    · intro l _ hne; simp [Pi.single_eq_of_ne hne]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  rw [MvPolynomial.dicksonSubspacePoly_eq_X_pow_add_sum, ZMod.card,
    ← Polynomial.coe_evalRingHom, map_add, map_pow, map_sum, Polynomial.coe_evalRingHom,
    Polynomial.eval_X] at heval0
  have heq : (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ n) =
      -∑ s : Fin n,
        ((-1) ^ (n - (s : ℕ)) * MvPolynomial.dicksonInvariant (ZMod p) n s) *
          MvPolynomial.X j ^ (p ^ (s : ℕ)) := by
    refine eq_neg_of_add_eq_zero_left (heval0.symm ▸ ?_)
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp
  rw [heq, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range
    (fun s ↦ (-1) ^ (n + s - 1) * MvPolynomial.X j ^ (p ^ s) * dicksonQ p n (s : ℤ)) n]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← dicksonQ_eq_dicksonInvariant, ← neg_mul, ← neg_mul, neg_neg_one_pow_sub_eq s.is_lt]
  ring

private lemma X_pow_prime_pow_add_eq_sum_dicksonQ (p : ℕ) [Fact p.Prime] {n : ℕ} (j : Fin n)
    (d : ℕ) :
    (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ (d + n)) =
      ∑ s ∈ Finset.range n,
        ((-1) ^ (n + s - 1) * dicksonQ p n (s : ℤ) ^ (p ^ d)) *
          MvPolynomial.X j ^ (p ^ (d + s)) := by
  have h := congrArg
    (FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin n) (ZMod p)) ^ d)
    (X_pow_prime_pow_eq_sum_dicksonQ p j)
  rw [frobenius_pow_apply_zmod, ← pow_mul, ← pow_add, add_comm n d, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [map_mul, map_mul, map_pow, map_neg, map_one, frobenius_pow_apply_zmod,
    frobenius_pow_apply_zmod, ← pow_mul, ← pow_add, add_comm s d]
  ring

private lemma det_updateRow_finset_sum {R α : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (r : Fin n) (s : Finset α) (g : α → Fin n → R) :
    (M.updateRow r (∑ a ∈ s, g a)).det = ∑ a ∈ s, (M.updateRow r (g a)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero r fun _ ↦ by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Finset.sum_insert ha, ih]

/-- Row-generalized form of Sum's bracket recurrence: incrementing the $r$-th exponent $e_r$ by
$n$ expands $[e_0, \dots, e_r + n, \dots, e_{n-1}]$ as a linear combination over $0 \le s < n$. -/
theorem dicksonBracket_update_add (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) (r : Fin n) :
    dicksonBracket p (Function.update e r (e r + n)) =
      ∑ s ∈ Finset.range n,
        (-1) ^ (n + s - 1) * dicksonBracket p (Function.update e r (e r + s)) *
          dicksonQ p n (s : ℤ) ^ (p ^ e r) := by
  classical
  have hmat : dicksonMatrix p (Function.update e r (e r + n)) =
      (dicksonMatrix p e).updateRow r
        (∑ s ∈ Finset.range n,
          ((-1) ^ (n + s - 1) * dicksonQ p n (s : ℤ) ^ (p ^ e r)) •
            fun j : Fin n ↦ MvPolynomial.X j ^ (p ^ (e r + s))) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hir : i = r
    · subst hir
      simp only [dicksonMatrix_apply, Function.update_self, Matrix.updateRow_self,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact X_pow_prime_pow_add_eq_sum_dicksonQ p j (e i)
    · simp [hir]
  rw [dicksonBracket_def, hmat, det_updateRow_finset_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.det_updateRow_smul]
  have hrow : (dicksonMatrix p e).updateRow r
      (fun j : Fin n ↦ MvPolynomial.X j ^ (p ^ (e r + s))) =
      dicksonMatrix p (Function.update e r (e r + s)) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hir : i = r <;> simp [hir]
  rw [hrow, ← dicksonBracket_def]; ring

/-- Sum's bracket recurrence in `Fin.snoc` form (`n = m + 1`). -/
theorem dicksonBracket_snoc_add_succ (p : ℕ) [Fact p.Prime] {m : ℕ} (eInit : Fin m → ℕ)
    (eLast : ℕ) :
    dicksonBracket p (Fin.snoc eInit (eLast + (m + 1))) =
      ∑ s ∈ Finset.range (m + 1),
        (-1) ^ (m + 1 + s - 1) * dicksonBracket p (Fin.snoc eInit (eLast + s)) *
          dicksonQ p (m + 1) (s : ℤ) ^ (p ^ eLast) := by
  have hsnoc : ∀ d : ℕ, Fin.snoc (α := fun _ ↦ ℕ) eInit (eLast + d) =
      Function.update (Fin.snoc (α := fun _ ↦ ℕ) eInit eLast) (Fin.last m)
        (Fin.snoc (α := fun _ ↦ ℕ) eInit eLast (Fin.last m) + d) := fun d ↦
    funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp [Fin.castSucc_ne_last j]) i
  rw [hsnoc (m + 1), dicksonBracket_update_add]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← hsnoc s, Fin.snoc_last]

/-- **Sum's bracket recurrence**: for $n \ge 1$ and any exponent tuple
$e : \mathrm{Fin}\,n \to \mathbb{N}$,
$$[e_0, \dots, e_{n-2}, e_{n-1} + n] =
\sum_{s=0}^{n-1} (-1)^{n + s - 1} [e_0, \dots, e_{n-2}, e_{n-1} + s] Q_{n, s}^{p^{e_{n-1}}}.$$ -/
theorem dicksonBracket_update_last_add (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n → ℕ) :
    dicksonBracket p (Function.update e ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      (e ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + n)) =
      ∑ s ∈ Finset.range n,
        (-1) ^ (n + s - 1) *
          dicksonBracket p (Function.update e ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            (e ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + s)) *
          dicksonQ p n (s : ℤ) ^ (p ^ e ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :=
  dicksonBracket_update_add p e ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Invariant-quotient form of `dicksonBracket_update_add` after dividing by $L_n$. -/
theorem dicksonQuot_update_add (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) (r : Fin n) :
    dicksonQuot p (Function.update e r (e r + n)) =
      ∑ s ∈ Finset.range n,
        (-1) ^ (n + s - 1) * dicksonQuot p (Function.update e r (e r + s)) *
          dicksonQ p n (s : ℤ) ^ (p ^ e r) := by
  rw [dicksonQuot_eq_iff, dicksonBracket_update_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← dicksonQuot_mul_dicksonL p (Function.update e r (e r + s))]; ring

/-- Invariant-quotient form of Sum's recurrence in `Fin.snoc` notation (`n = m + 1`). -/
theorem dicksonQuot_snoc_add_succ (p : ℕ) [Fact p.Prime] {m : ℕ} (eInit : Fin m → ℕ)
    (eLast : ℕ) :
    dicksonQuot p (Fin.snoc eInit (eLast + (m + 1))) =
      ∑ s ∈ Finset.range (m + 1),
        (-1) ^ (m + 1 + s - 1) * dicksonQuot p (Fin.snoc eInit (eLast + s)) *
          dicksonQ p (m + 1) (s : ℤ) ^ (p ^ eLast) := by
  rw [dicksonQuot_eq_iff, dicksonBracket_snoc_add_succ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← dicksonQuot_mul_dicksonL p (Fin.snoc eInit (eLast + s))]; ring

end BracketRecurrence

/-! ### 5. Auxiliary Invariants $P_{n, i, s}$ and $R_{n, i}$ and Explicit Evaluations -/

section AuxiliaryInvariants

/-- The exponent sequence $(0, 1, \dots, \hat{t}, \dots, n - 1, k)$ on `Fin n` for $0 \le t < n$,
placing $k$ in the last position $n - 1$ and skipping $t$ on the first $n - 1$ positions. -/
def omitAppendSeq (n t k : ℕ) (r : Fin n) : ℕ :=
  if (r : ℕ) = n - 1 then k else if (r : ℕ) < t then (r : ℕ) else (r : ℕ) + 1

/-- Explicit unfolding of `omitAppendSeq`. -/
theorem omitAppendSeq_def (n t k : ℕ) (r : Fin n) :
    omitAppendSeq n t k r =
      if (r : ℕ) = n - 1 then k else if (r : ℕ) < t then (r : ℕ) else (r : ℕ) + 1 := rfl

private lemma update_last_omitAppendSeq {n : ℕ} (hn : 1 ≤ n) (t k k' : ℕ) :
    Function.update (omitAppendSeq n t k) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ k' =
      omitAppendSeq n t k' := by
  ext r; by_cases hr : (r : ℕ) = n - 1
  · have hreq : r = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hr
    simp [hreq, omitAppendSeq]
  · have hrne : r ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := fun h ↦ hr (congrArg Fin.val h)
    simp [hrne, hr, omitAppendSeq]

/-- At $k = n$ with $t < n$, `omitAppendSeq n t n` coincides with the $t$-omitted sequence for
$L_{n, t}$. -/
theorem dicksonBracket_omitAppendSeq_last (p : ℕ) {n t : ℕ} (ht : t < n) :
    dicksonBracket p (omitAppendSeq n t n) = dicksonLSub p n t := by
  rw [dicksonLSub_of_le p ht.le]
  congr 1; ext r
  rw [omitAppendSeq_def]
  have hr_le : (r : ℕ) ≤ n - 1 := by omega
  by_cases hrt : (r : ℕ) < t
  · have hr_ne : (r : ℕ) ≠ n - 1 := by omega
    have hlt : r.castSucc < (⟨t, Nat.lt_succ_of_le ht.le⟩ : Fin (n + 1)) := hrt
    rw [ite_eq_right hr_ne, ite_eq_left hrt, Fin.succAbove_of_castSucc_lt _ _ hlt,
      Fin.val_castSucc]
  · have hge : (⟨t, Nat.lt_succ_of_le ht.le⟩ : Fin (n + 1)) ≤ r.castSucc := not_lt.mp hrt
    rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.val_succ]
    split_ifs with hrn
    · omega
    · rfl

/-- Quotient evaluation $[0, \dots, \hat{t}, \dots, n - 1, n] / L_n = Q_{n, t}$ for $t < n$. -/
theorem dicksonQuot_omitAppendSeq_last (p : ℕ) [Fact p.Prime] {n t : ℕ} (ht : t < n) :
    dicksonQuot p (omitAppendSeq n t n) = dicksonQ p n (t : ℤ) := by
  rw [dicksonQuot_eq_iff, dicksonBracket_omitAppendSeq_last p ht,
    ← dicksonQ_natCast_mul_dicksonL p ht]

/-- At $k = t < n$, $[0, \dots, \hat{t}, \dots, n - 1, t] = (-1)^{n - 1 - t} L_n$. -/
theorem dicksonBracket_omitAppendSeq_self (p : ℕ) {n t : ℕ} (ht : t < n) :
    dicksonBracket p (omitAppendSeq n t t) = (-1) ^ (n - 1 - t) * dicksonL p n := by
  have hn : 0 < n := Nat.zero_lt_of_lt ht
  let _ : NeZero n := .of_pos hn
  let m : Fin n := ⟨n - 1 - t, by omega⟩
  let σ : Equiv.Perm (Fin n) := Fin.revPerm * m.cycleRange.symm * Fin.revPerm
  have hrev : ∀ x : Fin n, (Fin.revPerm x : ℕ) = n - 1 - (x : ℕ) := fun x ↦ by
    change (x.rev : ℕ) = _; have := Fin.val_rev x; omega
  have hrev_inv : ∀ x : Fin n, Fin.revPerm (Fin.revPerm x) = x := Fin.rev_rev
  have hcomp : omitAppendSeq n t t = (fun r : Fin n ↦ (r : ℕ)) ∘ σ := by
    ext r
    change omitAppendSeq n t t r = ((Fin.revPerm (m.cycleRange.symm (Fin.revPerm r))) : ℕ)
    rw [omitAppendSeq_def]
    by_cases hr_last : (r : ℕ) = n - 1
    · have h0 : Fin.revPerm r = 0 := Fin.ext (by rw [hrev, hr_last, Nat.sub_self]; rfl)
      rw [ite_eq_left hr_last, h0, Fin.cycleRange_symm_zero, hrev]; dsimp [m]; omega
    · rw [ite_eq_right hr_last]
      by_cases hrt : (r : ℕ) < t
      · have hgt : m < Fin.revPerm r := by rw [Fin.lt_def, hrev]; dsimp [m]; omega
        have hfix : m.cycleRange.symm (Fin.revPerm r) = Fin.revPerm r :=
          m.cycleRange.injective (by rw [Equiv.apply_symm_apply, Fin.cycleRange_of_gt hgt])
        rw [ite_eq_left hrt, hfix, hrev_inv]
      · let j' : Fin n := ⟨n - 1 - ((r : ℕ) + 1), by omega⟩
        have hj'_lt : j' < m := by rw [Fin.lt_def]; dsimp [j', m]; omega
        have hcyc : m.cycleRange j' = Fin.revPerm r :=
          Fin.ext (by rw [Fin.coe_cycleRange_of_lt hj'_lt, hrev]; dsimp [j']; omega)
        have hsymm : m.cycleRange.symm (Fin.revPerm r) = j' :=
          m.cycleRange.injective (by rw [Equiv.apply_symm_apply, hcyc])
        rw [ite_eq_right hrt, hsymm, hrev]; dsimp [j']; omega
  have hrev_sq : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := Equiv.ext Fin.rev_rev
  have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (n - 1 - t) := by
    calc Equiv.Perm.sign σ
        = Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) *
            (Equiv.Perm.sign m.cycleRange)⁻¹ *
            Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) := by
          simp [σ]
      _ = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) *
            Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) *
            (Equiv.Perm.sign m.cycleRange)⁻¹ :=
          mul_right_comm _ _ _
      _ = (-1 : ℤˣ) ^ (n - 1 - t) := by
          rw [← map_mul, hrev_sq, map_one, one_mul, Fin.sign_cycleRange, ← inv_pow,
            show (-1 : ℤˣ)⁻¹ = -1 by decide]
  rw [hcomp, dicksonBracket_comp_equiv, hsign, Units.smul_def, zsmul_eq_mul, ← dicksonL_def]
  push_cast; rfl

/-- Quotient evaluation $[0, \dots, \hat{t}, \dots, n - 1, t] / L_n = (-1)^{n - 1 - t}$ for
$t < n$. -/
theorem dicksonQuot_omitAppendSeq_self (p : ℕ) [Fact p.Prime] {n t : ℕ} (ht : t < n) :
    dicksonQuot p (omitAppendSeq n t t) = (-1) ^ (n - 1 - t) := by
  rw [dicksonQuot_eq_iff, dicksonBracket_omitAppendSeq_self p ht]

/-- For $t < n$ and $k < n$ with $k \neq t$, `[0, ..., \hat{t}, ..., n - 1, k] = 0`. -/
theorem dicksonBracket_omitAppendSeq_eq_zero (p : ℕ) {n t k : ℕ} (ht : t < n) (hk : k < n)
    (hkt : k ≠ t) : dicksonBracket p (omitAppendSeq n t k) = 0 := by
  rcases lt_or_gt_of_ne hkt with hlt | hgt
  · refine dicksonBracket_eq_zero_of_eq
      (i := ⟨k, hk⟩) (j := ⟨n - 1, by omega⟩) (fun h ↦ ?_) ?_
    · have := congrArg Fin.val h; dsimp at this; omega
    · simp only [omitAppendSeq_def]
      have h1 : k ≠ n - 1 := by omega
      simp [h1, hlt]
  · refine dicksonBracket_eq_zero_of_eq
      (i := ⟨k - 1, by omega⟩) (j := ⟨n - 1, by omega⟩) (fun h ↦ ?_) ?_
    · have := congrArg Fin.val h; dsimp at this; omega
    · simp only [omitAppendSeq_def]
      have h1 : k - 1 ≠ n - 1 := by omega
      have h2 : ¬k - 1 < t := by omega
      simp [h1, h2]; omega

/-- Quotient vanishing $[0, \dots, \hat{t}, \dots, n - 1, k] / L_n = 0$ for $k < n$, $k \neq t$.
-/
theorem dicksonQuot_omitAppendSeq_eq_zero (p : ℕ) [Fact p.Prime] {n t k : ℕ} (ht : t < n)
    (hk : k < n) (hkt : k ≠ t) : dicksonQuot p (omitAppendSeq n t k) = 0 := by
  rw [dicksonQuot_eq_iff, zero_mul]
  exact dicksonBracket_omitAppendSeq_eq_zero p ht hk hkt

/-- Frobenius relation $[1, 2, \dots, n - 1, i] = [0, 1, \dots, n - 2, i - 1]^p$ for $n > 0$ and
$i \ge 1$. -/
theorem dicksonBracket_omitAppendSeq_zero_eq_pow (p : ℕ) [Fact p.Prime] {n i : ℕ} (hn : 0 < n)
    (hi : 1 ≤ i) :
    dicksonBracket p (omitAppendSeq n 0 i) =
      dicksonBracket p (omitAppendSeq n (n - 1) (i - 1)) ^ p := by
  rw [dicksonBracket_pow_prime]
  congr 1; ext r
  simp only [omitAppendSeq_def]
  by_cases hr : (r : ℕ) = n - 1
  · simp [hr]; omega
  · have hlt : (r : ℕ) < n - 1 := by omega
    simp [hr, hlt]

private lemma dicksonQuot_omitAppendSeq_add (p : ℕ) [Fact p.Prime] {n t : ℕ} (ht : t < n)
    (k : ℕ) :
    dicksonQuot p (omitAppendSeq n t (k + n)) =
      ∑ u ∈ Finset.range n,
        (-1) ^ (n + u - 1) * dicksonQuot p (omitAppendSeq n t (k + u)) *
          dicksonQ p n (u : ℤ) ^ (p ^ k) := by
  have hn : 1 ≤ n := by omega
  let rLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hk_last : omitAppendSeq n t k rLast = k := by simp [omitAppendSeq_def, rLast]
  have hupd_n : omitAppendSeq n t (k + n) =
      Function.update (omitAppendSeq n t k) rLast (omitAppendSeq n t k rLast + n) := by
    rw [hk_last, update_last_omitAppendSeq hn]
  rw [hupd_n, dicksonQuot_update_add, hk_last]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [update_last_omitAppendSeq hn]

private lemma dicksonQuot_omitAppendSeq_one_add (p : ℕ) [Fact p.Prime] {n t : ℕ} (ht : t < n) :
    dicksonQuot p (omitAppendSeq n t (1 + n)) =
      dicksonQ p n (t : ℤ) * dicksonQ p n ((n : ℤ) - 1) ^ p -
        dicksonQ p n ((t : ℤ) - 1) ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [dicksonQuot_omitAppendSeq_add p ht 1, pow_one]
  have hn_mem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hn_mem]
  have htop : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n + (n - 1) - 1) *
      dicksonQuot p (omitAppendSeq n t (1 + (n - 1))) *
      dicksonQ p n ((n - 1 : ℕ) : ℤ) ^ p =
      dicksonQ p n (t : ℤ) * dicksonQ p n ((n : ℤ) - 1) ^ p := by
    have hsign : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n + (n - 1) - 1) = 1 := by
      rw [show n + (n - 1) - 1 = 2 * (n - 1) by omega, pow_mul, neg_one_sq, one_pow]
    have h1 : 1 + (n - 1) = n := by omega
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hsign, one_mul, h1, dicksonQuot_omitAppendSeq_last p ht, hcast]
  have hrest : (∑ u ∈ (Finset.range n).erase (n - 1),
      (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n + u - 1) *
        dicksonQuot p (omitAppendSeq n t (1 + u)) * dicksonQ p n (u : ℤ) ^ p) =
      -dicksonQ p n ((t : ℤ) - 1) ^ p := by
    by_cases ht0 : t = 0
    · subst ht0
      push_cast
      rw [dicksonQ_of_neg p n (by omega : (-1 : ℤ) < 0), zero_pow hp, neg_zero]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_erase, Finset.mem_range] at hu
      rw [dicksonQuot_omitAppendSeq_eq_zero p ht (by omega) (by omega), mul_zero, zero_mul]
    · have ht_mem : t - 1 ∈ (Finset.range n).erase (n - 1) := by
        rw [Finset.mem_erase, Finset.mem_range]; omega
      rw [Finset.sum_eq_single (t - 1)]
      · have h1 : 1 + (t - 1) = t := by omega
        have hcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
        rw [h1, dicksonQuot_omitAppendSeq_self p ht, hcast, ← pow_add,
          show n + (t - 1) - 1 + (n - 1 - t) = 2 * (n - 2) + 1 by omega,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
      · intro u hu hne
        rw [Finset.mem_erase, Finset.mem_range] at hu
        rw [dicksonQuot_omitAppendSeq_eq_zero p ht (by omega) (by omega), mul_zero, zero_mul]
      · exact fun hnot ↦ False.elim (hnot ht_mem)
  rw [htop, hrest]; ring

private lemma dicksonQuot_omitAppendSeq_two_add (p : ℕ) [Fact p.Prime] {n t : ℕ} (ht : t < n) :
    dicksonQuot p (omitAppendSeq n t (2 + n)) =
      dicksonQ p n ((t : ℤ) - 2) ^ (p ^ 2) -
        dicksonQ p n ((t : ℤ) - 1) ^ p * dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2) -
        dicksonQ p n (t : ℤ) * dicksonQ p n ((n : ℤ) - 2) ^ (p ^ 2) +
        dicksonQ p n (t : ℤ) * dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2 + p) := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 (Fact.out : p.Prime).ne_zero
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_cases hn1 : n = 1
  · subst hn1
    have ht0 : t = 0 := by omega
    subst ht0
    rw [dicksonQuot_omitAppendSeq_add p ht 2, Finset.sum_range_one]
    have h2 : 2 + 0 = 1 + 1 := rfl
    rw [h2, dicksonQuot_omitAppendSeq_one_add p ht]
    push_cast
    rw [dicksonQ_of_neg p 1 (by omega : (-1 : ℤ) < 0),
      dicksonQ_of_neg p 1 (by omega : (-2 : ℤ) < 0), zero_pow hp, zero_pow hp2]
    simp only [pow_zero, one_mul, sub_zero, zero_mul, mul_zero]
    rw [zero_add, mul_assoc, ← pow_add, add_comm p (p ^ 2)]
  · have hn2 : 2 ≤ n := by omega
    rw [dicksonQuot_omitAppendSeq_add p ht 2]
    have hm1 : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hm1]
    have hm2 : n - 2 ∈ (Finset.range n).erase (n - 1) := by
      rw [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ hm2]
    have hterm1 : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n + (n - 1) - 1) *
        dicksonQuot p (omitAppendSeq n t (2 + (n - 1))) *
        dicksonQ p n ((n - 1 : ℕ) : ℤ) ^ (p ^ 2) =
        dicksonQ p n (t : ℤ) * dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2 + p) -
          dicksonQ p n ((t : ℤ) - 1) ^ p * dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2) := by
      have hsign : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n + (n - 1) - 1) = 1 := by
        rw [show n + (n - 1) - 1 = 2 * (n - 1) by omega, pow_mul, neg_one_sq, one_pow]
      have hidx : 2 + (n - 1) = 1 + n := by omega
      have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hsign, one_mul, hidx, dicksonQuot_omitAppendSeq_one_add p ht, hcast, sub_mul,
        mul_assoc, ← pow_add, add_comm p (p ^ 2)]
    have hterm2 : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n + (n - 2) - 1) *
        dicksonQuot p (omitAppendSeq n t (2 + (n - 2))) *
        dicksonQ p n ((n - 2 : ℕ) : ℤ) ^ (p ^ 2) =
        -(dicksonQ p n (t : ℤ) * dicksonQ p n ((n : ℤ) - 2) ^ (p ^ 2)) := by
      have hsign : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n + (n - 2) - 1) = -1 := by
        rw [show n + (n - 2) - 1 = 2 * (n - 2) + 1 by omega,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      have hidx : 2 + (n - 2) = n := by omega
      have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      rw [hsign, hidx, dicksonQuot_omitAppendSeq_last p ht, hcast]; ring
    have hterm3 : (∑ u ∈ ((Finset.range n).erase (n - 1)).erase (n - 2),
        (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n + u - 1) *
          dicksonQuot p (omitAppendSeq n t (2 + u)) * dicksonQ p n (u : ℤ) ^ (p ^ 2)) =
        dicksonQ p n ((t : ℤ) - 2) ^ (p ^ 2) := by
      by_cases ht2 : t < 2
      · rw [dicksonQ_of_neg p n (by omega : (t : ℤ) - 2 < 0), zero_pow hp2]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hu
        rw [dicksonQuot_omitAppendSeq_eq_zero p ht (by omega) (by omega), mul_zero, zero_mul]
      · have ht_mem : t - 2 ∈ ((Finset.range n).erase (n - 1)).erase (n - 2) := by
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range]; omega
        rw [Finset.sum_eq_single (t - 2)]
        · have hidx : 2 + (t - 2) = t := by omega
          have hcast : ((t - 2 : ℕ) : ℤ) = (t : ℤ) - 2 := by omega
          rw [hidx, dicksonQuot_omitAppendSeq_self p ht, hcast, ← pow_add,
            show n + (t - 2) - 1 + (n - 1 - t) = 2 * (n - 2) by omega,
            pow_mul, neg_one_sq, one_pow, one_mul]
        · intro u hu hne
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hu
          rw [dicksonQuot_omitAppendSeq_eq_zero p ht (by omega) (by omega), mul_zero, zero_mul]
        · exact fun hnot ↦ False.elim (hnot ht_mem)
    rw [hterm1, hterm2, hterm3]; ring

/-- Sum's auxiliary invariant $P_{n, i, s}$: equal to
$-[0, \dots, \widehat{s - 1}, \dots, n - 1, i - 1] / L_n$ for $0 < s < n$, with $P_{n, i, 0} = 0$
(and extended by $0$ for $s \ge n$). -/
noncomputable def dicksonP (p n i s : ℕ) [Fact p.Prime] : MvPolynomial (Fin n) (ZMod p) :=
  if 0 < s ∧ s < n then -dicksonQuot p (omitAppendSeq n (s - 1) (i - 1)) else 0

/-- Explicit unfolding of `dicksonP`. -/
theorem dicksonP_def (p n i s : ℕ) [Fact p.Prime] :
    dicksonP p n i s =
      if 0 < s ∧ s < n then -dicksonQuot p (omitAppendSeq n (s - 1) (i - 1)) else 0 := rfl

/-- Sum's auxiliary invariant $R_{n, i} = [0, 1, \dots, n - 2, i - 1] / L_n$ for $n > 0$
(extended by $0$ for $n = 0$). -/
noncomputable def dicksonR (p n i : ℕ) [Fact p.Prime] : MvPolynomial (Fin n) (ZMod p) :=
  if 0 < n then dicksonQuot p (omitAppendSeq n (n - 1) (i - 1)) else 0

/-- Explicit unfolding of `dicksonR`. -/
theorem dicksonR_def (p n i : ℕ) [Fact p.Prime] :
    dicksonR p n i =
      if 0 < n then dicksonQuot p (omitAppendSeq n (n - 1) (i - 1)) else 0 := rfl

/-- Boundary value $P_{n, i, 0} = 0$. -/
@[simp, grind =] theorem dicksonP_zero_right (p n i : ℕ) [Fact p.Prime] :
    dicksonP p n i 0 = 0 := by
  simp [dicksonP_def]

/-- Boundary value $R_{0, i} = 0$. -/
@[simp, grind =] theorem dicksonR_zero_vars (p i : ℕ) [Fact p.Prime] :
    dicksonR p 0 i = 0 := by
  simp [dicksonR_def]

/-- `dicksonP p n i s = 0` for $s \ge n$. -/
theorem dicksonP_of_ge (p : ℕ) [Fact p.Prime] {n i s : ℕ} (hs : n ≤ s) :
    dicksonP p n i s = 0 := by
  rw [dicksonP_def, ite_eq_right]; omega

/-- Quotient expression for $P_{n, i, s}$ when $0 < s < n$. -/
theorem dicksonP_of_pos (p : ℕ) [Fact p.Prime] {n i s : ℕ} (hs₀ : 0 < s) (hs : s < n) :
    dicksonP p n i s = -dicksonQuot p (omitAppendSeq n (s - 1) (i - 1)) :=
  ite_eq_left ⟨hs₀, hs⟩

/-- Quotient expression for $R_{n, i}$ when $0 < n$. -/
theorem dicksonR_of_pos (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (i : ℕ) :
    dicksonR p n i = dicksonQuot p (omitAppendSeq n (n - 1) (i - 1)) :=
  ite_eq_left hn

/-- Every `dicksonP p n i s` is invariant under $\mathrm{GL}_n(\mathbb{F}_p)$. -/
theorem generalLinearGroup_smul_dicksonP {p : ℕ} [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (i s : ℕ) :
    σ • dicksonP p n i s = dicksonP p n i s := by
  rw [dicksonP_def]; split_ifs
  · rw [smul_neg, generalLinearGroup_smul_dicksonQuot σ _]
  · exact smul_zero σ

/-- Every `dicksonR p n i` is invariant under $\mathrm{GL}_n(\mathbb{F}_p)$. -/
theorem generalLinearGroup_smul_dicksonR {p : ℕ} [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (i : ℕ) :
    σ • dicksonR p n i = dicksonR p n i := by
  rw [dicksonR_def]; split_ifs
  · exact generalLinearGroup_smul_dicksonQuot σ _
  · exact smul_zero σ

/-- Membership of `dicksonP p n i s` in the $\mathrm{GL}_n(\mathbb{F}_p)$-invariant subalgebra. -/
theorem dicksonP_mem_generalLinear_fixedPoints (p n i s : ℕ) [Fact p.Prime] :
    dicksonP p n i s ∈
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  fun σ ↦ generalLinearGroup_smul_dicksonP σ i s

/-- Membership of `dicksonR p n i` in the $\mathrm{GL}_n(\mathbb{F}_p)$-invariant subalgebra. -/
theorem dicksonR_mem_generalLinear_fixedPoints (p n i : ℕ) [Fact p.Prime] :
    dicksonR p n i ∈
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  fun σ ↦ generalLinearGroup_smul_dicksonR σ i

/-- Diagonal evaluation $R_{n, n} = 1$ for $n > 0$. -/
@[simp] theorem dicksonR_self (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    dicksonR p n n = 1 := by
  rw [dicksonR_of_pos p hn, dicksonQuot_omitAppendSeq_self p (by omega : n - 1 < n),
    Nat.sub_self, pow_zero]

/-- Vanishing $R_{n, i} = 0$ for $1 \le i < n$. -/
theorem dicksonR_eq_zero_of_lt (p : ℕ) [Fact p.Prime] {n i : ℕ} (hi₀ : 1 ≤ i) (hi : i < n) :
    dicksonR p n i = 0 := by
  rw [dicksonR_of_pos p (by omega)]
  exact dicksonQuot_omitAppendSeq_eq_zero p (by omega) (by omega) (by omega)

/-- Diagonal evaluation $P_{n, s, s} = (-1)^{n - s + 1}$ for $0 < s < n$. -/
theorem dicksonP_self (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs₀ : 0 < s) (hs : s < n) :
    dicksonP p n s s = (-1) ^ (n - s + 1) := by
  rw [dicksonP_of_pos p hs₀ hs, dicksonQuot_omitAppendSeq_self p (by omega : s - 1 < n),
    show n - 1 - (s - 1) = n - s by omega, pow_succ, mul_neg_one]

/-- Off-diagonal vanishing $P_{n, i, s} = 0$ for $1 \le i \le n$ with $i \neq s$. -/
theorem dicksonP_eq_zero_of_ne (p : ℕ) [Fact p.Prime] {n i s : ℕ} (hi₀ : 1 ≤ i) (hi : i ≤ n)
    (his : i ≠ s) : dicksonP p n i s = 0 := by
  rw [dicksonP_def]; split_ifs with h
  · rw [dicksonQuot_omitAppendSeq_eq_zero p (by omega) (by omega) (by omega), neg_zero]
  · rfl

/-- Un-powered recurrence for $P_{n, i + 1, s}$ when $i \ge n$. -/
theorem dicksonP_succ_eq_sum (p : ℕ) [Fact p.Prime] {n i : ℕ} (hi : n ≤ i) (s : ℕ) :
    ∑ t ∈ Finset.range n,
      (-1) ^ (n + t - 1) * dicksonP p n (i - n + 1 + t) s *
        dicksonQ p n (t : ℤ) ^ (p ^ (i - n)) =
      dicksonP p n (i + 1) s := by
  by_cases hs : 0 < s ∧ s < n
  · have hi_eq : i + 1 - 1 = (i - n) + n := by omega
    rw [dicksonP_of_pos p hs.1 hs.2, hi_eq,
      dicksonQuot_omitAppendSeq_add p (by omega : s - 1 < n) (i - n), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [dicksonP_of_pos p hs.1 hs.2, show i - n + 1 + t - 1 = i - n + t by omega]
    ring
  · simp only [dicksonP_def, ite_eq_right hs, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Frobenius-powered recurrence for $P_{n, i + 1, s}^p$ when $i \ge n$:
$$\sum_{t=0}^{n-1} (-1)^{n + t - 1} P_{n, i - n + 1 + t, s}^p Q_{n, t}^{p^{i - n + 1}} =
P_{n, i + 1, s}^p.$$ -/
theorem dicksonP_succ_pow_eq_sum (p : ℕ) [Fact p.Prime] {n i : ℕ} (hi : n ≤ i) (s : ℕ) :
    ∑ t ∈ Finset.range n,
      (-1) ^ (n + t - 1) * dicksonP p n (i - n + 1 + t) s ^ p *
        dicksonQ p n (t : ℤ) ^ (p ^ (i - n + 1)) =
      dicksonP p n (i + 1) s ^ p := by
  let F := FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin n) (ZMod p))
  have hF : ∀ x : MvPolynomial (Fin n) (ZMod p), F x = x ^ p :=
    fun x ↦ by simpa only [pow_one] using frobenius_pow_apply_zmod p 1 x
  have h := congrArg (⇑F) (dicksonP_succ_eq_sum p hi s)
  rw [map_sum, hF] at h
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans h
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hF, hF, ← pow_mul, ← pow_succ]

/-- Un-powered recurrence for $R_{n, i + 1}$ when $n > 0$ and $i \ge n$. -/
theorem dicksonR_succ_eq_sum (p : ℕ) [Fact p.Prime] {n i : ℕ} (hn : 0 < n) (hi : n ≤ i) :
    ∑ t ∈ Finset.range n,
      (-1) ^ (n + t - 1) * dicksonR p n (i - n + 1 + t) *
        dicksonQ p n (t : ℤ) ^ (p ^ (i - n)) =
      dicksonR p n (i + 1) := by
  have hi_eq : i + 1 - 1 = (i - n) + n := by omega
  rw [dicksonR_of_pos p hn, hi_eq,
    dicksonQuot_omitAppendSeq_add p (by omega : n - 1 < n) (i - n)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [dicksonR_of_pos p hn, show i - n + 1 + t - 1 = i - n + t by omega]

/-- Frobenius-powered recurrence for $R_{n, i + 1}^p$ when $n > 0$ and $i \ge n$:
$$\sum_{t=0}^{n-1} (-1)^{n + t - 1} R_{n, i - n + 1 + t}^p Q_{n, t}^{p^{i - n + 1}} =
R_{n, i + 1}^p.$$ -/
theorem dicksonR_succ_pow_eq_sum (p : ℕ) [Fact p.Prime] {n i : ℕ} (hn : 0 < n) (hi : n ≤ i) :
    ∑ t ∈ Finset.range n,
      (-1) ^ (n + t - 1) * dicksonR p n (i - n + 1 + t) ^ p *
        dicksonQ p n (t : ℤ) ^ (p ^ (i - n + 1)) =
      dicksonR p n (i + 1) ^ p := by
  let F := FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin n) (ZMod p))
  have hF : ∀ x : MvPolynomial (Fin n) (ZMod p), F x = x ^ p :=
    fun x ↦ by simpa only [pow_one] using frobenius_pow_apply_zmod p 1 x
  have h := congrArg (⇑F) (dicksonR_succ_eq_sum p hn hi)
  rw [map_sum, hF] at h
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans h
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hF, hF, ← pow_mul, ← pow_succ]

/-- Closed-form identity $P_{n, n + 1, s} = -Q_{n, s - 1}$ for $0 \le s < n$. -/
theorem dicksonP_add_one (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n) :
    dicksonP p n (n + 1) s = -dicksonQ p n ((s : ℤ) - 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs₀
  · simp
  · rw [dicksonP_of_pos p hs₀ hs, Nat.add_sub_cancel,
      dicksonQuot_omitAppendSeq_last p (by omega : s - 1 < n),
      show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega]

/-- Closed-form identity $R_{n, n + 1} = Q_{n, n - 1}$ for $n > 0$. -/
theorem dicksonR_add_one (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    dicksonR p n (n + 1) = dicksonQ p n ((n : ℤ) - 1) := by
  rw [dicksonR_of_pos p hn, Nat.add_sub_cancel,
    dicksonQuot_omitAppendSeq_last p (by omega : n - 1 < n),
    show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]

/-- Closed-form identity $P_{n, n + 2, s} = Q_{n, s - 2}^p - Q_{n, s - 1} Q_{n, n - 1}^p$ for
$0 \le s < n$. -/
theorem dicksonP_add_two (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n) :
    dicksonP p n (n + 2) s =
      dicksonQ p n ((s : ℤ) - 2) ^ p -
        dicksonQ p n ((s : ℤ) - 1) * dicksonQ p n ((n : ℤ) - 1) ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs₀
  · simp [zero_pow hp]
  · rw [dicksonP_of_pos p hs₀ hs, show n + 2 - 1 = 1 + n by omega,
      dicksonQuot_omitAppendSeq_one_add p (by omega : s - 1 < n),
      show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega,
      show (s : ℤ) - 1 - 1 = (s : ℤ) - 2 by ring, neg_sub]

/-- Closed-form identity $R_{n, n + 2} = Q_{n, n - 1}^{p + 1} - Q_{n, n - 2}^p$ for $n > 0$. -/
theorem dicksonR_add_two (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    dicksonR p n (n + 2) =
      dicksonQ p n ((n : ℤ) - 1) ^ (p + 1) - dicksonQ p n ((n : ℤ) - 2) ^ p := by
  rw [dicksonR_of_pos p hn, show n + 2 - 1 = 1 + n by omega,
    dicksonQuot_omitAppendSeq_one_add p (by omega : n - 1 < n),
    show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega,
    show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by ring, pow_succ']

/-- Closed-form identity for $P_{n, n + 3, s}$ ($0 \le s < n$):
$$P_{n, n + 3, s} = -Q_{n, s - 3}^{p^2} + Q_{n, s - 2}^p Q_{n, n - 1}^{p^2}
  + Q_{n, s - 1} Q_{n, n - 2}^{p^2} - Q_{n, s - 1} Q_{n, n - 1}^{p^2 + p}.$$ -/
theorem dicksonP_add_three (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n) :
    dicksonP p n (n + 3) s =
      -dicksonQ p n ((s : ℤ) - 3) ^ (p ^ 2) +
        dicksonQ p n ((s : ℤ) - 2) ^ p * dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2) +
        dicksonQ p n ((s : ℤ) - 1) * dicksonQ p n ((n : ℤ) - 2) ^ (p ^ 2) -
        dicksonQ p n ((s : ℤ) - 1) * dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2 + p) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs₀
  · simp [zero_pow hp, zero_pow hp2]
  · rw [dicksonP_of_pos p hs₀ hs, show n + 3 - 1 = 2 + n by omega,
      dicksonQuot_omitAppendSeq_two_add p (by omega : s - 1 < n),
      show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega,
      show (s : ℤ) - 1 - 1 = (s : ℤ) - 2 by ring,
      show (s : ℤ) - 1 - 2 = (s : ℤ) - 3 by ring]
    ring

/-- Closed-form identity for $R_{n, n + 3}$ ($n > 0$):
$$R_{n, n + 3} = Q_{n, n - 3}^{p^2} - Q_{n, n - 2}^{p^2} Q_{n, n - 1}
  - Q_{n, n - 2}^p Q_{n, n - 1}^{p^2} + Q_{n, n - 1}^{p^2 + p + 1}.$$ -/
theorem dicksonR_add_three (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    dicksonR p n (n + 3) =
      dicksonQ p n ((n : ℤ) - 3) ^ (p ^ 2) -
        dicksonQ p n ((n : ℤ) - 2) ^ (p ^ 2) * dicksonQ p n ((n : ℤ) - 1) -
        dicksonQ p n ((n : ℤ) - 2) ^ p * dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2) +
        dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2 + p + 1) := by
  rw [dicksonR_of_pos p hn, show n + 3 - 1 = 2 + n by omega,
    dicksonQuot_omitAppendSeq_two_add p (by omega : n - 1 < n),
    show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega,
    show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by ring,
    show (n : ℤ) - 1 - 2 = (n : ℤ) - 3 by ring, pow_succ']; ring

end AuxiliaryInvariants

end Papers.arxiv_2001_02138
end
