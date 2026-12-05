module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "A bijection proof of the Capelli's identity", arXiv:2006.10047 (v1),
https://arxiv.org/abs/2006.10047. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2006_10047.Config
public import Papers.arxiv_2006_10047.DiffOperators

/-! # Turnbull's Identity for Symmetric Matrices (Section 5)

This module formalizes Section 5 (`\section{The Turnbull's identity}`) of Rui Xiong, *A bijection
proof of the Capelli's identity* (`arXiv:2006.10047v1`), over the polynomial ring in symmetric
indeterminates $x_{ij} = x_{ji}$ (`Sym2 (Fin n)`):

## Main declarations

- `SymPoly`, `xSym`: symmetric indeterminate ring $R[x_{\{i,j\}}]$ with canonical symmetry
  `xSym_symm : xSym i j = xSym j i`.
- `pderivSym`: scaled symmetric partial derivative $\partial_{jk} = (1 + \delta_{jk})
  \partial/\partial x_{jk}$ (Section 5, line 384).
- `turnbullS`: symmetric polarization operator $S_{ij} = \sum_{k=1}^n (1 + \delta_{jk}) x_{ik}
  \partial/\partial x_{jk}$ (Section 5, line 342).
- `turnbull_two_factor_comm`: two-factor commutator identity (Section 5, lines 371--382),
  handling both $t \ne p$ and $t = p$.
- `SigmaPoly`, `tildeSigmaPoly`, `sigmaConfig`: auxiliary polynomials $\Sigma_{ij}$ and hybrid
  configuration operators $\Sigma(\sigma, \varphi, m)$ (Section 5, lines 348--357).
- `turnbullInvolution`: fixed-point-free sign-reversing involution $(D\sigma, D\varphi)$ on
  $\mathcal{C}^{r+1}$ (Section 5, lines 433--440).
- `turnbull_sum_step_lemma`: **Lemma 4** (Section 5, lines 363--366), cancelling the symmetric
  cross-terms by summation with signs.
- `turnbull_identity`: **Turnbull's Identity** (Section 5, line 344, with the sharp `+` diagonal
  shift $\det(S_{ij} + \delta_{ij}(n - 1 - i)) = \det(x_{ij}) \det((1 + \delta_{jk})
  \partial/\partial x_{jk})$). See `Counterexamples.lean` for the disproof of the literal `-`
  sign typo on line 344 and the failure of the fiberwise step identity (lines 358--359).
-/

@[expose] public section

namespace Papers.arxiv_2006_10047

/-! ### Symmetric Indeterminate Space `Sym2 (Fin n)` -/

/-- Unordered pair type `Sym2 (Fin n)` representing symmetric coordinates $x_{ij} = x_{ji}$. -/
abbrev SymVar (n : ℕ) := Sym2 (Fin n)

/-- Polynomial ring $R[x_{\{i,j\}}]$ in $\binom{n+1}{2}$ symmetric indeterminates. -/
abbrev SymPoly (n : ℕ) (R : Type*) [CommRing R] := MvPolynomial (SymVar n) R

/-- Auxiliary bipolynomial ring $R[x_{\{i,j\}}, y_{\{i,j\}}]$. -/
abbrev SymBipoly (n : ℕ) (R : Type*) [CommRing R] := Bipoly (SymVar n) R

/-- Algebra of $R$-linear differential operators on `SymPoly n R`. -/
abbrev SymDiffOp (n : ℕ) (R : Type*) [CommRing R] := DiffEnd (SymVar n) R

/-- Canonical duplicate-free enumeration of `Sym2 (Fin n)` via upper-triangular pairs $i \le j$. -/
def symVars (n : ℕ) : List (SymVar n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i ≤ j)).map fun j => s(i, j)

theorem nodup_symVars (n : ℕ) : (symVars n).Nodup := by
  unfold symVars
  have aux : ∀ L : List (Fin n), L.Nodup →
      (L.flatMap fun i =>
        ((List.finRange n).filter fun j => decide (i ≤ j)).map fun j => s(i, j)).Nodup := by
    intro L hL
    induction L with
    | nil => exact List.nodup_nil
    | cons i is ih =>
      rcases List.nodup_cons.mp hL with ⟨hi_not, his_nd⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih his_nd, ?_⟩
      · apply ((List.nodup_finRange n).filter _).map
        intro j₁ j₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h₂⟩ | ⟨h₁, h₂⟩
        · exact h₂
        · exact h₂.trans h₁
      · intro z hx₁ w hx₂ hzw
        subst hzw
        rcases List.mem_map.mp hx₁ with ⟨j₁, hj₁_mem, rfl⟩
        have hij₁ : i ≤ j₁ := of_decide_eq_true (List.mem_filter.mp hj₁_mem).2
        rcases List.mem_flatMap.mp hx₂ with ⟨i₂, hi₂_mem, hz₂'⟩
        rcases List.mem_map.mp hz₂' with ⟨j₂, hj₂_mem, heq⟩
        have hij₂ : i₂ ≤ j₂ := of_decide_eq_true (List.mem_filter.mp hj₂_mem).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h₁, h₂⟩
        · exact hi_not hi₂_mem
        · have hi_eq : i = i₂ := Fin.ext (by omega)
          exact hi_not (hi_eq ▸ hi₂_mem)
  exact aux (List.finRange n) (List.nodup_finRange n)

theorem mem_symVars (n : ℕ) (z : SymVar n) : z ∈ symVars n := by
  induction z using Sym2.ind with
  | _ a b =>
    unfold symVars
    rcases le_total a b with hab | hba
    · exact List.mem_flatMap.mpr
        ⟨a, List.mem_finRange a, List.mem_map.mpr
          ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hab⟩, rfl⟩⟩
    · rw [Sym2.eq_swap]
      exact List.mem_flatMap.mpr
        ⟨b, List.mem_finRange b, List.mem_map.mpr
          ⟨a, List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hba⟩, rfl⟩⟩

/-- Normal-ordering linear map $F \mapsto F(\partial)$ on `SymBipoly n R`. -/
noncomputable def symNormalOrder {n : ℕ} {R : Type*} [CommRing R] :
    SymBipoly n R →ₗ[R] SymDiffOp n R :=
  normalOrder (symVars n)

/-- Partial-derivative ring homomorphism $H(y) \mapsto H(\partial/\partial x)$ on `SymPoly n R`. -/
noncomputable def symEvalPDeriv {n : ℕ} {R : Type*} [CommRing R] :
    SymPoly n R →+* SymDiffOp n R :=
  evalPDeriv (symVars n) (nodup_symVars n) (mem_symVars n)

/-! ### Symmetric Coordinates $x_{ij}$ and Turnbull Operators $S_{ij}$ -/

/-- Symmetric indeterminate $x_{ij} = x_{ji}$ in `SymPoly n R` (Section 5, line 341). -/
noncomputable def xSym {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) : SymPoly n R :=
  MvPolynomial.X s(i, j)

theorem xSym_def {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    xSym (R := R) i j = MvPolynomial.X s(i, j) := rfl

theorem xSym_symm {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    xSym (R := R) i j = xSym j i := by
  rw [xSym_def, xSym_def, Sym2.eq_swap]

theorem xVar_symm {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    xVar (R := R) s(i, j) = xVar s(j, i) := by
  rw [xVar_def, xVar_def, Sym2.eq_swap]

/-- Scaled $y$-polynomial $(1 + \delta_{jk}) y_{\{j,k\}}$ in `SymPoly n R`. -/
noncomputable def ySymScaledPoly {n : ℕ} {R : Type*} [CommRing R] (j k : Fin n) : SymPoly n R :=
  (if j = k then (2 : R) else 1) • MvPolynomial.X s(j, k)

/-- Scaled $y$-variable $(1 + \delta_{jk}) y_{\{j,k\}}$ in `SymBipoly n R`. -/
noncomputable def ySymScaled {n : ℕ} {R : Type*} [CommRing R] (j k : Fin n) : SymBipoly n R :=
  (if j = k then (2 : R) else 1) • yVar s(j, k)

/-- Scaled symmetric partial derivative
$\partial_{jk} = (1 + \delta_{jk}) \frac{\partial}{\partial x_{jk}}$ (Section 5, line 384). -/
noncomputable def pderivSym {n : ℕ} {R : Type*} [CommRing R] (j k : Fin n) : SymDiffOp n R :=
  (if j = k then (2 : R) else 1) • pderivOp s(j, k)

theorem pderivSym_def {n : ℕ} {R : Type*} [CommRing R] (j k : Fin n) :
    pderivSym (R := R) j k = (if j = k then (2 : R) else 1) • pderivOp s(j, k) := rfl

@[simp]
theorem symEvalPDeriv_ySymScaledPoly {n : ℕ} {R : Type*} [CommRing R] (j k : Fin n) :
    symEvalPDeriv (ySymScaledPoly (R := R) j k) = pderivSym j k := by
  unfold ySymScaledPoly pderivSym symEvalPDeriv
  rw [evalPDeriv_apply, map_smul, map_smul, inrEmbed_X, ← one_mul (yVar s(j, k)),
    normalOrder_mul_yVar (nodup_symVars n) (mem_symVars n s(j, k)), normalOrder_one, one_mul]

/-- Symmetric polarization differential operator
$S_{ij} = \sum_{k=0}^{n-1} (1 + \delta_{jk}) x_{ik} \frac{\partial}{\partial x_{jk}}$
(Section 5, line 342). -/
noncomputable def turnbullS {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) : SymDiffOp n R :=
  ∑ k : Fin n, mulPoly (xSym i k) * pderivSym j k

theorem turnbullS_def {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    turnbullS (R := R) i j = ∑ k : Fin n, mulPoly (xSym i k) * pderivSym j k := rfl

/-- Auxiliary symmetric bipolynomial
$\Sigma_{ij} = \sum_{k=0}^{n-1} (1 + \delta_{jk}) x_{ik} y_{jk}$ (Section 5, line 348). -/
noncomputable def SigmaPoly {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) : SymBipoly n R :=
  ∑ k : Fin n, xVar s(i, k) * ySymScaled j k

@[simp]
theorem symNormalOrder_SigmaPoly {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    symNormalOrder (SigmaPoly (R := R) i j) = turnbullS i j := by
  unfold symNormalOrder SigmaPoly turnbullS ySymScaled pderivSym
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_smul_comm, map_smul,
    normalOrder_mul_yVar (nodup_symVars n) (mem_symVars n s(j, k)),
    ← mul_one (xVar s(i, k)), normalOrder_xVar_mul, normalOrder_one, mul_one, mul_smul_comm, xSym]

/-- Shifted Turnbull operator matrix $S_{ij} + \delta_{ij}(n - 1 - i)$ (with the sharp `+` sign). -/
noncomputable def turnbullMatrix (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    SymDiffOp n R :=
  turnbullS i j + if i = j then ((n - 1 - i.val : ℕ) : SymDiffOp n R) else 0

theorem turnbullMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    turnbullMatrix n R i j =
      turnbullS i j + if i = j then ((n - 1 - i.val : ℕ) : SymDiffOp n R) else 0 := rfl

/-- Symmetric coordinate matrix $(x_{ij})_{i,j \in \mathrm{Fin}\,n}$. -/
noncomputable def xSymMatrix (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) (SymPoly n R) :=
  Matrix.of fun i j => xSym i j

@[simp]
theorem xSymMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    xSymMatrix n R i j = xSym i j := rfl

/-- Scaled symmetric derivative matrix $((1 + \delta_{jk}) \partial/\partial x_{jk})_{j,k}$. -/
noncomputable def pderivSymMatrix (n : ℕ) (R : Type*) [CommRing R] (j k : Fin n) :
    SymDiffOp n R :=
  pderivSym j k

theorem pderivSymMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (j k : Fin n) :
    pderivSymMatrix n R j k = pderivSym j k := rfl

/-! ### Fundamental Symmetric Commutators (Section 5, lines 369--382) -/

/-- Uniform symmetric Kronecker law:
$(1 + \delta_{jk}) \frac{\partial x_{\{i,h\}}}{\partial x_{\{j,k\}}} =
\delta_{ij}\delta_{hk} + \delta_{ik}\delta_{hj}$ in every commutative ring `R`. -/
theorem scaled_pderiv_xVar_sym {n : ℕ} {R : Type*} [CommRing R] (j k i h : Fin n) :
    (if j = k then (2 : R) else 1) •
        MvPolynomial.pderiv (Sum.inl s(j, k)) (xVar (R := R) s(i, h)) =
      (if i = j ∧ h = k then 1 else 0) + (if i = k ∧ h = j then 1 else 0) := by
  rw [xVar_def]
  by_cases hsym : s(i, h) = s(j, k)
  · have hsum_eq : (Sum.inl s(i, h) : SymVar n ⊕ SymVar n) = Sum.inl s(j, k) :=
      congrArg Sum.inl hsym
    rw [hsum_eq, MvPolynomial.pderiv_X_self]
    by_cases hjk : j = k
    · subst hjk
      have hijh : i = j ∧ h = j := by
        rcases Sym2.eq_iff.mp hsym with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact ⟨h₁, h₂⟩
        · exact ⟨h₁, h₂⟩
      simp only [hijh.1, hijh.2, and_self, ↓reduceIte]
      exact two_smul R (1 : SymBipoly n R)
    · simp only [hjk, ↓reduceIte, one_smul]
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hnot : ¬ (i = h ∧ h = i) := fun hc => hjk hc.1
        simp only [and_self, ↓reduceIte, hnot, add_zero]
      · have hnot : ¬ (i = h ∧ h = i) := fun hc => hjk hc.2
        simp only [hnot, and_self, ↓reduceIte, zero_add]
  · have hsum_ne : (Sum.inl s(i, h) : SymVar n ⊕ SymVar n) ≠ Sum.inl s(j, k) :=
      fun hc => hsym (Sum.inl.inj hc)
    rw [MvPolynomial.pderiv_X_of_ne hsum_ne, smul_zero]
    have h₁ : ¬ (i = j ∧ h = k) := fun hc => hsym (by rw [hc.1, hc.2])
    have h₂ : ¬ (i = k ∧ h = j) := fun hc => hsym (by rw [hc.1, hc.2, Sym2.eq_swap])
    simp only [h₁, h₂, ↓reduceIte, add_zero]

/-- Derivative of $\Sigma_{u, q}$ under $(1 + \delta_{rk}) \partial/\partial x_{\{r, k\}}$. -/
theorem scaled_pderiv_SigmaPoly {n : ℕ} {R : Type*} [CommRing R]
    (r u q : Fin n) (k : Fin n) :
    (if r = k then (2 : R) else 1) •
        MvPolynomial.pderiv (Sum.inl s(r, k)) (SigmaPoly (R := R) u q) =
      (if u = r then ySymScaled q k else 0) + (if u = k then ySymScaled q r else 0) := by
  unfold SigmaPoly
  rw [map_sum, Finset.smul_sum]
  have hterm : ∀ h : Fin n,
      (if r = k then (2 : R) else 1) •
          MvPolynomial.pderiv (Sum.inl s(r, k)) (xVar (R := R) s(u, h) * ySymScaled q h) =
        (if u = r ∧ h = k then ySymScaled q h else 0) +
          (if u = k ∧ h = r then ySymScaled q h else 0) := by
    intro h
    rw [MvPolynomial.pderiv_mul]
    have hy0 : MvPolynomial.pderiv (Sum.inl s(r, k)) (ySymScaled (R := R) q h) = 0 := by
      unfold ySymScaled
      rw [yVar_def]
      rw [Derivation.map_smul,
        MvPolynomial.pderiv_X_of_ne (by simp only [ne_eq, reduceCtorEq, not_false_eq_true]),
        smul_zero]
    rw [hy0, mul_zero, add_zero, ← smul_mul_assoc, scaled_pderiv_xVar_sym, add_mul]
    congr 1
    · split_ifs
      · exact one_mul _
      · exact zero_mul _
    · split_ifs
      · exact one_mul _
      · exact zero_mul _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hur : u = r
    · subst hur
      simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hur, false_and, ↓reduceIte, Finset.sum_const_zero]
  · by_cases huk : u = k
    · subst huk
      simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [huk, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- Master normal-ordering commutation step for Turnbull operators $S_{ut}$:
$S_{ut} \circ P(\partial) = (\Sigma_{ut} P)(\partial) +
\bigl(\sum_k x_{uk} (1 + \delta_{tk}) \partial_{x_{tk}} P\bigr)(\partial)$. -/
theorem turnbullS_mul_symNormalOrder {n : ℕ} {R : Type*} [CommRing R]
    (u t : Fin n) (P : SymBipoly n R) :
    turnbullS (R := R) u t * symNormalOrder P =
      symNormalOrder (SigmaPoly u t * P) +
        symNormalOrder (∑ k : Fin n, xVar s(u, k) *
          ((if t = k then (2 : R) else 1) •
            MvPolynomial.pderiv (Sum.inl s(t, k)) P)) := by
  unfold turnbullS symNormalOrder pderivSym
  rw [Finset.sum_mul, SigmaPoly, Finset.sum_mul, map_sum, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  set ck : R := if t = k then 2 else 1
  have h₁ : mulPoly (xSym u k) * (ck • pderivOp s(t, k)) * normalOrder (symVars n) P =
      ck • (mulPoly (MvPolynomial.X s(u, k)) * normalOrder (symVars n) P * pderivOp s(t, k)) +
        ck • (mulPoly (MvPolynomial.X s(u, k)) *
          normalOrder (symVars n) (MvPolynomial.pderiv (Sum.inl s(t, k)) P)) := by
    rw [xSym, mul_smul_comm, smul_mul_assoc, mul_assoc, pderivOp_mul_normalOrder,
      mul_add, smul_add, mul_assoc]
  have h₂ : ck • (mulPoly (MvPolynomial.X s(u, k)) * normalOrder (symVars n) P *
        pderivOp s(t, k)) =
      normalOrder (symVars n) (xVar s(u, k) * ySymScaled t k * P) := by
    rw [← normalOrder_xVar_mul,
      ← normalOrder_mul_yVar (nodup_symVars n) (mem_symVars n s(t, k)),
      ← map_smul]
    congr 1
    unfold ySymScaled
    change ck • (xVar s(u, k) * P * yVar s(t, k)) =
      xVar s(u, k) * (ck • yVar s(t, k)) * P
    rw [mul_smul_comm, smul_mul_assoc, mul_right_comm]
  have h₃ : ck • (mulPoly (MvPolynomial.X s(u, k)) *
        normalOrder (symVars n) (MvPolynomial.pderiv (Sum.inl s(t, k)) P)) =
      normalOrder (symVars n)
        (xVar s(u, k) * (ck • MvPolynomial.pderiv (Sum.inl s(t, k)) P)) := by
    rw [← normalOrder_xVar_mul, ← map_smul, mul_smul_comm]
  rw [h₁, h₂, h₃]

/-- Two-factor Turnbull commutation calculation (Section 5, lines 371--382), simultaneously proving
both the $t \ne p$ formula (lines 372--374) and the $t = p$ formula (lines 377--382). -/
theorem turnbull_two_factor_comm {n : ℕ} {R : Type*} [CommRing R] (s t p q : Fin n) :
    turnbullS (R := R) s t * turnbullS p q =
      symNormalOrder (SigmaPoly s t * SigmaPoly p q) +
        (if t = p then turnbullS s q else 0) +
        mulPoly (xSym s p) * pderivSym q t := by
  rw [← symNormalOrder_SigmaPoly p q, turnbullS_mul_symNormalOrder, add_assoc]
  congr 1
  simp_rw [scaled_pderiv_SigmaPoly, mul_add, Finset.sum_add_distrib, map_add]
  congr 1
  · by_cases htp : t = p
    · subst htp
      simp only [↓reduceIte]
      rw [← SigmaPoly, symNormalOrder_SigmaPoly]
    · have hpt : p ≠ t := fun h => htp h.symm
      simp only [htp, hpt, ↓reduceIte, mul_zero, Finset.sum_const_zero, map_zero]
  · have hsum : (∑ k : Fin n, xVar (R := R) s(s, k) *
        (if p = k then ySymScaled q t else 0)) = xVar s(s, p) * ySymScaled q t := by
      have hite : ∀ k : Fin n,
          xVar (R := R) s(s, k) * (if p = k then ySymScaled q t else 0) =
            if k = p then xVar s(s, k) * ySymScaled q t else 0 := by
        intro k
        by_cases hkp : k = p
        · subst hkp
          simp only [↓reduceIte]
        · have hpk : p ≠ k := fun h => hkp h.symm
          simp only [hkp, hpk, ↓reduceIte, mul_zero]
      simp_rw [hite]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    unfold symNormalOrder ySymScaled pderivSym xSym
    rw [mul_smul_comm, map_smul,
      normalOrder_mul_yVar (nodup_symVars n) (mem_symVars n s(q, t)),
      ← mul_one (xVar s(s, p)), normalOrder_xVar_mul, normalOrder_one, mul_one, mul_smul_comm]

/-! ### Configuration Operators $\Sigma(\sigma, \varphi, m)$ (Section 5, lines 349--357) -/

/-- Configuration polynomial factor $\tilde{\Sigma}_{\sigma(i)i}$ (Section 5, lines 354--357):
equals $\Sigma_{\sigma(i)i}$ when $i \ne \sigma(i)$ or $\varphi(i) = i$, and $1$ otherwise. -/
noncomputable def tildeSigmaPoly {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) (i : Fin n) : SymBipoly n R :=
  if i ≠ c.σ i ∨ c.φ i = i then SigmaPoly (c.σ i) i else 1

theorem tildeSigmaPoly_eq_ite_phi {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) (i : Fin n) :
    tildeSigmaPoly (R := R) c i = if c.φ i = i then SigmaPoly (c.σ i) i else 1 := by
  unfold tildeSigmaPoly
  have heq : (i ≠ c.σ i ∨ c.φ i = i) ↔ c.φ i = i := by
    constructor
    · rintro (hne | hφ)
      · exact c.φ_nonfix i hne.symm
      · exact hφ
    · exact Or.inr
  by_cases h : c.φ i = i
  · have h' : i ≠ c.σ i ∨ c.φ i = i := heq.mpr h
    split_ifs
    rfl
  · have h' : ¬ (i ≠ c.σ i ∨ c.φ i = i) := fun hor => h (heq.mp hor)
    split_ifs
    rfl

/-- Left operator product $\tilde{\Sigma}_{\sigma(s-1), s-1}(\partial) \cdots
\tilde{\Sigma}_{\sigma(r), r}(\partial)$ over $r \le i < s$ in descending index order. -/
noncomputable def turnbullLeftRange {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) : ℕ → ℕ → SymDiffOp n R
  | _, 0 => 1
  | r, s + 1 =>
      if h : r ≤ s ∧ s < n then
        symNormalOrder (tildeSigmaPoly (R := R) c ⟨s, h.2⟩) * turnbullLeftRange c r s
      else
        turnbullLeftRange c r s

@[simp]
theorem turnbullLeftRange_self {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) (r : ℕ) :
    turnbullLeftRange (R := R) c r r = 1 := by
  have aux : ∀ s : ℕ, s ≤ r → turnbullLeftRange (R := R) c r s = 1 := by
    intro s hsr
    induction s with
    | zero => rfl
    | succ t iht =>
      have hnot : ¬ (r ≤ t ∧ t < n) := fun h => Nat.not_lt_of_ge h.1 hsr
      conv_lhs => unfold turnbullLeftRange
      split_ifs
      exact iht (Nat.le_of_succ_le hsr)
  exact aux r (le_refl r)

theorem turnbullLeftRange_succ {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) {r s : ℕ} (hrs : r ≤ s) (hsn : s < n) :
    turnbullLeftRange (R := R) c r (s + 1) =
      symNormalOrder (tildeSigmaPoly c ⟨s, hsn⟩) * turnbullLeftRange c r s := by
  have h : r ≤ s ∧ s < n := ⟨hrs, hsn⟩
  conv_lhs => unfold turnbullLeftRange
  split_ifs
  rfl

theorem turnbullLeftRange_split {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) (r : Fin n) :
    turnbullLeftRange (R := R) c r.val n =
      turnbullLeftRange c (r.val + 1) n * symNormalOrder (tildeSigmaPoly c r) := by
  have aux : ∀ s : ℕ, r.val + 1 ≤ s → s ≤ n →
      turnbullLeftRange (R := R) c r.val s =
        turnbullLeftRange c (r.val + 1) s * symNormalOrder (tildeSigmaPoly c r) := by
    intro s hrs hsn
    induction s with
    | zero => exact False.elim (Nat.not_succ_le_zero r.val hrs)
    | succ t iht =>
      rcases eq_or_lt_of_le hrs with heq | hlt
      · have htr : t = r.val := Nat.succ.inj heq.symm
        subst htr
        rw [turnbullLeftRange_succ c (le_refl r.val) r.isLt, turnbullLeftRange_self,
          turnbullLeftRange_self, mul_one, one_mul]
      · have hr1t : r.val + 1 ≤ t := Nat.le_of_lt_succ hlt
        have hrt : r.val ≤ t := le_trans (Nat.le_succ r.val) hr1t
        have htn : t < n := hsn
        rw [turnbullLeftRange_succ c hrt htn, turnbullLeftRange_succ c hr1t htn,
          iht hr1t (le_of_lt htn), mul_assoc]
  exact aux n (Nat.succ_le_of_lt r.isLt) (le_refl n)

theorem turnbullLeftRange_congr_ge {n : ℕ} {R : Type*} [CommRing R]
    {c₁ c₂ : CapelliConfig n} {r s : ℕ}
    (hσ : ∀ k : Fin n, r ≤ k.val → c₁.σ k = c₂.σ k)
    (hφ : ∀ k : Fin n, r ≤ k.val → c₁.φ k = c₂.φ k) :
    turnbullLeftRange (R := R) c₁ r s = turnbullLeftRange c₂ r s := by
  induction s with
  | zero => rfl
  | succ t iht =>
    by_cases h : r ≤ t ∧ t < n
    · rw [turnbullLeftRange_succ c₁ h.1 h.2, turnbullLeftRange_succ c₂ h.1 h.2, iht]
      congr 2
      rw [tildeSigmaPoly_eq_ite_phi, tildeSigmaPoly_eq_ite_phi,
        hσ ⟨t, h.2⟩ h.1, hφ ⟨t, h.2⟩ h.1]
    · have h₁ : turnbullLeftRange (R := R) c₁ r (t + 1) = turnbullLeftRange c₁ r t := by
        conv_lhs => unfold turnbullLeftRange
        split_ifs
        rfl
      have h₂ : turnbullLeftRange (R := R) c₂ r (t + 1) = turnbullLeftRange c₂ r t := by
        conv_lhs => unfold turnbullLeftRange
        split_ifs
        rfl
      rw [h₁, h₂, iht]

theorem turnbullLeftRange_zero_eq_list_prod {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) :
    turnbullLeftRange (R := R) c 0 n =
      ((List.finRange n).reverse.map fun i => symNormalOrder (tildeSigmaPoly c i)).prod := by
  have aux : ∀ s : ℕ, (hs : s ≤ n) →
      turnbullLeftRange (R := R) c 0 s =
        (((List.finRange s).map fun j : Fin s => (⟨j.val, lt_of_lt_of_le j.isLt hs⟩ : Fin n)
          ).reverse.map fun i => symNormalOrder (tildeSigmaPoly c i)).prod := by
    intro s hs
    induction s with
    | zero => rfl
    | succ t iht =>
      rw [turnbullLeftRange_succ c (Nat.zero_le t) hs, iht (le_of_lt hs),
        List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, List.map_map]
      congr 1
  rw [aux n (le_refl n)]
  have hfin : (List.finRange n).map (fun j : Fin n => (⟨j.val, j.isLt⟩ : Fin n)) =
      List.finRange n := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange]
    · intro idx h₁ h₂
      simp only [List.getElem_map, List.getElem_finRange]
  rw [hfin]

/-- Commutative right polynomial product $\prod_{i < r} \tilde{\Sigma}_{\sigma(i)i} \in R[x, y]$. -/
noncomputable def turnbullRightPoly {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) (r : ℕ) : SymBipoly n R :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), tildeSigmaPoly c i

@[simp]
theorem turnbullRightPoly_zero {n : ℕ} {R : Type*} [CommRing R] (c : CapelliConfig n) :
    turnbullRightPoly (R := R) c 0 = 1 := by
  unfold turnbullRightPoly
  convert Finset.prod_empty
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero,
    Finset.notMem_empty]

theorem turnbullRightPoly_succ {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) (r : Fin n) :
    turnbullRightPoly (R := R) c (r.val + 1) =
      tildeSigmaPoly c r * turnbullRightPoly c r.val := by
  unfold turnbullRightPoly
  have hset : Finset.univ.filter (fun i : Fin n => i.val < r.val + 1) =
      insert r (Finset.univ.filter (fun i : Fin n => i.val < r.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self i.val
      · exact Nat.lt_succ_of_lt hlt
  have hnot : r ∉ Finset.univ.filter (fun i : Fin n => i.val < r.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  rw [hset, Finset.prod_insert hnot]

/-- Hybrid Turnbull configuration differential operator $\Sigma(\sigma, \varphi, m)$
(Section 5, lines 350--352). -/
noncomputable def sigmaConfig {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) (r : ℕ) : SymDiffOp n R :=
  turnbullLeftRange c r n * symNormalOrder (turnbullRightPoly c r)

theorem sigmaConfig_def {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) (r : ℕ) :
    sigmaConfig (R := R) c r =
      turnbullLeftRange c r n * symNormalOrder (turnbullRightPoly c r) := rfl

/-! ### Sign-Reversing Involution $D$ and Lemma 4 (Section 5, lines 363--448) -/

/-- Fixed-point-free sign-reversing involution $(D\sigma, D\varphi)$ on $\mathcal{C}^{r+1}$
swapping inputs $j < r$ and $r$ (Section 5, lines 433--440; in the paper's exposition $j = 1$,
iterated over all $j < r$). Because every configuration in $\mathcal{C}^{r+1}$ satisfies
$\varphi(k) = k$ for all $k \le r$, $\varphi$ itself requires no modification. -/
def turnbullInvolution {n : ℕ} (r j : Fin n) (hjr : j < r)
    (c : CapelliConfig n) (hc : c.inStage (r.val + 1)) : CapelliConfig n where
  σ := c.σ * Equiv.swap j r
  φ := c.φ
  φ_le := c.φ_le
  φ_nonfix := fun k hne => by
    rcases lt_or_ge k.val (r.val + 1) with hk_lt | hk_ge
    · exact (CapelliConfig.inStage_iff_eq_lt (r.val + 1) c).mp hc k hk_lt
    · apply c.φ_nonfix k
      intro hfix
      apply hne
      have hkj : k ≠ j := Fin.ne_of_val_ne (ne_of_gt (lt_of_lt_of_le hjr
        (le_trans (Nat.le_succ r.val) hk_ge)))
      have hkr : k ≠ r := Fin.ne_of_val_ne (ne_of_gt hk_ge)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkj hkr, hfix]

theorem inStage_turnbullInvolution {n : ℕ} (r j : Fin n) (hjr : j < r)
    {c : CapelliConfig n} (hc : c.inStage (r.val + 1)) :
    (turnbullInvolution r j hjr c hc).inStage (r.val + 1) := by
  rw [CapelliConfig.inStage_iff_eq_lt] at hc ⊢
  exact hc

@[simp]
theorem turnbullInvolution_involutive {n : ℕ} (r j : Fin n) (hjr : j < r)
    (c : CapelliConfig n) (hc : c.inStage (r.val + 1)) :
    turnbullInvolution r j hjr (turnbullInvolution r j hjr c hc)
      (inStage_turnbullInvolution r j hjr hc) = c := by
  apply CapelliConfig.ext
  · dsimp only [turnbullInvolution]
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · rfl

theorem turnbullInvolution_sign {n : ℕ} (r j : Fin n) (hjr : j < r)
    (c : CapelliConfig n) (hc : c.inStage (r.val + 1)) :
    (turnbullInvolution r j hjr c hc).σ.sign = -c.σ.sign := by
  dsimp only [turnbullInvolution]
  rw [map_mul, Equiv.Perm.sign_swap (ne_of_lt hjr), mul_neg, mul_one]

/-- Symmetric cross-term operator arising at index $j < r$ when commuting $\Sigma_{\sigma(r)r}$
past $\prod_{i < r} \Sigma_{\sigma(i)i}$ (Section 5, lines 429--431). -/
noncomputable def turnbullCrossOp {n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig n) (r j : Fin n) : SymDiffOp n R :=
  let S := Finset.univ.filter (fun i : Fin n => i.val < r.val)
  turnbullLeftRange c (r.val + 1) n *
    symNormalOrder
      (xVar s(c.σ r, c.σ j) * ySymScaled j r * ∏ i ∈ S.erase j, SigmaPoly (c.σ i) i)

/-- Invariance of `turnbullCrossOp c r j` under `turnbullInvolution r j hjr` thanks to the
symmetry $x_{\sigma(r)\sigma(j)} = x_{\sigma(j)\sigma(r)}$ (Section 5, line 439). -/
theorem turnbullCrossOp_involution {n : ℕ} {R : Type*} [CommRing R]
    (r j : Fin n) (hjr : j < r) (c : CapelliConfig n) (hc : c.inStage (r.val + 1)) :
    turnbullCrossOp (R := R) (turnbullInvolution r j hjr c hc) r j =
      turnbullCrossOp c r j := by
  unfold turnbullCrossOp
  dsimp only
  congr 1
  · apply turnbullLeftRange_congr_ge
    · intro k hk
      have hkj : k ≠ j := Fin.ne_of_val_ne (ne_of_gt (lt_trans hjr hk))
      have hkr : k ≠ r := Fin.ne_of_val_ne (ne_of_gt hk)
      dsimp only [turnbullInvolution]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkj hkr]
    · intro _ _
      rfl
  · congr 1
    have hσ_r : (turnbullInvolution r j hjr c hc).σ r = c.σ j := by
      dsimp only [turnbullInvolution]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have hσ_j : (turnbullInvolution r j hjr c hc).σ j = c.σ r := by
      dsimp only [turnbullInvolution]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rw [hσ_r, hσ_j, xVar_symm]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hij, hi_S⟩
    have hir : i ≠ r := Fin.ne_of_val_ne (ne_of_lt (Finset.mem_filter.mp hi_S).2)
    have hσ_i : (turnbullInvolution r j hjr c hc).σ i = c.σ i := by
      dsimp only [turnbullInvolution]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hir]
    rw [hσ_i]

/-- Cancellation of the signed sum of `turnbullCrossOp c r j` over $\mathcal{C}^{r+1}$ via the
sign-reversing involution `turnbullInvolution` (Section 5, lines 439--440), valid in any
commutative ring `R` without characteristic hypotheses. -/
theorem sum_turnbullCrossOp_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (r j : Fin n) (hjr : j < r) :
    (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.inStage (r.val + 1)),
        c.σ.sign • turnbullCrossOp (R := R) c r j) = 0 := by
  let U := Finset.univ.filter (fun c : CapelliConfig n => c.inStage (r.val + 1))
  let Upos := U.filter (fun c => c.σ.sign = 1)
  let Uneg := U.filter (fun c => c.σ.sign = -1)
  have hpart : U = Upos ∪ Uneg := by
    ext c
    simp only [U, Upos, Uneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc
      rcases Int.units_eq_one_or c.σ.sign with hs | hs
      · exact Or.inl ⟨hc, hs⟩
      · exact Or.inr ⟨hc, hs⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩)
      · exact hc
      · exact hc
  have hdisj : Disjoint Upos Uneg := by
    rw [Finset.disjoint_left]
    intro c h₁ h₂
    have hs₁ : c.σ.sign = 1 := (Finset.mem_filter.mp h₁).2
    have hs₂ : c.σ.sign = -1 := (Finset.mem_filter.mp h₂).2
    have hcontra : (1 : ℤˣ) = -1 := hs₁.symm.trans hs₂
    exact absurd (congrArg Units.val hcontra) (by decide)
  change (∑ c ∈ U, c.σ.sign • turnbullCrossOp (R := R) c r j) = 0
  rw [hpart, Finset.sum_union hdisj]
  have hpos_sum : (∑ c ∈ Upos, c.σ.sign • turnbullCrossOp (R := R) c r j) =
      ∑ c ∈ Upos, turnbullCrossOp (R := R) c r j := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [(Finset.mem_filter.mp hc).2, one_smul]
  have hneg_sum : (∑ c ∈ Uneg, c.σ.sign • turnbullCrossOp (R := R) c r j) =
      -(∑ c ∈ Uneg, turnbullCrossOp (R := R) c r j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    rw [(Finset.mem_filter.mp hc).2, Units.smul_def, Units.val_neg, Units.val_one,
      neg_one_zsmul]
  -- Bijection between `Upos` and `Uneg` via `turnbullInvolution`:
  have hbij : (∑ c ∈ Upos, turnbullCrossOp (R := R) c r j) =
      ∑ c ∈ Uneg, turnbullCrossOp (R := R) c r j := by
    refine Finset.sum_bij (fun c hc =>
      turnbullInvolution r j hjr c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2)
      ?_ ?_ ?_ ?_
    · intro c hc
      have hU := (Finset.mem_filter.mp hc).1
      have hstage := (Finset.mem_filter.mp hU).2
      have hs := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, inStage_turnbullInvolution r j hjr hstage⟩, ?_⟩
      rw [turnbullInvolution_sign, hs]
    · intro c₁ hc₁ c₂ hc₂ heq
      have hs₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2
      have hs₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2
      have hinv₁ := turnbullInvolution_involutive r j hjr c₁ hs₁
      have hinv₂ := turnbullInvolution_involutive r j hjr c₂ hs₂
      calc c₁ = turnbullInvolution r j hjr (turnbullInvolution r j hjr c₁ hs₁)
            (inStage_turnbullInvolution r j hjr hs₁) := hinv₁.symm
        _ = turnbullInvolution r j hjr (turnbullInvolution r j hjr c₂ hs₂)
            (inStage_turnbullInvolution r j hjr hs₂) := by
          congr 1
        _ = c₂ := hinv₂
    · intro d hd
      have hUd := (Finset.mem_filter.mp hd).1
      have hsd_stage := (Finset.mem_filter.mp hUd).2
      have hsd_sign := (Finset.mem_filter.mp hd).2
      let c := turnbullInvolution r j hjr d hsd_stage
      have hc_pos : c ∈ Upos := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, inStage_turnbullInvolution r j hjr hsd_stage⟩, ?_⟩
        dsimp only [c]
        rw [turnbullInvolution_sign, hsd_sign, neg_neg]
      exact ⟨c, hc_pos, turnbullInvolution_involutive r j hjr d hsd_stage⟩
    · intro c hc
      have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      exact (turnbullCrossOp_involution r j hjr c hs).symm
  rw [hpos_sum, hneg_sum, hbij, add_neg_cancel]

/-- Fiberwise expansion of $\Sigma(c, r)$ for $c \in \mathcal{C}^{r+1}$ into $\Sigma(c, r + 1)$,
the partner configuration term (when $\sigma^{-1}(r) < r$), and the sum of symmetric cross-terms
`turnbullCrossOp c r j` over $j < r$. -/
theorem sigmaConfig_step_decomp {n : ℕ} {R : Type*} [CommRing R]
    (r : Fin n) {c : CapelliConfig n} (hc : c.inStage (r.val + 1)) :
    (∑ c' ∈ Finset.univ.filter
        (fun c' : CapelliConfig n => c'.inStage r.val ∧ lambdaStep r c' = c),
        c'.σ.sign • sigmaConfig (R := R) c' r.val) =
      c.σ.sign • sigmaConfig c (r.val + 1) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r.val),
          c.σ.sign • turnbullCrossOp c r j := by
  set S := Finset.univ.filter (fun i : Fin n => i.val < r.val)
  set P := turnbullRightPoly (R := R) c r.val
  have hφ_r : c.φ r = r :=
    (CapelliConfig.inStage_iff_eq_lt (r.val + 1) c).mp hc r (Nat.lt_succ_self r.val)
  have htilde_r : tildeSigmaPoly (R := R) c r = SigmaPoly (c.σ r) r := by
    rw [tildeSigmaPoly_eq_ite_phi]
    simp only [hφ_r, ↓reduceIte]
  have hP_prod : P = ∏ i ∈ S, SigmaPoly (c.σ i) i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hφ_i := (CapelliConfig.inStage_iff_eq_lt (r.val + 1) c).mp hc i
      (Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2)
    rw [tildeSigmaPoly_eq_ite_phi]
    simp only [hφ_i, ↓reduceIte]
  have hdc_r : sigmaConfig (R := R) c r.val =
      turnbullLeftRange c (r.val + 1) n * (turnbullS (c.σ r) r * symNormalOrder P) := by
    unfold sigmaConfig
    rw [turnbullLeftRange_split c r, htilde_r, symNormalOrder_SigmaPoly, mul_assoc]
  -- Expand the commutator derivative sum over `j ∈ S`:
  have hderiv_expand : (∑ k : Fin n, xVar s(c.σ r, k) *
      ((if r = k then (2 : R) else 1) • MvPolynomial.pderiv (Sum.inl s(r, k)) P)) =
      (∑ j ∈ S, if c.σ j = r then SigmaPoly (R := R) (c.σ r) j *
          ∏ i ∈ S.erase j, SigmaPoly (c.σ i) i else 0) +
        ∑ j ∈ S, xVar s(c.σ r, c.σ j) * ySymScaled j r *
          ∏ i ∈ S.erase j, SigmaPoly (c.σ i) i := by
    rw [hP_prod]
    have hk_term : ∀ k : Fin n,
        xVar s(c.σ r, k) * ((if r = k then (2 : R) else 1) •
          MvPolynomial.pderiv (Sum.inl s(r, k)) (∏ i ∈ S, SigmaPoly (R := R) (c.σ i) i)) =
        ∑ j ∈ S,
          ((if c.σ j = r then xVar s(c.σ r, k) * ySymScaled j k *
              ∏ i ∈ S.erase j, SigmaPoly (c.σ i) i else 0) +
           (if c.σ j = k then xVar s(c.σ r, k) * ySymScaled j r *
              ∏ i ∈ S.erase j, SigmaPoly (c.σ i) i else 0)) := by
      intro k
      rw [pderiv_finset_prod, Finset.smul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← smul_mul_assoc, scaled_pderiv_SigmaPoly, add_mul, mul_add]
      congr 1
      · split_ifs
        · rw [← mul_assoc]
        · rw [zero_mul, mul_zero]
      · split_ifs
        · rw [← mul_assoc]
        · rw [zero_mul, mul_zero]
    simp_rw [hk_term]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hcj : c.σ j = r
      · simp only [hcj, ↓reduceIte, ← Finset.sum_mul]
        rfl
      · simp only [hcj, ↓reduceIte, Finset.sum_const_zero]
    · apply Finset.sum_congr rfl
      intro j _
      have hite : ∀ k : Fin n,
          (if c.σ j = k then xVar (R := R) s(c.σ r, k) * ySymScaled j r *
              ∏ i ∈ S.erase j, SigmaPoly (c.σ i) i else 0) =
            if k = c.σ j then xVar s(c.σ r, k) * ySymScaled j r *
              ∏ i ∈ S.erase j, SigmaPoly (c.σ i) i else 0 := by
        intro k
        by_cases hk : k = c.σ j
        · subst hk
          simp only [↓reduceIte]
        · have hk' : c.σ j ≠ k := fun h => hk h.symm
          simp only [hk, hk', ↓reduceIte]
      simp_rw [hite]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcross_eq : turnbullLeftRange c (r.val + 1) n *
      symNormalOrder (∑ j ∈ S, xVar s(c.σ r, c.σ j) * ySymScaled j r *
        ∏ i ∈ S.erase j, SigmaPoly (R := R) (c.σ i) i) =
      ∑ j ∈ S, turnbullCrossOp c r j := by
    rw [map_sum, Finset.mul_sum]
    rfl
  by_cases hlt : c.σ.symm r < r
  · let j₀ := c.σ.symm r
    have hj₀_mem : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hlt⟩
    have hfirst : (∑ j ∈ S, if c.σ j = r then SigmaPoly (R := R) (c.σ r) j *
        ∏ i ∈ S.erase j, SigmaPoly (c.σ i) i else 0) =
        turnbullRightPoly (partnerConfig r c hc hlt) r.val := by
      rw [Finset.sum_eq_single j₀]
      · have hcj₀ : c.σ j₀ = r := Equiv.apply_symm_apply c.σ r
        simp only [hcj₀, ↓reduceIte]
        unfold turnbullRightPoly
        have hp_stage := inStage_partnerConfig r c hc hlt
        have hp_prod : (∏ i ∈ S, tildeSigmaPoly (R := R) (partnerConfig r c hc hlt) i) =
            ∏ i ∈ S, SigmaPoly ((partnerConfig r c hc hlt).σ i) i := by
          apply Finset.prod_congr rfl
          intro i hi
          have hφ_i := (CapelliConfig.inStage_iff_eq_lt r.val _).mp hp_stage i
            (Finset.mem_filter.mp hi).2
          rw [tildeSigmaPoly_eq_ite_phi]
          simp only [hφ_i, ↓reduceIte]
        rw [hp_prod, ← Finset.mul_prod_erase S _ hj₀_mem]
        congr 1
        · have hσ_j₀ : (partnerConfig r c hc hlt).σ j₀ = c.σ r := by
            simp only [partnerConfig_σ, j₀, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          rw [hσ_j₀]
        · apply Finset.prod_congr rfl
          intro i hi
          rcases Finset.mem_erase.mp hi with ⟨hi_ne_j₀, hi_S⟩
          have hi_ne_r : i ≠ r := Fin.ne_of_val_ne (ne_of_lt (Finset.mem_filter.mp hi_S).2)
          have hσ_i : (partnerConfig r c hc hlt).σ i = c.σ i := by
            simp only [partnerConfig_σ, j₀, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hi_ne_j₀ hi_ne_r]
          rw [hσ_i]
      · intro j _ hj_ne
        have hcj_ne : c.σ j ≠ r := by
          intro hcj
          apply hj_ne
          calc j = c.σ.symm (c.σ j) := (Equiv.symm_apply_apply c.σ j).symm
            _ = j₀ := congrArg c.σ.symm hcj
        simp only [hcj_ne, ↓reduceIte]
      · intro hj₀_not
        exact False.elim (hj₀_not hj₀_mem)
    have hp_dc : sigmaConfig (R := R) (partnerConfig r c hc hlt) r.val =
        turnbullLeftRange c (r.val + 1) n *
          symNormalOrder (turnbullRightPoly (partnerConfig r c hc hlt) r.val) := by
      unfold sigmaConfig
      congr 1
      rw [turnbullLeftRange_split (partnerConfig r c hc hlt) r]
      have hp_tilde : tildeSigmaPoly (R := R) (partnerConfig r c hc hlt) r = 1 := by
        rw [tildeSigmaPoly_eq_ite_phi]
        have hp_φ : (partnerConfig r c hc hlt).φ r ≠ r := by
          simp only [partnerConfig_φ, Function.update_self]
          exact ne_of_lt hlt
        simp only [hp_φ, ↓reduceIte]
      have hp_ge : turnbullLeftRange (R := R) (partnerConfig r c hc hlt) (r.val + 1) n =
          turnbullLeftRange c (r.val + 1) n := by
        apply turnbullLeftRange_congr_ge
        · intro k hk
          have hkr : k ≠ r := Fin.ne_of_val_ne (ne_of_gt hk)
          have hkj : k ≠ c.σ.symm r := Fin.ne_of_val_ne (ne_of_gt (lt_trans hlt hk))
          simp only [partnerConfig_σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkj hkr]
        · intro k hk
          have hkr : k ≠ r := Fin.ne_of_val_ne (ne_of_gt hk)
          simp only [partnerConfig_φ, Function.update_of_ne hkr]
      rw [hp_tilde, symNormalOrder, normalOrder_one, mul_one, hp_ge]
    have hsucc_P : SigmaPoly (R := R) (c.σ r) r * P = turnbullRightPoly c (r.val + 1) := by
      rw [turnbullRightPoly_succ, htilde_r]
    rw [fiber_lambdaStep_of_lt r hc hlt,
      Finset.sum_pair (partnerConfig_ne_self r c hc hlt).symm,
      partnerConfig_sign r c hc hlt, hdc_r, turnbullS_mul_symNormalOrder, hderiv_expand,
      hfirst, map_add, mul_add, mul_add, hsucc_P, ← sigmaConfig, ← hp_dc,
      hcross_eq, smul_add, smul_add, units_neg_smul, Finset.smul_sum]
    abel
  · have hge : r ≤ c.σ.symm r := le_of_not_gt hlt
    have hfirst0 : (∑ j ∈ S, if c.σ j = r then SigmaPoly (R := R) (c.σ r) j *
        ∏ i ∈ S.erase j, SigmaPoly (c.σ i) i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hcj_ne : c.σ j ≠ r := by
        intro hcj
        have hj_eq : j = c.σ.symm r := by
          calc j = c.σ.symm (c.σ j) := (Equiv.symm_apply_apply c.σ j).symm
            _ = c.σ.symm r := congrArg c.σ.symm hcj
        exact hlt (hj_eq ▸ (Finset.mem_filter.mp hj).2)
      simp only [hcj_ne, ↓reduceIte]
    have hsucc_P : SigmaPoly (R := R) (c.σ r) r * P = turnbullRightPoly c (r.val + 1) := by
      rw [turnbullRightPoly_succ, htilde_r]
    rw [fiber_lambdaStep_of_ge r hc hge, Finset.sum_singleton, hdc_r,
      turnbullS_mul_symNormalOrder, hderiv_expand, hfirst0, zero_add, hsucc_P,
      mul_add, ← sigmaConfig, hcross_eq, smul_add, Finset.smul_sum]

/-- **Lemma 4** (`arXiv:2006.10047v1`, Section 5, lines 363--366):
Summing over $\mathcal{C}^{r+1}$ cancels the symmetric cross-terms via `turnbullInvolution`, giving
$\sum_{c \in \mathcal{C}^{r+1}} (-1)^{c.\sigma} \Sigma(c, r + 1) =
\sum_{c' \in \mathcal{C}^r} (-1)^{c'.\sigma} \Sigma(c', r)$. -/
theorem turnbull_sum_step_lemma {n : ℕ} {R : Type*} [CommRing R] (r : Fin n) :
    (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.inStage (r.val + 1)),
        c.σ.sign • sigmaConfig (R := R) c (r.val + 1)) =
      ∑ c' ∈ Finset.univ.filter (fun c' : CapelliConfig n => c'.inStage r.val),
        c'.σ.sign • sigmaConfig (R := R) c' r.val := by
  let U_next := Finset.univ.filter (fun c : CapelliConfig n => c.inStage (r.val + 1))
  let U_curr := Finset.univ.filter (fun c' : CapelliConfig n => c'.inStage r.val)
  -- Partition `U_curr` into `lambdaStep r` fibers over `U_next`:
  have hpart : (∑ c' ∈ U_curr, c'.σ.sign • sigmaConfig (R := R) c' r.val) =
      ∑ c ∈ U_next,
        ∑ c' ∈ Finset.univ.filter
          (fun c' : CapelliConfig n => c'.inStage r.val ∧ lambdaStep r c' = c),
          c'.σ.sign • sigmaConfig (R := R) c' r.val := by
    have hmaps : ∀ c' ∈ U_curr, lambdaStep r c' ∈ U_next := by
      intro c' hc'
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, inStage_lambdaStep r (Finset.mem_filter.mp hc').2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    ext c'
    simp only [U_curr, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hpart]
  have hfib : ∀ c ∈ U_next,
      (∑ c' ∈ Finset.univ.filter
          (fun c' : CapelliConfig n => c'.inStage r.val ∧ lambdaStep r c' = c),
          c'.σ.sign • sigmaConfig (R := R) c' r.val) =
        c.σ.sign • sigmaConfig c (r.val + 1) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r.val),
            c.σ.sign • turnbullCrossOp c r j := by
    intro c hc
    exact sigmaConfig_step_decomp r (Finset.mem_filter.mp hc).2
  rw [Finset.sum_congr rfl hfib, Finset.sum_add_distrib, Finset.sum_comm]
  have hcross0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r.val),
      ∑ c ∈ U_next, c.σ.sign • turnbullCrossOp (R := R) c r j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact sum_turnbullCrossOp_eq_zero r j (Finset.mem_filter.mp hj).2
  rw [hcross0, add_zero]

/-! ### Deriving Turnbull's Identity (Section 5, line 344) -/

/-- Summing $\Sigma(\sigma, \varphi, 0)$ over all $\varphi$ for a fixed permutation $\sigma$. -/
theorem sum_sigmaConfig_zero_of_perm {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) :
    (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.σ = σ),
        sigmaConfig (R := R) c 0) =
      ((List.finRange n).reverse.map fun i =>
        turnbullS (σ i) i + if σ i = i then (i.val : SymDiffOp n R) else 0).prod := by
  let T : Fin n → Type := fun i => {k : Fin n // k ≤ i ∧ (σ i ≠ i → k = i)}
  let e : {c : CapelliConfig n // c.σ = σ} ≃ ((i : Fin n) → T i) :=
    { toFun := fun c i =>
        ⟨c.1.φ i, ⟨c.1.φ_le i, fun hne => c.1.φ_nonfix i (by rwa [c.2])⟩⟩
      invFun := fun g =>
        ⟨⟨σ, fun i => (g i).1, fun i => (g i).2.1, fun i hne => (g i).2.2 hne⟩, rfl⟩
      left_inv := fun ⟨c, hc⟩ => Subtype.ext (CapelliConfig.ext hc.symm rfl)
      right_inv := fun _ => rfl }
  have hterm : ∀ c : {c : CapelliConfig n // c.σ = σ},
      sigmaConfig (R := R) c.1 0 =
        ((List.finRange n).reverse.map fun i =>
          if (e c i).1 = i then turnbullS (σ i) i else 1).prod := by
    intro ⟨c, hc⟩
    unfold sigmaConfig
    rw [turnbullRightPoly_zero, symNormalOrder, normalOrder_one, mul_one,
      turnbullLeftRange_zero_eq_list_prod]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [tildeSigmaPoly_eq_ite_phi]
    change normalOrder (symVars n) (if c.φ i = i then SigmaPoly (c.σ i) i else 1) =
      if c.φ i = i then turnbullS (σ i) i else 1
    by_cases hφ : c.φ i = i
    · simp only [hφ, ↓reduceIte, hc]
      exact symNormalOrder_SigmaPoly (σ i) i
    · simp only [hφ, ↓reduceIte, normalOrder_one]
  let S_perm := Finset.univ.filter (fun c : CapelliConfig n => c.σ = σ)
  change (∑ c ∈ S_perm, sigmaConfig (R := R) c 0) = _
  rw [← Finset.sum_coe_sort S_perm]
  have hsub : (∑ x : S_perm, sigmaConfig (R := R) x.1 0) =
      ∑ c : {c : CapelliConfig n // c.σ = σ}, sigmaConfig (R := R) c.1 0 := by
    let e_mem : S_perm ≃ {c : CapelliConfig n // c.σ = σ} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Equiv.sum_comp e_mem fun c => sigmaConfig c.1 0
  rw [hsub]
  simp_rw [hterm]
  rw [← Equiv.sum_comp e.symm]
  simp_rw [Equiv.apply_symm_apply]
  rw [sum_pi_finRange_reverse_prod T (fun i t => if t.1 = i then turnbullS (σ i) i else 1)]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hfix : σ i = i
  · simp only [hfix, ↓reduceIte]
    let top : T i := ⟨i, ⟨le_refl i, fun hne => False.elim (hne hfix)⟩⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ top)]
    have htop : (if top.1 = i then turnbullS (R := R) i i else 1) = turnbullS i i := by
      simp only [top, ↓reduceIte]
    have herase_val : ∀ t ∈ Finset.univ.erase top,
        (if t.1 = i then turnbullS (R := R) i i else 1) = 1 := by
      intro t ht
      have hne_top : t ≠ top := (Finset.mem_erase.mp ht).1
      have hne_val : t.1 ≠ i := fun h => hne_top (Subtype.ext h)
      simp only [hne_val, ↓reduceIte]
    rw [htop, Finset.sum_congr rfl herase_val, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ top), Finset.card_univ]
    have hcard_Ti : Fintype.card (T i) = i.val + 1 := by
      let eTi : T i ≃ Fin (i.val + 1) :=
        { toFun := fun k => ⟨k.1.val, Nat.lt_succ_of_le k.2.1⟩
          invFun := fun b =>
            ⟨⟨b.val, lt_of_lt_of_le b.isLt i.isLt⟩,
              ⟨Nat.le_of_lt_succ b.isLt, fun hne => False.elim (hne hfix)⟩⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Fin.ext rfl }
      rw [Fintype.card_congr eTi, Fintype.card_fin]
    rw [hcard_Ti, Nat.add_sub_cancel, nsmul_one]
  · simp only [hfix, ↓reduceIte, add_zero]
    let _ : Unique (T i) :=
      { default := ⟨i, ⟨le_refl i, fun _ => rfl⟩⟩
        uniq := fun k => Subtype.ext (k.2.2 hfix) }
    rw [Fintype.sum_unique]
    have hdef : (default : T i).1 = i := rfl
    simp only [hdef, ↓reduceIte]

/-- Symmetric index-reversal involution `s(i, j) ↦ s(Fin.rev i, Fin.rev j)` on `Sym2 (Fin n)`. -/
def symRevEquiv (n : ℕ) : SymVar n ≃ SymVar n where
  toFun := Sym2.map (finRevPerm n)
  invFun := Sym2.map (finRevPerm n)
  left_inv z := by
    induction z using Sym2.ind with
    | _ a b =>
      change s(Fin.rev (Fin.rev a), Fin.rev (Fin.rev b)) = s(a, b)
      rw [Fin.rev_rev, Fin.rev_rev]
  right_inv z := by
    induction z using Sym2.ind with
    | _ a b =>
      change s(Fin.rev (Fin.rev a), Fin.rev (Fin.rev b)) = s(a, b)
      rw [Fin.rev_rev, Fin.rev_rev]

@[simp]
theorem symRevEquiv_apply_mk {n : ℕ} (i j : Fin n) :
    symRevEquiv n s(i, j) = s(Fin.rev i, Fin.rev j) := rfl

@[simp]
theorem symRevEquiv_apply_self {n : ℕ} (z : SymVar n) :
    symRevEquiv n (symRevEquiv n z) = z := by
  induction z using Sym2.ind with
  | _ a b => simp only [symRevEquiv_apply_mk, Fin.rev_rev]

/-- Polynomial algebra involution induced by `symRevEquiv n`. -/
noncomputable def symRevAlgEquiv (n : ℕ) (R : Type*) [CommRing R] :
    SymPoly n R ≃ₐ[R] SymPoly n R :=
  MvPolynomial.renameEquiv R (symRevEquiv n)

@[simp]
theorem symRevAlgEquiv_apply_self {n : ℕ} {R : Type*} [CommRing R] (f : SymPoly n R) :
    symRevAlgEquiv n R (symRevAlgEquiv n R f) = f := by
  change MvPolynomial.rename (symRevEquiv n) (MvPolynomial.rename (symRevEquiv n) f) = f
  rw [MvPolynomial.rename_rename]
  have hcomp : (symRevEquiv n ∘ symRevEquiv n) = id := funext symRevEquiv_apply_self
  rw [hcomp, MvPolynomial.rename_id]
  rfl

/-- Ring automorphism of `SymDiffOp n R` induced by conjugating with `symRevAlgEquiv`. -/
noncomputable def conjSymRev {n : ℕ} {R : Type*} [CommRing R] :
    SymDiffOp n R →+* SymDiffOp n R where
  toFun T := (symRevAlgEquiv n R).toLinearMap * T * (symRevAlgEquiv n R).toLinearMap
  map_one' := LinearMap.ext symRevAlgEquiv_apply_self
  map_mul' S T := by
    apply LinearMap.ext
    intro f
    change symRevAlgEquiv n R ((S * T) (symRevAlgEquiv n R f)) =
      symRevAlgEquiv n R (S (symRevAlgEquiv n R
        (symRevAlgEquiv n R (T (symRevAlgEquiv n R f)))))
    rw [symRevAlgEquiv_apply_self]
    rfl
  map_zero' := by simp only [mul_zero, zero_mul]
  map_add' _ _ := by simp only [mul_add, add_mul]

private theorem conjSymRev_mulPoly {n : ℕ} {R : Type*} [CommRing R] (g : SymPoly n R) :
    conjSymRev (mulPoly g) = mulPoly (symRevAlgEquiv n R g) := by
  apply LinearMap.ext
  intro f
  change symRevAlgEquiv n R (g * symRevAlgEquiv n R f) = symRevAlgEquiv n R g * f
  rw [map_mul, symRevAlgEquiv_apply_self]

private theorem conjSymRev_pderivOp {n : ℕ} {R : Type*} [CommRing R] (z : SymVar n) :
    conjSymRev (pderivOp (R := R) z) = pderivOp (symRevEquiv n z) := by
  apply LinearMap.ext
  intro f
  change MvPolynomial.rename (symRevEquiv n)
      (MvPolynomial.pderiv z (symRevAlgEquiv n R f)) =
    MvPolynomial.pderiv (symRevEquiv n z) f
  rw [← MvPolynomial.pderiv_rename (symRevEquiv n).injective]
  change MvPolynomial.pderiv (symRevEquiv n z)
      (symRevAlgEquiv n R (symRevAlgEquiv n R f)) = _
  rw [symRevAlgEquiv_apply_self]

private theorem conjSymRev_smul {n : ℕ} {R : Type*} [CommRing R] (r : R) (T : SymDiffOp n R) :
    conjSymRev (r • T) = r • conjSymRev T := by
  apply LinearMap.ext
  intro f
  change symRevAlgEquiv n R (r • T (symRevAlgEquiv n R f)) =
    r • symRevAlgEquiv n R (T (symRevAlgEquiv n R f))
  exact map_smul (symRevAlgEquiv n R) r _

private theorem conjSymRev_turnbullS_rev {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    conjSymRev (turnbullS (R := R) (Fin.rev i) (Fin.rev j)) = turnbullS i j := by
  unfold turnbullS
  rw [map_sum]
  -- Reindex `k` by `finRevPerm n`:
  rw [← Equiv.sum_comp (finRevPerm n)]
  apply Finset.sum_congr rfl
  intro k _
  rw [finRevPerm_apply, map_mul, conjSymRev_mulPoly]
  have hx : symRevAlgEquiv n R (xSym (Fin.rev i) (Fin.rev k)) = xSym i k := by
    change MvPolynomial.rename (symRevEquiv n) (MvPolynomial.X s(Fin.rev i, Fin.rev k)) =
      MvPolynomial.X s(i, k)
    rw [MvPolynomial.rename_X, symRevEquiv_apply_mk, Fin.rev_rev, Fin.rev_rev]
  have hp : conjSymRev (pderivSym (R := R) (Fin.rev j) (Fin.rev k)) = pderivSym j k := by
    unfold pderivSym
    rw [conjSymRev_smul, conjSymRev_pderivOp, symRevEquiv_apply_mk, Fin.rev_rev, Fin.rev_rev]
    congr 1
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
    · have hrev_ne : Fin.rev j ≠ Fin.rev k := fun h => hjk (Fin.rev_inj.mp h)
      simp only [hjk, hrev_ne, ↓reduceIte]
  rw [hx, hp]

private theorem conjSymRev_symEvalPDeriv {n : ℕ} {R : Type*} [CommRing R] (H : SymPoly n R) :
    conjSymRev (symEvalPDeriv H) = symEvalPDeriv (symRevAlgEquiv n R H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have hC₁ : symEvalPDeriv (MvPolynomial.C a : SymPoly n R) = a • 1 := by
      change normalOrder (symVars n) (inrEmbed (MvPolynomial.C a)) = a • 1
      rw [inrEmbed_def, MvPolynomial.rename_C, normalOrder_C]
    have hC₂ : symRevAlgEquiv n R (MvPolynomial.C a) = MvPolynomial.C a :=
      MvPolynomial.rename_C (symRevEquiv n) a
    rw [hC₂, hC₁, conjSymRev_smul, map_one]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p z hp =>
    have hX : symRevAlgEquiv n R (MvPolynomial.X z) = MvPolynomial.X (symRevEquiv n z) :=
      MvPolynomial.rename_X (symRevEquiv n) z
    have hz₁ : symEvalPDeriv (MvPolynomial.X z : SymPoly n R) = pderivOp z :=
      evalPDeriv_X (symVars n) (nodup_symVars n) (mem_symVars n) z
    have hz₂ : symEvalPDeriv (MvPolynomial.X (symRevEquiv n z) : SymPoly n R) =
        pderivOp (symRevEquiv n z) :=
      evalPDeriv_X (symVars n) (nodup_symVars n) (mem_symVars n) (symRevEquiv n z)
    rw [map_mul, map_mul, hp, hz₁, conjSymRev_pderivOp, map_mul, hX, map_mul, hz₂]

/-- Simultaneous permutation of both rows and columns of an $n \times n$ matrix by `finRevPerm n`
preserves `Matrix.det`. -/
private theorem det_submatrix_rev_both {B : Type*} [CommRing B] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) B) :
    Matrix.det (M.submatrix (finRevPerm n) (finRevPerm n)) = Matrix.det M := by
  have hsplit : M.submatrix (finRevPerm n) (finRevPerm n) =
      (M.submatrix (finRevPerm n) id).submatrix id (finRevPerm n) := by
    apply Matrix.ext
    intro i j
    rfl
  rw [hsplit]
  have hcol : Matrix.det ((M.submatrix (finRevPerm n) id).submatrix id (finRevPerm n)) =
      (finRevPerm n).sign • Matrix.det (M.submatrix (finRevPerm n) id) := by
    have htr : (M.submatrix (finRevPerm n) id).submatrix id (finRevPerm n) =
        ((M.submatrix (finRevPerm n) id).transpose.submatrix (finRevPerm n) id).transpose := by
      apply Matrix.ext
      intro i j
      rfl
    rw [htr, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose,
      Units.smul_def, zsmul_eq_mul]
  rw [hcol, Matrix.det_permute, Units.smul_def, zsmul_eq_mul, ← mul_assoc]
  have hsq : ((finRevPerm n).sign : B) * ((finRevPerm n).sign : B) = 1 := by
    have hu : ((finRevPerm n).sign : ℤ) * ((finRevPerm n).sign : ℤ) = 1 := by
      rw [← Units.val_mul, ← sq, Int.units_sq, Units.val_one]
    rw [← Int.cast_mul, hu, Int.cast_one]
  rw [hsq, one_mul]

/-- **Turnbull's Identity** (`arXiv:2006.10047v1`, Section 5, line 344, with the sharp `+` diagonal
shift proved by Lemma 4):
Over the symmetric indeterminate ring $R[x_{ij} : x_{ij} = x_{ji}]$,
$$\mathrm{colDet}\bigl(S_{ij} + \delta_{ij}(n - 1 - i)\bigr) =
\det(x_{ij}) \cdot \det\bigl((1 + \delta_{jk}) \tfrac{\partial}{\partial x_{jk}}\bigr).$$ -/
theorem turnbull_identity (n : ℕ) (R : Type*) [CommRing R] :
    colDet (turnbullMatrix n R) =
      mulPoly (Matrix.det (xSymMatrix n R)) * colDet (pderivSymMatrix n R) := by
  -- Step 1: Telescope Lemma 4 from `r = 0` to `r = n`.
  have htele : ∀ r : ℕ, r ≤ n →
      (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.inStage r),
          c.σ.sign • sigmaConfig (R := R) c r) =
        ∑ c : CapelliConfig n, c.σ.sign • sigmaConfig (R := R) c 0 := by
    intro r hrn
    induction r with
    | zero =>
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, CapelliConfig.inStage_zero]
    | succ t iht =>
      rw [turnbull_sum_step_lemma ⟨t, hrn⟩]
      exact iht (le_of_lt hrn)
  have hn_eq_0 := htele n (le_refl n)
  -- Step 2: Identify the stage-0 sum with `colDet` of the `Fin.rev`-shifted Turnbull matrix.
  have hrhs_rev : (∑ c : CapelliConfig n, c.σ.sign • sigmaConfig (R := R) c 0) =
      colDet (fun i j : Fin n =>
        turnbullS (Fin.rev i) (Fin.rev j) +
          if i = j then ((n - 1 - i.val : ℕ) : SymDiffOp n R) else 0) := by
    have hrev_eq : colDet (fun i j : Fin n =>
        turnbullS (Fin.rev i) (Fin.rev j) +
          if i = j then ((n - 1 - i.val : ℕ) : SymDiffOp n R) else 0) =
        revColDet (fun i j : Fin n =>
          turnbullS i j + if i = j then (j.val : SymDiffOp n R) else 0) := by
      rw [revColDet_eq_colDet_rev]
      congr 1
      funext i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Fin.val_rev]
        have hsub_eq : n - 1 - i.val = n - (i.val + 1) := by omega
        rw [hsub_eq]
      · have hrev_ne : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_inj.mp h)
        simp only [hij, hrev_ne, ↓reduceIte]
    rw [hrev_eq]
    rw [revColDet_def]
    rw [← Finset.sum_fiberwise_of_maps_to (g := CapelliConfig.σ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro σ _
    have hpull : (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.σ = σ),
        c.σ.sign • sigmaConfig (R := R) c 0) =
        σ.sign • ∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.σ = σ),
          sigmaConfig (R := R) c 0 := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [(Finset.mem_filter.mp hc).2]
    rw [hpull, sum_sigmaConfig_zero_of_perm σ]
  -- Step 3: Identify the stage-n sum with `symNormalOrder (det SigmaPoly)`.
  have hlhs_det : (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.inStage n),
      c.σ.sign • sigmaConfig (R := R) c n) =
      symNormalOrder (Matrix.det (Matrix.of fun i j : Fin n => SigmaPoly (R := R) i j)) := by
    have hbij : (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.inStage n),
        c.σ.sign • sigmaConfig (R := R) c n) =
        ∑ σ : Equiv.Perm (Fin n),
          σ.sign • sigmaConfig (R := R) (CapelliConfig.ofPerm σ) n := by
      refine Finset.sum_bij (fun c _ => c.σ) ?_ ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ hσ
        have hf₁ : c₁.inFinal := (Finset.mem_filter.mp hc₁).2
        have hf₂ : c₂.inFinal := (Finset.mem_filter.mp hc₂).2
        refine CapelliConfig.ext hσ ?_
        funext k
        rw [(CapelliConfig.inFinal_iff_eq_id c₁).mp hf₁ k,
          (CapelliConfig.inFinal_iff_eq_id c₂).mp hf₂ k]
      · intro σ _
        refine ⟨CapelliConfig.ofPerm σ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, CapelliConfig.inFinal_ofPerm σ⟩, rfl⟩
      · intro c hc
        have hf : c.inFinal := (Finset.mem_filter.mp hc).2
        have heq_c : c = CapelliConfig.ofPerm c.σ := by
          refine CapelliConfig.ext rfl ?_
          funext k
          exact (CapelliConfig.inFinal_iff_eq_id c).mp hf k
        conv_lhs => rw [heq_c]
        rfl
    rw [hbij, Matrix.det_apply, map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    congr 1
    unfold sigmaConfig
    rw [turnbullLeftRange_self, one_mul]
    congr 1
    unfold turnbullRightPoly
    have huniv : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact i.isLt
    rw [huniv]
    apply Finset.prod_congr rfl
    intro i _
    rw [tildeSigmaPoly_eq_ite_phi, CapelliConfig.ofPerm_φ, CapelliConfig.ofPerm_σ]
    simp only [↓reduceIte, Matrix.of_apply]
  -- Step 4: Factor `Matrix.of SigmaPoly` as `X_sym * Y_symScaledᵀ` and apply `conjSymRev`.
  let YMat : Matrix (Fin n) (Fin n) (SymPoly n R) :=
    Matrix.of fun j k => ySymScaledPoly j k
  have hSigma_mul : (Matrix.of fun i j : Fin n => SigmaPoly (R := R) i j) =
      RingHom.mapMatrix inlEmbed.toRingHom (xSymMatrix n R) *
        (RingHom.mapMatrix inrEmbed.toRingHom YMat).transpose := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, xSymMatrix, YMat, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, xSym, inlEmbed_X, ySymScaledPoly, map_smul, inrEmbed_X, SigmaPoly,
      ySymScaled]
  have hdet_pure : symNormalOrder
      (Matrix.det (Matrix.of fun i j : Fin n => SigmaPoly (R := R) i j)) =
      mulPoly (Matrix.det (xSymMatrix n R)) * symEvalPDeriv (Matrix.det YMat) := by
    rw [hSigma_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, ← RingHom.map_det]
    exact normalOrder_pure_mul (symVars n) (nodup_symVars n) (mem_symVars n) _ _
  have hconj := congrArg conjSymRev (hlhs_det.symm.trans (hn_eq_0.trans hrhs_rev)).symm
  rw [ringHom_colDet] at hconj
  have hlhs_clean : colDet (fun i j : Fin n =>
      conjSymRev (turnbullS (Fin.rev i) (Fin.rev j) +
        if i = j then ((n - 1 - i.val : ℕ) : SymDiffOp n R) else 0)) =
      colDet (turnbullMatrix n R) := by
    congr 1
    funext i j
    rw [map_add, conjSymRev_turnbullS_rev]
    unfold turnbullMatrix
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_natCast]
    · simp only [hij, ↓reduceIte, map_zero]
  rw [← hlhs_clean, hconj, hdet_pure, map_mul, conjSymRev_mulPoly, conjSymRev_symEvalPDeriv]
  -- Both `det (xSymMatrix n R)` and `det YMat` are invariant under `symRevAlgEquiv`:
  let ρ : SymPoly n R →+* SymPoly n R := (symRevAlgEquiv n R).toRingEquiv.toRingHom
  have hx_inv : symRevAlgEquiv n R (Matrix.det (xSymMatrix n R)) =
      Matrix.det (xSymMatrix n R) := by
    change ρ (Matrix.det (xSymMatrix n R)) = _
    rw [RingHom.map_det]
    have hsub : RingHom.mapMatrix ρ (xSymMatrix n R) =
        (xSymMatrix n R).submatrix (finRevPerm n) (finRevPerm n) := by
      apply Matrix.ext
      intro i j
      change MvPolynomial.rename (symRevEquiv n) (MvPolynomial.X s(i, j)) =
        MvPolynomial.X s(Fin.rev i, Fin.rev j)
      rw [MvPolynomial.rename_X, symRevEquiv_apply_mk]
    rw [hsub, det_submatrix_rev_both]
  have hy_inv : symRevAlgEquiv n R (Matrix.det YMat) = Matrix.det YMat := by
    change ρ (Matrix.det YMat) = _
    rw [RingHom.map_det]
    have hsub : RingHom.mapMatrix ρ YMat =
        YMat.submatrix (finRevPerm n) (finRevPerm n) := by
      apply Matrix.ext
      intro j k
      change symRevAlgEquiv n R ((if j = k then (2 : R) else 1) • MvPolynomial.X s(j, k)) =
        (if Fin.rev j = Fin.rev k then (2 : R) else 1) •
          MvPolynomial.X s(Fin.rev j, Fin.rev k)
      rw [map_smul]
      have hX : symRevAlgEquiv n R (MvPolynomial.X s(j, k)) =
          MvPolynomial.X s(Fin.rev j, Fin.rev k) :=
        MvPolynomial.rename_X (symRevEquiv n) s(j, k)
      rw [hX]
      congr 1
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
      · have hrev_ne : Fin.rev j ≠ Fin.rev k := fun h => hjk (Fin.rev_inj.mp h)
        simp only [hjk, hrev_ne, ↓reduceIte]
    rw [hsub, det_submatrix_rev_both]
  rw [hx_inv, hy_inv, map_det_eq_colDet symEvalPDeriv YMat]
  congr 2
  funext j k
  simp only [YMat, Matrix.of_apply, symEvalPDeriv_ySymScaledPoly, pderivSymMatrix]

end Papers.arxiv_2006_10047
