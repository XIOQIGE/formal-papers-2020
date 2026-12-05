module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "A bijection proof of the Capelli's identity", arXiv:2006.10047 (v1),
https://arxiv.org/abs/2006.10047. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2006_10047.CapelliCauchyBinet
public import Papers.arxiv_2006_10047.TurnbullIdentity
public import Papers.arxiv_2006_10047.CayleyIdentity

/-! # Source Discrepancy Counterexamples and Concrete Joint Witnesses

This module serves two verification roles for the formalization of Rui Xiong, *A bijection proof of
the Capelli's identity* (`arXiv:2006.10047v1`):

1. **Shared-Carrier Disproofs of Preprint Typos & Non-Identities**:
   - `not_capelli_cauchy_binet_literal_n_sub_i` and `not_capelli_cauchy_binet_literal_n_sub_m`:
     formal counterexamples over `RectDiffOp m n ℤ` disproving the literal copy-paste diagonal
     shifts `n - 1 - i` and `n - m - i` in Theorem 3 (Section 4, lines 266--273), contrasted with
     the proved sharp shift `m - 1 - i` in `capelli_cauchy_binet_of_lt`.
   - `not_turnbull_literal_minus_shift` and `not_turnbull_literal_parenthesis_rhs`:
     formal counterexamples over `SymDiffOp n ℤ` disproving the literal `-` diagonal sign typo and
     misplaced parenthesis in the displayed Turnbull identity (Section 5, line 344), contrasted with
     the proved identity `turnbull_identity`.
   - `not_turnbull_fiberwise_step`: formal verification of the paper's negative observation in
     Section 5 (lines 358--359) that the fiberwise step identity fails for Turnbull's $\Sigma$.
2. **Unconditional Non-Trivial Concrete Joint Witnesses**:
   - Concrete inhabitants of `CapelliConfig`, `inStage`, `inStageStar`, `inFinal`, and `NoInrRow`,
     and non-zero polynomial evaluations over `ℤ` simultaneously witnessing every headline identity
     (`capelli_identity`, `capelli_cauchy_binet_of_lt`, `turnbull_identity`,
     `dual_capelli_identity`, `cayley_identity`, and `cayley_identity_one`) in
     `joint_headline_witnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2006_10047

/-! ### Small-Dimension Column Determinant Expansions -/

/-- For a $1 \times 1$ matrix over any ring `A`, `colDet M = M 0 0`. -/
theorem colDet_fin_one {A : Type*} [Ring A] (M : Fin 1 → Fin 1 → A) :
    colDet M = M 0 0 := by
  rw [colDet_def]
  let _ : Unique (Equiv.Perm (Fin 1)) :=
    { default := 1
      uniq := fun σ => Equiv.ext fun x => Subsingleton.elim (σ x) x }
  rw [Fintype.sum_unique]
  have hl : List.finRange 1 = [(0 : Fin 1)] := rfl
  have hdef : (default : Equiv.Perm (Fin 1)) = 1 := rfl
  rw [hdef, hl]
  simp only [Equiv.Perm.sign_one, one_smul, List.map_singleton, List.prod_singleton,
    Equiv.Perm.one_apply]

/-- For a $2 \times 2$ matrix over any noncommutative ring `A`,
`colDet M = M 0 0 * M 1 1 - M 1 0 * M 0 1`. -/
theorem colDet_fin_two {A : Type*} [Ring A] (M : Fin 2 → Fin 2 → A) :
    colDet M = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
  rw [colDet_def]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hl : List.finRange 2 = [(0 : Fin 2), 1] := rfl
  rw [huniv, Finset.sum_pair hne, hl, Equiv.Perm.sign_one, one_smul,
    Equiv.Perm.sign_swap h01, units_neg_smul, one_smul]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, sub_eq_add_neg]

/-! ### Part 1: Shared-Carrier Counterexamples for Source Discrepancies -/

/-- **Counterexample to Theorem 3 with literal `n - 1 - i` shift** (Section 4, lines 266--273):
replacing the sharp rectangular diagonal shift `m - 1 - i` by the square shift `n - 1 - i` fails at
$m = 1 < n = 2$ over $\mathbb{Z}$ (already when acting on the constant polynomial $1$). -/
theorem not_capelli_cauchy_binet_literal_n_sub_i :
    ¬ ∀ (m n : ℕ), m < n →
      colDet (fun i j : Fin m =>
        polarD i j + if i = j then ((n - 1 - i.val : ℕ) : RectDiffOp m n ℤ) else 0) =
      ∑ f : Fin m ↪o Fin n,
        mulPoly (Matrix.det (Matrix.of fun a b : Fin m => MvPolynomial.X (a, f b))) *
          colDet (fun a b : Fin m => pderivOp (a, f b)) := by
  intro hall
  have h12 := hall 1 2 (by decide)
  rw [← capelli_cauchy_binet_identity 1 2 ℤ, colDet_fin_one, colDet_fin_one] at h12
  have heval := congrArg (fun T : RectDiffOp 1 2 ℤ => MvPolynomial.constantCoeff (T 1)) h12
  have hp0 : polarD (0 : Fin 1) 0 (1 : RectPoly 1 2 ℤ) = 0 := by
    simp only [polarD_apply, MvPolynomial.pderiv_one, mul_zero, Finset.sum_const_zero]
  simp only [↓reduceIte, Fin.val_zero, rectCapelliMatrix_apply, Nat.reduceSub, Nat.cast_one,
    Nat.cast_zero, add_zero, LinearMap.add_apply, one_apply_eq_self] at heval
  rw [hp0, zero_add, map_one, map_zero] at heval
  exact one_ne_zero heval

/-- **Counterexample to Theorem 3 with literal `n - m - i` top-left shift** (Section 4, line 269):
the top-left entry of the displayed matrix on line 269 writes $D_{11} + (n - m)$; extending this
shift to $D_{ij} + \delta_{ij}(n - m - i)$ likewise fails at $m = 1 < n = 2$ over $\mathbb{Z}$. -/
theorem not_capelli_cauchy_binet_literal_n_sub_m :
    ¬ ∀ (m n : ℕ), m < n →
      colDet (fun i j : Fin m =>
        polarD i j + if i = j then ((n - m - i.val : ℕ) : RectDiffOp m n ℤ) else 0) =
      ∑ f : Fin m ↪o Fin n,
        mulPoly (Matrix.det (Matrix.of fun a b : Fin m => MvPolynomial.X (a, f b))) *
          colDet (fun a b : Fin m => pderivOp (a, f b)) := by
  intro hall
  have h12 := hall 1 2 (by decide)
  rw [← capelli_cauchy_binet_identity 1 2 ℤ, colDet_fin_one, colDet_fin_one] at h12
  have heval := congrArg (fun T : RectDiffOp 1 2 ℤ => MvPolynomial.constantCoeff (T 1)) h12
  have hp0 : polarD (0 : Fin 1) 0 (1 : RectPoly 1 2 ℤ) = 0 := by
    simp only [polarD_apply, MvPolynomial.pderiv_one, mul_zero, Finset.sum_const_zero]
  simp only [↓reduceIte, Fin.val_zero, rectCapelliMatrix_apply, Nat.reduceSub, Nat.cast_one,
    Nat.cast_zero, add_zero, LinearMap.add_apply, one_apply_eq_self] at heval
  rw [hp0, zero_add, map_one, map_zero] at heval
  exact one_ne_zero heval

/-- **Counterexample to Turnbull's Identity with literal `-` diagonal shift** (Section 5, line 344):
the displayed equation on line 344 writes $\det(S_{ij} - \delta_{ij}(n - i))$ with a minus sign
instead of the `+` sign proved by Lemma 4 (`turnbull_identity`); at $n = 2$ acting on
$x_{\{1, 1\}} \in \mathbb{Z}[x]$, the difference between the `+` and `-` determinants is
$2 S_{11}(x_{\{1, 1\}}) = 4 x_{\{1, 1\}} \ne 0$. -/
theorem not_turnbull_literal_minus_shift :
    ¬ ∀ n : ℕ,
      colDet (fun i j : Fin n =>
        turnbullS i j - if i = j then ((n - 1 - i.val : ℕ) : SymDiffOp n ℤ) else 0) =
      mulPoly (Matrix.det (xSymMatrix n ℤ)) * colDet (pderivSymMatrix n ℤ) := by
  intro hall
  have hminus := hall 2
  rw [← turnbull_identity 2 ℤ, colDet_fin_two, colDet_fin_two] at hminus
  have h00_plus : turnbullMatrix 2 ℤ 0 0 = turnbullS 0 0 + 1 := by
    rw [turnbullMatrix_apply]
    simp only [↓reduceIte, Fin.val_zero, Nat.reduceSub, Nat.cast_one]
  have h11_plus : turnbullMatrix 2 ℤ 1 1 = turnbullS 1 1 := by
    rw [turnbullMatrix_apply]
    simp only [↓reduceIte, Fin.isValue, Fin.val_one, Nat.sub_self, Nat.cast_zero, add_zero]
  have h10_plus : turnbullMatrix 2 ℤ 1 0 = turnbullS 1 0 := by
    rw [turnbullMatrix_apply]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, add_zero]
  have h01_plus : turnbullMatrix 2 ℤ 0 1 = turnbullS 0 1 := by
    rw [turnbullMatrix_apply]
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [hne, ↓reduceIte, add_zero]
  rw [h00_plus, h11_plus, h10_plus, h01_plus] at hminus
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [↓reduceIte, hne10, hne01, Fin.val_zero, Fin.isValue, Fin.val_one, Nat.reduceSub,
    Nat.sub_self, Nat.cast_one, Nat.cast_zero, sub_zero] at hminus
  have h2S : (turnbullS (R := ℤ) (1 : Fin 2) 1 + turnbullS 1 1) = 0 := by
    have hsub := sub_eq_zero.mpr hminus
    rw [sub_sub_sub_cancel_right, ← sub_mul] at hsub
    have htwo : (turnbullS (R := ℤ) (0 : Fin 2) 0 - 1) - (turnbullS 0 0 + 1) = -(1 + 1) := by
      abel
    rw [htwo, neg_mul, add_mul, one_mul, neg_eq_zero] at hsub
    exact hsub
  -- Evaluate `turnbullS 1 1 + turnbullS 1 1` on `xSym 1 1` and apply `MvPolynomial.eval`:
  let ev1 : SymPoly 2 ℤ →+* ℤ := MvPolynomial.eval (fun _ => 1)
  have heval := congrArg (fun T : SymDiffOp 2 ℤ => ev1 (T (xSym 1 1))) h2S
  have hS11 : turnbullS (R := ℤ) (1 : Fin 2) 1 (xSym 1 1) = (2 : ℤ) • xSym 1 1 := by
    rw [turnbullS_def, Fin.sum_univ_two, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp]
    simp_rw [pderivSym_def, xSym_def]
    have hsym_ne : s((1 : Fin 2), 1) ≠ s(1, 0) := by decide
    simp only [hne10, ↓reduceIte, one_smul, LinearMap.smul_apply, pderivOp_apply,
      MvPolynomial.pderiv_X_of_ne hsym_ne, MvPolynomial.pderiv_X_self, mulPoly_apply,
      mul_zero, zero_add, mul_smul_comm, mul_one]
  rw [LinearMap.add_apply, LinearMap.zero_apply, hS11, map_zero, map_add,
    map_zsmul, smul_eq_mul] at heval
  have hev_x : ev1 (xSym 1 1) = 1 := MvPolynomial.eval_X _
  rw [hev_x] at heval
  omega

/-- **Counterexample to Turnbull's Identity with misplaced parenthesis** (Section 5, line 344):
the displayed right-hand side on line 344 writes $\det((1 + \delta_{jk}\partial/\partial x_{jk}))$
instead of $\det((1 + \delta_{jk})\partial/\partial x_{jk})$ (clarified on line 384); this literal
parenthesization fails already at $n = 1$ acting on $1 \in \mathbb{Z}[x]$. -/
theorem not_turnbull_literal_parenthesis_rhs :
    ¬ ∀ n : ℕ,
      colDet (turnbullMatrix n ℤ) =
        mulPoly (Matrix.det (xSymMatrix n ℤ)) *
          colDet (fun j k : Fin n =>
            1 + if j = k then pderivOp (R := ℤ) s(j, k) else 0) := by
  intro hall
  have h1 := hall 1
  rw [colDet_fin_one, colDet_fin_one, Matrix.det_fin_one] at h1
  let ev1 : SymPoly 1 ℤ →+* ℤ := MvPolynomial.eval (fun _ => 1)
  have heval := congrArg (fun T : SymDiffOp 1 ℤ => ev1 (T 1)) h1
  have hlhs : turnbullMatrix 1 ℤ 0 0 1 = 0 := by
    rw [turnbullMatrix_apply, turnbullS_def]
    simp_rw [pderivSym_def]
    simp only [↓reduceIte, Fin.val_zero, Nat.sub_self, Nat.cast_zero, add_zero, Fin.sum_univ_one,
      mul_apply_eq_comp, LinearMap.smul_apply, pderivOp_apply, MvPolynomial.pderiv_one,
      smul_zero, mulPoly_apply, mul_zero]
  have hrhs : ((mulPoly (xSymMatrix 1 ℤ 0 0) *
      (1 + if (0 : Fin 1) = 0 then pderivOp (R := ℤ) s(0, 0) else 0) : SymDiffOp 1 ℤ)) 1 =
      MvPolynomial.X s(0, 0) := by
    simp only [↓reduceIte, xSymMatrix_apply, xSym_def, mul_apply_eq_comp,
      LinearMap.add_apply, one_apply_eq_self, pderivOp_apply, MvPolynomial.pderiv_one,
      add_zero, mulPoly_apply, mul_one]
  rw [hlhs, hrhs, map_zero] at heval
  have hevX : ev1 (MvPolynomial.X s(0, 0)) = 1 := MvPolynomial.eval_X _
  rw [hevX] at heval
  exact zero_ne_one heval

/-- **Verification of Section 5 Fiberwise Non-Identity** (`arXiv:2006.10047v1`, lines 358--359):
for Turnbull's configuration operators $\Sigma(\sigma, \varphi, m)$, the fiberwise step identity
$(-1)^\sigma \Sigma(\sigma, \varphi, m + 1) =
\sum_{\Lambda^m(\sigma', \varphi') = (\sigma, \varphi)}
(-1)^{\sigma'} \Sigma(\sigma', \varphi', m)$ does **not** hold; it fails at $n = 2$, $r = 1$, and
$c = (\mathrm{id}, \mathrm{id}) \in \mathcal{C}^2$ on $x_{\{0, 1\}} \in \mathbb{Z}[x]$. -/
theorem not_turnbull_fiberwise_step :
    ¬ ∀ (n : ℕ) (r : Fin n) (c : CapelliConfig n), c.inStage (r.val + 1) →
      c.σ.sign • sigmaConfig (R := ℤ) c (r.val + 1) =
        ∑ c' ∈ Finset.univ.filter
            (fun c' : CapelliConfig n => c'.inStage r.val ∧ lambdaStep r c' = c),
          c'.σ.sign • sigmaConfig (R := ℤ) c' r.val := by
  intro hall
  let c : CapelliConfig 2 := CapelliConfig.ofPerm 1
  have hc : c.inStage 2 := CapelliConfig.inFinal_ofPerm 1
  have hstep := hall 2 1 c hc
  have hge : (1 : Fin 2) ≤ c.σ.symm 1 := le_refl 1
  rw [fiber_lambdaStep_of_ge 1 hc hge, Finset.sum_singleton] at hstep
  have hsign : c.σ.sign = 1 := Equiv.Perm.sign_one
  rw [hsign, one_smul, one_smul] at hstep
  have hstep' : sigmaConfig (R := ℤ) c 2 = sigmaConfig c 1 := hstep
  have hr1 : turnbullRightPoly (R := ℤ) c 1 = SigmaPoly 0 0 := by
    have h0 := turnbullRightPoly_succ (R := ℤ) c (0 : Fin 2)
    simp only [Fin.val_zero, zero_add] at h0
    rw [turnbullRightPoly_zero, mul_one, tildeSigmaPoly_eq_ite_phi] at h0
    simp only [c, CapelliConfig.ofPerm_φ, CapelliConfig.ofPerm_σ, ↓reduceIte,
      Equiv.Perm.one_apply] at h0
    exact h0
  have hc1 : sigmaConfig (R := ℤ) c 1 = turnbullS 1 1 * turnbullS 0 0 := by
    rw [sigmaConfig_def]
    have hl : turnbullLeftRange (R := ℤ) c 1 2 = turnbullS 1 1 := by
      rw [turnbullLeftRange_succ c (le_refl 1) (by decide : 1 < 2), turnbullLeftRange_self,
        mul_one, tildeSigmaPoly_eq_ite_phi]
      simp only [c, CapelliConfig.ofPerm_φ, CapelliConfig.ofPerm_σ, ↓reduceIte,
        Equiv.Perm.one_apply, symNormalOrder_SigmaPoly]
      rfl
    rw [hl, hr1, symNormalOrder_SigmaPoly]
  have hc2 : sigmaConfig (R := ℤ) c 2 = symNormalOrder (SigmaPoly 1 1 * SigmaPoly 0 0) := by
    rw [sigmaConfig_def]
    rw [turnbullLeftRange_self, one_mul]
    congr 1
    have h1 := turnbullRightPoly_succ (R := ℤ) c (1 : Fin 2)
    simp only [Fin.isValue, Fin.val_one] at h1
    rw [h1, hr1, tildeSigmaPoly_eq_ite_phi]
    simp only [c, CapelliConfig.ofPerm_φ, CapelliConfig.ofPerm_σ, ↓reduceIte,
      Equiv.Perm.one_apply]
  rw [hc1, hc2, turnbull_two_factor_comm] at hstep'
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [hne10, ↓reduceIte, add_zero] at hstep'
  have hcross0 : mulPoly (xSym (R := ℤ) (1 : Fin 2) 0) * pderivSym 0 1 = 0 := by
    have hsub := sub_eq_zero.mpr hstep'.symm
    rw [add_sub_cancel_left] at hsub
    exact hsub
  let ev1 : SymPoly 2 ℤ →+* ℤ := MvPolynomial.eval (fun _ => 1)
  have heval := congrArg (fun T : SymDiffOp 2 ℤ => ev1 (T (MvPolynomial.X s(0, 1)))) hcross0
  have hact : ((mulPoly (xSym (R := ℤ) (1 : Fin 2) 0) * pderivSym 0 1 : SymDiffOp 2 ℤ))
      (MvPolynomial.X s(0, 1)) = MvPolynomial.X s(1, 0) := by
    rw [pderivSym_def, xSym_def]
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [hne01, ↓reduceIte, one_smul, mul_apply_eq_comp, pderivOp_apply,
      MvPolynomial.pderiv_X_self, mulPoly_apply, mul_one]
  rw [hact, LinearMap.zero_apply, map_zero, MvPolynomial.eval_X] at heval
  exact one_ne_zero heval

/-! ### Part 2: Concrete Non-Trivial Inhabitants and Joint Headline Witnesses -/

/-- Non-trivial configuration in `CapelliConfig 4` with non-identity permutation
$\sigma = \mathrm{swap}(1, 2)$ and non-identity fixed-point pointer $\varphi(3) = 0 < 3$,
inhabiting `inStage 1` while strictly outside `inFinal`. -/
def witnessConfig4 : CapelliConfig 4 where
  σ := Equiv.swap 1 2
  φ := fun i => if i = 3 then 0 else i
  φ_le := fun i => by
    by_cases h : i = 3
    · subst h
      decide
    · simp only [h, ↓reduceIte, le_refl]
  φ_nonfix := fun i hne => by
    by_cases h : i = 3
    · subst h
      exact False.elim (hne (by decide))
    · simp only [h, ↓reduceIte]

/-- Non-trivial configuration in `CapelliConfig 3` with $\sigma = \mathrm{swap}(1, 2) \ne 1$ fixing
the prefix $\{0\}$, simultaneously inhabiting `inStage 1`, `inStageStar 1`, and `inFinal`. -/
def witnessStarConfig3 : CapelliConfig 3 :=
  CapelliConfig.ofPerm (Equiv.swap 1 2)

theorem witness_configs_nontrivial :
    witnessConfig4.σ ≠ 1 ∧
      witnessConfig4.inStage 1 ∧
      ¬ witnessConfig4.inFinal ∧
      witnessStarConfig3.σ ≠ 1 ∧
      witnessStarConfig3.inStageStar 1 ∧
      witnessStarConfig3.inFinal ∧
      NoInrRow (0 : Fin 2) (DeltaPoly (n := 2) (R := ℤ) (0 : Fin 2) 1) ∧
      DeltaPoly (n := 2) (R := ℤ) (0 : Fin 2) 1 ≠ 0 := by
  refine ⟨by decide, ?_, ?_, by decide, ?_, CapelliConfig.inFinal_ofPerm _,
    noInrRow_DeltaPoly (by decide : (1 : Fin 2) ≠ 0), ?_⟩
  · rw [CapelliConfig.inStage_iff_eq_lt]
    intro i hi
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    subst hi0
    decide
  · intro hfin
    have h3 := (CapelliConfig.inFinal_iff_eq_id witnessConfig4).mp hfin 3
    exact absurd h3 (by decide)
  · refine ⟨?_, ?_, ?_⟩
    · rw [CapelliConfig.inStage_iff_eq_lt]
      intro i _
      rfl
    · intro j hj
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
      subst hj0
      decide
    · intro k hk _
      exact hk
  · intro h0
    let ev : RectBipoly 2 2 ℤ →+* ℤ := MvPolynomial.eval (fun _ => 1)
    have hev := congrArg ev h0
    rw [DeltaPoly_def] at hev
    simp_rw [xVar_def, yVar_def] at hev
    rw [Fin.sum_univ_two, map_add, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
      MvPolynomial.eval_X, MvPolynomial.eval_X, map_zero] at hev
    omega

/-- Action of `polarD i j` on a single indeterminate `X (a, k)`. -/
theorem polarD_X {m n : ℕ} {R : Type*} [CommRing R] (i j a : Fin m) (k : Fin n) :
    polarD i j (MvPolynomial.X (a, k) : RectPoly m n R) =
      if j = a then MvPolynomial.X (i, k) else 0 := by
  rw [polarD_apply]
  by_cases hja : j = a
  · subst hja
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single k]
    · rw [MvPolynomial.pderiv_X_self, mul_one]
    · intro h _ hhk
      have hne : (j, k) ≠ (j, h) := fun hc => hhk (Prod.mk.inj hc).2.symm
      rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero]
    · intro hk_not
      exact False.elim (hk_not (Finset.mem_univ k))
  · simp only [hja, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro h _
    have hne : (a, k) ≠ (j, h) := fun hc => hja (Prod.mk.inj hc).1.symm
    rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero]

/-- **Master Unconditional Joint Witness Theorem**:
Simultaneously instantiates and witnesses non-zero polynomial evaluations over $\mathbb{Z}$ for
every headline theorem in the formalization:
1. **Classical Capelli's Identity** ($n = 2$) acting on $\det(X_{2 \times 2})$, producing
   $2 \det(X_{2 \times 2}) \ne 0$.
2. **Capelli--Cauchy--Binet Identity** ($m = 2 < n = 3$, strictly rectangular) acting on
   $x_{00} x_{11}$, producing the non-zero minor $x_{00} x_{11} - x_{10} x_{01} \ne 0$.
3. **Turnbull's Identity** ($n = 2$, symmetric matrix) acting on $x_{\{0,0\}} x_{\{1,1\}}$,
   producing $4 \det(X^{\mathrm{sym}}_{2 \times 2}) \ne 0$.
4. **Dual Capelli Identity** ($n = 2$) acting on $\det(X_{2 \times 2})$, producing
   $6 \det(X_{2 \times 2}) \ne 0$.
5. **Cayley Identity** ($n = 2, s = 2 \ge 1$) acting on $\det(X_{2 \times 2})^2$, producing
   $6 \det(X_{2 \times 2}) \ne 0$, together with $s = 1$ producing $2! = 2 \ne 0$. -/
theorem joint_headline_witnesses :
    -- (1) Classical Capelli (n = 2):
    (colDet (capelliMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ)) =
        (mulPoly (Matrix.det (xMatrix 2 ℤ)) * colDet (pderivMatrix 2 ℤ))
          (Matrix.det (xMatrix 2 ℤ)) ∧
      colDet (capelliMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ)) =
        (2 : ℤ) • Matrix.det (xMatrix 2 ℤ) ∧
      colDet (capelliMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ)) ≠ 0) ∧
    -- (2) Capelli--Cauchy--Binet (m = 2 < n = 3):
    (2 < 3 ∧
      colDet (rectCapelliMatrix 2 3 ℤ) (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)) =
        ((∑ f : Fin 2 ↪o Fin 3,
          mulPoly (Matrix.det (Matrix.of fun a b : Fin 2 => MvPolynomial.X (a, f b))) *
            colDet (fun a b : Fin 2 => pderivOp (R := ℤ) (a, f b))) : RectDiffOp 2 3 ℤ)
          (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)) ∧
      colDet (rectCapelliMatrix 2 3 ℤ) (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)) =
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
          MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) ∧
      colDet (rectCapelliMatrix 2 3 ℤ) (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)) ≠ 0) ∧
    -- (3) Turnbull's Identity (n = 2):
    (colDet (turnbullMatrix 2 ℤ) (xSym 0 0 * xSym 1 1) =
        (mulPoly (Matrix.det (xSymMatrix 2 ℤ)) * colDet (pderivSymMatrix 2 ℤ))
          (xSym 0 0 * xSym 1 1) ∧
      colDet (turnbullMatrix 2 ℤ) (xSym 0 0 * xSym 1 1) =
        (4 : ℤ) • Matrix.det (xSymMatrix 2 ℤ) ∧
      colDet (turnbullMatrix 2 ℤ) (xSym 0 0 * xSym 1 1) ≠ 0) ∧
    -- (4) Dual Capelli & Cayley Identity (n = 2, s = 2 and s = 1):
    (colDet (dualCapelliMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ)) =
        (6 : ℤ) • Matrix.det (xMatrix 2 ℤ) ∧
      colDet (pderivMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ) ^ 2) =
        (6 : ℤ) • Matrix.det (xMatrix 2 ℤ) ∧
      colDet (pderivMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ) ^ 2) ≠ 0 ∧
      colDet (pderivMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ)) = 2 ∧
      colDet (pderivMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ)) ≠ 0) := by
  let evalDiag (m n : ℕ) : RectPoly m n ℤ →+* ℤ :=
    MvPolynomial.eval (fun v => if v.1.val = v.2.val then 1 else 0)
  have heval_det2 : evalDiag 2 2 (Matrix.det (xMatrix 2 ℤ)) = 1 := by
    rw [Matrix.det_fin_two]
    simp only [evalDiag, xMatrix_apply, map_sub, map_mul, MvPolynomial.eval_X,
      Fin.val_zero, Fin.isValue, Fin.val_one]
    decide
  have h2det_ne : ((2 : ℤ) • Matrix.det (xMatrix 2 ℤ)) ≠ 0 := by
    intro h0
    have hev := congrArg (evalDiag 2 2) h0
    rw [map_zsmul, heval_det2, smul_eq_mul, map_zero] at hev
    omega
  have h6det_ne : ((6 : ℤ) • Matrix.det (xMatrix 2 ℤ)) ≠ 0 := by
    intro h0
    have hev := congrArg (evalDiag 2 2) h0
    rw [map_zsmul, heval_det2, smul_eq_mul, map_zero] at hev
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Classical Capelli (n = 2):
    have hcap := congrArg (fun T : RectDiffOp 2 2 ℤ => T (Matrix.det (xMatrix 2 ℤ)))
      (capelli_identity 2 ℤ)
    have hcay1 := cayley_identity_one 2 ℤ
    have hval : (mulPoly (Matrix.det (xMatrix 2 ℤ)) * colDet (pderivMatrix 2 ℤ))
        (Matrix.det (xMatrix 2 ℤ)) = (2 : ℤ) • Matrix.det (xMatrix 2 ℤ) := by
      rw [mul_apply_eq_comp, mulPoly_apply, hcay1]
      have hfac : (Nat.factorial 2 : RectPoly 2 2 ℤ) = 2 := rfl
      rw [hfac, two_smul]
      ring
    exact ⟨hcap, hcap.trans hval, (hcap.trans hval) ▸ h2det_ne⟩
  · -- (2) Capelli--Cauchy--Binet (m = 2 < n = 3):
    have hlt23 : 2 < 3 := by decide
    have hccb := congrArg
      (fun T : RectDiffOp 2 3 ℤ => T (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)))
      (capelli_cauchy_binet_of_lt hlt23 ℤ)
    have hval : colDet (rectCapelliMatrix 2 3 ℤ)
        (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)) =
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
          MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) := by
      rw [colDet_fin_two, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      simp_rw [rectCapelliMatrix_apply]
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [↓reduceIte, hne10, hne01, Fin.val_zero, Fin.isValue, Fin.val_one, Nat.reduceSub,
        Nat.sub_self, Nat.cast_one, Nat.cast_zero, add_zero, LinearMap.add_apply,
        one_apply_eq_self]
      have hp11 : polarD (n := 3) (R := ℤ) (1 : Fin 2) 1
          (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)) =
          MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) := by
        rw [polarD_mul, polarD_X, polarD_X]
        simp only [hne10, ↓reduceIte, zero_mul, add_zero]
      have hp00 : polarD (n := 3) (R := ℤ) (0 : Fin 2) 0
          (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)) =
          MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) := by
        rw [polarD_mul, polarD_X, polarD_X]
        simp only [hne01, ↓reduceIte, mul_zero, zero_add]
      have hp01 : polarD (n := 3) (R := ℤ) (0 : Fin 2) 1
          (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)) =
          MvPolynomial.X (0, 0) * MvPolynomial.X (0, 1) := by
        rw [polarD_mul, polarD_X, polarD_X]
        simp only [hne10, ↓reduceIte, zero_mul, add_zero]
      have hp10 : polarD (n := 3) (R := ℤ) (1 : Fin 2) 0
          (MvPolynomial.X (0, 0) * MvPolynomial.X (0, 1)) =
          MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) +
            MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) := by
        rw [polarD_mul, polarD_X, polarD_X]
        simp only [↓reduceIte]
      rw [hp11, hp00, hp01, hp10]
      ring
    have hminor_ne : (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1) : RectPoly 2 3 ℤ) ≠ 0 := by
      intro h0
      have hev := congrArg (evalDiag 2 3) h0
      simp only [evalDiag, map_sub, map_mul, MvPolynomial.eval_X, map_zero,
        Fin.val_zero, Fin.isValue, Fin.val_one] at hev
      exact absurd hev (by decide)
    exact ⟨hlt23, hccb, hval, hval ▸ hminor_ne⟩
  · -- (3) Turnbull's Identity (n = 2):
    have htb := congrArg (fun T : SymDiffOp 2 ℤ => T (xSym 0 0 * xSym 1 1))
      (turnbull_identity 2 ℤ)
    have hpderiv_act : colDet (pderivSymMatrix 2 ℤ) (xSym 0 0 * xSym 1 1) =
        (4 : ℤ) • (1 : SymPoly 2 ℤ) := by
      rw [colDet_fin_two, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      simp_rw [pderivSymMatrix_apply, pderivSym_def, xSym_def]
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have hs00_11 : s((0 : Fin 2), 0) ≠ s(1, 1) := by decide
      have hs00_01 : s((0 : Fin 2), 0) ≠ s(0, 1) := by decide
      have hs11_01 : s((1 : Fin 2), 1) ≠ s(0, 1) := by decide
      simp only [↓reduceIte, hne10, hne01, one_smul, LinearMap.smul_apply, pderivOp_apply,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hs00_11,
        MvPolynomial.pderiv_X_of_ne hs00_01, MvPolynomial.pderiv_X_of_ne hs11_01,
        mul_one, mul_zero, zero_mul, zero_add, map_zero, sub_zero, map_smul,
        smul_smul]
      rfl
    have hval : (mulPoly (Matrix.det (xSymMatrix 2 ℤ)) * colDet (pderivSymMatrix 2 ℤ))
        (xSym 0 0 * xSym 1 1) = (4 : ℤ) • Matrix.det (xSymMatrix 2 ℤ) := by
      rw [mul_apply_eq_comp, mulPoly_apply, hpderiv_act, mul_smul_comm, mul_one]
    have h4sym_ne : ((4 : ℤ) • Matrix.det (xSymMatrix 2 ℤ)) ≠ 0 := by
      intro h0
      let evalSymDiag : SymPoly 2 ℤ →+* ℤ :=
        MvPolynomial.eval (fun z => if z = s(0, 0) ∨ z = s(1, 1) then 1 else 0)
      have hev := congrArg evalSymDiag h0
      rw [map_zsmul, smul_eq_mul, Matrix.det_fin_two] at hev
      simp only [evalSymDiag, xSymMatrix_apply, xSym_def, map_sub, map_mul,
        MvPolynomial.eval_X, map_zero] at hev
      have hs01 : ¬ (s((0 : Fin 2), 1) = s(0, 0) ∨ s((0 : Fin 2), 1) = s(1, 1)) := by decide
      have hs10 : ¬ (s((1 : Fin 2), 0) = s(0, 0) ∨ s((1 : Fin 2), 0) = s(1, 1)) := by decide
      simp only [true_or, or_true, hs01, hs10, ↓reduceIte] at hev
      omega
    exact ⟨htb, htb.trans hval, (htb.trans hval) ▸ h4sym_ne⟩
  · -- (4) Dual Capelli & Cayley Identity (n = 2, s = 2 and s = 1):
    have hcay2 : colDet (pderivMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ) ^ 2) =
        (6 : ℤ) • Matrix.det (xMatrix 2 ℤ) := by
      have h := cayley_identity 2 ℤ (s := 2) (by decide)
      simp only [Nat.reduceSub, pow_one, Fin.prod_univ_two, Fin.val_zero, Fin.isValue,
        Fin.val_one] at h
      convert h using 2
      norm_num
    have hdual : colDet (dualCapelliMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ)) =
        (6 : ℤ) • Matrix.det (xMatrix 2 ℤ) := by
      rw [dual_capelli_identity 2 ℤ, mul_apply_eq_comp, mulPoly_apply, ← sq, hcay2]
    have hcay1 : colDet (pderivMatrix 2 ℤ) (Matrix.det (xMatrix 2 ℤ)) = 2 :=
      cayley_identity_one 2 ℤ
    have h2_ne : (2 : RectPoly 2 2 ℤ) ≠ 0 := by
      intro h0
      have hev := congrArg MvPolynomial.constantCoeff h0
      have hc2 : MvPolynomial.constantCoeff ((1 : RectPoly 2 2 ℤ) + 1) = 2 := by
        rw [map_add, map_one]
        rfl
      have h2_eq : (2 : RectPoly 2 2 ℤ) = 1 + 1 := one_add_one_eq_two.symm
      rw [h2_eq, hc2, map_zero] at hev
      omega
    exact ⟨hdual, hcay2, hcay2 ▸ h6det_ne, hcay1, hcay1 ▸ h2_ne⟩

end Papers.arxiv_2006_10047
