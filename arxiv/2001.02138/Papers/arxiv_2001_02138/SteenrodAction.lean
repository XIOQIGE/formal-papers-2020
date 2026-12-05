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

public import PaperLib.RingTheory.Invariant.MooreDeterminant
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2001_02138.DualSteenrod

import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Action of the Mod-$p$ Steenrod–Milnor Operations on $P_n$ and $P_n^{\mathrm{GL}_n}$

This module formalizes the Cartan module action of the mod-$p$ Steenrod algebra $\mathcal{A}(p)$
on the polynomial algebra $P_n = \mathbb{F}_p[X_0, \dots, X_{n-1}]$ and its
$\mathrm{GL}_n(\mathbb{F}_p)$-invariant subalgebra $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$ for an
arbitrary prime $p$:
1. The total Steenrod–Milnor algebra homomorphism
   $\mathcal{P} : P_n \to P_n[[\xi_1, \xi_2, \dots]]$ (`totalSteenrodMilnor p n`) sending each
   coordinate generator $X_j$ to $X_j + \sum_{k \ge 1} X_j^{p^k} \xi_k$
   (`totalSteenrodMilnorGen p n j`).
2. The Milnor basis operations $St^R : P_n \to_{\mathbb{F}_p} P_n$ (`stMilnorAction p n R`)
   extracted as the $\xi^R$-coefficients of $\mathcal{P}$, satisfying $St^0 = \mathrm{id}$,
   $St^R(1) = \delta_{R, 0}$, and Milnor's Cartan formula
   $St^R(f g) = \sum_{U + V = R} St^U(f)\,St^V(g)$ (`stMilnorAction_mul`).
3. The Steenrod reduced powers $P^k = St^{(k)}$ (`steenrodPAction p n k`) and Steenrod squares
   $Sq^k$ (`steenrodSqAction n k`), together with $P^0 = \mathrm{id}$, $P^1(X_j) = X_j^p$,
   $P^k(X_j) = 0$ for $k > 1$, the classical Cartan formula (`steenrodPAction_mul`), and
   uniqueness of Cartan families (`steenrodPAction_unique`).
4. The primitive Steenrod–Milnor operations $St^{\Delta_i}$ (`stPrimitiveAction p n i`),
   satisfying $St^{\Delta_0} = \mathrm{id}$, $St^{\Delta_1} = P^1$,
   $St^{\Delta_i}(X_j) = X_j^{p^i}$ for $i \ge 1$, the Leibniz derivation rule
   (`stPrimitiveAction_mul`), the bundled $\mathbb{F}_p$-derivation `stPrimitiveDerivation`, and
   the power rule `stPrimitiveAction_pow`.
5. $\mathrm{GL}_n(\mathbb{F}_p)$-equivariance of $St^R$, $P^k$, and $St^{\Delta_i}$ via Frobenius
   linearity over $\mathbb{F}_p$, invariance of the fixed-point subalgebra
   $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$, and the inherited endomorphisms
   `stMilnorFixedPointsAction`, `steenrodPFixedPointsAction`, and `stPrimitiveFixedPointsAction`.

## Main declarations

* `Papers.arxiv_2001_02138.totalSteenrodMilnorGen`,
  `Papers.arxiv_2001_02138.totalSteenrodMilnor`,
  `Papers.arxiv_2001_02138.totalSteenrodMilnor_X`,
  `Papers.arxiv_2001_02138.coeff_totalSteenrodMilnor_X`: total Steenrod–Milnor power series
  homomorphism on $P_n$.
* `Papers.arxiv_2001_02138.stMilnorAction`, `Papers.arxiv_2001_02138.stMilnorAction_zero`,
  `Papers.arxiv_2001_02138.stMilnorAction_one`, `Papers.arxiv_2001_02138.stMilnorAction_X`,
  `Papers.arxiv_2001_02138.stMilnorAction_mul`: Milnor basis operations $St^R$ and Cartan formula.
* `Papers.arxiv_2001_02138.steenrodPAction`, `Papers.arxiv_2001_02138.steenrodSqAction`,
  `Papers.arxiv_2001_02138.steenrodPAction_mul`,
  `Papers.arxiv_2001_02138.steenrodPAction_unique`: Steenrod reduced powers $P^k$, Steenrod
  squares $Sq^k$, and Cartan uniqueness.
* `Papers.arxiv_2001_02138.stPrimitiveAction`,
  `Papers.arxiv_2001_02138.stPrimitiveAction_mul`,
  `Papers.arxiv_2001_02138.stPrimitiveDerivation`,
  `Papers.arxiv_2001_02138.stPrimitiveAction_pow`:
  primitive Steenrod–Milnor derivations $St^{\Delta_i}$.
* `Papers.arxiv_2001_02138.generalLinearGroup_smul_stMilnorAction`,
  `Papers.arxiv_2001_02138.stMilnorFixedPointsAction`,
  `Papers.arxiv_2001_02138.steenrodPFixedPointsAction`,
  `Papers.arxiv_2001_02138.stPrimitiveFixedPointsAction`:
  $\mathrm{GL}_n(\mathbb{F}_p)$-equivariance and inherited action on
  $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$.

## Source correspondence

* `main.tex` (`arXiv:2001.02138v5`), Section 1 (lines 52–59):
  Steenrod–Milnor operations $St^R$, Steenrod reduced powers $P^k$ and squares $Sq^k$, primitive
  operations $St^{\Delta_i}$, Cartan formula on $P_n$, $\mathrm{GL}_n(\mathbb{F}_p)$-equivariance,
  and inherited action on $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$.
-/

@[expose] public section

namespace Papers.arxiv_2001_02138

/-! ### 1. Total Steenrod–Milnor Power Series Homomorphism -/

/-- The image of the coordinate variable $X_j$ under the total Steenrod–Milnor operation,
given by $X_j + \sum_{k \ge 1} X_j^{p^k} \xi_k \in P_n[[\xi_1, \xi_2, \dots]]$. -/
noncomputable def totalSteenrodMilnorGen (p n : ℕ) (j : Fin n) :
    MvPowerSeries ℕ+ (MvPolynomial (Fin n) (ZMod p)) := by
  classical
  exact fun R ↦
    if R = 0 then MvPolynomial.X j
    else if h : ∃ k : ℕ+, R = Finsupp.single k 1 then
      MvPolynomial.X j ^ (p ^ (h.choose : ℕ))
    else 0

/-- The constant ($R = 0$) coefficient of `totalSteenrodMilnorGen p n j` is $X_j$. -/
@[simp, grind =]
theorem coeff_totalSteenrodMilnorGen_zero (p n : ℕ) (j : Fin n) :
    MvPowerSeries.coeff 0 (totalSteenrodMilnorGen p n j) = MvPolynomial.X j := by
  classical
  change (if (0 : MilnorSeq) = 0 then MvPolynomial.X (R := ZMod p) j else 0) = _
  rw [ite_eq_left rfl]

/-- For $k \in \mathbb{N}_+$, the $\Delta_k$-coefficient of `totalSteenrodMilnorGen p n j`
is $X_j^{p^k}$. -/
@[simp, grind =]
theorem coeff_totalSteenrodMilnorGen_single_one (p n : ℕ) (j : Fin n) (k : ℕ+) :
    MvPowerSeries.coeff (Finsupp.single k 1) (totalSteenrodMilnorGen p n j) =
      MvPolynomial.X j ^ (p ^ (k : ℕ)) := by
  classical
  have hne : Finsupp.single k 1 ≠ (0 : MilnorSeq) :=
    Finsupp.single_eq_zero.not.mpr one_ne_zero
  have hex : ∃ k' : ℕ+, Finsupp.single k 1 = Finsupp.single k' 1 := ⟨k, rfl⟩
  change (if Finsupp.single k 1 = (0 : MilnorSeq) then MvPolynomial.X j
    else if h : ∃ k' : ℕ+, Finsupp.single k 1 = Finsupp.single k' 1 then
      MvPolynomial.X j ^ (p ^ (h.choose : ℕ))
    else 0) = _
  rw [ite_eq_right hne, dite_eq_left hex]
  have hk : hex.choose = k :=
    ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp hex.choose_spec).symm
  rw [hk]

/-- All coefficients of `totalSteenrodMilnorGen p n j` outside $0$ and $\{\Delta_k : k \ge 1\}$
vanish. -/
theorem coeff_totalSteenrodMilnorGen_of_ne (p n : ℕ) (j : Fin n) {R : MilnorSeq}
    (h0 : R ≠ 0) (hs : ∀ k : ℕ+, R ≠ Finsupp.single k 1) :
    MvPowerSeries.coeff R (totalSteenrodMilnorGen p n j) = 0 := by
  classical
  have hnot : ¬∃ k : ℕ+, R = Finsupp.single k 1 := not_exists.mpr hs
  change (if R = 0 then MvPolynomial.X j
    else if h : ∃ k : ℕ+, R = Finsupp.single k 1 then
      MvPolynomial.X j ^ (p ^ (h.choose : ℕ))
    else 0) = 0
  rw [ite_eq_right h0, dite_eq_right hnot]

/-- The total Steenrod–Milnor $\mathbb{F}_p$-algebra homomorphism
$\mathcal{P} : P_n \to P_n[[\xi_1, \xi_2, \dots]]$ sending $X_j \mapsto
X_j + \sum_{k \ge 1} X_j^{p^k} \xi_k$. -/
noncomputable def totalSteenrodMilnor (p n : ℕ) :
    MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p]
      MvPowerSeries ℕ+ (MvPolynomial (Fin n) (ZMod p)) :=
  MvPolynomial.aeval (totalSteenrodMilnorGen p n)

/-- Explicit unfolding of `totalSteenrodMilnor`. -/
theorem totalSteenrodMilnor_def (p n : ℕ) :
    totalSteenrodMilnor p n = MvPolynomial.aeval (totalSteenrodMilnorGen p n) := rfl

/-- Evaluation of `totalSteenrodMilnor` on a coordinate variable `X j`. -/
@[simp, grind =]
theorem totalSteenrodMilnor_X (p n : ℕ) (j : Fin n) :
    totalSteenrodMilnor p n (MvPolynomial.X j) = totalSteenrodMilnorGen p n j :=
  MvPolynomial.aeval_X (totalSteenrodMilnorGen p n) j

/-- Coefficient of `totalSteenrodMilnor p n (X j)` at any Milnor multi-index $R$. -/
theorem coeff_totalSteenrodMilnor_X (p n : ℕ) (R : MilnorSeq) (j : Fin n) :
    MvPowerSeries.coeff R (totalSteenrodMilnor p n (MvPolynomial.X j)) =
      MvPowerSeries.coeff R (totalSteenrodMilnorGen p n j) := by
  rw [totalSteenrodMilnor_X]

/-! ### 2. Milnor Basis Operations $St^R$ and Cartan Formula -/

/-- The Milnor basis operation $St^R : P_n \to_{\mathbb{F}_p} P_n$ extracted as the
$\xi^R$-coefficient of `totalSteenrodMilnor p n`. -/
noncomputable def stMilnorAction (p n : ℕ) (R : MilnorSeq) :
    MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
  ((MvPowerSeries.coeff R).restrictScalars (ZMod p)).comp (totalSteenrodMilnor p n).toLinearMap

/-- Explicit unfolding of `stMilnorAction` on a polynomial $f$. -/
theorem stMilnorAction_apply (p n : ℕ) (R : MilnorSeq) (f : MvPolynomial (Fin n) (ZMod p)) :
    stMilnorAction p n R f = MvPowerSeries.coeff R (totalSteenrodMilnor p n f) := rfl

private noncomputable def constantCoeffAlgHom (p n : ℕ) :
    MvPowerSeries ℕ+ (MvPolynomial (Fin n) (ZMod p)) →ₐ[ZMod p]
      MvPolynomial (Fin n) (ZMod p) where
  toRingHom := MvPowerSeries.constantCoeff
  commutes' c := by
    rw [MvPowerSeries.algebraMap_apply]
    exact MvPowerSeries.coeff_zero_C _

/-- The zero-sequence Milnor operation $St^0$ is the identity on $P_n$. -/
@[simp, grind =]
theorem stMilnorAction_zero (p n : ℕ) : stMilnorAction p n 0 = LinearMap.id := by
  have hcomp :
      (constantCoeffAlgHom p n).comp (totalSteenrodMilnor p n) =
        AlgHom.id (ZMod p) (MvPolynomial (Fin n) (ZMod p)) := by
    apply MvPolynomial.algHom_ext
    intro j
    change MvPowerSeries.coeff 0 (totalSteenrodMilnor p n (MvPolynomial.X j)) = MvPolynomial.X j
    rw [totalSteenrodMilnor_X, coeff_totalSteenrodMilnorGen_zero]
  exact LinearMap.ext fun f ↦ DFunLike.congr_fun hcomp f

/-- Action of $St^R$ on the multiplicative identity $1 \in P_n$. -/
@[simp, grind =]
theorem stMilnorAction_one (p n : ℕ) (R : MilnorSeq) :
    stMilnorAction p n R 1 = if R = 0 then 1 else 0 := by
  rw [stMilnorAction_apply, map_one, MvPowerSeries.coeff_one]

/-- Action of $St^R$ on a coordinate variable $X_j$. -/
theorem stMilnorAction_X (p n : ℕ) (R : MilnorSeq) (j : Fin n) :
    stMilnorAction p n R (MvPolynomial.X j) =
      MvPowerSeries.coeff R (totalSteenrodMilnorGen p n j) := by
  rw [stMilnorAction_apply, totalSteenrodMilnor_X]

/-- Action of $St^{\Delta_k}$ ($k \in \mathbb{N}_+$) on a coordinate variable $X_j$. -/
@[simp, grind =]
theorem stMilnorAction_X_single_one (p n : ℕ) (k : ℕ+) (j : Fin n) :
    stMilnorAction p n (Finsupp.single k 1) (MvPolynomial.X j) =
      MvPolynomial.X j ^ (p ^ (k : ℕ)) := by
  rw [stMilnorAction_X, coeff_totalSteenrodMilnorGen_single_one]

/-- Vanishing of $St^R(X_j)$ when $R \neq 0$ and $R \neq \Delta_k$ for every $k \in \mathbb{N}_+$.
-/
theorem stMilnorAction_X_of_ne (p n : ℕ) {R : MilnorSeq}
    (h0 : R ≠ 0) (hs : ∀ k : ℕ+, R ≠ Finsupp.single k 1) (j : Fin n) :
    stMilnorAction p n R (MvPolynomial.X j) = 0 := by
  rw [stMilnorAction_X, coeff_totalSteenrodMilnorGen_of_ne p n j h0 hs]

/-- Milnor's Cartan formula for $St^R$ on products in $P_n$:
$St^R(f g) = \sum_{U + V = R} St^U(f)\,St^V(g)$. -/
theorem stMilnorAction_mul (p n : ℕ) (R : MilnorSeq)
    (f g : MvPolynomial (Fin n) (ZMod p)) :
    stMilnorAction p n R (f * g) =
      ∑ uv ∈ Finset.antidiagonal R, stMilnorAction p n uv.1 f * stMilnorAction p n uv.2 g := by
  rw [stMilnorAction_apply, map_mul, MvPowerSeries.coeff_mul]
  rfl

/-! ### 3. Steenrod Reduced Powers $P^k$ and Steenrod Squares $Sq^k$ -/

/-- The $k$-th mod-$p$ Steenrod reduced power $P^k = St^{(k)}$ acting on $P_n$. -/
noncomputable def steenrodPAction (p n k : ℕ) :
    MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
  stMilnorAction p n (Finsupp.single 1 k)

/-- Explicit unfolding of `steenrodPAction`. -/
theorem steenrodPAction_def (p n k : ℕ) :
    steenrodPAction p n k = stMilnorAction p n (Finsupp.single 1 k) := rfl

/-- The $k$-th mod-$2$ Steenrod square $Sq^k = P^k$ acting on
$\mathbb{F}_2[X_0, \dots, X_{n-1}]$. -/
noncomputable def steenrodSqAction (n k : ℕ) :
    MvPolynomial (Fin n) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) :=
  steenrodPAction 2 n k

/-- Explicit unfolding of `steenrodSqAction`. -/
theorem steenrodSqAction_def (n k : ℕ) :
    steenrodSqAction n k = steenrodPAction 2 n k := rfl

/-- The zero-th Steenrod reduced power $P^0$ is the identity on $P_n$. -/
@[simp, grind =]
theorem steenrodPAction_zero (p n : ℕ) : steenrodPAction p n 0 = LinearMap.id := by
  rw [steenrodPAction_def, Finsupp.single_zero, stMilnorAction_zero]

/-- Action of $P^0$ on a coordinate variable $X_j$. -/
@[grind =]
theorem steenrodPAction_X_zero (p n : ℕ) (j : Fin n) :
    steenrodPAction p n 0 (MvPolynomial.X j) = MvPolynomial.X j := by
  rw [steenrodPAction_zero, LinearMap.id_apply]

/-- Action of $P^1$ on a coordinate variable $X_j$: $P^1(X_j) = X_j^p$. -/
@[simp, grind =]
theorem steenrodPAction_X_one (p n : ℕ) (j : Fin n) :
    steenrodPAction p n 1 (MvPolynomial.X j) = MvPolynomial.X j ^ p := by
  rw [steenrodPAction_def, stMilnorAction_X_single_one]
  simp

/-- Vanishing of $P^k(X_j)$ for all $k > 1$. -/
theorem steenrodPAction_X_of_one_lt {p n k : ℕ} (hk : 1 < k) (j : Fin n) :
    steenrodPAction p n k (MvPolynomial.X j) = 0 := by
  rw [steenrodPAction_def]
  refine stMilnorAction_X_of_ne p n ?_ ?_ j
  · exact Finsupp.single_eq_zero.not.mpr (by omega)
  · intro m hm
    have hval : (Finsupp.single (1 : ℕ+) k) 1 = (Finsupp.single m 1) 1 :=
      congrArg (fun R : MilnorSeq ↦ R 1) hm
    rw [Finsupp.single_eq_same] at hval
    by_cases hm1 : m = 1
    · subst hm1
      rw [Finsupp.single_eq_same] at hval
      omega
    · rw [Finsupp.single_eq_of_ne' hm1] at hval
      omega

/-- The classical Cartan formula for Steenrod reduced powers on products in $P_n$:
$P^k(f g) = \sum_{a + b = k} P^a(f)\,P^b(g)$. -/
theorem steenrodPAction_mul (p n k : ℕ)
    (f g : MvPolynomial (Fin n) (ZMod p)) :
    steenrodPAction p n k (f * g) =
      ∑ ab ∈ Finset.antidiagonal k,
        steenrodPAction p n ab.1 f * steenrodPAction p n ab.2 g := by
  rw [steenrodPAction_def, stMilnorAction_mul]
  symm
  refine Finset.sum_nbij'
    (fun ab : ℕ × ℕ ↦ (Finsupp.single (1 : ℕ+) ab.1, Finsupp.single (1 : ℕ+) ab.2))
    (fun uv : MilnorSeq × MilnorSeq ↦ (uv.1 1, uv.2 1)) ?_ ?_ ?_ ?_ ?_
  · intro ab hab
    rw [Finset.mem_antidiagonal] at hab ⊢
    rw [← Finsupp.single_add, hab]
  · intro uv huv
    rw [Finset.mem_antidiagonal] at huv ⊢
    have h1 : (uv.1 + uv.2) 1 = (Finsupp.single (1 : ℕ+) k) 1 :=
      congrArg (fun R : MilnorSeq ↦ R 1) huv
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using h1
  · intro ab _
    ext <;> simp
  · intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    ext m
    · by_cases hm : m = 1
      · subst hm; simp
      · have hsum : uv.1 m + uv.2 m = 0 := by
          have h := congrArg (fun R : MilnorSeq ↦ R m) huv
          simpa [Finsupp.single_eq_of_ne' (Ne.symm hm)] using h
        have h1 : uv.1 m = 0 := by omega
        simp [Finsupp.single_eq_of_ne' (Ne.symm hm), h1]
    · by_cases hm : m = 1
      · subst hm; simp
      · have hsum : uv.1 m + uv.2 m = 0 := by
          have h := congrArg (fun R : MilnorSeq ↦ R m) huv
          simpa [Finsupp.single_eq_of_ne' (Ne.symm hm)] using h
        have h2 : uv.2 m = 0 := by omega
        simp [Finsupp.single_eq_of_ne' (Ne.symm hm), h2]
  · intro _ _
    rfl

private lemma cartanFamily_one {p n : ℕ}
    (Q : ℕ → MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p))
    (h0 : Q 0 = LinearMap.id)
    (hmul : ∀ (k : ℕ) (f g : MvPolynomial (Fin n) (ZMod p)),
      Q k (f * g) = ∑ ab ∈ Finset.antidiagonal k, Q ab.1 f * Q ab.2 g)
    (k : ℕ) : Q k 1 = if k = 0 then 1 else 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp [h0]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m)]
      have h1 : Q (m + 1) (1 * 1) = Q (m + 1) 1 := by rw [mul_one]
      rw [hmul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ'] at h1
      have hmid :
          ∑ x ∈ Finset.range m, Q (x + 1) 1 * Q (m + 1 - (x + 1)) 1 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        rw [ih (x + 1) (by omega), ite_eq_right (Nat.succ_ne_zero x), zero_mul]
      rw [hmid, Nat.sub_self, Nat.sub_zero, zero_add] at h1
      have h0_one : Q 0 1 = 1 := by simp [h0]
      rw [h0_one, one_mul, mul_one] at h1
      exact add_eq_left.mp h1

/-- Uniqueness of the Steenrod reduced powers $P^k$ on $P_n$: any family of $\mathbb{F}_p$-linear
endomorphisms satisfying $Q^0 = \mathrm{id}$, the Cartan formula on products, $Q^1(X_j) = X_j^p$,
and $Q^k(X_j) = 0$ for $k > 1$ coincides with `steenrodPAction p n`. -/
theorem steenrodPAction_unique {p n : ℕ}
    (Q : ℕ → MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p))
    (h0 : Q 0 = LinearMap.id)
    (hmul : ∀ (k : ℕ) (f g : MvPolynomial (Fin n) (ZMod p)),
      Q k (f * g) = ∑ ab ∈ Finset.antidiagonal k, Q ab.1 f * Q ab.2 g)
    (hX1 : ∀ j : Fin n, Q 1 (MvPolynomial.X j) = MvPolynomial.X j ^ p)
    (hXgt : ∀ (k : ℕ) (j : Fin n), 1 < k → Q k (MvPolynomial.X j) = 0)
    (k : ℕ) : Q k = steenrodPAction p n k := by
  have hX : ∀ (m : ℕ) (j : Fin n),
      Q m (MvPolynomial.X j) = steenrodPAction p n m (MvPolynomial.X j) := by
    intro m j
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [h0]
    · rcases eq_or_ne m 1 with rfl | hm1
      · rw [hX1, steenrodPAction_X_one]
      · have hgt : 1 < m := by omega
        rw [hXgt m j hgt, steenrodPAction_X_of_one_lt hgt j]
  refine LinearMap.ext fun f ↦ ?_
  induction f using MvPolynomial.induction_on generalizing k with
  | C a =>
    rw [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
      map_smul, map_smul, cartanFamily_one Q h0 hmul k,
      cartanFamily_one (steenrodPAction p n) (steenrodPAction_zero p n)
        (steenrodPAction_mul p n) k]
  | add f g ihf ihg =>
    rw [map_add, map_add, ihf k, ihg k]
  | mul_X f j ihf =>
    rw [hmul, steenrodPAction_mul]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [ihf ab.1, hX ab.2 j]

/-- The zero-th Steenrod square $Sq^0$ is the identity on $\mathbb{F}_2[X_0, \dots, X_{n-1}]$. -/
@[simp, grind =]
theorem steenrodSqAction_zero (n : ℕ) : steenrodSqAction n 0 = LinearMap.id :=
  steenrodPAction_zero 2 n

/-- Action of $Sq^1$ on a coordinate variable $X_j$: $Sq^1(X_j) = X_j^2$. -/
@[simp, grind =]
theorem steenrodSqAction_X_one (n : ℕ) (j : Fin n) :
    steenrodSqAction n 1 (MvPolynomial.X j) = MvPolynomial.X j ^ 2 :=
  steenrodPAction_X_one 2 n j

/-- Vanishing of $Sq^k(X_j)$ for all $k > 1$. -/
theorem steenrodSqAction_X_of_one_lt {n k : ℕ} (hk : 1 < k) (j : Fin n) :
    steenrodSqAction n k (MvPolynomial.X j) = 0 :=
  steenrodPAction_X_of_one_lt hk j

/-- The Cartan formula for Steenrod squares on products in $\mathbb{F}_2[X_0, \dots, X_{n-1}]$. -/
theorem steenrodSqAction_mul (n k : ℕ)
    (f g : MvPolynomial (Fin n) (ZMod 2)) :
    steenrodSqAction n k (f * g) =
      ∑ ab ∈ Finset.antidiagonal k,
        steenrodSqAction n ab.1 f * steenrodSqAction n ab.2 g :=
  steenrodPAction_mul 2 n k f g

/-! ### 4. Primitive Steenrod–Milnor Operations $St^{\Delta_i}$ -/

/-- The $i$-th primitive Steenrod–Milnor operation $St^{\Delta_i}$ acting on $P_n$. -/
noncomputable def stPrimitiveAction (p n i : ℕ) :
    MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
  stMilnorAction p n (deltaSeq i)

/-- Explicit unfolding of `stPrimitiveAction`. -/
theorem stPrimitiveAction_def (p n i : ℕ) :
    stPrimitiveAction p n i = stMilnorAction p n (deltaSeq i) := rfl

/-- For $i = 0$, $St^{\Delta_0} = St^0 = \mathrm{id}$ on $P_n$. -/
@[simp, grind =]
theorem stPrimitiveAction_zero (p n : ℕ) : stPrimitiveAction p n 0 = LinearMap.id := by
  rw [stPrimitiveAction_def, deltaSeq_zero, stMilnorAction_zero]

/-- For $i = 1$, $St^{\Delta_1} = P^1$ on $P_n$. -/
@[simp, grind =]
theorem stPrimitiveAction_one (p n : ℕ) : stPrimitiveAction p n 1 = steenrodPAction p n 1 := by
  rw [stPrimitiveAction_def, deltaSeq_one, steenrodPAction_def]

/-- For $i \ge 1$, the primitive Milnor operation $St^{\Delta_i}$ sends $X_j$ to $X_j^{p^i}$. -/
@[simp, grind =]
theorem stPrimitiveAction_X {p n i : ℕ} (hi : 1 ≤ i) (j : Fin n) :
    stPrimitiveAction p n i (MvPolynomial.X j) = MvPolynomial.X j ^ (p ^ i) := by
  rw [stPrimitiveAction_def, deltaSeq_of_pos hi]
  exact stMilnorAction_X_single_one p n ⟨i, hi⟩ j

private lemma antidiagonal_single_one (m : ℕ+) :
    Finset.antidiagonal (Finsupp.single m 1) =
      {(Finsupp.single m 1, 0), (0, Finsupp.single m 1)} := by
  ext uv
  simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro huv
    have hm : uv.1 m + uv.2 m = 1 := by
      have h := congrArg (fun R : MilnorSeq ↦ R m) huv
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using h
    have hother : ∀ k : ℕ+, k ≠ m → uv.1 k = 0 ∧ uv.2 k = 0 := by
      intro k hkm
      have h := congrArg (fun R : MilnorSeq ↦ R k) huv
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hkm)] at h
      exact ⟨by omega, by omega⟩
    rcases (by omega : uv.1 m = 1 ∧ uv.2 m = 0 ∨ uv.1 m = 0 ∧ uv.2 m = 1) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      ext k <;> by_cases hkm : k = m
      · subst hkm; simp [h1]
      · simp [Finsupp.single_eq_of_ne' (Ne.symm hkm), (hother k hkm).1]
      · subst hkm; simp [h2]
      · simp [(hother k hkm).2]
    · right
      ext k <;> by_cases hkm : k = m
      · subst hkm; simp [h1]
      · simp [(hother k hkm).1]
      · subst hkm; simp [h2]
      · simp [Finsupp.single_eq_of_ne' (Ne.symm hkm), (hother k hkm).2]
  · rintro (rfl | rfl) <;> simp

/-- Leibniz derivation identity for the primitive Steenrod–Milnor operation $St^{\Delta_i}$
($i \ge 1$): $St^{\Delta_i}(f g) = St^{\Delta_i}(f)\,g + f\,St^{\Delta_i}(g)$. -/
theorem stPrimitiveAction_mul {p n i : ℕ} (hi : 1 ≤ i)
    (f g : MvPolynomial (Fin n) (ZMod p)) :
    stPrimitiveAction p n i (f * g) =
      stPrimitiveAction p n i f * g + f * stPrimitiveAction p n i g := by
  let m : ℕ+ := ⟨i, hi⟩
  have hne : (Finsupp.single m 1, (0 : MilnorSeq)) ≠ (0, Finsupp.single m 1) := by
    intro h
    have h0 : Finsupp.single m 1 = (0 : MilnorSeq) := congrArg Prod.fst h
    exact Finsupp.single_eq_zero.not.mpr one_ne_zero h0
  rw [stPrimitiveAction_def, deltaSeq_of_pos hi]
  change stMilnorAction p n (Finsupp.single m 1) (f * g) =
    stMilnorAction p n (Finsupp.single m 1) f * g + f * stMilnorAction p n (Finsupp.single m 1) g
  rw [stMilnorAction_mul, antidiagonal_single_one m, Finset.sum_pair hne, stMilnorAction_zero,
    LinearMap.id_apply, LinearMap.id_apply]

/-- For $i \ge 1$, the primitive Steenrod–Milnor operation $St^{\Delta_i}$ bundled as an
$\mathbb{F}_p$-derivation on $P_n$. -/
noncomputable def stPrimitiveDerivation (p n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    Derivation (ZMod p) (MvPolynomial (Fin n) (ZMod p)) (MvPolynomial (Fin n) (ZMod p)) where
  toLinearMap := stPrimitiveAction p n i
  map_one_eq_zero' := by
    let m : ℕ+ := ⟨i, hi⟩
    rw [stPrimitiveAction_def, deltaSeq_of_pos hi]
    change stMilnorAction p n (Finsupp.single m 1) 1 = 0
    rw [stMilnorAction_one, ite_eq_right (Finsupp.single_eq_zero.not.mpr one_ne_zero)]
  leibniz' a b := by
    change stPrimitiveAction p n i (a * b) =
      a • stPrimitiveAction p n i b + b • stPrimitiveAction p n i a
    rw [stPrimitiveAction_mul hi a b, smul_eq_mul, smul_eq_mul, add_comm]
    ring

/-- Explicit unfolding of `stPrimitiveDerivation`. -/
@[simp]
theorem stPrimitiveDerivation_apply (p n : ℕ) {i : ℕ} (hi : 1 ≤ i)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    stPrimitiveDerivation p n hi f = stPrimitiveAction p n i f := rfl

/-- Power rule for the primitive Steenrod–Milnor operation $St^{\Delta_i}$ ($i \ge 1$):
$St^{\Delta_i}(f^m) = m \cdot (f^{m - 1} St^{\Delta_i}(f))$. -/
theorem stPrimitiveAction_pow {p n i : ℕ} (hi : 1 ≤ i)
    (f : MvPolynomial (Fin n) (ZMod p)) (m : ℕ) :
    stPrimitiveAction p n i (f ^ m) =
      (m : ZMod p) • (f ^ (m - 1) * stPrimitiveAction p n i f) := by
  have hpow := (stPrimitiveDerivation p n hi).leibniz_pow f m
  rw [stPrimitiveDerivation_apply, stPrimitiveDerivation_apply, smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul (ZMod p)] at hpow
  exact hpow

/-! ### 5. $\mathrm{GL}_n(\mathbb{F}_p)$-Equivariance and Inherited Action on $P_n^{\mathrm{GL}_n}$
-/

private lemma generalLinearAlgHom_pow_prime_pow (p : ℕ) [Fact p.Prime] (n : ℕ)
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (j : Fin n) (k : ℕ) :
    MvPolynomial.generalLinearAlgHom σ (MvPolynomial.X j ^ (p ^ k)) =
      ∑ l : Fin n,
        (σ : Matrix (Fin n) (Fin n) (ZMod p)) l j • (MvPolynomial.X l ^ (p ^ k)) := by
  rw [map_pow, MvPolynomial.generalLinearAlgHom_X]
  let frobPow : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
    (FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin n) (ZMod p))) ^ k
  have hfrob : ∀ g : MvPolynomial (Fin n) (ZMod p), frobPow g = g ^ (p ^ k) := fun g ↦ by
    rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_zmod]
  rw [← hfrob, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, hfrob]

private lemma map_generalLinearAlgHom_comp_totalSteenrodMilnor (p : ℕ) [Fact p.Prime] (n : ℕ)
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    (MvPowerSeries.mapAlgHom (MvPolynomial.generalLinearAlgHom σ)).comp
        (totalSteenrodMilnor p n) =
      (totalSteenrodMilnor p n).comp (MvPolynomial.generalLinearAlgHom σ) := by
  classical
  apply MvPolynomial.algHom_ext
  intro j
  ext R
  simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_map,
    totalSteenrodMilnor_X, MvPolynomial.generalLinearAlgHom_X, map_sum, map_smul]
  by_cases h0 : R = 0
  · subst h0
    simp
  · by_cases hs : ∃ k : ℕ+, R = Finsupp.single k 1
    · obtain ⟨k, rfl⟩ := hs
      simp [generalLinearAlgHom_pow_prime_pow]
    · have hnot : ∀ k : ℕ+, R ≠ Finsupp.single k 1 := not_exists.mp hs
      simp [coeff_totalSteenrodMilnorGen_of_ne p n j h0 hnot,
        fun l ↦ coeff_totalSteenrodMilnorGen_of_ne p n l h0 hnot]

/-- The Milnor basis operations $St^R$ commute with the linear substitution action of
$\mathrm{GL}_n(\mathbb{F}_p)$ on $P_n$. -/
theorem generalLinearGroup_smul_stMilnorAction (p : ℕ) [Fact p.Prime] (n : ℕ) (R : MilnorSeq)
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p))
    (f : MvPolynomial (Fin n) (ZMod p)) :
    σ • stMilnorAction p n R f = stMilnorAction p n R (σ • f) := by
  have h := congrArg (MvPowerSeries.coeff R)
    (DFunLike.congr_fun (map_generalLinearAlgHom_comp_totalSteenrodMilnor p n σ) f)
  simpa only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_map,
    MvPolynomial.generalLinearGroup_smul_def, stMilnorAction_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h

/-- The Steenrod reduced powers $P^k$ commute with the action of $\mathrm{GL}_n(\mathbb{F}_p)$
on $P_n$. -/
theorem generalLinearGroup_smul_steenrodPAction (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p))
    (f : MvPolynomial (Fin n) (ZMod p)) :
    σ • steenrodPAction p n k f = steenrodPAction p n k (σ • f) :=
  generalLinearGroup_smul_stMilnorAction p n (Finsupp.single 1 k) σ f

/-- The primitive Steenrod–Milnor operations $St^{\Delta_i}$ commute with the action of
$\mathrm{GL}_n(\mathbb{F}_p)$ on $P_n$. -/
theorem generalLinearGroup_smul_stPrimitiveAction (p : ℕ) [Fact p.Prime] (n i : ℕ)
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p))
    (f : MvPolynomial (Fin n) (ZMod p)) :
    σ • stPrimitiveAction p n i f = stPrimitiveAction p n i (σ • f) :=
  generalLinearGroup_smul_stMilnorAction p n (deltaSeq i) σ f

/-- Each Milnor basis operation $St^R$ preserves the $\mathrm{GL}_n(\mathbb{F}_p)$-invariant
subalgebra $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
theorem stMilnorAction_mem_generalLinear_fixedPoints (p : ℕ) [Fact p.Prime] (n : ℕ) (R : MilnorSeq)
    {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : f ∈ FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    stMilnorAction p n R f ∈
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := by
  intro σ
  rw [generalLinearGroup_smul_stMilnorAction, hf σ]

/-- Each Steenrod reduced power $P^k$ preserves the $\mathrm{GL}_n(\mathbb{F}_p)$-invariant
subalgebra $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
theorem steenrodPAction_mem_generalLinear_fixedPoints (p : ℕ) [Fact p.Prime] (n k : ℕ)
    {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : f ∈ FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    steenrodPAction p n k f ∈
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  stMilnorAction_mem_generalLinear_fixedPoints p n (Finsupp.single 1 k) hf

/-- Each primitive Steenrod–Milnor operation $St^{\Delta_i}$ preserves the
$\mathrm{GL}_n(\mathbb{F}_p)$-invariant subalgebra $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
theorem stPrimitiveAction_mem_generalLinear_fixedPoints (p : ℕ) [Fact p.Prime] (n i : ℕ)
    {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : f ∈ FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    stPrimitiveAction p n i f ∈
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  stMilnorAction_mem_generalLinear_fixedPoints p n (deltaSeq i) hf

/-- The inherited $\mathbb{F}_p$-linear action of $St^R$ on the invariant subalgebra
$P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
noncomputable def stMilnorFixedPointsAction (p : ℕ) [Fact p.Prime] (n : ℕ) (R : MilnorSeq) :
    FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) →ₗ[ZMod p]
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) where
  toFun f := ⟨stMilnorAction p n R f.1, stMilnorAction_mem_generalLinear_fixedPoints p n R f.2⟩
  map_add' f g := Subtype.ext (map_add (stMilnorAction p n R) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (stMilnorAction p n R) c f.1)

/-- Underlying polynomial value of `stMilnorFixedPointsAction`. -/
@[simp, grind =]
theorem coe_stMilnorFixedPointsAction (p : ℕ) [Fact p.Prime] (n : ℕ) (R : MilnorSeq)
    (f : FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    (stMilnorFixedPointsAction p n R f : MvPolynomial (Fin n) (ZMod p)) =
      stMilnorAction p n R f := rfl

/-- Cartan formula for the inherited action of $St^R$ on $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
theorem stMilnorFixedPointsAction_mul (p : ℕ) [Fact p.Prime] (n : ℕ) (R : MilnorSeq)
    (f g : FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    stMilnorFixedPointsAction p n R (f * g) =
      ∑ uv ∈ Finset.antidiagonal R,
        stMilnorFixedPointsAction p n uv.1 f * stMilnorFixedPointsAction p n uv.2 g := by
  ext
  simp [stMilnorAction_mul]

/-- The inherited $\mathbb{F}_p$-linear action of the Steenrod reduced power $P^k$ on
$P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
noncomputable def steenrodPFixedPointsAction (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) →ₗ[ZMod p]
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) where
  toFun f := ⟨steenrodPAction p n k f.1, steenrodPAction_mem_generalLinear_fixedPoints p n k f.2⟩
  map_add' f g := Subtype.ext (map_add (steenrodPAction p n k) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (steenrodPAction p n k) c f.1)

/-- Underlying polynomial value of `steenrodPFixedPointsAction`. -/
@[simp, grind =]
theorem coe_steenrodPFixedPointsAction (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (f : FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    (steenrodPFixedPointsAction p n k f : MvPolynomial (Fin n) (ZMod p)) =
      steenrodPAction p n k f := rfl

/-- Cartan formula for the inherited action of $P^k$ on $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
theorem steenrodPFixedPointsAction_mul (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (f g : FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    steenrodPFixedPointsAction p n k (f * g) =
      ∑ ab ∈ Finset.antidiagonal k,
        steenrodPFixedPointsAction p n ab.1 f * steenrodPFixedPointsAction p n ab.2 g := by
  ext
  simp [steenrodPAction_mul]

/-- The inherited $\mathbb{F}_p$-linear action of the primitive Steenrod–Milnor operation
$St^{\Delta_i}$ on $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
noncomputable def stPrimitiveFixedPointsAction (p : ℕ) [Fact p.Prime] (n i : ℕ) :
    FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) →ₗ[ZMod p]
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) where
  toFun f :=
    ⟨stPrimitiveAction p n i f.1, stPrimitiveAction_mem_generalLinear_fixedPoints p n i f.2⟩
  map_add' f g := Subtype.ext (map_add (stPrimitiveAction p n i) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (stPrimitiveAction p n i) c f.1)

/-- Underlying polynomial value of `stPrimitiveFixedPointsAction`. -/
@[simp, grind =]
theorem coe_stPrimitiveFixedPointsAction (p : ℕ) [Fact p.Prime] (n i : ℕ)
    (f : FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    (stPrimitiveFixedPointsAction p n i f : MvPolynomial (Fin n) (ZMod p)) =
      stPrimitiveAction p n i f := rfl

/-- Leibniz derivation identity for the inherited action of $St^{\Delta_i}$ ($i \ge 1$) on
$P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
theorem stPrimitiveFixedPointsAction_mul (p : ℕ) [Fact p.Prime] (n : ℕ) {i : ℕ} (hi : 1 ≤ i)
    (f g : FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    stPrimitiveFixedPointsAction p n i (f * g) =
      stPrimitiveFixedPointsAction p n i f * g + f * stPrimitiveFixedPointsAction p n i g := by
  ext
  simp [stPrimitiveAction_mul hi]

/-- For $i \ge 1$, the inherited action of $St^{\Delta_i}$ bundled as an $\mathbb{F}_p$-derivation
on $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
noncomputable def stPrimitiveFixedPointsDerivation (p : ℕ) [Fact p.Prime] (n : ℕ) {i : ℕ}
    (hi : 1 ≤ i) :
    Derivation (ZMod p)
      (FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)))
      (FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) where
  toLinearMap := stPrimitiveFixedPointsAction p n i
  map_one_eq_zero' := by
    ext m
    change (stPrimitiveAction p n i 1).coeff m = 0
    rw [← stPrimitiveDerivation_apply p n hi, (stPrimitiveDerivation p n hi).map_one_eq_zero]
    exact DFunLike.congr_fun AddMonoidAlgebra.coeff_zero m
  leibniz' a b := by
    change stPrimitiveFixedPointsAction p n i (a * b) =
      a • stPrimitiveFixedPointsAction p n i b + b • stPrimitiveFixedPointsAction p n i a
    rw [stPrimitiveFixedPointsAction_mul p n hi a b, smul_eq_mul, smul_eq_mul, add_comm]
    ring

end Papers.arxiv_2001_02138

end
