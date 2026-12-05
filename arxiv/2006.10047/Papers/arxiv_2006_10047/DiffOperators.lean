module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "A bijection proof of the Capelli's identity", arXiv:2006.10047 (v1),
https://arxiv.org/abs/2006.10047. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Polynomial Differential Operators, Noncommutative Column Determinants, and Normal Ordering

This module provides the shared algebraic infrastructure for `arXiv:2006.10047v1`:

1. Left-to-right noncommutative column determinants (`colDet` and `revColDet`), matching Section 1
   (lines 53--55), together with their agreement with `Matrix.det` on commuting families and their
   reversal symmetry under `Fin.rev`.
2. Polynomial multiplication (`mulPoly`) and formal partial differentiation (`pderivOp`) as
   $R$-linear endomorphisms of `MvPolynomial V R`.
3. The auxiliary commutative bipolynomial ring `Bipoly V R := MvPolynomial (V ⊕ V) R` in variables
   $\{x_v\} \cup \{y_v\}$, together with the normal-ordering linear map `normalOrder` sending
   $G(x) H(y) \mapsto G(x) H(\partial/\partial x)$ (Section 3, lines 146--148) and the dual
   anti-normal-ordering linear map `antiNormalOrder` sending $G(x) H(y) \mapsto
   H(\partial/\partial x) G(x)$ (Section 6, line 498), along with their exact Weyl commutator laws
   and descending-product summation utilities (`sum_pi_finRange_reverse_prod`, `units_neg_smul`).
-/

@[expose] public section

namespace Papers.arxiv_2006_10047

/-! ### Noncommutative Column Determinants -/

/-- Left-to-right noncommutative column determinant
$\sum_{\sigma \in \mathcal{S}_m} (-1)^\sigma M_{\sigma(0), 0} \cdots M_{\sigma(m-1), m-1}$
(Section 1, lines 53--55). -/
def colDet {A : Type*} [Ring A] {m : ℕ} (M : Fin m → Fin m → A) : A :=
  ∑ σ : Equiv.Perm (Fin m), σ.sign • ((List.finRange m).map fun j => M (σ j) j).prod

theorem colDet_def {A : Type*} [Ring A] {m : ℕ} (M : Fin m → Fin m → A) :
    colDet M = ∑ σ : Equiv.Perm (Fin m),
      σ.sign • ((List.finRange m).map fun j => M (σ j) j).prod := rfl

/-- Right-to-left (descending-column) noncommutative determinant
$\sum_{\sigma \in \mathcal{S}_m} (-1)^\sigma M_{\sigma(m-1), m-1} \cdots M_{\sigma(0), 0}$,
arising directly from the product ordering in Section 3 (lines 152--155 and 220--226). -/
def revColDet {A : Type*} [Ring A] {m : ℕ} (M : Fin m → Fin m → A) : A :=
  ∑ σ : Equiv.Perm (Fin m), σ.sign • ((List.finRange m).reverse.map fun j => M (σ j) j).prod

theorem revColDet_def {A : Type*} [Ring A] {m : ℕ} (M : Fin m → Fin m → A) :
    revColDet M = ∑ σ : Equiv.Perm (Fin m),
      σ.sign • ((List.finRange m).reverse.map fun j => M (σ j) j).prod := rfl

/-- Order-reversing permutation $i \mapsto m - 1 - i$ on `Fin m`. -/
def finRevPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp]
theorem finRevPerm_apply {m : ℕ} (i : Fin m) : finRevPerm m i = Fin.rev i := rfl

@[simp]
theorem finRevPerm_symm (m : ℕ) : (finRevPerm m).symm = finRevPerm m := rfl

@[simp]
theorem finRevPerm_mul_self (m : ℕ) : finRevPerm m * finRevPerm m = 1 := by
  apply Equiv.ext
  intro x
  exact Fin.rev_rev x

theorem list_finRange_reverse (m : ℕ) :
    (List.finRange m).reverse = (List.finRange m).map Fin.rev := by
  apply List.ext_getElem
  · simp only [List.length_reverse, List.length_finRange, List.length_map]
  · intro i h₁ h₂
    simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
      List.getElem_map]
    ext
    simp only [Fin.val_rev, Fin.val_cast]
    omega

/-- Reversing the column product order transforms `revColDet M` into `colDet` of the matrix with
both rows and columns reversed by `Fin.rev` (Section 3, lines 220--228). -/
theorem revColDet_eq_colDet_rev {A : Type*} [Ring A] {m : ℕ} (M : Fin m → Fin m → A) :
    revColDet M = colDet (fun i j => M (Fin.rev i) (Fin.rev j)) := by
  unfold revColDet colDet
  let rev := finRevPerm m
  have hrev_sq : rev * rev = 1 := finRevPerm_mul_self m
  let conj : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun σ => rev * σ * rev
      invFun := fun τ => rev * τ * rev
      left_inv := fun σ => by
        calc rev * (rev * σ * rev) * rev
            = (rev * rev) * σ * (rev * rev) := by simp only [mul_assoc]
          _ = σ := by rw [hrev_sq, one_mul, mul_one]
      right_inv := fun τ => by
        calc rev * (rev * τ * rev) * rev
            = (rev * rev) * τ * (rev * rev) := by simp only [mul_assoc]
          _ = τ := by rw [hrev_sq, one_mul, mul_one] }
  rw [← Equiv.sum_comp conj]
  apply Finset.sum_congr rfl
  intro σ _
  have hsign : (conj σ).sign = σ.sign := by
    change (rev * σ * rev).sign = σ.sign
    rw [map_mul, map_mul, mul_right_comm, ← sq]
    have hsq : rev.sign ^ 2 = 1 := Int.units_sq rev.sign
    rw [hsq, one_mul]
  rw [hsign, list_finRange_reverse, List.map_map]
  congr 2
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, conj, rev, Equiv.coe_fn_mk, Equiv.Perm.mul_apply,
    finRevPerm_apply, Fin.rev_rev]

/-- Over a commutative ring, `colDet` agrees with `Matrix.det`. -/
theorem colDet_eq_det {B : Type*} [CommRing B] {m : ℕ} (M : Matrix (Fin m) (Fin m) B) :
    colDet (fun i j => M i j) = Matrix.det M := by
  unfold colDet
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_def]

/-- Any ring homomorphism preserves `colDet`. -/
theorem ringHom_colDet {A₁ A₂ : Type*} [Ring A₁] [Ring A₂] (f : A₁ →+* A₂) {m : ℕ}
    (M : Fin m → Fin m → A₁) :
    f (colDet M) = colDet (fun i j => f (M i j)) := by
  unfold colDet
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def, Units.smul_def, map_zsmul f, map_list_prod, List.map_map]
  rfl

/-- Any ring homomorphism maps `Matrix.det` to `colDet` of the entrywise image. -/
theorem map_det_eq_colDet {B A : Type*} [CommRing B] [Ring A] (f : B →+* A) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) :
    f (Matrix.det M) = colDet (fun i j => f (M i j)) := by
  rw [← colDet_eq_det, ringHom_colDet]

/-! ### Polynomial Differential Operators and Weyl Commutators -/

/-- Algebra of $R$-linear operators on `MvPolynomial V R`. -/
abbrev DiffEnd (V : Type*) (R : Type*) [CommRing R] :=
  Module.End R (MvPolynomial V R)

/-- Multiplication operator $f \mapsto g \cdot f$ on `MvPolynomial V R`. -/
noncomputable def mulPoly {V R : Type*} [CommRing R] (g : MvPolynomial V R) : DiffEnd V R :=
  LinearMap.mulLeft R g

@[simp]
theorem mulPoly_apply {V R : Type*} [CommRing R] (g f : MvPolynomial V R) :
    mulPoly g f = g * f := rfl

@[simp]
theorem mulPoly_one {V R : Type*} [CommRing R] : mulPoly (1 : MvPolynomial V R) = 1 :=
  LinearMap.ext fun f => one_mul f

@[simp]
theorem mulPoly_zero {V R : Type*} [CommRing R] : mulPoly (0 : MvPolynomial V R) = 0 :=
  LinearMap.ext fun f => zero_mul f

theorem mulPoly_add {V R : Type*} [CommRing R] (g₁ g₂ : MvPolynomial V R) :
    mulPoly (g₁ + g₂) = mulPoly g₁ + mulPoly g₂ :=
  LinearMap.ext fun f => add_mul g₁ g₂ f

theorem mulPoly_mul {V R : Type*} [CommRing R] (g₁ g₂ : MvPolynomial V R) :
    mulPoly (g₁ * g₂) = mulPoly g₁ * mulPoly g₂ :=
  LinearMap.ext fun f => mul_assoc g₁ g₂ f

theorem mulPoly_smul {V R : Type*} [CommRing R] (r : R) (g : MvPolynomial V R) :
    mulPoly (r • g) = r • mulPoly g :=
  LinearMap.ext fun f => smul_mul_assoc r g f

/-- Multiplication operator bundled as a ring homomorphism `MvPolynomial V R →+* DiffEnd V R`. -/
noncomputable def mulPolyRingHom (V R : Type*) [CommRing R] :
    MvPolynomial V R →+* DiffEnd V R where
  toFun := mulPoly
  map_one' := mulPoly_one
  map_mul' := mulPoly_mul
  map_zero' := mulPoly_zero
  map_add' := mulPoly_add

theorem mulPoly_comm {V R : Type*} [CommRing R] (g₁ g₂ : MvPolynomial V R) :
    Commute (mulPoly g₁) (mulPoly g₂) := by
  rw [Commute, SemiconjBy, ← mulPoly_mul, ← mulPoly_mul, mul_comm]

/-- Formal partial derivative operator $\partial/\partial x_v$ on `MvPolynomial V R`. -/
noncomputable def pderivOp {V R : Type*} [CommRing R] (v : V) : DiffEnd V R :=
  (MvPolynomial.pderiv v).toLinearMap

@[simp]
theorem pderivOp_apply {V R : Type*} [CommRing R] (v : V) (f : MvPolynomial V R) :
    pderivOp v f = MvPolynomial.pderiv v f := rfl

theorem pderivOp_comm {V R : Type*} [CommRing R] (u v : V) :
    Commute (pderivOp (R := R) u) (pderivOp v) :=
  LinearMap.ext fun f => MvPolynomial.pderiv_comm u v f

/-- Fundamental polynomial Leibniz operator identity:
$\partial_v \circ \mathrm{mul}(g) = \mathrm{mul}(g) \circ \partial_v +
\mathrm{mul}(\partial_v g)$. -/
theorem pderivOp_mul_mulPoly {V R : Type*} [CommRing R] (v : V) (g : MvPolynomial V R) :
    pderivOp v * mulPoly g = mulPoly g * pderivOp v + mulPoly (MvPolynomial.pderiv v g) := by
  apply LinearMap.ext
  intro f
  change MvPolynomial.pderiv v (g * f) = g * MvPolynomial.pderiv v f + MvPolynomial.pderiv v g * f
  rw [MvPolynomial.pderiv_mul, add_comm]

/-- Commutator of $\partial_v^k$ with multiplication by $x_w$:
for $w = v$, $\partial_v^k x_v = x_v \partial_v^k + k \partial_v^{k-1}$; for $w \ne v$, they
commute. -/
theorem pderivOp_pow_mul_mulX {V R : Type*} [DecidableEq V] [CommRing R]
    (u v : V) (k : ℕ) :
    pderivOp (R := R) u ^ k * mulPoly (MvPolynomial.X v) =
      mulPoly (MvPolynomial.X v) * pderivOp u ^ k +
        if v = u then (k : R) • pderivOp u ^ (k - 1) else 0 := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_smul, ite_self, add_zero]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, ← mul_assoc, pderivOp_mul_mulPoly]
    by_cases hvu : v = u
    · subst hvu
      simp only [↓reduceIte, MvPolynomial.pderiv_X_self, mulPoly_one, Nat.add_sub_cancel,
        add_mul, one_mul, mul_smul_comm, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      have hpow : pderivOp (R := R) v * pderivOp v ^ m = pderivOp v ^ (m + 1) :=
        (pow_succ' (pderivOp v) m).symm
      have hpow2 : pderivOp (R := R) v * pderivOp v ^ (m - 1) =
          if m = 0 then pderivOp v else pderivOp v ^ m := by
        cases m with
        | zero => simp only [Nat.zero_sub, pow_zero, mul_one, ↓reduceIte]
        | succ m' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          exact (pow_succ' (pderivOp v) m').symm
      rw [mul_assoc (mulPoly (MvPolynomial.X v)), hpow, hpow2]
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_smul, add_zero, pow_zero]
        abel
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        abel
    · simp only [hvu, ↓reduceIte, MvPolynomial.pderiv_X_of_ne hvu, mulPoly_zero, add_zero,
        mul_zero]
      rw [mul_assoc, ← pow_succ']

/-! ### Auxiliary Bipolynomial Ring `Bipoly V R` and Normal / Anti-Normal Ordering -/

/-- Commutative polynomial ring in $\{x_v : v \in V\} \cup \{y_v : v \in V\}$
(Section 3, line 143). -/
abbrev Bipoly (V : Type*) (R : Type*) [CommRing R] :=
  MvPolynomial (V ⊕ V) R

/-- Indeterminate $x_v$ in `Bipoly V R`. -/
noncomputable def xVar {V R : Type*} [CommRing R] (v : V) : Bipoly V R :=
  MvPolynomial.X (Sum.inl v)

theorem xVar_def {V R : Type*} [CommRing R] (v : V) :
    xVar (R := R) v = MvPolynomial.X (Sum.inl v) := rfl

/-- Indeterminate $y_v$ in `Bipoly V R`. -/
noncomputable def yVar {V R : Type*} [CommRing R] (v : V) : Bipoly V R :=
  MvPolynomial.X (Sum.inr v)

theorem yVar_def {V R : Type*} [CommRing R] (v : V) :
    yVar (R := R) v = MvPolynomial.X (Sum.inr v) := rfl

/-- Embedding $G(x) \in R[x]$ into $R[x, y]$. -/
noncomputable def inlEmbed {V R : Type*} [CommRing R] :
    MvPolynomial V R →ₐ[R] Bipoly V R :=
  MvPolynomial.rename Sum.inl

/-- Embedding $H(y) \in R[y]$ into $R[x, y]$. -/
noncomputable def inrEmbed {V R : Type*} [CommRing R] :
    MvPolynomial V R →ₐ[R] Bipoly V R :=
  MvPolynomial.rename Sum.inr

theorem inrEmbed_def {V R : Type*} [CommRing R] (p : MvPolynomial V R) :
    inrEmbed p = MvPolynomial.rename Sum.inr p := rfl

@[simp]
theorem inlEmbed_X {V R : Type*} [CommRing R] (v : V) :
    inlEmbed (MvPolynomial.X v : MvPolynomial V R) = xVar v :=
  MvPolynomial.rename_X Sum.inl v

@[simp]
theorem inrEmbed_X {V R : Type*} [CommRing R] (v : V) :
    inrEmbed (MvPolynomial.X v : MvPolynomial V R) = yVar v :=
  MvPolynomial.rename_X Sum.inr v

/-- $x$-exponent multi-index extracted from $d : (V \oplus V) \to_0 \mathbb{N}$. -/
noncomputable def inlDeg {V : Type*} (d : (V ⊕ V) →₀ ℕ) : V →₀ ℕ :=
  d.comapDomain Sum.inl Sum.inl_injective.injOn

@[simp]
theorem inlDeg_apply {V : Type*} (d : (V ⊕ V) →₀ ℕ) (v : V) :
    inlDeg d v = d (Sum.inl v) := rfl

@[simp]
theorem inlDeg_zero {V : Type*} : inlDeg (0 : (V ⊕ V) →₀ ℕ) = 0 := by
  ext v
  rfl

theorem inlDeg_add {V : Type*} (d₁ d₂ : (V ⊕ V) →₀ ℕ) :
    inlDeg (d₁ + d₂) = inlDeg d₁ + inlDeg d₂ := by
  ext v
  rfl

theorem inlDeg_sub_inl_single {V : Type*} (d : (V ⊕ V) →₀ ℕ) (v : V) :
    inlDeg (d - Finsupp.single (Sum.inl v) 1) = inlDeg d - Finsupp.single v 1 := by
  classical
  ext w
  simp only [inlDeg_apply, Finsupp.tsub_apply, Finsupp.single_apply, Sum.inl.injEq]

theorem inlDeg_sub_inr_single {V : Type*} (d : (V ⊕ V) →₀ ℕ) (v : V) :
    inlDeg (d - Finsupp.single (Sum.inr v) 1) = inlDeg d := by
  classical
  ext w
  simp only [inlDeg_apply, Finsupp.tsub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
    Nat.sub_zero]

/-- Multiplication operator for the $x$-monomial part of $d$. -/
noncomputable def xMonomOp {V R : Type*} [CommRing R] (d : (V ⊕ V) →₀ ℕ) : DiffEnd V R :=
  mulPoly (MvPolynomial.monomial (inlDeg d) 1)

@[simp]
theorem xMonomOp_zero {V R : Type*} [CommRing R] :
    xMonomOp (0 : (V ⊕ V) →₀ ℕ) = (1 : DiffEnd V R) := by
  unfold xMonomOp
  rw [inlDeg_zero, MvPolynomial.monomial_zero', map_one, mulPoly_one]

theorem xMonomOp_add {V R : Type*} [CommRing R] (d₁ d₂ : (V ⊕ V) →₀ ℕ) :
    xMonomOp (R := R) (d₁ + d₂) = xMonomOp d₁ * xMonomOp d₂ := by
  unfold xMonomOp
  rw [inlDeg_add, ← mulPoly_mul, MvPolynomial.monomial_mul_monomial, one_mul]

theorem xMonomOp_single_inl {V R : Type*} [CommRing R] (v : V) :
    xMonomOp (R := R) (Finsupp.single (Sum.inl v) 1) = mulPoly (MvPolynomial.X v) := by
  classical
  unfold xMonomOp
  have hdeg : inlDeg (Finsupp.single (Sum.inl v) 1 : (V ⊕ V) →₀ ℕ) = Finsupp.single v 1 := by
    ext w
    simp only [inlDeg_apply, Finsupp.single_apply, Sum.inl.injEq]
  rw [hdeg, ← MvPolynomial.X]

/-- Differential operator for the $y$-monomial part of $d$, ordered along `L : List V`. -/
noncomputable def yMonomOp {V R : Type*} [CommRing R] (L : List V) (d : (V ⊕ V) →₀ ℕ) :
    DiffEnd V R :=
  (L.map fun v => pderivOp (R := R) v ^ d (Sum.inr v)).prod

theorem commute_pderivOp_yMonomOp {V R : Type*} [CommRing R] (u : V) (L : List V)
    (d : (V ⊕ V) →₀ ℕ) :
    Commute (pderivOp (R := R) u) (yMonomOp L d) := by
  unfold yMonomOp
  apply Commute.list_prod_right
  intro T hT
  rcases List.mem_map.mp hT with ⟨v, _, rfl⟩
  exact (pderivOp_comm u v).pow_right _

@[simp]
theorem yMonomOp_zero {V R : Type*} [CommRing R] (L : List V) :
    yMonomOp (R := R) L 0 = 1 := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    simp only [yMonomOp, List.map_cons, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
      List.prod_cons, one_mul]
    exact ih

theorem yMonomOp_add {V R : Type*} [CommRing R] (L : List V) (d₁ d₂ : (V ⊕ V) →₀ ℕ) :
    yMonomOp (R := R) L (d₁ + d₂) = yMonomOp L d₁ * yMonomOp L d₂ := by
  induction L with
  | nil =>
    simp only [yMonomOp, List.map_nil, List.prod_nil, mul_one]
  | cons v vs ih =>
    simp only [yMonomOp, List.map_cons, Finsupp.coe_add, Pi.add_apply, pow_add,
      List.prod_cons] at ih ⊢
    rw [ih]
    have hcomm : Commute (pderivOp (R := R) v ^ d₂ (Sum.inr v)) (yMonomOp vs d₁) :=
      (commute_pderivOp_yMonomOp v vs d₁).pow_left _
    have hcomm' : pderivOp (R := R) v ^ d₂ (Sum.inr v) *
        (List.map (fun x => pderivOp x ^ d₁ (Sum.inr x)) vs).prod =
        (List.map (fun x => pderivOp x ^ d₁ (Sum.inr x)) vs).prod *
        pderivOp v ^ d₂ (Sum.inr v) := hcomm.eq
    calc pderivOp v ^ d₁ (Sum.inr v) * pderivOp v ^ d₂ (Sum.inr v) *
          ((List.map (fun x => pderivOp x ^ d₁ (Sum.inr x)) vs).prod *
           (List.map (fun x => pderivOp x ^ d₂ (Sum.inr x)) vs).prod)
        = pderivOp v ^ d₁ (Sum.inr v) *
            ((pderivOp v ^ d₂ (Sum.inr v) *
              (List.map (fun x => pderivOp x ^ d₁ (Sum.inr x)) vs).prod) *
             (List.map (fun x => pderivOp x ^ d₂ (Sum.inr x)) vs).prod) := by
          simp only [mul_assoc]
      _ = pderivOp v ^ d₁ (Sum.inr v) *
            (((List.map (fun x => pderivOp x ^ d₁ (Sum.inr x)) vs).prod *
              pderivOp v ^ d₂ (Sum.inr v)) *
             (List.map (fun x => pderivOp x ^ d₂ (Sum.inr x)) vs).prod) := by
          rw [hcomm']
      _ = (pderivOp v ^ d₁ (Sum.inr v) *
            (List.map (fun x => pderivOp x ^ d₁ (Sum.inr x)) vs).prod) *
           (pderivOp v ^ d₂ (Sum.inr v) *
            (List.map (fun x => pderivOp x ^ d₂ (Sum.inr x)) vs).prod) := by
          simp only [mul_assoc]

theorem yMonomOp_congr_inr {V R : Type*} [CommRing R] (L : List V)
    {d₁ d₂ : (V ⊕ V) →₀ ℕ} (h : ∀ v : V, d₁ (Sum.inr v) = d₂ (Sum.inr v)) :
    yMonomOp (R := R) L d₁ = yMonomOp L d₂ := by
  unfold yMonomOp
  congr 1
  apply List.map_congr_left
  intro v _
  rw [h v]

theorem yMonomOp_single_inr {V R : Type*} [CommRing R]
    {L : List V} (hnd : L.Nodup) {v : V} (hv : v ∈ L) :
    yMonomOp (R := R) L (Finsupp.single (Sum.inr v) 1) = pderivOp v := by
  classical
  induction L with
  | nil => cases hv
  | cons u us ih =>
    rcases List.nodup_cons.mp hnd with ⟨hu_not_mem, hus_nd⟩
    rcases List.mem_cons.mp hv with rfl | hv_us
    · unfold yMonomOp
      rw [List.map_cons, Finsupp.single_eq_same, pow_one, List.prod_cons]
      have hmap : List.map (fun w => pderivOp (R := R) w ^
          (Finsupp.single (Sum.inr v) 1 : (V ⊕ V) →₀ ℕ) (Sum.inr w)) us =
          List.map (fun _ => (1 : DiffEnd V R)) us := by
        apply List.map_congr_left
        intro w hw
        have hne : (Sum.inr w : V ⊕ V) ≠ Sum.inr v := by
          intro heq
          cases heq
          exact hu_not_mem hw
        simp only [Finsupp.single_apply, hne.symm, ↓reduceIte, pow_zero]
      rw [hmap, List.prod_eq_one]
      · exact mul_one _
      · intro x hx
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
        rfl
    · have hne_uv : v ≠ u := by
        rintro rfl
        exact hu_not_mem hv_us
      have hne_sum : (Sum.inr u : V ⊕ V) ≠ Sum.inr v := by
        intro heq
        cases heq
        exact hne_uv rfl
      change pderivOp u ^ (Finsupp.single (Sum.inr v) 1 : (V ⊕ V) →₀ ℕ) (Sum.inr u) *
        yMonomOp us (Finsupp.single (Sum.inr v) 1) = pderivOp v
      rw [Finsupp.single_eq_of_ne hne_sum, pow_zero, one_mul]
      exact ih hus_nd hv_us

/-- Commutator of `yMonomOp L d` with `mulPoly (X v)` when `L` has no duplicates and contains
`v`. -/
theorem yMonomOp_mul_mulX {V R : Type*} [CommRing R]
    {L : List V} (hnd : L.Nodup) (v : V) (d : (V ⊕ V) →₀ ℕ)
    (hv_or : v ∈ L ∨ d (Sum.inr v) = 0) :
    yMonomOp (R := R) L d * mulPoly (MvPolynomial.X v) =
      mulPoly (MvPolynomial.X v) * yMonomOp L d +
        (d (Sum.inr v) : R) • yMonomOp L (d - Finsupp.single (Sum.inr v) 1) := by
  classical
  induction L with
  | nil =>
    rcases hv_or with hv | hzero
    · cases hv
    · simp only [yMonomOp, List.map_nil, List.prod_nil, one_mul, mul_one, hzero,
        Nat.cast_zero, zero_smul, add_zero]
  | cons u us ih =>
    rcases List.nodup_cons.mp hnd with ⟨hu_not_mem, hus_nd⟩
    let d' : (V ⊕ V) →₀ ℕ := d - Finsupp.single (Sum.inr v) 1
    have hcons : ∀ (ws : List V) (x : V), yMonomOp (R := R) (x :: ws) d =
        pderivOp x ^ d (Sum.inr x) * yMonomOp ws d := fun _ _ => rfl
    have hcons_sub : ∀ (ws : List V) (x : V), yMonomOp (R := R) (x :: ws) d' =
        pderivOp x ^ d' (Sum.inr x) * yMonomOp ws d' := fun _ _ => rfl
    by_cases hvu : v = u
    · subst hvu
      have hcomm_tail : yMonomOp (R := R) us d * mulPoly (MvPolynomial.X v) =
          mulPoly (MvPolynomial.X v) * yMonomOp us d := by
        have aux : ∀ ws : List V, v ∉ ws →
            yMonomOp (R := R) ws d * mulPoly (MvPolynomial.X v) =
              mulPoly (MvPolynomial.X v) * yMonomOp ws d := by
          intro ws hnot
          induction ws with
          | nil => simp only [yMonomOp, List.map_nil, List.prod_nil, one_mul, mul_one]
          | cons w ws' ihw =>
            have hvw : v ≠ w := fun h => hnot (h ▸ List.mem_cons_self)
            have hvw' : v ∉ ws' := fun h => hnot (List.mem_cons_of_mem w h)
            change pderivOp w ^ d (Sum.inr w) * yMonomOp ws' d * mulPoly (MvPolynomial.X v) =
              mulPoly (MvPolynomial.X v) * (pderivOp w ^ d (Sum.inr w) * yMonomOp ws' d)
            rw [mul_assoc, ihw hvw', ← mul_assoc, pderivOp_pow_mul_mulX]
            simp only [hvw, ↓reduceIte, add_zero, mul_assoc]
        exact aux us hu_not_mem
      have htail_sub : yMonomOp (R := R) us (d - Finsupp.single (Sum.inr v) 1) =
          yMonomOp us d := by
        unfold yMonomOp
        congr 1
        apply List.map_congr_left
        intro w hw
        have hne : Sum.inr v ≠ (Sum.inr w : V ⊕ V) := by
          intro heq
          cases heq
          exact hu_not_mem hw
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, hne, ↓reduceIte, Nat.sub_zero]
      rw [hcons, show yMonomOp (R := R) (v :: us) (d - Finsupp.single (Sum.inr v) 1) =
          pderivOp v ^ d' (Sum.inr v) * yMonomOp us d' from hcons_sub us v,
        mul_assoc, hcomm_tail, ← mul_assoc, pderivOp_pow_mul_mulX]
      simp only [d', ↓reduceIte, add_mul, mul_assoc, smul_mul_assoc, Finsupp.tsub_apply,
        Finsupp.single_eq_same, htail_sub]
    · have hv_us : v ∈ us ∨ d (Sum.inr v) = 0 := by
        rcases hv_or with hv | hzero
        · exact Or.inl (List.mem_of_ne_of_mem hvu hv)
        · exact Or.inr hzero
      have hne_sum : Sum.inr v ≠ (Sum.inr u : V ⊕ V) := by
        intro heq
        cases heq
        exact hvu rfl
      rw [hcons, show yMonomOp (R := R) (u :: us) (d - Finsupp.single (Sum.inr v) 1) =
          pderivOp u ^ d' (Sum.inr u) * yMonomOp us d' from hcons_sub us u,
        mul_assoc, ih hus_nd hv_us, mul_add, ← mul_assoc, pderivOp_pow_mul_mulX]
      simp only [d', hvu, ↓reduceIte, add_zero, mul_assoc, mul_smul_comm, Finsupp.tsub_apply,
        Finsupp.single_apply, hne_sum, Nat.sub_zero]

/-- Linear map built from a monomial-indexed family `T : ((V ⊕ V) →₀ ℕ) → DiffEnd V R`. -/
noncomputable def bipolyLift {V R : Type*} [CommRing R]
    (T : ((V ⊕ V) →₀ ℕ) → DiffEnd V R) : Bipoly V R →ₗ[R] DiffEnd V R where
  toFun F := ∑ d ∈ F.support, F.coeff d • T d
  map_add' F₁ F₂ := by
    classical
    have h₁ : ∑ d ∈ F₁.support, F₁.coeff d • T d =
        ∑ d ∈ F₁.support ∪ F₂.support, F₁.coeff d • T d :=
      Finset.sum_subset Finset.subset_union_left fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
    have h₂ : ∑ d ∈ F₂.support, F₂.coeff d • T d =
        ∑ d ∈ F₁.support ∪ F₂.support, F₂.coeff d • T d :=
      Finset.sum_subset Finset.subset_union_right fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
    have h₁₂ : ∑ d ∈ (F₁ + F₂).support, (F₁ + F₂).coeff d • T d =
        ∑ d ∈ F₁.support ∪ F₂.support, (F₁ + F₂).coeff d • T d :=
      Finset.sum_subset MvPolynomial.support_add fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
    rw [h₁, h₂, h₁₂, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
      MvPolynomial.lcoeff_apply, add_smul]
  map_smul' r F := by
    classical
    dsimp only [RingHom.id_apply]
    have hr : ∑ d ∈ (r • F).support, (r • F).coeff d • T d =
        ∑ d ∈ F.support, (r • F).coeff d • T d :=
      Finset.sum_subset MvPolynomial.support_smul fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
    rw [hr, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

@[simp]
theorem bipolyLift_monomial {V R : Type*} [CommRing R]
    (T : ((V ⊕ V) →₀ ℕ) → DiffEnd V R) (d : (V ⊕ V) →₀ ℕ) (r : R) :
    bipolyLift T (MvPolynomial.monomial d r) = r • T d := by
  classical
  dsimp only [bipolyLift, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hr : r = 0
  · subst hr
    simp only [MvPolynomial.monomial_zero, MvPolynomial.support_zero, Finset.sum_empty,
      zero_smul]
  · have hsupp : (MvPolynomial.monomial d r).support = {d} :=
      MvPolynomial.support_monomial_subset.antisymm fun x hx => by
        rw [Finset.mem_singleton.mp hx, MvPolynomial.mem_support_iff,
          MvPolynomial.coeff_monomial]
        simp only [↓reduceIte]
        exact hr
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp only [↓reduceIte]

/-- Normal-ordering linear map $F \mapsto F(\partial)$ sending $G(x) H(y) \mapsto
G(x) H(\partial/\partial x)$ (Section 3, lines 146--148). -/
noncomputable def normalOrder {V R : Type*} [CommRing R] (L : List V) :
    Bipoly V R →ₗ[R] DiffEnd V R :=
  bipolyLift fun d => xMonomOp d * yMonomOp L d

/-- Dual anti-normal-ordering linear map $F \mapsto F^{\mathrm{dual}}(\partial)$ sending
$G(x) H(y) \mapsto H(\partial/\partial x) G(x)$ (Section 6, line 498). -/
noncomputable def antiNormalOrder {V R : Type*} [CommRing R] (L : List V) :
    Bipoly V R →ₗ[R] DiffEnd V R :=
  bipolyLift fun d => yMonomOp L d * xMonomOp d

@[simp]
theorem normalOrder_monomial {V R : Type*} [CommRing R] (L : List V)
    (d : (V ⊕ V) →₀ ℕ) (r : R) :
    normalOrder L (MvPolynomial.monomial d r) = r • (xMonomOp d * yMonomOp L d) :=
  bipolyLift_monomial _ d r

@[simp]
theorem antiNormalOrder_monomial {V R : Type*} [CommRing R] (L : List V)
    (d : (V ⊕ V) →₀ ℕ) (r : R) :
    antiNormalOrder L (MvPolynomial.monomial d r) = r • (yMonomOp L d * xMonomOp d) :=
  bipolyLift_monomial _ d r

@[simp]
theorem normalOrder_one {V R : Type*} [CommRing R] (L : List V) :
    normalOrder L (1 : Bipoly V R) = 1 := by
  change normalOrder L (MvPolynomial.monomial 0 1) = 1
  rw [normalOrder_monomial, xMonomOp_zero, yMonomOp_zero, one_mul, one_smul]

@[simp]
theorem antiNormalOrder_one {V R : Type*} [CommRing R] (L : List V) :
    antiNormalOrder L (1 : Bipoly V R) = 1 := by
  change antiNormalOrder L (MvPolynomial.monomial 0 1) = 1
  rw [antiNormalOrder_monomial, yMonomOp_zero, xMonomOp_zero, one_mul, one_smul]

@[simp]
theorem normalOrder_C {V R : Type*} [CommRing R] (L : List V) (r : R) :
    normalOrder L (MvPolynomial.C r) = r • (1 : DiffEnd V R) := by
  rw [MvPolynomial.C_eq_smul_one, map_smul, normalOrder_one]

@[simp]
theorem antiNormalOrder_C {V R : Type*} [CommRing R] (L : List V) (r : R) :
    antiNormalOrder L (MvPolynomial.C r) = r • (1 : DiffEnd V R) := by
  rw [MvPolynomial.C_eq_smul_one, map_smul, antiNormalOrder_one]

theorem normalOrder_xVar_mul {V R : Type*} [CommRing R] (L : List V)
    (v : V) (F : Bipoly V R) :
    normalOrder L (xVar v * F) = mulPoly (MvPolynomial.X v) * normalOrder L F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial d r =>
    have hx : (xVar v : Bipoly V R) = MvPolynomial.monomial (Finsupp.single (Sum.inl v) 1) 1 :=
      rfl
    rw [hx, MvPolynomial.monomial_mul_monomial, one_mul, normalOrder_monomial,
      normalOrder_monomial, mul_smul_comm, xMonomOp_add, xMonomOp_single_inl, mul_assoc]
    have hy : yMonomOp (R := R) L (Finsupp.single (Sum.inl v) 1 + d) = yMonomOp L d := by
      apply yMonomOp_congr_inr
      intro w
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
        zero_add]
    rw [hy]

theorem antiNormalOrder_mul_xVar {V R : Type*} [CommRing R] (L : List V)
    (F : Bipoly V R) (v : V) :
    antiNormalOrder L (F * xVar v) = antiNormalOrder L F * mulPoly (MvPolynomial.X v) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial d r =>
    have hx : (xVar v : Bipoly V R) = MvPolynomial.monomial (Finsupp.single (Sum.inl v) 1) 1 :=
      rfl
    rw [hx, MvPolynomial.monomial_mul_monomial, mul_one, antiNormalOrder_monomial,
      antiNormalOrder_monomial, smul_mul_assoc, xMonomOp_add, xMonomOp_single_inl, ← mul_assoc]
    have hy : yMonomOp (R := R) L (d + Finsupp.single (Sum.inl v) 1) = yMonomOp L d := by
      apply yMonomOp_congr_inr
      intro w
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
        add_zero]
    rw [hy]

theorem normalOrder_inlEmbed_mul {V R : Type*} [CommRing R] (L : List V)
    (G : MvPolynomial V R) (F : Bipoly V R) :
    normalOrder L (inlEmbed G * F) = mulPoly G * normalOrder L F := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [inlEmbed, MvPolynomial.rename_C, MvPolynomial.C_mul', map_smul,
      MvPolynomial.C_eq_smul_one, mulPoly_smul, mulPoly_one, smul_mul_assoc, one_mul]
  | add p q hp hq =>
    rw [map_add, add_mul, map_add, hp, hq, mulPoly_add, add_mul]
  | mul_X p v hp =>
    rw [mul_comm p, map_mul inlEmbed, inlEmbed_X, mul_assoc, normalOrder_xVar_mul, hp,
      mulPoly_mul, mul_assoc]

theorem antiNormalOrder_mul_inlEmbed {V R : Type*} [CommRing R] (L : List V)
    (F : Bipoly V R) (G : MvPolynomial V R) :
    antiNormalOrder L (F * inlEmbed G) = antiNormalOrder L F * mulPoly G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [inlEmbed, MvPolynomial.rename_C, mul_comm F, MvPolynomial.C_mul', map_smul,
      MvPolynomial.C_eq_smul_one, mulPoly_smul, mulPoly_one, mul_smul_comm, mul_one]
  | add p q hp hq =>
    rw [map_add, mul_add, map_add, hp, hq, mulPoly_add, mul_add]
  | mul_X p v hp =>
    rw [map_mul inlEmbed, inlEmbed_X, ← mul_assoc, antiNormalOrder_mul_xVar, hp, mul_assoc,
      ← mulPoly_mul]

@[simp]
theorem normalOrder_inlEmbed {V R : Type*} [CommRing R] (L : List V)
    (G : MvPolynomial V R) :
    normalOrder L (inlEmbed G) = mulPoly G := by
  simpa only [mul_one, normalOrder_one] using normalOrder_inlEmbed_mul L G 1

@[simp]
theorem antiNormalOrder_inlEmbed {V R : Type*} [CommRing R] (L : List V)
    (G : MvPolynomial V R) :
    antiNormalOrder L (inlEmbed G) = mulPoly G := by
  simpa only [one_mul, antiNormalOrder_one] using antiNormalOrder_mul_inlEmbed L 1 G

theorem normalOrder_mul_yVar {V R : Type*} [CommRing R]
    {L : List V} (hnd : L.Nodup) {v : V} (hv : v ∈ L) (F : Bipoly V R) :
    normalOrder L (F * yVar v) = normalOrder L F * pderivOp v := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial d r =>
    have hy : (yVar v : Bipoly V R) = MvPolynomial.monomial (Finsupp.single (Sum.inr v) 1) 1 :=
      rfl
    rw [hy, MvPolynomial.monomial_mul_monomial, mul_one, normalOrder_monomial,
      normalOrder_monomial, smul_mul_assoc, yMonomOp_add, yMonomOp_single_inr hnd hv, ← mul_assoc]
    have hx : xMonomOp (R := R) (d + Finsupp.single (Sum.inr v) 1) = xMonomOp d := by
      unfold xMonomOp
      have hdeg : inlDeg (d + Finsupp.single (Sum.inr v) 1) = inlDeg d := by
        ext w
        simp only [inlDeg_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          reduceCtorEq, ↓reduceIte, add_zero]
      rw [hdeg]
    rw [hx]

theorem antiNormalOrder_yVar_mul {V R : Type*} [CommRing R]
    {L : List V} (hnd : L.Nodup) {v : V} (hv : v ∈ L) (F : Bipoly V R) :
    antiNormalOrder L (yVar v * F) = pderivOp v * antiNormalOrder L F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial d r =>
    have hy : (yVar v : Bipoly V R) = MvPolynomial.monomial (Finsupp.single (Sum.inr v) 1) 1 :=
      rfl
    rw [hy, MvPolynomial.monomial_mul_monomial, one_mul, antiNormalOrder_monomial,
      antiNormalOrder_monomial, mul_smul_comm, yMonomOp_add, yMonomOp_single_inr hnd hv,
      mul_assoc]
    have hx : xMonomOp (R := R) (Finsupp.single (Sum.inr v) 1 + d) = xMonomOp d := by
      unfold xMonomOp
      have hdeg : inlDeg (Finsupp.single (Sum.inr v) 1 + d) = inlDeg d := by
        ext w
        simp only [inlDeg_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          reduceCtorEq, ↓reduceIte, zero_add]
      rw [hdeg]
    rw [hx]

/-- Ring homomorphism $H(y) \mapsto H(\partial/\partial x)$ into `DiffEnd V R`. -/
noncomputable def evalPDeriv {V R : Type*} [CommRing R]
    (L : List V) (hnd : L.Nodup) (hall : ∀ v : V, v ∈ L) :
    MvPolynomial V R →+* DiffEnd V R where
  toFun H := normalOrder L (inrEmbed H)
  map_one' := by rw [map_one, normalOrder_one]
  map_zero' := by rw [map_zero, map_zero]
  map_add' p q := by rw [map_add, map_add]
  map_mul' p q := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [mul_comm p, map_mul inrEmbed, inrEmbed, MvPolynomial.rename_C, MvPolynomial.C_mul',
        map_smul, MvPolynomial.C_eq_smul_one, map_smul, normalOrder_one, mul_smul_comm, mul_one]
    | add q₁ q₂ h₁ h₂ =>
      rw [mul_add, map_add, map_add, h₁, h₂, map_add, map_add, mul_add]
    | mul_X q₁ v hq₁ =>
      rw [← mul_assoc, map_mul inrEmbed, inrEmbed_X, normalOrder_mul_yVar hnd (hall v), hq₁,
        map_mul inrEmbed, inrEmbed_X, normalOrder_mul_yVar hnd (hall v), mul_assoc]

theorem evalPDeriv_apply {V R : Type*} [CommRing R]
    (L : List V) (hnd : L.Nodup) (hall : ∀ v : V, v ∈ L) (H : MvPolynomial V R) :
    evalPDeriv L hnd hall H = normalOrder L (inrEmbed H) := rfl

@[simp]
theorem evalPDeriv_X {V R : Type*} [CommRing R]
    (L : List V) (hnd : L.Nodup) (hall : ∀ v : V, v ∈ L) (v : V) :
    evalPDeriv L hnd hall (MvPolynomial.X v) = pderivOp (R := R) v := by
  dsimp only [evalPDeriv, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [inrEmbed_X, ← one_mul (yVar (R := R) v), normalOrder_mul_yVar hnd (hall v),
    normalOrder_one, one_mul]

/-- Section 3 defining specification (line 147): for $F(x, y) = G(x) H(y)$,
$F(\partial) = G(x) H(\partial/\partial x)$. -/
theorem normalOrder_pure_mul {V R : Type*} [CommRing R]
    (L : List V) (hnd : L.Nodup) (hall : ∀ v : V, v ∈ L)
    (G H : MvPolynomial V R) :
    normalOrder L (inlEmbed G * inrEmbed H) = mulPoly G * evalPDeriv L hnd hall H :=
  normalOrder_inlEmbed_mul L G (inrEmbed H)

/-- Agreement of `antiNormalOrder` and `evalPDeriv` on pure $y$-polynomials $H(y)$. -/
theorem antiNormalOrder_inrEmbed {V R : Type*} [CommRing R]
    (L : List V) (hnd : L.Nodup) (hall : ∀ v : V, v ∈ L) (H : MvPolynomial V R) :
    antiNormalOrder L (inrEmbed H) = evalPDeriv L hnd hall H := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a =>
    dsimp only [evalPDeriv, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [inrEmbed, MvPolynomial.rename_C, antiNormalOrder_C, normalOrder_C]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add]
  | mul_X p v hp =>
    rw [mul_comm p, map_mul inrEmbed, inrEmbed_X, antiNormalOrder_yVar_mul hnd (hall v), hp,
      mul_comm (MvPolynomial.X v), map_mul (evalPDeriv L hnd hall), evalPDeriv_X]
    have hcomm : Commute (pderivOp (R := R) v) (evalPDeriv L hnd hall p) := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C a =>
        have hC : evalPDeriv L hnd hall (MvPolynomial.C a) = a • (1 : DiffEnd V R) := by
          dsimp only [evalPDeriv, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [inrEmbed, MvPolynomial.rename_C, normalOrder_C]
        rw [hC]
        exact (Commute.one_right (pderivOp v)).smul_right a
      | add q₁ q₂ h₁ h₂ =>
        rw [map_add]
        exact h₁.add_right h₂
      | mul_X q₁ w hq₁ =>
        rw [map_mul, evalPDeriv_X]
        exact hq₁.mul_right (pderivOp_comm v w)
    exact hcomm.eq

/-- Section 6 dual defining specification (line 498): for $F(x, y) = G(x) H(y)$,
$F^{\mathrm{dual}}(\partial) = H(\partial/\partial x) G(x)$. -/
theorem antiNormalOrder_pure_mul {V R : Type*} [CommRing R]
    (L : List V) (hnd : L.Nodup) (hall : ∀ v : V, v ∈ L)
    (G H : MvPolynomial V R) :
    antiNormalOrder L (inlEmbed G * inrEmbed H) =
      evalPDeriv L hnd hall H * mulPoly G := by
  rw [mul_comm, antiNormalOrder_mul_inlEmbed, antiNormalOrder_inrEmbed]

/-- Master Weyl commutator for `normalOrder` (driving Theorem 1 and Lemma 4):
$\partial_v \circ F(\partial) = F(\partial) \circ \partial_v + (\partial_{x_v} F)(\partial)$. -/
theorem pderivOp_mul_normalOrder {V R : Type*} [CommRing R]
    (L : List V) (v : V) (F : Bipoly V R) :
    pderivOp v * normalOrder L F =
      normalOrder L F * pderivOp v + normalOrder L (MvPolynomial.pderiv (Sum.inl v) F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, hp, hq, add_mul, map_add, map_add]
    abel
  | monomial d r =>
    rw [normalOrder_monomial, mul_smul_comm, smul_mul_assoc, ← mul_assoc, xMonomOp,
      pderivOp_mul_mulPoly, add_mul, mul_assoc, (commute_pderivOp_yMonomOp v L d).eq,
      ← mul_assoc, ← xMonomOp]
    rw [MvPolynomial.pderiv_monomial, one_mul, MvPolynomial.pderiv_monomial,
      normalOrder_monomial, smul_add, inlDeg_apply]
    congr 1
    have hmon : MvPolynomial.monomial (inlDeg d - Finsupp.single v 1) (d (Sum.inl v) : R) =
        (d (Sum.inl v) : R) • MvPolynomial.monomial (inlDeg d - Finsupp.single v 1) 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, mulPoly_smul, smul_mul_assoc, smul_smul]
    congr 1
    unfold xMonomOp
    rw [inlDeg_sub_inl_single]
    congr 1
    apply yMonomOp_congr_inr
    intro w
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
      Nat.sub_zero]

/-- Dual master Weyl commutator for `antiNormalOrder` (driving Section 6):
$F^{\mathrm{dual}}(\partial) \circ x_v = x_v \circ F^{\mathrm{dual}}(\partial) +
(\partial_{y_v} F)^{\mathrm{dual}}(\partial)$. -/
theorem antiNormalOrder_mul_mulX {V R : Type*} [CommRing R]
    {L : List V} (hnd : L.Nodup) (hall : ∀ v : V, v ∈ L) (v : V) (F : Bipoly V R) :
    antiNormalOrder L F * mulPoly (MvPolynomial.X v) =
      mulPoly (MvPolynomial.X v) * antiNormalOrder L F +
        antiNormalOrder L (MvPolynomial.pderiv (Sum.inr v) F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul, hp, hq, mul_add, map_add, map_add]
    abel
  | monomial d r =>
    have hx_comm : xMonomOp (R := R) d * mulPoly (MvPolynomial.X v) =
        mulPoly (MvPolynomial.X v) * xMonomOp d :=
      mulPoly_comm (MvPolynomial.monomial (inlDeg d) 1) (MvPolynomial.X v)
    rw [antiNormalOrder_monomial, smul_mul_assoc, mul_smul_comm, mul_assoc, hx_comm,
      ← mul_assoc, yMonomOp_mul_mulX hnd v d (Or.inl (hall v)), add_mul, mul_assoc,
      smul_mul_assoc, smul_add, smul_smul, MvPolynomial.pderiv_monomial,
      antiNormalOrder_monomial]
    congr 3
    unfold xMonomOp
    rw [inlDeg_sub_inr_single]

/-- Leibniz rule for formal partial derivatives of a `Finset.prod` of polynomials. -/
theorem pderiv_finset_prod {ι σ R : Type*} [DecidableEq ι] [CommRing R]
    (v : σ) (S : Finset ι) (f : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv v (∏ i ∈ S, f i) =
      ∑ j ∈ S, MvPolynomial.pderiv v (f j) * ∏ i ∈ S.erase j, f i := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, MvPolynomial.pderiv_one, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    have ha_erase : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert ha_erase,
      ← mul_assoc, mul_comm (f a), mul_assoc]

/-- Noncommutative distributive expansion of an ordered list product of sums:
for any list `L` and finite choice sets `T i`, the sum over position-indexed choice functions
`g : (k : Fin L.length) → T L[k]` of ordered products equals the ordered product of sums. -/
theorem sum_fin_list_prod {ι A : Type*} [Ring A]
    (L : List ι) (T : ι → Type*) [∀ i, Fintype (T i)]
    (F : (i : ι) → T i → A) :
    (∑ g : (k : Fin L.length) → T L[k],
      ((List.finRange L.length).map fun k => F L[k] (g k)).prod) =
      (L.map fun i => ∑ t : T i, F i t).prod := by
  induction L with
  | nil =>
    let _ : Unique ((k : Fin ([] : List ι).length) → T [][k]) :=
      { default := fun k => Fin.elim0 k
        uniq := fun g => funext fun k => Fin.elim0 k }
    rw [Fintype.sum_unique]
    rfl
  | cons a as ih =>
    let splitEquiv : ((k : Fin (a :: as).length) → T (a :: as)[k]) ≃
        T a × ((k : Fin as.length) → T as[k]) :=
      { toFun := fun g => (g 0, fun k => g k.succ)
        invFun := fun p k => Fin.cases p.1 p.2 k
        left_inv := fun g => by
          funext k
          exact Fin.cases rfl (fun _ => rfl) k
        right_inv := fun ⟨_, _⟩ => by
          apply Prod.ext
          · rfl
          · funext _
            rfl }
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
    have hbody : ∀ t : T a, ∀ g' : (k : Fin as.length) → T as[k],
        ((List.finRange (a :: as).length).map fun k =>
          F (a :: as)[k] (splitEquiv.symm (t, g') k)).prod =
          F a t * ((List.finRange as.length).map fun k => F as[k] (g' k)).prod := by
      intro t g'
      simp only [List.length_cons, List.finRange_succ, List.map_cons, List.prod_cons,
        List.map_map]
      rfl
    simp_rw [hbody, ← Finset.mul_sum, ih, ← Finset.sum_mul, List.map_cons, List.prod_cons]

/-- Negated integer-unit scalar action on an additive commutative group. -/
theorem units_neg_smul {A : Type*} [AddCommGroup A] (u : ℤˣ) (x : A) :
    (-u) • x = -(u • x) := by
  rw [Units.smul_def, Units.smul_def, Units.val_neg, neg_smul]

private theorem finRange_succ_reverse (k : ℕ) :
    (List.finRange (k + 1)).reverse =
      Fin.last k :: ((List.finRange k).reverse.map Fin.castSucc) := by
  rw [list_finRange_reverse, list_finRange_reverse, List.finRange_succ, List.map_cons,
    List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  ext
  simp only [Function.comp_apply, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
  omega

/-- Noncommutative distributive expansion of a descending `Fin m` product of sums:
summing `∏_{i = m-1}^0 F i (g i)` over all choice functions `g : (i : Fin m) → T i` equals the
descending product `∏_{i = m-1}^0 (∑_{t : T i} F i t)`. -/
theorem sum_pi_finRange_reverse_prod {m : ℕ} {A : Type*} [Ring A]
    (T : Fin m → Type*) [∀ i, Fintype (T i)]
    (F : (i : Fin m) → T i → A) :
    (∑ g : (i : Fin m) → T i,
      ((List.finRange m).reverse.map fun i => F i (g i)).prod) =
      ((List.finRange m).reverse.map fun i => ∑ t : T i, F i t).prod := by
  induction m with
  | zero =>
    let _ : Unique ((i : Fin 0) → T i) :=
      { default := fun i => Fin.elim0 i
        uniq := fun g => funext fun i => Fin.elim0 i }
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    let splitEquiv : ((i : Fin (k + 1)) → T i) ≃
        T (Fin.last k) × ((j : Fin k) → T j.castSucc) :=
      { toFun := fun g => (g (Fin.last k), fun j => g j.castSucc)
        invFun := fun p i => Fin.lastCases p.1 p.2 i
        left_inv := fun g => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · exact Fin.lastCases_last
          · intro j
            exact Fin.lastCases_castSucc j
        right_inv := fun ⟨_, _⟩ => by
          apply Prod.ext
          · exact Fin.lastCases_last
          · funext j
            exact Fin.lastCases_castSucc j }
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
    have hbody : ∀ (t : T (Fin.last k)) (g' : (j : Fin k) → T j.castSucc),
        ((List.finRange (k + 1)).reverse.map fun i =>
          F i (splitEquiv.symm (t, g') i)).prod =
          F (Fin.last k) t *
            ((List.finRange k).reverse.map fun j => F j.castSucc (g' j)).prod := by
      intro t g'
      rw [finRange_succ_reverse, List.map_cons, List.prod_cons, List.map_map]
      dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]
      rw [Fin.lastCases_last]
      congr 1
      congr 1
      apply List.map_congr_left
      intro j _
      dsimp only [Function.comp_apply]
      rw [Fin.lastCases_castSucc]
    simp_rw [hbody, ← Finset.mul_sum, ih (fun j => T j.castSucc) (fun j => F j.castSucc),
      ← Finset.sum_mul]
    rw [finRange_succ_reverse, List.map_cons, List.prod_cons, List.map_map]
    rfl

end Papers.arxiv_2006_10047
