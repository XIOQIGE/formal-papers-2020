module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Crass, "Solving the octic by
   iteration in six dimensions", arXiv:2003.01528v1, https://arxiv.org/abs/2003.01528v1.
   Original paper copyright (c) 2020 Scott Crass, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Projective Geometry and Invariants of the $\mathcal{S}_8$ Action on $\mathbf{CP}^6$

Formalizes Sections 2.1 and 2.2 (`action.tex:13-125`) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under
standard Lean axioms.

## Main declarations

- `traceZeroHyperplane8`, `finrank_traceZeroHyperplane8`, `permAct8`, `permMatrix8`,
  `permHyperplaneAct8`, `permHyperplaneAct8_faithful`, `permHyperplaneAct8_irreducible`,
  `permHyperplaneRep8`, `permHyperplaneRep8_isIrreducible`, `permProjAct8`,
  `permProjAct8_faithful`: the $7$-dimensional trace-zero hyperplane $\mathcal{H}_x$ and the
  faithful, irreducible linear and projective $\mathcal{S}_8$ actions on
  $\mathbf{P}(\mathcal{H}_x) \simeq \mathbf{CP}^6$.
- `dualHyperplane`, `dualHyperplane_invariant_of_projStab`,
  `dualHyperplane_invariant_iff_projStab`: point-hyperplane duality.
- `omega8`, `matrixH`, `matrixH_mul_conjTranspose`, `conjTranspose_mul_matrixH_apply`,
  `revId7`, `conj_matrixH_eq`, `toHyperplaneCoord`, `fromHyperplaneCoord`: Hermitian hyperplane
  coordinates $u = H x$, $x = \overline{H^T} u$.
- `powerSum8`, `phiInv`, `phiInv_two_eq`, `phiInv_three_eq`, `borderedHessian`, `prop_hess`:
  power-sum invariants, bordered Hessian relative invariance, and explicit $\Phi_2, \Phi_3$.

## Source correspondence

- `action.tex:13-55`: `traceZeroHyperplane8`–`fromHyperplaneCoord`,
  `permHyperplaneAct8_faithful`, `permHyperplaneAct8_irreducible`, `permHyperplaneRep8`,
  `dualHyperplane_invariant_iff_projStab`.
- `action.tex:66-100`: `powerSum8`–`prop_hess`.

## Formalization Notes

- Equation (2.1) (`action.tex:53`): prints $\overline{H^T} H$ with diagonal $-7/8$ and
  off-diagonal $+1/8$; true
  values are $+7/8$ and $-1/8$ (`conjTranspose_mul_matrixH_apply`,
  `erratum_conjTranspose_mul_matrixH`).
-/

namespace Papers.arxiv_2003_01528

public section

/-! ### Trace-zero hyperplane and $\mathcal{S}_8$ action -/

/-- The trace-zero hyperplane $\mathcal{H}_x = \{x \in \mathbf{C}^8 : \sum_i x_i = 0\}$. -/
@[expose] def traceZeroHyperplane8 : Submodule ℂ (Fin 8 → ℂ) where
  carrier := {x | ∑ i, x i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i, (x + y) i = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [show ∑ i, x i = 0 from hx, show ∑ i, y i = 0 from hy, add_zero]
  zero_mem' := by
    change ∑ i : Fin 8, (0 : ℂ) = 0
    simp
  smul_mem' c {x} hx := by
    change ∑ i, (c • x) i = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show ∑ i, x i = 0 from hx, mul_zero]

@[simp]
theorem mem_traceZeroHyperplane8_iff (x : Fin 8 → ℂ) :
    x ∈ traceZeroHyperplane8 ↔ ∑ i, x i = 0 := Iff.rfl

/-- Extensionality for vectors in `traceZeroHyperplane8`. -/
theorem traceZeroHyperplane8_ext {x y : traceZeroHyperplane8} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)

/-- The permutation action of $\sigma \in \mathcal{S}_8$ on $\mathbf{C}^8$ given by
$(\sigma \cdot x)_i = x_{\sigma^{-1}(i)}$. -/
@[expose] def permAct8 (σ : Equiv.Perm (Fin 8)) : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) where
  toFun x i := x (σ⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem permAct8_apply (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℂ) (i : Fin 8) :
    permAct8 σ x i = x (σ⁻¹ i) := rfl

@[simp]
theorem permAct8_one : permAct8 1 = LinearMap.id := by ext x i; rfl

theorem permAct8_mul (σ τ : Equiv.Perm (Fin 8)) :
    permAct8 (σ * τ) = (permAct8 σ).comp (permAct8 τ) := by
  ext x i
  simp only [LinearMap.coe_comp, Function.comp_apply, permAct8_apply, mul_inv_rev,
    Equiv.Perm.coe_mul]

/-- The $8 \times 8$ permutation matrix associated to $\sigma \in \mathcal{S}_8$. -/
@[expose] def permMatrix8 (σ : Equiv.Perm (Fin 8)) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j ↦ if σ⁻¹ i = j then 1 else 0

@[simp]
theorem permMatrix8_apply (σ : Equiv.Perm (Fin 8)) (i j : Fin 8) :
    permMatrix8 σ i j = if σ⁻¹ i = j then 1 else 0 := rfl

theorem permMatrix8_mulVec (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℂ) :
    (permMatrix8 σ).mulVec x = permAct8 σ x := by
  ext i; simp [Matrix.mulVec, dotProduct]

private theorem perm_apply_inv (σ : Equiv.Perm (Fin 8)) (i : Fin 8) : σ (σ⁻¹ i) = i :=
  Equiv.apply_symm_apply σ i

private theorem perm_inv_apply (σ : Equiv.Perm (Fin 8)) (i : Fin 8) : σ⁻¹ (σ i) = i :=
  Equiv.symm_apply_apply σ i

/-- Each permutation matrix $P_\sigma$ is unitary: $P_\sigma^* P_\sigma = I_8$. -/
theorem permMatrix8_unitary (σ : Equiv.Perm (Fin 8)) :
    star (permMatrix8 σ) * permMatrix8 σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, permMatrix8_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [perm_inv_apply, ↓reduceIte, mul_one]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  · intro k _ hk
    have hkj : σ⁻¹ k ≠ j := fun h ↦ hk (by rw [← h, perm_apply_inv])
    split_ifs with h1 <;> simp_all
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

theorem permMatrix8_mul_star (σ : Equiv.Perm (Fin 8)) :
    permMatrix8 σ * star (permMatrix8 σ) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, permMatrix8_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ⁻¹ j)]
  · simp only [↓reduceIte, star_one, mul_one]
    by_cases hij : i = j <;> simp [hij]
  · intro k _ hk
    split_ifs with h1 h2 <;> simp_all
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

theorem isUnit_permMatrix8_det (σ : Equiv.Perm (Fin 8)) : IsUnit (permMatrix8 σ).det := by
  rw [isUnit_iff_exists_inv]
  refine ⟨(star (permMatrix8 σ)).det, ?_⟩
  rw [← Matrix.det_mul, permMatrix8_mul_star, Matrix.det_one]

/-- The permutation action preserves `traceZeroHyperplane8`. -/
theorem permAct8_mem_traceZeroHyperplane8 (σ : Equiv.Perm (Fin 8)) {x : Fin 8 → ℂ}
    (hx : x ∈ traceZeroHyperplane8) : permAct8 σ x ∈ traceZeroHyperplane8 := by
  rw [mem_traceZeroHyperplane8_iff] at hx ⊢
  simpa [permAct8_apply] using (Equiv.sum_comp σ⁻¹ x).trans hx

/-- Restriction of `permAct8 σ` to `traceZeroHyperplane8`. -/
@[expose] def permHyperplaneAct8 (σ : Equiv.Perm (Fin 8)) :
    traceZeroHyperplane8 →ₗ[ℂ] traceZeroHyperplane8 where
  toFun x := ⟨permAct8 σ x.1, permAct8_mem_traceZeroHyperplane8 σ x.2⟩
  map_add' x y := Subtype.ext (map_add (permAct8 σ) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (permAct8 σ) c x.1)

@[simp]
theorem permHyperplaneAct8_coe_apply (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8)
    (i : Fin 8) : (permHyperplaneAct8 σ x).1 i = x.1 (σ⁻¹ i) := rfl

@[simp]
theorem permHyperplaneAct8_one : permHyperplaneAct8 1 = LinearMap.id := by
  ext x i; rfl

theorem permHyperplaneAct8_mul (σ τ : Equiv.Perm (Fin 8)) :
    permHyperplaneAct8 (σ * τ) = (permHyperplaneAct8 σ).comp (permHyperplaneAct8 τ) := by
  ext x i
  simp only [LinearMap.coe_comp, Function.comp_apply, permHyperplaneAct8_coe_apply, mul_inv_rev,
    Equiv.Perm.coe_mul]

theorem permHyperplaneAct8_injective (σ : Equiv.Perm (Fin 8)) :
    Function.Injective (permHyperplaneAct8 σ) := by
  intro x y h
  ext i
  have hi := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 (σ i)) h
  simpa using hi

/-- The induced projective action of $\mathcal{S}_8$ on $\mathbf{P}(\mathcal{H}_x)$. -/
@[expose] noncomputable def permProjAct8 (σ : Equiv.Perm (Fin 8)) :
    Projectivization ℂ traceZeroHyperplane8 → Projectivization ℂ traceZeroHyperplane8 :=
  Projectivization.map (permHyperplaneAct8 σ) (permHyperplaneAct8_injective σ)

@[simp]
theorem permProjAct8_mk (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8) (hx : x ≠ 0) :
    permProjAct8 σ (Projectivization.mk ℂ x hx) =
      Projectivization.mk ℂ (permHyperplaneAct8 σ x)
        (fun h ↦ hx (permHyperplaneAct8_injective σ (by simpa using h))) := rfl

/-- The projective action of $\mathcal{S}_8$ on $\mathbf{P}(\mathcal{H}_x)$ is faithful. -/
theorem permProjAct8_faithful (σ : Equiv.Perm (Fin 8))
    (h : ∀ p : Projectivization ℂ traceZeroHyperplane8, permProjAct8 σ p = p) : σ = 1 := by
  by_contra hσ
  have hex : ∃ i : Fin 8, σ⁻¹ i ≠ i := by
    by_contra hall
    push Not at hall
    apply hσ
    ext i
    have hi : σ (σ⁻¹ i) = σ i := congr_arg σ (hall i)
    rw [perm_apply_inv] at hi
    exact congr_arg Fin.val hi.symm
  rcases hex with ⟨i, hi⟩
  have hk : ∃ k : Fin 8, k ≠ i ∧ k ≠ σ⁻¹ i := by
    generalize σ⁻¹ i = j at hi ⊢
    fin_cases i <;> fin_cases j <;> decide
  rcases hk with ⟨k, hki, hkσ⟩
  let v : traceZeroHyperplane8 :=
    ⟨fun m ↦ if m = i then 1 else if m = k then -1 else 0, by
      rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]
      fin_cases i <;> fin_cases k <;> simp at hki ⊢⟩
  have hv0 : v ≠ 0 := by
    intro hv
    have := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) hv
    simp [v] at this
  have hp := h (Projectivization.mk ℂ v hv0)
  rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff] at hp
  rcases hp with ⟨c, hc⟩
  have hci : c.1 * v.1 i = v.1 (σ⁻¹ i) :=
    congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) hc
  simp only [v, ↓reduceIte, mul_one] at hci
  split_ifs at hci with h1 h2
  · exact False.elim (hi h1)
  · exact False.elim (hkσ h2.symm)
  · exact c.ne_zero hci

/-- The $\mathcal{S}_8$-dual hyperplane $\{x \in \mathcal{H}_x : \sum_i \overline{a_i} x_i = 0\}$
associated to $a \in \mathcal{H}_x$. -/
@[expose] def dualHyperplane (a : traceZeroHyperplane8) : Submodule ℂ traceZeroHyperplane8 where
  carrier := {x | ∑ i, star (a.1 i) * x.1 i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i, star (a.1 i) * (x + y).1 i = 0
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [show ∑ i, star (a.1 i) * x.1 i = 0 from hx,
      show ∑ i, star (a.1 i) * y.1 i = 0 from hy, add_zero]
  zero_mem' := by
    change ∑ i, star (a.1 i) * (0 : traceZeroHyperplane8).1 i = 0
    simp
  smul_mem' c {x} hx := by
    change ∑ i, star (a.1 i) * (c • x).1 i = 0
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ i, star (a.1 i) * (c * x.1 i) = c * (star (a.1 i) * x.1 i) := fun i ↦ by ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [show ∑ i, star (a.1 i) * x.1 i = 0 from hx, mul_zero]

@[simp]
theorem mem_dualHyperplane_iff (a x : traceZeroHyperplane8) :
    x ∈ dualHyperplane a ↔ ∑ i, star (a.1 i) * x.1 i = 0 := Iff.rfl

/-- If $\sigma \in \mathcal{S}_8$ stabilizes $[a] \in \mathbf{P}(\mathcal{H}_x)$, then $\sigma$
leaves the dual hyperplane $\mathcal{L}_a = \{\overline{a} \cdot x = 0\}$ invariant. -/
theorem dualHyperplane_invariant_of_projStab {a : traceZeroHyperplane8}
    {σ : Equiv.Perm (Fin 8)} {c : ℂˣ} (hσ : permHyperplaneAct8 σ a = c.1 • a)
    (x : traceZeroHyperplane8) :
    permHyperplaneAct8 σ x ∈ dualHyperplane a ↔ x ∈ dualHyperplane a := by
  simp only [mem_dualHyperplane_iff, permHyperplaneAct8_coe_apply]
  have ha : ∀ j, a.1 (σ j) = c.1⁻¹ * a.1 j := by
    intro j
    have hj := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 (σ j)) hσ
    simp only [permHyperplaneAct8_coe_apply, perm_inv_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hj
    rw [hj, inv_mul_cancel_left₀ c.ne_zero]
  have hsum : ∑ i, star (a.1 i) * x.1 (σ⁻¹ i) =
      star c.1⁻¹ * ∑ j, star (a.1 j) * x.1 j := by
    rw [← Equiv.sum_comp σ (fun i ↦ star (a.1 i) * x.1 (σ⁻¹ i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [perm_inv_apply, ha, star_mul]
    ring
  rw [hsum, mul_eq_zero, star_eq_zero, inv_eq_zero]
  simp [c.ne_zero]

theorem dualHyperplane_invariant_of_stab {a : traceZeroHyperplane8}
    {σ : Equiv.Perm (Fin 8)} (hσ : permHyperplaneAct8 σ a = a) (x : traceZeroHyperplane8) :
    permHyperplaneAct8 σ x ∈ dualHyperplane a ↔ x ∈ dualHyperplane a :=
  dualHyperplane_invariant_of_projStab (c := 1) (by simpa using hσ) x

/-! ### Hyperplane coordinates $H$ -/

/-- The primitive eighth root of unity $\omega = e^{\pi i / 4}$. -/
@[expose] noncomputable def omega8 : ℂ :=
  Complex.exp (Real.pi * Complex.I / 4)

theorem omega8_def : omega8 = Complex.exp (Real.pi * Complex.I / 4) := rfl

theorem omega8_pow_four : omega8 ^ 4 = -1 := by
  rw [omega8_def, ← Complex.exp_nat_mul]
  have h : (4 : ℕ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

theorem omega8_pow_eight : omega8 ^ 8 = 1 := by
  calc omega8 ^ 8 = (omega8 ^ 4) ^ 2 := by ring
    _ = 1 := by rw [omega8_pow_four]; norm_num

theorem star_omega8 : star omega8 = omega8 ^ 7 := by
  rw [omega8_def, Complex.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (Real.pi * Complex.I / 4) = -(Real.pi * Complex.I / 4) := by
    rw [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  rw [hconj, Complex.exp_neg]
  apply inv_eq_of_mul_eq_one_right
  calc Complex.exp (Real.pi * Complex.I / 4) * omega8 ^ 7 = omega8 ^ 8 := by rw [← omega8_def]; ring
    _ = 1 := omega8_pow_eight

private theorem omega8_pow_eq_mod (k : ℕ) : omega8 ^ k = omega8 ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, omega8_pow_eight, one_pow, one_mul]

private noncomputable def omega8Pow (m : Fin 8) : ℂ :=
  match m with
  | 0 => 1 | 1 => omega8 | 2 => omega8 ^ 2 | 3 => omega8 ^ 3
  | 4 => -1 | 5 => -omega8 | 6 => -omega8 ^ 2 | 7 => -omega8 ^ 3

private theorem omega8_pow_eq_lookup (k : ℕ) :
    omega8 ^ k = omega8Pow ⟨k % 8, Nat.mod_lt k (by decide)⟩ := by
  rw [omega8_pow_eq_mod]
  generalize hm_def : (⟨k % 8, Nat.mod_lt k (by decide)⟩ : Fin 8) = m
  have hm : k % 8 = m.1 := congr_arg Fin.val hm_def
  rw [hm]
  fin_cases m
  · rfl
  · simp [omega8Pow]
  · simp [omega8Pow]
  · simp [omega8Pow]
  · simp [omega8Pow, omega8_pow_four]
  · simp only [omega8Pow]
    calc omega8 ^ 5 = omega8 ^ 4 * omega8 := by ring
      _ = -omega8 := by rw [omega8_pow_four]; ring
  · simp only [omega8Pow]
    calc omega8 ^ 6 = omega8 ^ 4 * omega8 ^ 2 := by ring
      _ = -omega8 ^ 2 := by rw [omega8_pow_four]; ring
  · simp only [omega8Pow]
    calc omega8 ^ 7 = omega8 ^ 4 * omega8 ^ 3 := by ring
      _ = -omega8 ^ 3 := by rw [omega8_pow_four]; ring

private theorem complex_sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- The $7 \times 8$ Hermitian coordinate matrix $H$ with
$H_{r,c} = \frac{1}{2\sqrt{2}} \omega^{(r+1)c}$ ($0 \le r \le 6$, $0 \le c \le 7$). -/
@[expose] noncomputable def matrixH : Matrix (Fin 7) (Fin 8) ℂ :=
  Matrix.of fun r c ↦ (1 / (2 * Real.sqrt 2 : ℂ)) * omega8 ^ ((r.1 + 1) * c.1)

@[simp]
theorem matrixH_apply (r : Fin 7) (c : Fin 8) :
    matrixH r c = (1 / (2 * Real.sqrt 2 : ℂ)) * omega8 ^ ((r.1 + 1) * c.1) := rfl

private theorem star_inv_two_sqrt_two :
    star (1 / (2 * Real.sqrt 2 : ℂ)) = 1 / (2 * Real.sqrt 2 : ℂ) := by
  have hreal : (1 / (2 * Real.sqrt 2 : ℂ)) = ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.star_def, Complex.conj_ofReal]

private theorem matrixH_entry_mul_star (r₁ r₂ : Fin 7) (c : Fin 8) :
    matrixH r₁ c * star (matrixH r₂ c) =
      (1 / 8 : ℂ) *
        omega8Pow ⟨((r₁.1 + 1) * c.1 + 7 * ((r₂.1 + 1) * c.1)) % 8,
          Nat.mod_lt _ (by decide)⟩ := by
  simp only [matrixH_apply, star_mul, star_pow, star_omega8, ← pow_mul, star_inv_two_sqrt_two]
  have hcoef : (1 / (2 * Real.sqrt 2 : ℂ)) * (1 / (2 * Real.sqrt 2 : ℂ)) = (1 / 8 : ℂ) := by
    rw [div_mul_div_comm, one_mul]
    have hden : (2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ) = 8 := by
      linear_combination 4 * complex_sqrt_two_sq
    rw [hden]
  calc (1 / (2 * Real.sqrt 2 : ℂ)) * omega8 ^ ((r₁.1 + 1) * c.1) *
        (omega8 ^ (7 * ((r₂.1 + 1) * c.1)) * (1 / (2 * Real.sqrt 2 : ℂ)))
      = ((1 / (2 * Real.sqrt 2 : ℂ)) * (1 / (2 * Real.sqrt 2 : ℂ))) *
          omega8 ^ ((r₁.1 + 1) * c.1 + 7 * ((r₂.1 + 1) * c.1)) := by rw [pow_add]; ring
    _ = (1 / 8 : ℂ) *
          omega8Pow ⟨((r₁.1 + 1) * c.1 + 7 * ((r₂.1 + 1) * c.1)) % 8,
            Nat.mod_lt _ (by decide)⟩ := by rw [hcoef, omega8_pow_eq_lookup]

private theorem sum_omega8Pow_rows (r₁ r₂ : Fin 7) :
    ∑ c : Fin 8,
      omega8Pow ⟨((r₁.1 + 1) * c.1 + 7 * ((r₂.1 + 1) * c.1)) % 8,
        Nat.mod_lt _ (by decide)⟩ = if r₁ = r₂ then 8 else 0 := by
  fin_cases r₁ <;> fin_cases r₂ <;> simp [Fin.sum_univ_eight, omega8Pow] <;> ring

private theorem sum_omega8Pow_cols (i j : Fin 8) :
    ∑ r : Fin 7,
      omega8Pow ⟨((r.1 + 1) * j.1 + 7 * ((r.1 + 1) * i.1)) % 8,
        Nat.mod_lt _ (by decide)⟩ = if i = j then 7 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_seven, omega8Pow] <;> ring

/-- Orthogonality of the rows of $H$: $H \overline{H^T} = I_7$. -/
theorem matrixH_mul_conjTranspose : matrixH * matrixH.conjTranspose = 1 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  simp_rw [matrixH_entry_mul_star, ← Finset.mul_sum, sum_omega8Pow_rows]
  split_ifs <;> norm_num

/-- The orthogonal projection $\overline{H^T} H = I_8 - \frac{1}{8} J_8$ onto $\mathcal{H}_x$,
with diagonal entries $7/8$ and off-diagonal entries $-1/8$. -/
theorem conjTranspose_mul_matrixH_apply (i j : Fin 8) :
    (matrixH.conjTranspose * matrixH) i j = if i = j then (7 / 8 : ℂ) else (-1 / 8 : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matrixH_apply, star_mul, star_pow,
    star_omega8, ← pow_mul, star_inv_two_sqrt_two]
  have hcoef : (1 / (2 * Real.sqrt 2 : ℂ)) * (1 / (2 * Real.sqrt 2 : ℂ)) = (1 / 8 : ℂ) := by
    rw [div_mul_div_comm, one_mul]
    have hden : (2 * Real.sqrt 2 : ℂ) * (2 * Real.sqrt 2 : ℂ) = 8 := by
      linear_combination 4 * complex_sqrt_two_sq
    rw [hden]
  have hterm : ∀ r : Fin 7,
      omega8 ^ (7 * ((r.1 + 1) * i.1)) * (1 / (2 * Real.sqrt 2 : ℂ)) *
          ((1 / (2 * Real.sqrt 2 : ℂ)) * omega8 ^ ((r.1 + 1) * j.1)) =
        (1 / 8 : ℂ) *
          omega8Pow ⟨((r.1 + 1) * j.1 + 7 * ((r.1 + 1) * i.1)) % 8,
            Nat.mod_lt _ (by decide)⟩ := by
    intro r
    calc omega8 ^ (7 * ((r.1 + 1) * i.1)) * (1 / (2 * Real.sqrt 2 : ℂ)) *
            ((1 / (2 * Real.sqrt 2 : ℂ)) * omega8 ^ ((r.1 + 1) * j.1))
        = ((1 / (2 * Real.sqrt 2 : ℂ)) * (1 / (2 * Real.sqrt 2 : ℂ))) *
            omega8 ^ ((r.1 + 1) * j.1 + 7 * ((r.1 + 1) * i.1)) := by rw [pow_add]; ring
      _ = (1 / 8 : ℂ) *
            omega8Pow ⟨((r.1 + 1) * j.1 + 7 * ((r.1 + 1) * i.1)) % 8,
              Nat.mod_lt _ (by decide)⟩ := by rw [hcoef, omega8_pow_eq_lookup]
  simp_rw [hterm, ← Finset.mul_sum, sum_omega8Pow_cols]
  split_ifs <;> norm_num

/-- Explicit counterexample to `action.tex:53`, which prints $-7/8$ on the diagonal of
$\overline{H^T} H$ instead of $+7/8$. -/
theorem erratum_conjTranspose_mul_matrixH :
    (matrixH.conjTranspose * matrixH) 0 0 ≠ (-7 / 8 : ℂ) := by
  rw [conjTranspose_mul_matrixH_apply]
  norm_num

/-- The $7 \times 7$ order-reversing permutation matrix $R_7$ (`revId7`). -/
@[expose] def revId7 : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

@[simp]
theorem revId7_apply (i j : Fin 7) : revId7 i j = if i.rev = j then 1 else 0 := rfl

theorem revId7_sq : revId7 * revId7 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revId7_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j.rev]
  · simp only [↓reduceIte, Fin.rev_rev]
    by_cases hij : i = j <;> simp [hij]
  · intro k _ hk
    by_cases hkj : k.rev = j
    · exact False.elim (hk (by rw [← hkj, Fin.rev_rev]))
    · simp [hkj]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

/-- Complex conjugation acts on the rows of $H$ via reversal: $\overline{H} = R_7 H$. -/
theorem conj_matrixH_eq : matrixH.map star = revId7 * matrixH := by
  ext r c
  simp only [Matrix.map_apply, Matrix.mul_apply, revId7_apply]
  rw [Finset.sum_eq_single r.rev]
  · simp only [↓reduceIte, one_mul, matrixH_apply]
    rw [star_mul, star_inv_two_sqrt_two, star_pow, star_omega8, ← pow_mul, omega8_pow_eq_lookup,
      mul_comm _ (1 / (2 * Real.sqrt 2 : ℂ)), omega8_pow_eq_lookup]
    refine congr_arg ((1 / (2 * Real.sqrt 2 : ℂ)) * ·) (congr_arg omega8Pow ?_)
    ext
    fin_cases r <;> fin_cases c <;> decide
  · intro k _ hk
    simp [hk.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

private theorem sum_conjTranspose_matrixH_col (r : Fin 7) :
    ∑ i : Fin 8, matrixH.conjTranspose i r = 0 := by
  simp only [Matrix.conjTranspose_apply, matrixH_apply]
  have h1 : ∀ i : Fin 8,
      star ((1 / (2 * Real.sqrt 2 : ℂ)) * omega8 ^ ((r.1 + 1) * i.1)) =
        (1 / (2 * Real.sqrt 2 : ℂ)) *
          omega8Pow ⟨(7 * ((r.1 + 1) * i.1)) % 8, Nat.mod_lt _ (by decide)⟩ := by
    intro i
    rw [star_mul, star_inv_two_sqrt_two, star_pow, star_omega8, ← pow_mul, omega8_pow_eq_lookup,
      mul_comm]
  simp_rw [h1, ← Finset.mul_sum, mul_eq_zero]
  right
  fin_cases r <;> simp [Fin.sum_univ_eight, omega8Pow] <;> ring

/-- Forward hyperplane coordinate map $u = H x$ from $\mathcal{H}_x$ to $\mathbf{C}^7$. -/
@[expose] noncomputable def toHyperplaneCoord : traceZeroHyperplane8 →ₗ[ℂ] (Fin 7 → ℂ) where
  toFun x := matrixH.mulVec x.1
  map_add' x y := Matrix.mulVec_add matrixH x.1 y.1
  map_smul' c x := Matrix.mulVec_smul matrixH c x.1

@[simp]
theorem toHyperplaneCoord_apply (x : traceZeroHyperplane8) :
    toHyperplaneCoord x = matrixH.mulVec x.1 := rfl

/-- Inverse hyperplane coordinate map $x = \overline{H^T} u$ from $\mathbf{C}^7$ to
$\mathcal{H}_x$. -/
@[expose] noncomputable def fromHyperplaneCoord : (Fin 7 → ℂ) →ₗ[ℂ] traceZeroHyperplane8 where
  toFun u :=
    ⟨matrixH.conjTranspose.mulVec u, by
      rw [mem_traceZeroHyperplane8_iff]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp_rw [mul_comm (matrixH.conjTranspose _ r) (u r), ← Finset.mul_sum,
        sum_conjTranspose_matrixH_col, mul_zero]⟩
  map_add' u v := Subtype.ext (Matrix.mulVec_add matrixH.conjTranspose u v)
  map_smul' c u := Subtype.ext (Matrix.mulVec_smul matrixH.conjTranspose c u)

@[simp]
theorem fromHyperplaneCoord_coe_apply (u : Fin 7 → ℂ) :
    (fromHyperplaneCoord u).1 = matrixH.conjTranspose.mulVec u := rfl

theorem toHyperplaneCoord_fromHyperplaneCoord (u : Fin 7 → ℂ) :
    toHyperplaneCoord (fromHyperplaneCoord u) = u := by
  simp only [toHyperplaneCoord_apply, fromHyperplaneCoord_coe_apply, Matrix.mulVec_mulVec,
    matrixH_mul_conjTranspose, Matrix.one_mulVec]

theorem fromHyperplaneCoord_toHyperplaneCoord (x : traceZeroHyperplane8) :
    fromHyperplaneCoord (toHyperplaneCoord x) = x := by
  apply traceZeroHyperplane8_ext
  intro i
  simp only [fromHyperplaneCoord_coe_apply, toHyperplaneCoord_apply, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, conjTranspose_mul_matrixH_apply]
  have hsum : ∑ j : Fin 8, (if i = j then (7 / 8 : ℂ) else (-1 / 8 : ℂ)) * x.1 j =
      x.1 i - (1 / 8 : ℂ) * ∑ j : Fin 8, x.1 j := by
    simp only [Fin.sum_univ_eight]
    fin_cases i <;> simp <;> ring
  rw [hsum, (mem_traceZeroHyperplane8_iff x.1).mp x.2]
  ring

/-- The linear isomorphism $\mathcal{H}_x \simeq_{\mathbf{C}} \mathbf{C}^7$ induced by $H$. -/
noncomputable def hyperplaneCoordEquiv : traceZeroHyperplane8 ≃ₗ[ℂ] (Fin 7 → ℂ) :=
  LinearEquiv.ofLinearMap toHyperplaneCoord fromHyperplaneCoord
    (LinearMap.ext toHyperplaneCoord_fromHyperplaneCoord)
    (LinearMap.ext fromHyperplaneCoord_toHyperplaneCoord)

/-- The trace-zero hyperplane $\mathcal{H}_x \subset \mathbf{C}^8$ has complex dimension $7$. -/
theorem finrank_traceZeroHyperplane8 : Module.finrank ℂ traceZeroHyperplane8 = 7 := by
  rw [LinearEquiv.finrank_eq hyperplaneCoordEquiv, Module.finrank_pi]
  simp

/-! ### Power sums, $\Phi_2, \dots, \Phi_8$, and Bordered Hessian -/

/-- The $k$-th power sum $F_k(x) = \sum_{i=0}^7 x_i^k$ on $\mathbf{C}^8$. -/
@[expose] def powerSum8 (k : ℕ) (x : Fin 8 → ℂ) : ℂ :=
  ∑ i, x i ^ k

@[simp]
theorem powerSum8_apply (k : ℕ) (x : Fin 8 → ℂ) : powerSum8 k x = ∑ i, x i ^ k := rfl

/-- The $k$-th power-sum invariant $\Phi_k(u) = F_k(\overline{H^T} u)$ in hyperplane
coordinates. -/
@[expose] noncomputable def phiInv (k : ℕ) (u : Fin 7 → ℂ) : ℂ :=
  powerSum8 k (matrixH.conjTranspose.mulVec u)

@[simp]
theorem phiInv_apply (k : ℕ) (u : Fin 7 → ℂ) :
    phiInv k u = powerSum8 k (matrixH.conjTranspose.mulVec u) := rfl

private theorem conjTranspose_mulVec_apply (u : Fin 7 → ℂ) (i : Fin 8) :
    matrixH.conjTranspose.mulVec u i =
      (1 / (2 * Real.sqrt 2 : ℂ)) *
        ∑ r : Fin 7, omega8Pow ⟨(7 * ((r.1 + 1) * i.1)) % 8, Nat.mod_lt _ (by decide)⟩ * u r := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, matrixH_apply, star_mul,
    star_inv_two_sqrt_two]
  have hpow : ∀ r : Fin 7,
      star (omega8 ^ ((r.1 + 1) * i.1)) =
        omega8Pow ⟨(7 * ((r.1 + 1) * i.1)) % 8, Nat.mod_lt _ (by decide)⟩ := by
    intro r
    rw [star_pow, star_omega8, ← pow_mul, omega8_pow_eq_lookup]
  simp_rw [hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private theorem omega8_pow_six : omega8 ^ 6 = -omega8 ^ 2 := by
  calc omega8 ^ 6 = omega8 ^ 4 * omega8 ^ 2 := by ring
    _ = -omega8 ^ 2 := by rw [omega8_pow_four]; ring

private theorem complex_sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h
  have := congr_arg (· ^ 2) h
  rw [complex_sqrt_two_sq] at this
  norm_num at this

/-- Explicit quadratic form $\Phi_2(u)$ in $0$-indexed hyperplane coordinates (`action.tex:70`). -/
theorem phiInv_two_eq (u : Fin 7 → ℂ) :
    phiInv 2 u = u 3 ^ 2 + 2 * u 2 * u 4 + 2 * u 1 * u 5 + 2 * u 0 * u 6 := by
  simp only [phiInv_apply, powerSum8_apply, conjTranspose_mulVec_apply, Fin.sum_univ_eight,
    Fin.sum_univ_seven, omega8Pow]
  field_simp [complex_sqrt_two_ne_zero]
  ring_nf
  simp only [omega8_pow_four, omega8_pow_six, complex_sqrt_two_sq]
  ring

/-- Explicit cubic form $\Phi_3(u)$ in $0$-indexed hyperplane coordinates (`action.tex:72-75`). -/
theorem phiInv_three_eq (u : Fin 7 → ℂ) :
    phiInv 3 u = (3 / (2 * Real.sqrt 2 : ℂ)) *
      (u 1 * u 2 ^ 2 + u 1 ^ 2 * u 3 + 2 * u 0 * u 2 * u 3 + 2 * u 0 * u 1 * u 4 +
        u 0 ^ 2 * u 5 + u 4 ^ 2 * u 5 + u 3 * u 5 ^ 2 + 2 * u 3 * u 4 * u 6 +
        2 * u 2 * u 5 * u 6 + u 1 * u 6 ^ 2) := by
  simp only [phiInv_apply, powerSum8_apply, conjTranspose_mulVec_apply, Fin.sum_univ_eight,
    Fin.sum_univ_seven, omega8Pow]
  field_simp [complex_sqrt_two_ne_zero]
  ring_nf
  simp only [omega8_pow_four, omega8_pow_six, omega8_pow_eight, complex_sqrt_two_sq]
  ring

/-- Partial derivative $\partial f / \partial x_i$ on $\mathbf{C}^n$. -/
@[expose] noncomputable def partialDeriv {n : ℕ} (f : (Fin n → ℂ) → ℂ) (i : Fin n)
    (x : Fin n → ℂ) : ℂ :=
  fderiv ℂ f x (Pi.single i 1)

theorem partialDeriv_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ) (i : Fin n) (x : Fin n → ℂ) :
    partialDeriv f i x = fderiv ℂ f x (Pi.single i 1) := rfl

/-- Second partial derivative $\partial^2 F / (\partial x_j \partial x_i)$ on $\mathbf{C}^n$. -/
@[expose] noncomputable def secondPartialDeriv {n : ℕ} (F : (Fin n → ℂ) → ℂ) (i j : Fin n)
    (x : Fin n → ℂ) : ℂ :=
  partialDeriv (partialDeriv F i) j x

theorem secondPartialDeriv_apply {n : ℕ} (F : (Fin n → ℂ) → ℂ) (i j : Fin n) (x : Fin n → ℂ) :
    secondPartialDeriv F i j x = partialDeriv (partialDeriv F i) j x := rfl

/-- The $(n+1) \times (n+1)$ bordered Hessian $BH(F, G, J)(x)$ (`action.tex:82-89`). -/
@[expose] noncomputable def borderedHessian {n : ℕ} (F G J : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun a b ↦
    Fin.lastCases
      (Fin.lastCases (0 : ℂ) (fun j ↦ partialDeriv J j x) b)
      (fun i ↦ Fin.lastCases (partialDeriv G i x) (fun j ↦ secondPartialDeriv F i j x) b)
      a

@[simp]
theorem borderedHessian_apply {n : ℕ} (F G J : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ)
    (a b : Fin (n + 1)) :
    borderedHessian F G J x a b =
      Fin.lastCases
        (Fin.lastCases (0 : ℂ) (fun j ↦ partialDeriv J j x) b)
        (fun i ↦ Fin.lastCases (partialDeriv G i x) (fun j ↦ secondPartialDeriv F i j x) b)
        a := rfl

private theorem partialDeriv_comp_mulVec {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) (i : Fin n) (x : Fin n → ℂ) :
    partialDeriv (fun y ↦ f (T.mulVec y)) i x =
      ∑ k : Fin n, T k i * partialDeriv f k (T.mulVec x) := by
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := (Matrix.mulVecLin T).toContinuousLinearMap
  have hcomp : fderiv ℂ (fun y ↦ f (L y)) x = (fderiv ℂ f (L x)).comp L :=
    (hf (L x)).hasFDerivAt.comp x L.hasFDerivAt |>.fderiv
  have hL : L (Pi.single i 1) = ∑ k : Fin n, T k i • Pi.single k 1 := by
    ext m; simp [L, Pi.single_apply]
  change fderiv ℂ (fun y ↦ f (L y)) x (Pi.single i 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, hL, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]; rfl

/-- Relative invariance of the bordered Hessian determinant (Proposition 2.1, `action.tex:93-99`):
for $T \in \mathrm{GL}_n(\mathbf{C})$ and $T$-invariant $F, G, J$,
$\det BH(F, G, J)(T x) = (\det T)^{-2} \det BH(F, G, J)(x)$. -/
theorem prop_hess {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : IsUnit T.det)
    {F G J : (Fin n → ℂ) → ℂ}
    (hFd : Differentiable ℂ F) (hF2 : ∀ i, Differentiable ℂ (partialDeriv F i))
    (hGd : Differentiable ℂ G) (hJd : Differentiable ℂ J)
    (hF : ∀ y, F (T.mulVec y) = F y) (hG : ∀ y, G (T.mulVec y) = G y)
    (hJ : ∀ y, J (T.mulVec y) = J y) (x : Fin n → ℂ) :
    (borderedHessian F G J (T.mulVec x)).det =
      (T.det)⁻¹ ^ 2 * (borderedHessian F G J x).det := by
  have hG_part : ∀ i, partialDeriv G i x = ∑ k, T k i * partialDeriv G k (T.mulVec x) := by
    intro i; have hfun : (fun y ↦ G (T.mulVec y)) = G := funext hG
    conv_lhs => rw [← hfun]; exact partialDeriv_comp_mulVec T hGd i x
  have hJ_part : ∀ j, partialDeriv J j x = ∑ l, T l j * partialDeriv J l (T.mulVec x) := by
    intro j; have hfun : (fun y ↦ J (T.mulVec y)) = J := funext hJ
    conv_lhs => rw [← hfun]; exact partialDeriv_comp_mulVec T hJd j x
  have hF_part1 : ∀ i y, partialDeriv F i y = ∑ k, T k i * partialDeriv F k (T.mulVec y) := by
    intro i y; have hfun : (fun z ↦ F (T.mulVec z)) = F := funext hF
    conv_lhs => rw [← hfun]; exact partialDeriv_comp_mulVec T hFd i y
  have hF_part2 : ∀ i j, secondPartialDeriv F i j x =
      ∑ k, ∑ l, T k i * secondPartialDeriv F k l (T.mulVec x) * T l j := by
    intro i j
    unfold secondPartialDeriv
    have hfun : partialDeriv F i =
        ∑ k : Fin n, fun y ↦ T k i * partialDeriv F k (T.mulVec y) := by
      ext y; simp [hF_part1 i y]
    rw [hfun]
    have hcomp_diff : ∀ k : Fin n, Differentiable ℂ (fun y ↦ partialDeriv F k (T.mulVec y)) :=
      fun k ↦ (hF2 k).comp (Matrix.mulVecLin T).toContinuousLinearMap.differentiable
    have hdiff : ∀ k ∈ Finset.univ,
        DifferentiableAt ℂ (fun y ↦ T k i * partialDeriv F k (T.mulVec y)) x :=
      fun k _ ↦ (hcomp_diff k x).const_mul _
    change fderiv ℂ (∑ k ∈ Finset.univ, fun y ↦ T k i * partialDeriv F k (T.mulVec y)) x
      (Pi.single j 1) = _
    rw [fderiv_sum hdiff, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_const_mul (hcomp_diff k x) (T k i), smul_apply, smul_eq_mul]
    have hk := partialDeriv_comp_mulVec T (hF2 k) j x
    change T k i * partialDeriv (fun y ↦ partialDeriv F k (T.mulVec y)) j x = _
    rw [hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun a b ↦
      Fin.lastCases (Fin.lastCases (1 : ℂ) (fun _ ↦ (0 : ℂ)) b)
        (fun i ↦ Fin.lastCases (0 : ℂ) (fun j ↦ T i j) b) a
  have hmat : borderedHessian F G J x = M.transpose * borderedHessian F G J (T.mulVec x) * M := by
    ext a b
    simp only [borderedHessian, M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    revert b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · intro b
      refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · simp [Fin.sum_univ_castSucc]
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.sum_univ_castSucc,
          mul_zero, zero_mul, add_zero, zero_add, one_mul, Finset.sum_const_zero]
        rw [hJ_part j]
        refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    · intro b
      refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.sum_univ_castSucc,
          zero_mul, mul_zero, add_zero, zero_add, mul_one, Finset.sum_const_zero]
        exact hG_part i
      · simp only [Fin.lastCases_castSucc, Fin.sum_univ_castSucc, Fin.lastCases_last,
          mul_zero, zero_mul, add_zero]
        rw [hF_part2 i j, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
  have hMdet : M.det = T.det := by
    rw [Matrix.det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · have hsub : M.submatrix Fin.castSucc Fin.castSucc = T := by ext i j; simp [M]
      simp [M, hsub]
    · intro b _ hb
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
      simp [M]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hdet := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hMdet] at hdet
  have hunit : T.det * (T.det)⁻¹ = 1 := mul_inv_cancel₀ hT.ne_zero
  calc (borderedHessian F G J (T.mulVec x)).det
      = (T.det * (T.det)⁻¹) ^ 2 * (borderedHessian F G J (T.mulVec x)).det := by
          rw [hunit, one_pow, one_mul]
    _ = (T.det)⁻¹ ^ 2 * (T.det * (borderedHessian F G J (T.mulVec x)).det * T.det) := by ring
    _ = (T.det)⁻¹ ^ 2 * (borderedHessian F G J x).det := by rw [← hdet]

/-! ### Faithfulness, Irreducibility, and Point–Hyperplane Duality Equivalence -/

/-- The $\mathcal{S}_8$ representation on $\mathcal{H}_x$ is faithful. -/
theorem permHyperplaneAct8_faithful (σ : Equiv.Perm (Fin 8))
    (h : permHyperplaneAct8 σ = LinearMap.id) : σ = 1 :=
  permProjAct8_faithful σ fun p ↦ by
    induction p using Projectivization.ind with
    | h v hv =>
      rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by simp [LinearMap.ext_iff.mp h v]⟩

private def diffVec8 (i j : Fin 8) : traceZeroHyperplane8 :=
  ⟨fun m ↦ (if m = i then (1 : ℂ) else 0) - (if m = j then 1 else 0), by
    rw [mem_traceZeroHyperplane8_iff, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp⟩

@[simp]
private theorem diffVec8_coe_apply (i j m : Fin 8) :
    (diffVec8 i j).1 m = (if m = i then (1 : ℂ) else 0) - (if m = j then 1 else 0) := rfl

private theorem permHyperplaneAct8_diffVec8 (σ : Equiv.Perm (Fin 8)) (i j : Fin 8) :
    permHyperplaneAct8 σ (diffVec8 i j) = diffVec8 (σ i) (σ j) := by
  apply traceZeroHyperplane8_ext
  intro m
  have h1 : σ⁻¹ m = i ↔ m = σ i := ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
  have h2 : σ⁻¹ m = j ↔ m = σ j := ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
  simp only [permHyperplaneAct8_coe_apply, diffVec8_coe_apply, h1, h2]

private theorem exists_perm_zero_one {i j : Fin 8} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 8), σ 0 = i ∧ σ 1 = j := by
  by_cases hi1 : i = 1
  · subst hi1
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨Equiv.swap 0 1, by decide, by decide⟩
    · refine ⟨Equiv.swap 0 j * Equiv.swap 0 1, ?_, by simp⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) hij
  · refine ⟨Equiv.swap 1 j * Equiv.swap 0 i, ?_, ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hi1 hij
    · have h1 : (Equiv.swap (0 : Fin 8) i) 1 = 1 := by
        by_cases hi0 : i = 0
        · subst hi0; simp
        · exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hi1)
      simp [h1]

private theorem exists_perm_pair8 {a b i j : Fin 8} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 8), σ a = i ∧ σ b = j := by
  obtain ⟨σ₁, h10, h11⟩ := exists_perm_zero_one hab
  obtain ⟨σ₂, h20, h21⟩ := exists_perm_zero_one hij
  refine ⟨σ₂ * σ₁⁻¹, ?_, ?_⟩
  · simp [← h10, h20]
  · simp [← h11, h21]

/-- Any nonzero $\mathcal{S}_8$-invariant subspace of $\mathcal{H}_x$ equals $\mathcal{H}_x$
(`action.tex:16-17`). -/
theorem permHyperplaneAct8_irreducible (W : Submodule ℂ traceZeroHyperplane8)
    (hinv : ∀ σ : Equiv.Perm (Fin 8), ∀ x ∈ W, permHyperplaneAct8 σ x ∈ W)
    (hne : W ≠ ⊥) : W = ⊤ := by
  rw [Submodule.ne_bot_iff] at hne
  rcases hne with ⟨w, hwW, hw0⟩
  have hex : ∃ a : Fin 8, w.1 a ≠ w.1 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i : Fin 8, w.1 i = 8 * w.1 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hall i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [(mem_traceZeroHyperplane8_iff w.1).mp w.2] at hsum
    have hw0_coord : w.1 0 = 0 := by linear_combination -hsum / 8
    apply hw0
    apply traceZeroHyperplane8_ext
    intro i
    rw [hall i, hw0_coord]
    rfl
  rcases hex with ⟨a, ha⟩
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ rfl)
  let τ : Equiv.Perm (Fin 8) := Equiv.swap a 0
  have hdiff_eq : w - permHyperplaneAct8 τ w = (w.1 a - w.1 0) • diffVec8 a 0 := by
    apply traceZeroHyperplane8_ext
    intro m
    have hτ : τ⁻¹ = Equiv.swap a 0 := Equiv.symm_swap a 0
    change w.1 m - w.1 (τ⁻¹ m) = (w.1 a - w.1 0) * (diffVec8 a 0).1 m
    rw [hτ, diffVec8_coe_apply]
    by_cases hma : m = a
    · subst hma; simp [ha0]
    · by_cases hm0 : m = 0
      · subst hm0; simp [ha0.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hma hm0, hma, hm0]
  have ha0_mem : diffVec8 a 0 ∈ W := by
    have hsub : w - permHyperplaneAct8 τ w ∈ W := W.sub_mem hwW (hinv τ w hwW)
    rw [hdiff_eq] at hsub
    have hc : w.1 a - w.1 0 ≠ 0 := sub_ne_zero.mpr ha
    simpa [hc] using W.smul_mem (w.1 a - w.1 0)⁻¹ hsub
  have hall_diff : ∀ i j : Fin 8, i ≠ j → diffVec8 i j ∈ W := by
    intro i j hij
    obtain ⟨σ, hσa, hσ0⟩ := exists_perm_pair8 ha0 hij
    rw [← hσa, ← hσ0, ← permHyperplaneAct8_diffVec8]
    exact hinv σ _ ha0_mem
  rw [eq_top_iff]
  intro x _
  have hx_eq : x = ∑ i ∈ Finset.univ.erase (0 : Fin 8), x.1 i • diffVec8 i 0 := by
    apply traceZeroHyperplane8_ext
    intro m
    rw [Submodule.coe_sum]
    simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, diffVec8_coe_apply]
    by_cases hm0 : m = 0
    · subst hm0
      have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin 8),
          x.1 i * ((if (0 : Fin 8) = i then (1 : ℂ) else 0) - if (0 : Fin 8) = 0 then 1 else 0) =
            -x.1 i := by
        intro i hi
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [hi0.symm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      have hsum := Finset.add_sum_erase Finset.univ x.1 (Finset.mem_univ (0 : Fin 8))
      rw [(mem_traceZeroHyperplane8_iff x.1).mp x.2] at hsum
      linear_combination hsum
    · have hm_mem : m ∈ Finset.univ.erase (0 : Fin 8) :=
        Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩
      rw [← Finset.add_sum_erase _ _ hm_mem]
      have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin 8)).erase m,
          x.1 i * ((if m = i then (1 : ℂ) else 0) - if m = 0 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i ≠ m := (Finset.mem_erase.mp hi).1
        simp [him.symm, hm0]
      rw [hrest, add_zero]
      simp [hm0]
  rw [hx_eq]
  exact W.sum_mem fun i hi ↦ W.smul_mem (x.1 i) (hall_diff i 0 (Finset.mem_erase.mp hi).1)

/-- The canonical $7$-dimensional complex `Representation` of $\mathcal{S}_8$ on
$\mathcal{H}_x$. -/
@[expose] def permHyperplaneRep8 : Representation ℂ (Equiv.Perm (Fin 8)) traceZeroHyperplane8 where
  toFun := permHyperplaneAct8
  map_one' := permHyperplaneAct8_one
  map_mul' := permHyperplaneAct8_mul

@[simp]
theorem permHyperplaneRep8_apply (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8) :
    permHyperplaneRep8 σ x = permHyperplaneAct8 σ x := rfl

/-- The canonical representation `permHyperplaneRep8` is irreducible (`action.tex:16-17`). -/
theorem permHyperplaneRep8_isIrreducible : Representation.IsIrreducible permHyperplaneRep8 := by
  have : Nontrivial (Subrepresentation permHyperplaneRep8) := by
    refine ⟨⟨⊥, ⊤, fun hbot ↦ ?_⟩⟩
    have hv_ne : diffVec8 0 1 ≠ 0 := by
      intro h0
      have h00 := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 0) h0
      simp at h00
    have hv_mem : diffVec8 0 1 ∈ (⊤ : Subrepresentation permHyperplaneRep8) := trivial
    rw [← hbot] at hv_mem
    exact hv_ne hv_mem
  refine ⟨fun S ↦ ?_⟩
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    apply Subrepresentation.toSubmodule_injective
    exact permHyperplaneAct8_irreducible S.toSubmodule
      (fun σ x hx ↦ S.apply_mem_toSubmodule σ hx)
      (Subrepresentation.toSubmodule_injective.ne hS)

private def inner8 (u v : traceZeroHyperplane8) : ℂ :=
  ∑ i : Fin 8, star (u.1 i) * v.1 i

private theorem inner8_smul_left (c : ℂ) (u v : traceZeroHyperplane8) :
    inner8 (c • u) v = star c * inner8 u v := by
  simp only [inner8, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem inner8_smul_right (c : ℂ) (u v : traceZeroHyperplane8) :
    inner8 u (c • v) = c * inner8 u v := by
  simp only [inner8, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem inner8_sub_left (u₁ u₂ v : traceZeroHyperplane8) :
    inner8 (u₁ - u₂) v = inner8 u₁ v - inner8 u₂ v := by
  simp only [inner8, Submodule.coe_sub, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

private theorem inner8_sub_right (u v₁ v₂ : traceZeroHyperplane8) :
    inner8 u (v₁ - v₂) = inner8 u v₁ - inner8 u v₂ := by
  simp only [inner8, Submodule.coe_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem inner8_permHyperplaneAct8 (σ : Equiv.Perm (Fin 8))
    (u v : traceZeroHyperplane8) :
    inner8 (permHyperplaneAct8 σ u) (permHyperplaneAct8 σ v) = inner8 u v := by
  simp only [inner8, permHyperplaneAct8_coe_apply]
  exact Equiv.sum_comp σ⁻¹ (fun i ↦ star (u.1 i) * v.1 i)

private theorem inner8_self_eq_zero_iff (y : traceZeroHyperplane8) :
    inner8 y y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    have hre : (inner8 y y).re = 0 := by rw [hy]; rfl
    rw [inner8, Complex.re_sum] at hre
    have hterm : ∀ i : Fin 8, (star (y.1 i) * y.1 i).re = Complex.normSq (y.1 i) := fun i ↦ by
      simp [Complex.normSq_apply]
    simp_rw [hterm] at hre
    have hns : ∀ i ∈ (Finset.univ : Finset (Fin 8)), Complex.normSq (y.1 i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _).mp hre
    apply traceZeroHyperplane8_ext
    intro i
    exact Complex.normSq_eq_zero.mp (hns i (Finset.mem_univ i))
  · rintro rfl; simp [inner8]

/-- Exact equivalence between stabilizing $[a] \in \mathbf{P}(\mathcal{H}_x)$ and leaving the dual
hyperplane $\mathcal{L}_a = \{\overline{a} \cdot x = 0\}$ invariant (`action.tex:25-29`). -/
theorem dualHyperplane_invariant_iff_projStab {a : traceZeroHyperplane8} (ha : a ≠ 0)
    (σ : Equiv.Perm (Fin 8)) :
    (∀ x : traceZeroHyperplane8,
      permHyperplaneAct8 σ x ∈ dualHyperplane a ↔ x ∈ dualHyperplane a) ↔
      permProjAct8 σ (Projectivization.mk ℂ a ha) = Projectivization.mk ℂ a ha := by
  constructor
  · intro hinv
    let b : traceZeroHyperplane8 := permHyperplaneAct8 σ⁻¹ a
    have hb_eq : ∀ x : traceZeroHyperplane8, x ∈ dualHyperplane b ↔ x ∈ dualHyperplane a := by
      intro x
      have hx : permHyperplaneAct8 σ⁻¹ (permHyperplaneAct8 σ x) = x := by
        apply traceZeroHyperplane8_ext; intro i; simp
      have h1 : inner8 b x = inner8 a (permHyperplaneAct8 σ x) := by
        calc inner8 b x
            = inner8 (permHyperplaneAct8 σ⁻¹ a)
                (permHyperplaneAct8 σ⁻¹ (permHyperplaneAct8 σ x)) := by rw [hx]
          _ = inner8 a (permHyperplaneAct8 σ x) := inner8_permHyperplaneAct8 σ⁻¹ _ _
      rw [mem_dualHyperplane_iff, mem_dualHyperplane_iff]
      change inner8 b x = 0 ↔ inner8 a x = 0
      rw [h1]
      exact hinv x
    let y : traceZeroHyperplane8 := inner8 a a • b - inner8 a b • a
    have hya : y ∈ dualHyperplane a := by
      rw [mem_dualHyperplane_iff]
      change inner8 a y = 0
      rw [inner8_sub_right, inner8_smul_right, inner8_smul_right, sub_eq_zero]
      ring
    have hyb : y ∈ dualHyperplane b := (hb_eq y).mpr hya
    have hyy : inner8 y y = 0 := by
      change inner8 (inner8 a a • b - inner8 a b • a) y = 0
      rw [inner8_sub_left, inner8_smul_left, inner8_smul_left]
      have ha0 : inner8 a y = 0 := (mem_dualHyperplane_iff a y).mp hya
      have hb0 : inner8 b y = 0 := (mem_dualHyperplane_iff b y).mp hyb
      rw [ha0, hb0, mul_zero, mul_zero, sub_self]
    have hy0 : y = 0 := (inner8_self_eq_zero_iff y).mp hyy
    have haa_ne : inner8 a a ≠ 0 := by
      intro h0
      exact ha ((inner8_self_eq_zero_iff a).mp h0)
    have hb_ne : b ≠ 0 := by
      intro hb0
      apply ha
      have h1 := congr_arg (permHyperplaneAct8 σ) hb0
      have h2 : permHyperplaneAct8 σ b = a := by
        apply traceZeroHyperplane8_ext; intro i; simp [b]
      rw [h2, map_zero] at h1
      exact h1
    have hab_ne : inner8 a b ≠ 0 := by
      intro hab0
      have hy0' : inner8 a a • b = 0 := by
        simpa [y, hab0] using hy0
      rcases smul_eq_zero.mp hy0' with h0 | h0
      · exact haa_ne h0
      · exact hb_ne h0
    have hrel : inner8 a a • b = inner8 a b • a := sub_eq_zero.mp hy0
    have hact := congr_arg (permHyperplaneAct8 σ) hrel
    have hσb : permHyperplaneAct8 σ b = a := by
      apply traceZeroHyperplane8_ext; intro i; simp [b]
    rw [map_smul, map_smul, hσb] at hact
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (inner8 a a / inner8 a b) (div_ne_zero haa_ne hab_ne), ?_⟩
    apply traceZeroHyperplane8_ext; intro i
    have hi := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) hact
    simp only [Units.smul_def, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      Units.val_mk0] at hi ⊢
    calc (inner8 a a / inner8 a b) * a.1 i
        = (inner8 a a * a.1 i) / inner8 a b := by ring
      _ = (inner8 a b * (permHyperplaneAct8 σ a).1 i) / inner8 a b := by rw [hi]
      _ = (permHyperplaneAct8 σ a).1 i := mul_div_cancel_left₀ _ hab_ne
  · intro hproj
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff] at hproj
    rcases hproj with ⟨c, hc⟩
    exact dualHyperplane_invariant_of_projStab (c := c) hc.symm

end

end Papers.arxiv_2003_01528
