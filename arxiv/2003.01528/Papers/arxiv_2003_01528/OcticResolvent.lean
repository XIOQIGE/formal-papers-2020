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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2003_01528.Geometry
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quotient Map and Tschirnhaus Octic Resolvent

Formalizes Sections 4.1–4.3 (`solve.tex:19-198`) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under standard Lean
axioms.

## Main declarations

- `paramK1`–`paramK6`, `quotientMapK`: the six degree-$0$ $\mathcal{S}_8$-invariant rational
  functions $K_1, \dots, K_6$ and the degree-$16$ homogeneous quotient map on
  $\mathbf{CP}^6 \setminus \{\Phi_2 = \Phi_3 = \Phi_5 = 0\}$, together with generic and
  exceptional fiber characterizations.
- `linearFormX`, `linearFormL`, `resolventRoot`, `resolventPolyV`, `resolventCoeffK`,
  `resolventPolyK`, `resolventPolyV_eq_resolventPolyK`: the $8$-orbit of linear forms
  $X_k, L_k$, the resolvent roots $\sigma_k(v)$, the octic resolvent $R_v(s)$, and its
  $K$-parametrization $R_K(s)$.
- `generalOctic`, `depressedOcticCoeffs`, `depressedOctic`, `generalOctic_comp_shift`,
  `sigmaResolvent`, `invertOcticParamsK`, `invertOcticLambda`, `sigmaResolvent_invertOctic_eq`,
  `root_ascent`: Tschirnhaus depression of the general octic, rational inversion to $(K, \lambda)$,
  non-degeneracy locus formulas, and root ascent from $R_K$ to $p$.
- `erratum_solve_resolventCoeffK`, `erratum_solve_b8`: explicit counterexamples documenting the
  printed coefficient typos in $C_3, C_4, C_6, C_7, C_8$ and $b_8$.

## Source correspondence

- `solve.tex:21-58`: `paramK1`–`paramK6`, `quotientMapK`, `quotientMapK_fiber_iff`,
  `quotientMapK_exceptional_phi3`, `quotientMapK_exceptional_phi5`,
  `quotientMapK_exceptional_phi2`.
- `solve.tex:61-111`: `linearFormX`–`resolventPolyV_eq_resolventPolyK`.
- `solve.tex:115-198`: `generalOctic`–`root_ascent`.

## Formalization Notes

- `solve.tex:90, 92, 96, 98, 100`: prints $C_3 = 512/(3 K_1^2)$, $C_4 = 512(1-2K_2)/(8K_1^2)$,
  $C_6 = -16384(-3+8K_1+18K_2-24K_4)/(9K_1^3)$,
  $C_7 = 262144(35-70K_2-84K_3-120K_3K_5)/(105K_1^3)$, and
  $C_8 = 131072(15-160K_1+180K_2+180K_2^2+384K_1K_3+480K_4-720K_6)/(45K_1^4)$; the true
  coefficients of $R_v(s)$ have denominator $3 K_1$ in $C_3$, denominator $K_1^2$ in $C_4$, sign
  $+16384$ in $C_6$, sign $+120 K_3 K_5$ in $C_7$, and sign $-180 K_2$ in $C_8$
  (`resolventPolyV_eq_resolventPolyK`, `erratum_solve_resolventCoeffK`).
- `solve.tex:146-150`: pulls $-7$ outside the entire bracket for $b_8$; in fact $-7$ multiplies
  only $a_1^8$, while the remaining terms have leading factor $+1/16777216$
  (`generalOctic_comp_shift`, `erratum_solve_b8`).
-/

namespace Papers.arxiv_2003_01528

public section

/-! ### Section 4.1: Quotient parameters $K_1, \dots, K_6$ and quotient map -/

/-- The first degree-$0$ $\mathcal{S}_8$-invariant quotient parameter
$K_1(u) = \Phi_3(u)^2 / \Phi_2(u)^3$. -/
@[expose] noncomputable def paramK1 (u : Fin 7 → ℂ) : ℂ :=
  phiInv 3 u ^ 2 / phiInv 2 u ^ 3

@[simp]
theorem paramK1_apply (u : Fin 7 → ℂ) : paramK1 u = phiInv 3 u ^ 2 / phiInv 2 u ^ 3 := rfl

/-- The second degree-$0$ $\mathcal{S}_8$-invariant quotient parameter
$K_2(u) = \Phi_4(u) / \Phi_2(u)^2$. -/
@[expose] noncomputable def paramK2 (u : Fin 7 → ℂ) : ℂ :=
  phiInv 4 u / phiInv 2 u ^ 2

@[simp]
theorem paramK2_apply (u : Fin 7 → ℂ) : paramK2 u = phiInv 4 u / phiInv 2 u ^ 2 := rfl

/-- The third degree-$0$ $\mathcal{S}_8$-invariant quotient parameter
$K_3(u) = \Phi_5(u) / (\Phi_2(u)\,\Phi_3(u))$. -/
@[expose] noncomputable def paramK3 (u : Fin 7 → ℂ) : ℂ :=
  phiInv 5 u / (phiInv 2 u * phiInv 3 u)

@[simp]
theorem paramK3_apply (u : Fin 7 → ℂ) :
    paramK3 u = phiInv 5 u / (phiInv 2 u * phiInv 3 u) := rfl

/-- The fourth degree-$0$ $\mathcal{S}_8$-invariant quotient parameter
$K_4(u) = \Phi_6(u) / \Phi_2(u)^3$. -/
@[expose] noncomputable def paramK4 (u : Fin 7 → ℂ) : ℂ :=
  phiInv 6 u / phiInv 2 u ^ 3

@[simp]
theorem paramK4_apply (u : Fin 7 → ℂ) : paramK4 u = phiInv 6 u / phiInv 2 u ^ 3 := rfl

/-- The fifth degree-$0$ $\mathcal{S}_8$-invariant quotient parameter
$K_5(u) = \Phi_7(u) / (\Phi_2(u)\,\Phi_5(u))$. -/
@[expose] noncomputable def paramK5 (u : Fin 7 → ℂ) : ℂ :=
  phiInv 7 u / (phiInv 2 u * phiInv 5 u)

@[simp]
theorem paramK5_apply (u : Fin 7 → ℂ) :
    paramK5 u = phiInv 7 u / (phiInv 2 u * phiInv 5 u) := rfl

/-- The sixth degree-$0$ $\mathcal{S}_8$-invariant quotient parameter
$K_6(u) = \Phi_8(u) / \Phi_2(u)^4$. -/
@[expose] noncomputable def paramK6 (u : Fin 7 → ℂ) : ℂ :=
  phiInv 8 u / phiInv 2 u ^ 4

@[simp]
theorem paramK6_apply (u : Fin 7 → ℂ) : paramK6 u = phiInv 8 u / phiInv 2 u ^ 4 := rfl

/-- Homogeneity of degree $k$ for $\Phi_k$: $\Phi_k(c u) = c^k \Phi_k(u)$. -/
theorem phiInv_smul (k : ℕ) (c : ℂ) (u : Fin 7 → ℂ) :
    phiInv k (c • u) = c ^ k * phiInv k u := by
  simp only [phiInv_apply, powerSum8_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    mul_pow, ← Finset.mul_sum]

/-- Degree-$0$ projective homogeneity of $K_1$. -/
theorem paramK1_smul {c : ℂ} (hc : c ≠ 0) (u : Fin 7 → ℂ) :
    paramK1 (c • u) = paramK1 u := by
  simp only [paramK1_apply, phiInv_smul]
  have hc6 : c ^ 6 ≠ 0 := pow_ne_zero 6 hc
  calc (c ^ 3 * phiInv 3 u) ^ 2 / (c ^ 2 * phiInv 2 u) ^ 3
      = (c ^ 6 * phiInv 3 u ^ 2) / (c ^ 6 * phiInv 2 u ^ 3) := by ring
    _ = phiInv 3 u ^ 2 / phiInv 2 u ^ 3 := mul_div_mul_left _ _ hc6

/-- Degree-$0$ projective homogeneity of $K_2$. -/
theorem paramK2_smul {c : ℂ} (hc : c ≠ 0) (u : Fin 7 → ℂ) :
    paramK2 (c • u) = paramK2 u := by
  simp only [paramK2_apply, phiInv_smul]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  calc (c ^ 4 * phiInv 4 u) / (c ^ 2 * phiInv 2 u) ^ 2
      = (c ^ 4 * phiInv 4 u) / (c ^ 4 * phiInv 2 u ^ 2) := by ring
    _ = phiInv 4 u / phiInv 2 u ^ 2 := mul_div_mul_left _ _ hc4

/-- Degree-$0$ projective homogeneity of $K_3$. -/
theorem paramK3_smul {c : ℂ} (hc : c ≠ 0) (u : Fin 7 → ℂ) :
    paramK3 (c • u) = paramK3 u := by
  simp only [paramK3_apply, phiInv_smul]
  have hc5 : c ^ 5 ≠ 0 := pow_ne_zero 5 hc
  calc (c ^ 5 * phiInv 5 u) / ((c ^ 2 * phiInv 2 u) * (c ^ 3 * phiInv 3 u))
      = (c ^ 5 * phiInv 5 u) / (c ^ 5 * (phiInv 2 u * phiInv 3 u)) := by ring
    _ = phiInv 5 u / (phiInv 2 u * phiInv 3 u) := mul_div_mul_left _ _ hc5

/-- Degree-$0$ projective homogeneity of $K_4$. -/
theorem paramK4_smul {c : ℂ} (hc : c ≠ 0) (u : Fin 7 → ℂ) :
    paramK4 (c • u) = paramK4 u := by
  simp only [paramK4_apply, phiInv_smul]
  have hc6 : c ^ 6 ≠ 0 := pow_ne_zero 6 hc
  calc (c ^ 6 * phiInv 6 u) / (c ^ 2 * phiInv 2 u) ^ 3
      = (c ^ 6 * phiInv 6 u) / (c ^ 6 * phiInv 2 u ^ 3) := by ring
    _ = phiInv 6 u / phiInv 2 u ^ 3 := mul_div_mul_left _ _ hc6

/-- Degree-$0$ projective homogeneity of $K_5$. -/
theorem paramK5_smul {c : ℂ} (hc : c ≠ 0) (u : Fin 7 → ℂ) :
    paramK5 (c • u) = paramK5 u := by
  simp only [paramK5_apply, phiInv_smul]
  have hc7 : c ^ 7 ≠ 0 := pow_ne_zero 7 hc
  calc (c ^ 7 * phiInv 7 u) / ((c ^ 2 * phiInv 2 u) * (c ^ 5 * phiInv 5 u))
      = (c ^ 7 * phiInv 7 u) / (c ^ 7 * (phiInv 2 u * phiInv 5 u)) := by ring
    _ = phiInv 7 u / (phiInv 2 u * phiInv 5 u) := mul_div_mul_left _ _ hc7

/-- Degree-$0$ projective homogeneity of $K_6$. -/
theorem paramK6_smul {c : ℂ} (hc : c ≠ 0) (u : Fin 7 → ℂ) :
    paramK6 (c • u) = paramK6 u := by
  simp only [paramK6_apply, phiInv_smul]
  have hc8 : c ^ 8 ≠ 0 := pow_ne_zero 8 hc
  calc (c ^ 8 * phiInv 8 u) / (c ^ 2 * phiInv 2 u) ^ 4
      = (c ^ 8 * phiInv 8 u) / (c ^ 8 * phiInv 2 u ^ 4) := by ring
    _ = phiInv 8 u / phiInv 2 u ^ 4 := mul_div_mul_left _ _ hc8

/-- On hyperplane coordinates $u = H x$ with $x \in \mathcal{H}_x$, $\Phi_k(H x) = F_k(x)$. -/
theorem phiInv_toHyperplaneCoord (k : ℕ) (x : traceZeroHyperplane8) :
    phiInv k (toHyperplaneCoord x) = powerSum8 k x.1 := by
  have hx : matrixH.conjTranspose.mulVec (toHyperplaneCoord x) = x.1 :=
    congr_arg Subtype.val (fromHyperplaneCoord_toHyperplaneCoord x)
  rw [phiInv_apply, hx]

/-- Each power sum $F_k$ is $\mathcal{S}_8$-invariant. -/
theorem powerSum8_permAct8 (k : ℕ) (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℂ) :
    powerSum8 k (permAct8 σ x) = powerSum8 k x := by
  simp only [powerSum8_apply, permAct8_apply]
  exact Equiv.sum_comp σ⁻¹ (fun i ↦ x i ^ k)

/-- Each invariant $\Phi_k$ is $\mathcal{S}_8$-invariant in hyperplane coordinates. -/
theorem phiInv_permHyperplaneAct8 (k : ℕ) (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8) :
    phiInv k (toHyperplaneCoord (permHyperplaneAct8 σ x)) = phiInv k (toHyperplaneCoord x) := by
  rw [phiInv_toHyperplaneCoord, phiInv_toHyperplaneCoord]
  exact powerSum8_permAct8 k σ x.1

/-- $\mathcal{S}_8$-invariance of $K_1, \dots, K_6$ in hyperplane coordinates. -/
theorem paramK_permHyperplaneAct8 (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8) :
    paramK1 (toHyperplaneCoord (permHyperplaneAct8 σ x)) = paramK1 (toHyperplaneCoord x) ∧
    paramK2 (toHyperplaneCoord (permHyperplaneAct8 σ x)) = paramK2 (toHyperplaneCoord x) ∧
    paramK3 (toHyperplaneCoord (permHyperplaneAct8 σ x)) = paramK3 (toHyperplaneCoord x) ∧
    paramK4 (toHyperplaneCoord (permHyperplaneAct8 σ x)) = paramK4 (toHyperplaneCoord x) ∧
    paramK5 (toHyperplaneCoord (permHyperplaneAct8 σ x)) = paramK5 (toHyperplaneCoord x) ∧
    paramK6 (toHyperplaneCoord (permHyperplaneAct8 σ x)) = paramK6 (toHyperplaneCoord x) := by
  simp only [paramK1_apply, paramK2_apply, paramK3_apply, paramK4_apply, paramK5_apply,
    paramK6_apply, phiInv_permHyperplaneAct8, and_self]

/-- The degree-$16$ homogeneous $\mathcal{S}_8$-quotient map
$u \mapsto [\Phi_2\Phi_3^3\Phi_5, \Phi_2^2\Phi_3\Phi_4\Phi_5, \Phi_2^3\Phi_5^2,
\Phi_2\Phi_3\Phi_5\Phi_6, \Phi_2^3\Phi_3\Phi_7, \Phi_3\Phi_5\Phi_8, \Phi_2^4\Phi_3\Phi_5]$. -/
noncomputable def quotientMapK (u : Fin 7 → ℂ) : Fin 7 → ℂ :=
  ![phiInv 2 u * phiInv 3 u ^ 3 * phiInv 5 u,
    phiInv 2 u ^ 2 * phiInv 3 u * phiInv 4 u * phiInv 5 u,
    phiInv 2 u ^ 3 * phiInv 5 u ^ 2,
    phiInv 2 u * phiInv 3 u * phiInv 5 u * phiInv 6 u,
    phiInv 2 u ^ 3 * phiInv 3 u * phiInv 7 u,
    phiInv 3 u * phiInv 5 u * phiInv 8 u,
    phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u]

/-- The quotient map `quotientMapK` is homogeneous of degree $16$. -/
theorem quotientMapK_smul (c : ℂ) (u : Fin 7 → ℂ) :
    quotientMapK (c • u) = c ^ 16 • quotientMapK u := by
  ext i
  fin_cases i
  · change phiInv 2 (c • u) * phiInv 3 (c • u) ^ 3 * phiInv 5 (c • u) =
      c ^ 16 * (phiInv 2 u * phiInv 3 u ^ 3 * phiInv 5 u)
    simp only [phiInv_smul]; ring
  · change phiInv 2 (c • u) ^ 2 * phiInv 3 (c • u) * phiInv 4 (c • u) * phiInv 5 (c • u) =
      c ^ 16 * (phiInv 2 u ^ 2 * phiInv 3 u * phiInv 4 u * phiInv 5 u)
    simp only [phiInv_smul]; ring
  · change phiInv 2 (c • u) ^ 3 * phiInv 5 (c • u) ^ 2 =
      c ^ 16 * (phiInv 2 u ^ 3 * phiInv 5 u ^ 2)
    simp only [phiInv_smul]; ring
  · change phiInv 2 (c • u) * phiInv 3 (c • u) * phiInv 5 (c • u) * phiInv 6 (c • u) =
      c ^ 16 * (phiInv 2 u * phiInv 3 u * phiInv 5 u * phiInv 6 u)
    simp only [phiInv_smul]; ring
  · change phiInv 2 (c • u) ^ 3 * phiInv 3 (c • u) * phiInv 7 (c • u) =
      c ^ 16 * (phiInv 2 u ^ 3 * phiInv 3 u * phiInv 7 u)
    simp only [phiInv_smul]; ring
  · change phiInv 3 (c • u) * phiInv 5 (c • u) * phiInv 8 (c • u) =
      c ^ 16 * (phiInv 3 u * phiInv 5 u * phiInv 8 u)
    simp only [phiInv_smul]; ring
  · change phiInv 2 (c • u) ^ 4 * phiInv 3 (c • u) * phiInv 5 (c • u) =
      c ^ 16 * (phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u)
    simp only [phiInv_smul]; ring

/-- On $\{\Phi_2 \Phi_3 \Phi_5 \ne 0\}$, `quotientMapK u` represents
$[K_1(u) : K_2(u) : K_3(u) : K_4(u) : K_5(u) : K_6(u) : 1]$ in $\mathbf{CP}^6$. -/
theorem quotientMapK_eq_paramK (u : Fin 7 → ℂ)
    (h2 : phiInv 2 u ≠ 0) (h3 : phiInv 3 u ≠ 0) (h5 : phiInv 5 u ≠ 0) :
    quotientMapK u =
      (phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u) •
        ![paramK1 u, paramK2 u, paramK3 u, paramK4 u, paramK5 u, paramK6 u, 1] := by
  ext i
  fin_cases i
  · change phiInv 2 u * phiInv 3 u ^ 3 * phiInv 5 u =
      (phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u) * (phiInv 3 u ^ 2 / phiInv 2 u ^ 3)
    field_simp [h2]
  · change phiInv 2 u ^ 2 * phiInv 3 u * phiInv 4 u * phiInv 5 u =
      (phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u) * (phiInv 4 u / phiInv 2 u ^ 2)
    field_simp [h2]
  · change phiInv 2 u ^ 3 * phiInv 5 u ^ 2 =
      (phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u) * (phiInv 5 u / (phiInv 2 u * phiInv 3 u))
    field_simp [h2, h3]
  · change phiInv 2 u * phiInv 3 u * phiInv 5 u * phiInv 6 u =
      (phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u) * (phiInv 6 u / phiInv 2 u ^ 3)
    field_simp [h2]
  · change phiInv 2 u ^ 3 * phiInv 3 u * phiInv 7 u =
      (phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u) * (phiInv 7 u / (phiInv 2 u * phiInv 5 u))
    field_simp [h2, h5]
  · change phiInv 3 u * phiInv 5 u * phiInv 8 u =
      (phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u) * (phiInv 8 u / phiInv 2 u ^ 4)
    field_simp [h2]
  · change phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u =
      (phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u) * 1
    ring

/-- The base locus of `quotientMapK` in $\mathbf{CP}^6$: `quotientMapK u = 0` iff either
$\Phi_2(u) = 0$ and $\Phi_3(u) \Phi_5(u) \Phi_8(u) = 0$, or $\Phi_3(u) = 0$ and
$\Phi_2(u) \Phi_5(u) = 0$, or $\Phi_5(u) = 0$ and $\Phi_2(u) \Phi_3(u) \Phi_7(u) = 0$. -/
theorem quotientMapK_eq_zero_iff (u : Fin 7 → ℂ) :
    quotientMapK u = 0 ↔
      (phiInv 2 u = 0 ∧ (phiInv 3 u = 0 ∨ phiInv 5 u = 0 ∨ phiInv 8 u = 0)) ∨
      (phiInv 3 u = 0 ∧ (phiInv 2 u = 0 ∨ phiInv 5 u = 0)) ∨
      (phiInv 5 u = 0 ∧ (phiInv 2 u = 0 ∨ phiInv 3 u = 0 ∨ phiInv 7 u = 0)) := by
  constructor
  · intro h
    have h6 : quotientMapK u 6 = 0 := congr_fun h 6
    change phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u = 0 at h6
    rcases mul_eq_zero.mp h6 with h23 | h5
    · rcases mul_eq_zero.mp h23 with h2 | h3
      · have h2' : phiInv 2 u = 0 := by simpa using h2
        have h5' : quotientMapK u 5 = 0 := congr_fun h 5
        change phiInv 3 u * phiInv 5 u * phiInv 8 u = 0 at h5'
        rcases mul_eq_zero.mp h5' with h35 | h8
        · rcases mul_eq_zero.mp h35 with h3 | h5
          · exact Or.inl ⟨h2', Or.inl h3⟩
          · exact Or.inl ⟨h2', Or.inr (Or.inl h5)⟩
        · exact Or.inl ⟨h2', Or.inr (Or.inr h8)⟩
      · have h2' : quotientMapK u 2 = 0 := congr_fun h 2
        change phiInv 2 u ^ 3 * phiInv 5 u ^ 2 = 0 at h2'
        rcases mul_eq_zero.mp h2' with h2 | h5
        · exact Or.inr (Or.inl ⟨h3, Or.inl (by simpa using h2)⟩)
        · exact Or.inr (Or.inl ⟨h3, Or.inr (by simpa using h5)⟩)
    · have h4' : quotientMapK u 4 = 0 := congr_fun h 4
      change phiInv 2 u ^ 3 * phiInv 3 u * phiInv 7 u = 0 at h4'
      rcases mul_eq_zero.mp h4' with h23 | h7
      · rcases mul_eq_zero.mp h23 with h2 | h3
        · exact Or.inr (Or.inr ⟨h5, Or.inl (by simpa using h2)⟩)
        · exact Or.inr (Or.inr ⟨h5, Or.inr (Or.inl h3)⟩)
      · exact Or.inr (Or.inr ⟨h5, Or.inr (Or.inr h7)⟩)
  · rintro (⟨h2, h3 | h5 | h8⟩ | ⟨h3, h2 | h5⟩ | ⟨h5, h2 | h3 | h7⟩)
    · ext i; fin_cases i <;> simp [-phiInv_apply, quotientMapK, h2, h3]
    · ext i; fin_cases i <;> simp [-phiInv_apply, quotientMapK, h2, h5]
    · ext i; fin_cases i <;> simp [-phiInv_apply, quotientMapK, h2, h8]
    · ext i; fin_cases i <;> simp [-phiInv_apply, quotientMapK, h3, h2]
    · ext i; fin_cases i <;> simp [-phiInv_apply, quotientMapK, h3, h5]
    · ext i; fin_cases i <;> simp [-phiInv_apply, quotientMapK, h5, h2]
    · ext i; fin_cases i <;> simp [-phiInv_apply, quotientMapK, h5, h3]
    · ext i; fin_cases i <;> simp [-phiInv_apply, quotientMapK, h5, h7]

/-- Generic fiber equations over $[K_1 : K_2 : K_3 : K_4 : K_5 : K_6 : 1]$ on
$\{\Phi_2 \Phi_3 \Phi_5 \ne 0\}$. -/
theorem quotientMapK_fiber_iff (u : Fin 7 → ℂ) (K : Fin 6 → ℂ)
    (h2 : phiInv 2 u ≠ 0) (h3 : phiInv 3 u ≠ 0) (h5 : phiInv 5 u ≠ 0) :
    (∃ t : ℂ, t ≠ 0 ∧ quotientMapK u = t • ![K 0, K 1, K 2, K 3, K 4, K 5, 1]) ↔
      phiInv 3 u ^ 2 = K 0 * phiInv 2 u ^ 3 ∧
      phiInv 4 u = K 1 * phiInv 2 u ^ 2 ∧
      phiInv 5 u = K 2 * phiInv 2 u * phiInv 3 u ∧
      phiInv 6 u = K 3 * phiInv 2 u ^ 3 ∧
      phiInv 7 u = K 4 * phiInv 2 u * phiInv 5 u ∧
      phiInv 8 u = K 5 * phiInv 2 u ^ 4 := by
  have hscale : phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) h3) h5
  constructor
  · rintro ⟨t, _, ht⟩
    have h0 := congr_fun ht 0
    have h1 := congr_fun ht 1
    have h2' := congr_fun ht 2
    have h3' := congr_fun ht 3
    have h4 := congr_fun ht 4
    have h5' := congr_fun ht 5
    have h6 := congr_fun ht 6
    change phiInv 2 u * phiInv 3 u ^ 3 * phiInv 5 u = t * K 0 at h0
    change phiInv 2 u ^ 2 * phiInv 3 u * phiInv 4 u * phiInv 5 u = t * K 1 at h1
    change phiInv 2 u ^ 3 * phiInv 5 u ^ 2 = t * K 2 at h2'
    change phiInv 2 u * phiInv 3 u * phiInv 5 u * phiInv 6 u = t * K 3 at h3'
    change phiInv 2 u ^ 3 * phiInv 3 u * phiInv 7 u = t * K 4 at h4
    change phiInv 3 u * phiInv 5 u * phiInv 8 u = t * K 5 at h5'
    change phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u = t * 1 at h6
    rw [mul_one] at h6
    rw [← h6] at h0 h1 h2' h3' h4 h5'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h3) h5)
      linear_combination h0
    · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) h3) h5)
      linear_combination h1
    · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 h2) h5)
      linear_combination h2'
    · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h3) h5)
      linear_combination h3'
    · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 h2) h3)
      linear_combination h4
    · apply mul_left_cancel₀ (mul_ne_zero h3 h5)
      linear_combination h5'
  · rintro ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩
    refine ⟨phiInv 2 u ^ 4 * phiInv 3 u * phiInv 5 u, hscale, ?_⟩
    rw [quotientMapK_eq_paramK u h2 h3 h5]
    congr 1
    ext i
    fin_cases i
    · change phiInv 3 u ^ 2 / phiInv 2 u ^ 3 = K 0
      rw [hk1]; field_simp [h2]
    · change phiInv 4 u / phiInv 2 u ^ 2 = K 1
      rw [hk2]; field_simp [h2]
    · change phiInv 5 u / (phiInv 2 u * phiInv 3 u) = K 2
      rw [hk3]; field_simp [h2, h3]
    · change phiInv 6 u / phiInv 2 u ^ 3 = K 3
      rw [hk4]; field_simp [h2]
    · change phiInv 7 u / (phiInv 2 u * phiInv 5 u) = K 4
      rw [hk5]; field_simp [h2, h5]
    · change phiInv 8 u / phiInv 2 u ^ 4 = K 5
      rw [hk6]; field_simp [h2]
    · rfl

/-- Exceptional fiber over $[0 : 0 : 1 : 0 : 0 : 0 : 0]$: points with $\Phi_3(u) = 0$ map to
$[0 : 0 : 1 : 0 : 0 : 0 : 0]$. -/
theorem quotientMapK_exceptional_phi3 (u : Fin 7 → ℂ) (h3 : phiInv 3 u = 0) :
    quotientMapK u = (phiInv 2 u ^ 3 * phiInv 5 u ^ 2) • ![0, 0, 1, 0, 0, 0, 0] := by
  ext i
  simp only [quotientMapK, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [-phiInv_apply, h3]

/-- Exceptional fiber over $[0 : 0 : 0 : 0 : 1 : 0 : 0]$: points with $\Phi_5(u) = 0$ map to
$[0 : 0 : 0 : 0 : 1 : 0 : 0]$. -/
theorem quotientMapK_exceptional_phi5 (u : Fin 7 → ℂ) (h5 : phiInv 5 u = 0) :
    quotientMapK u = (phiInv 2 u ^ 3 * phiInv 3 u * phiInv 7 u) • ![0, 0, 0, 0, 1, 0, 0] := by
  ext i
  simp only [quotientMapK, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [-phiInv_apply, h5]

/-- Exceptional fiber over $[0 : 0 : 0 : 0 : 0 : 1 : 0]$: points with $\Phi_2(u) = 0$ map to
$[0 : 0 : 0 : 0 : 0 : 1 : 0]$. -/
theorem quotientMapK_exceptional_phi2 (u : Fin 7 → ℂ) (h2 : phiInv 2 u = 0) :
    quotientMapK u = (phiInv 3 u * phiInv 5 u * phiInv 8 u) • ![0, 0, 0, 0, 0, 1, 0] := by
  ext i
  simp only [quotientMapK, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [-phiInv_apply, h2]

/-! ### Section 4.2: Resolvent octic $R_v(s)$ and $K$-expression $R_K(s)$ -/

/-- The eight linear forms $X_k(x) = -7 x_k + \sum_{i \ne k} x_i$ on $\mathbf{C}^8$. -/
@[expose] def linearFormX (k : Fin 8) (x : Fin 8 → ℂ) : ℂ :=
  -7 * x k + ∑ i ∈ Finset.univ.erase k, x i

theorem linearFormX_def (k : Fin 8) :
    linearFormX k = fun x ↦ -7 * x k + ∑ i ∈ Finset.univ.erase k, x i := by
  unfold linearFormX; rfl

@[simp]
theorem linearFormX_apply (k : Fin 8) (x : Fin 8 → ℂ) :
    linearFormX k x = -7 * x k + ∑ i ∈ Finset.univ.erase k, x i := rfl

/-- On $\mathcal{H}_x = \{\sum x_i = 0\}$, $X_k(x) = -8 x_k$. -/
theorem linearFormX_eq_neg_eight_mul {x : Fin 8 → ℂ} (hx : x ∈ traceZeroHyperplane8) (k : Fin 8) :
    linearFormX k x = -8 * x k := by
  have hsum : ∑ i : Fin 8, x i = 0 := (mem_traceZeroHyperplane8_iff x).mp hx
  have herase : ∑ i ∈ Finset.univ.erase k, x i = (∑ i : Fin 8, x i) - x k :=
    Finset.sum_erase_eq_sub (Finset.mem_univ k)
  rw [linearFormX_apply, herase, hsum]
  ring

/-- The eight linear forms $L_k(u) = X_k(\overline{H^T} u)$ on $\mathbf{C}^7$. -/
@[expose] noncomputable def linearFormL (k : Fin 8) (u : Fin 7 → ℂ) : ℂ :=
  linearFormX k (matrixH.conjTranspose.mulVec u)

@[simp]
theorem linearFormL_apply (k : Fin 8) (u : Fin 7 → ℂ) :
    linearFormL k u = linearFormX k (matrixH.conjTranspose.mulVec u) := rfl

/-- Since $\overline{H^T} u \in \mathcal{H}_x$, $L_k(u) = -8 (\overline{H^T} u)_k$. -/
theorem linearFormL_eq_neg_eight_mul (k : Fin 8) (u : Fin 7 → ℂ) :
    linearFormL k u = -8 * (matrixH.conjTranspose.mulVec u k) :=
  linearFormX_eq_neg_eight_mul (fromHyperplaneCoord u).2 k

/-- The eight resolvent roots $\sigma_k(v) = \Phi_2(v) L_k(v) / \Phi_3(v)$. -/
@[expose] noncomputable def resolventRoot (k : Fin 8) (v : Fin 7 → ℂ) : ℂ :=
  phiInv 2 v * linearFormL k v / phiInv 3 v

@[simp]
theorem resolventRoot_apply (k : Fin 8) (v : Fin 7 → ℂ) :
    resolventRoot k v = phiInv 2 v * linearFormL k v / phiInv 3 v := rfl

/-- Simplified formula $\sigma_k(v) = (-8 \Phi_2(v) / \Phi_3(v)) (\overline{H^T} v)_k$. -/
theorem resolventRoot_eq (k : Fin 8) (v : Fin 7 → ℂ) :
    resolventRoot k v = (-8 * phiInv 2 v / phiInv 3 v) * (matrixH.conjTranspose.mulVec v k) := by
  rw [resolventRoot_apply, linearFormL_eq_neg_eight_mul]
  ring

/-- $\mathcal{S}_8$ permutes the eight linear forms $X_k$:
$X_k(\sigma \cdot x) = X_{\sigma^{-1}(k)}(x)$. -/
theorem linearFormX_permAct8 (σ : Equiv.Perm (Fin 8)) (k : Fin 8) (x : Fin 8 → ℂ) :
    linearFormX k (permAct8 σ x) = linearFormX (σ⁻¹ k) x := by
  simp only [linearFormX_apply, permAct8_apply]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ σ⁻¹ i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
    exact fun h ↦ hi (σ⁻¹.injective h)
  · intro i₁ _ i₂ _ h
    exact σ⁻¹.injective h
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    refine ⟨σ j, ?_, Equiv.symm_apply_apply σ j⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h ↦ hj (by rw [← h]; exact (Equiv.symm_apply_apply σ j).symm)
  · intro _ _
    rfl

/-- $\mathcal{S}_8$ permutes the eight forms $L_k(H x)$. -/
theorem linearFormL_permHyperplaneAct8 (σ : Equiv.Perm (Fin 8)) (k : Fin 8)
    (x : traceZeroHyperplane8) :
    linearFormL k (toHyperplaneCoord (permHyperplaneAct8 σ x)) =
      linearFormL (σ⁻¹ k) (toHyperplaneCoord x) := by
  have hx1 : matrixH.conjTranspose.mulVec (toHyperplaneCoord (permHyperplaneAct8 σ x)) =
      permAct8 σ x.1 :=
    congr_arg Subtype.val (fromHyperplaneCoord_toHyperplaneCoord (permHyperplaneAct8 σ x))
  have hx2 : matrixH.conjTranspose.mulVec (toHyperplaneCoord x) = x.1 :=
    congr_arg Subtype.val (fromHyperplaneCoord_toHyperplaneCoord x)
  rw [linearFormL_apply, hx1, linearFormL_apply, hx2]
  exact linearFormX_permAct8 σ k x.1

/-- $\mathcal{S}_8$ permutes the eight resolvent roots $\sigma_k(H x)$. -/
theorem resolventRoot_permHyperplaneAct8 (σ : Equiv.Perm (Fin 8)) (k : Fin 8)
    (x : traceZeroHyperplane8) :
    resolventRoot k (toHyperplaneCoord (permHyperplaneAct8 σ x)) =
      resolventRoot (σ⁻¹ k) (toHyperplaneCoord x) := by
  simp only [resolventRoot_apply, phiInv_permHyperplaneAct8, linearFormL_permHyperplaneAct8]

/-- The resolvent octic $R_v(s) = \prod_{k=0}^7 (s - \sigma_k(v))$. -/
noncomputable def resolventPolyV (v : Fin 7 → ℂ) : Polynomial ℂ :=
  ∏ k : Fin 8, (Polynomial.X - Polynomial.C (resolventRoot k v))

theorem resolventPolyV_def (v : Fin 7 → ℂ) :
    resolventPolyV v = ∏ k : Fin 8, (Polynomial.X - Polynomial.C (resolventRoot k v)) := by
  unfold resolventPolyV; rfl

/-- The resolvent octic $R_{H x}(s)$ is $\mathcal{S}_8$-invariant. -/
theorem resolventPolyV_permHyperplaneAct8 (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8) :
    resolventPolyV (toHyperplaneCoord (permHyperplaneAct8 σ x)) =
      resolventPolyV (toHyperplaneCoord x) := by
  simp only [resolventPolyV, resolventRoot_permHyperplaneAct8]
  exact Equiv.prod_comp σ⁻¹ (fun k ↦ Polynomial.X - Polynomial.C (resolventRoot k _))

/-- Corrected coefficients $C_0(K), \dots, C_8(K)$ of the $K$-parametrized resolvent octic
$R_K(s) = \sum_{n=0}^8 C_n(K) s^{8-n}$ (and $0$ for $n > 8$). -/
noncomputable def resolventCoeffK (n : ℕ) (K : Fin 6 → ℂ) : ℂ :=
  match n with
  | 0 => 1
  | 1 => 0
  | 2 => -32 / K 0
  | 3 => 512 / (3 * K 0)
  | 4 => 512 * (1 - 2 * K 1) / K 0 ^ 2
  | 5 => 16384 * (-5 + 6 * K 2) / (15 * K 0 ^ 2)
  | 6 => 16384 * (-3 + 8 * K 0 + 18 * K 1 - 24 * K 3) / (9 * K 0 ^ 3)
  | 7 => 262144 * (35 - 70 * K 1 - 84 * K 2 + 120 * K 2 * K 4) / (105 * K 0 ^ 3)
  | 8 => 131072 * (15 - 160 * K 0 - 180 * K 1 + 180 * K 1 ^ 2 +
      384 * K 0 * K 2 + 480 * K 3 - 720 * K 5) / (45 * K 0 ^ 4)
  | _ + 9 => 0

/-- The $K$-parametrized resolvent octic $R_K(s) = \sum_{n=0}^8 C_n(K) s^{8-n}$. -/
noncomputable def resolventPolyK (K : Fin 6 → ℂ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range 9, Polynomial.C (resolventCoeffK n K) * Polynomial.X ^ (8 - n)

/-- Tuple $(K_1(v), K_2(v), K_3(v), K_4(v), K_5(v), K_6(v))$ of quotient parameters at $v$. -/
noncomputable def quotientParams (v : Fin 7 → ℂ) : Fin 6 → ℂ :=
  ![paramK1 v, paramK2 v, paramK3 v, paramK4 v, paramK5 v, paramK6 v]

theorem quotientParams_def (v : Fin 7 → ℂ) :
    quotientParams v = ![paramK1 v, paramK2 v, paramK3 v, paramK4 v, paramK5 v, paramK6 v] := by
  unfold quotientParams; rfl

private theorem resolventPolyK_coeff (n : Fin 9) (K : Fin 6 → ℂ) :
    (resolventPolyK K).coeff (8 - n.1) = resolventCoeffK n.1 K := by
  simp only [resolventPolyK, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  fin_cases n <;> simp

private def newton_inv (e1 e2 e3 e4 e5 e6 e7 e8 p1 p2 p3 p4 p5 p6 p7 p8 : ℂ) : Prop :=
  e1 = p1 ∧
  2 * e2 = e1 * p1 - p2 ∧
  3 * e3 = e2 * p1 - e1 * p2 + p3 ∧
  4 * e4 = e3 * p1 - e2 * p2 + e1 * p3 - p4 ∧
  5 * e5 = e4 * p1 - e3 * p2 + e2 * p3 - e1 * p4 + p5 ∧
  6 * e6 = e5 * p1 - e4 * p2 + e3 * p3 - e2 * p4 + e1 * p5 - p6 ∧
  7 * e7 = e6 * p1 - e5 * p2 + e4 * p3 - e3 * p4 + e2 * p5 - e1 * p6 + p7 ∧
  8 * e8 = e7 * p1 - e6 * p2 + e5 * p3 - e4 * p4 + e3 * p5 - e2 * p6 + e1 * p7 - p8

private theorem newton_step (e1 e2 e3 e4 e5 e6 e7 e8 p1 p2 p3 p4 p5 p6 p7 p8 y : ℂ)
    (h : newton_inv e1 e2 e3 e4 e5 e6 e7 e8 p1 p2 p3 p4 p5 p6 p7 p8) :
    newton_inv (e1 + y) (e2 + e1 * y) (e3 + e2 * y) (e4 + e3 * y)
      (e5 + e4 * y) (e6 + e5 * y) (e7 + e6 * y) (e8 + e7 * y)
      (p1 + y) (p2 + y ^ 2) (p3 + y ^ 3) (p4 + y ^ 4)
      (p5 + y ^ 5) (p6 + y ^ 6) (p7 + y ^ 7) (p8 + y ^ 8) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2 + y * h1
  · linear_combination h3 + y * h2
  · linear_combination h4 + y * h3
  · linear_combination h5 + y * h4
  · linear_combination h6 + y * h5
  · linear_combination h7 + y * h6
  · linear_combination h8 + y * h7

private theorem vieta_step (e1 e2 e3 e4 e5 e6 e7 α y z : ℂ) :
    (z ^ 8 - α * e1 * z ^ 7 + α ^ 2 * e2 * z ^ 6 - α ^ 3 * e3 * z ^ 5 + α ^ 4 * e4 * z ^ 4 -
      α ^ 5 * e5 * z ^ 3 + α ^ 6 * e6 * z ^ 2 - α ^ 7 * e7 * z) * (z - α * y) =
      z * (z ^ 8 - α * (e1 + y) * z ^ 7 + α ^ 2 * (e2 + e1 * y) * z ^ 6 -
        α ^ 3 * (e3 + e2 * y) * z ^ 5 + α ^ 4 * (e4 + e3 * y) * z ^ 4 -
        α ^ 5 * (e5 + e4 * y) * z ^ 3 + α ^ 6 * (e6 + e5 * y) * z ^ 2 -
        α ^ 7 * (e7 + e6 * y) * z + α ^ 8 * (e7 * y)) := by
  ring

private theorem octic_coeff_eq (c7 c6 c5 c4 c3 c2 c1 c0 : ℂ) :
    let Q : Polynomial ℂ :=
      Polynomial.X ^ 8 + Polynomial.C c7 * Polynomial.X ^ 7 +
        Polynomial.C c6 * Polynomial.X ^ 6 + Polynomial.C c5 * Polynomial.X ^ 5 +
        Polynomial.C c4 * Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
        Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
    Q.coeff 8 = 1 ∧ Q.coeff 7 = c7 ∧ Q.coeff 6 = c6 ∧ Q.coeff 5 = c5 ∧
      Q.coeff 4 = c4 ∧ Q.coeff 3 = c3 ∧ Q.coeff 2 = c2 ∧ Q.coeff 1 = c1 ∧ Q.coeff 0 = c0 := by
  intro Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Q]

private theorem poly_eight_coeff_eq (x0 x1 x2 x3 x4 x5 x6 x7 α : ℂ)
    (hsum : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = 0) :
    let P : Polynomial ℂ :=
      (Polynomial.X - Polynomial.C (α * x0)) * (Polynomial.X - Polynomial.C (α * x1)) *
      (Polynomial.X - Polynomial.C (α * x2)) * (Polynomial.X - Polynomial.C (α * x3)) *
      (Polynomial.X - Polynomial.C (α * x4)) * (Polynomial.X - Polynomial.C (α * x5)) *
      (Polynomial.X - Polynomial.C (α * x6)) * (Polynomial.X - Polynomial.C (α * x7))
    let p2 := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2
    let p3 := x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 + x5 ^ 3 + x6 ^ 3 + x7 ^ 3
    let p4 := x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4 + x5 ^ 4 + x6 ^ 4 + x7 ^ 4
    let p5 := x0 ^ 5 + x1 ^ 5 + x2 ^ 5 + x3 ^ 5 + x4 ^ 5 + x5 ^ 5 + x6 ^ 5 + x7 ^ 5
    let p6 := x0 ^ 6 + x1 ^ 6 + x2 ^ 6 + x3 ^ 6 + x4 ^ 6 + x5 ^ 6 + x6 ^ 6 + x7 ^ 6
    let p7 := x0 ^ 7 + x1 ^ 7 + x2 ^ 7 + x3 ^ 7 + x4 ^ 7 + x5 ^ 7 + x6 ^ 7 + x7 ^ 7
    let p8 := x0 ^ 8 + x1 ^ 8 + x2 ^ 8 + x3 ^ 8 + x4 ^ 8 + x5 ^ 8 + x6 ^ 8 + x7 ^ 8
    P.coeff 8 = 1 ∧
    P.coeff 7 = 0 ∧
    P.coeff 6 = -(1 / 2 : ℂ) * α ^ 2 * p2 ∧
    P.coeff 5 = -(1 / 3 : ℂ) * α ^ 3 * p3 ∧
    P.coeff 4 = (1 / 8 : ℂ) * α ^ 4 * (p2 ^ 2 - 2 * p4) ∧
    P.coeff 3 = (1 / 30 : ℂ) * α ^ 5 * (5 * p2 * p3 - 6 * p5) ∧
    P.coeff 2 = (1 / 144 : ℂ) * α ^ 6 * (-3 * p2 ^ 3 + 8 * p3 ^ 2 + 18 * p2 * p4 - 24 * p6) ∧
    P.coeff 1 = (1 / 840 : ℂ) * α ^ 7 *
      (-35 * p2 ^ 2 * p3 + 70 * p3 * p4 + 84 * p2 * p5 - 120 * p7) ∧
    P.coeff 0 = (1 / 5760 : ℂ) * α ^ 8 *
      (15 * p2 ^ 4 - 160 * p2 * p3 ^ 2 - 180 * p2 ^ 2 * p4 + 180 * p4 ^ 2 +
        384 * p3 * p5 + 480 * p2 * p6 - 720 * p8) := by
  intro P p2 p3 p4 p5 p6 p7 p8
  set e1_1 := x0
  set e1_2 := e1_1 + x1; set e2_2 := e1_1 * x1
  set e1_3 := e1_2 + x2; set e2_3 := e2_2 + e1_2 * x2; set e3_3 := e2_2 * x2
  set e1_4 := e1_3 + x3; set e2_4 := e2_3 + e1_3 * x3; set e3_4 := e3_3 + e2_3 * x3
  set e4_4 := e3_3 * x3
  set e1_5 := e1_4 + x4; set e2_5 := e2_4 + e1_4 * x4; set e3_5 := e3_4 + e2_4 * x4
  set e4_5 := e4_4 + e3_4 * x4; set e5_5 := e4_4 * x4
  set e1_6 := e1_5 + x5; set e2_6 := e2_5 + e1_5 * x5; set e3_6 := e3_5 + e2_5 * x5
  set e4_6 := e4_5 + e3_5 * x5; set e5_6 := e5_5 + e4_5 * x5; set e6_6 := e5_5 * x5
  set e1_7 := e1_6 + x6; set e2_7 := e2_6 + e1_6 * x6; set e3_7 := e3_6 + e2_6 * x6
  set e4_7 := e4_6 + e3_6 * x6; set e5_7 := e5_6 + e4_6 * x6; set e6_7 := e6_6 + e5_6 * x6
  set e7_7 := e6_6 * x6
  set e1 := e1_7 + x7; set e2 := e2_7 + e1_7 * x7; set e3 := e3_7 + e2_7 * x7
  set e4 := e4_7 + e3_7 * x7; set e5 := e5_7 + e4_7 * x7; set e6 := e6_7 + e5_7 * x7
  set e7 := e7_7 + e6_7 * x7; set e8 := e7_7 * x7
  set p1_1 := x0; set p2_1 := x0 ^ 2; set p3_1 := x0 ^ 3; set p4_1 := x0 ^ 4
  set p5_1 := x0 ^ 5; set p6_1 := x0 ^ 6; set p7_1 := x0 ^ 7; set p8_1 := x0 ^ 8
  set p1_2 := p1_1 + x1; set p2_2 := p2_1 + x1 ^ 2; set p3_2 := p3_1 + x1 ^ 3
  set p4_2 := p4_1 + x1 ^ 4; set p5_2 := p5_1 + x1 ^ 5; set p6_2 := p6_1 + x1 ^ 6
  set p7_2 := p7_1 + x1 ^ 7; set p8_2 := p8_1 + x1 ^ 8
  set p1_3 := p1_2 + x2; set p2_3 := p2_2 + x2 ^ 2; set p3_3 := p3_2 + x2 ^ 3
  set p4_3 := p4_2 + x2 ^ 4; set p5_3 := p5_2 + x2 ^ 5; set p6_3 := p6_2 + x2 ^ 6
  set p7_3 := p7_2 + x2 ^ 7; set p8_3 := p8_2 + x2 ^ 8
  set p1_4 := p1_3 + x3; set p2_4 := p2_3 + x3 ^ 2; set p3_4 := p3_3 + x3 ^ 3
  set p4_4 := p4_3 + x3 ^ 4; set p5_4 := p5_3 + x3 ^ 5; set p6_4 := p6_3 + x3 ^ 6
  set p7_4 := p7_3 + x3 ^ 7; set p8_4 := p8_3 + x3 ^ 8
  set p1_5 := p1_4 + x4; set p2_5 := p2_4 + x4 ^ 2; set p3_5 := p3_4 + x4 ^ 3
  set p4_5 := p4_4 + x4 ^ 4; set p5_5 := p5_4 + x4 ^ 5; set p6_5 := p6_4 + x4 ^ 6
  set p7_5 := p7_4 + x4 ^ 7; set p8_5 := p8_4 + x4 ^ 8
  set p1_6 := p1_5 + x5; set p2_6 := p2_5 + x5 ^ 2; set p3_6 := p3_5 + x5 ^ 3
  set p4_6 := p4_5 + x5 ^ 4; set p5_6 := p5_5 + x5 ^ 5; set p6_6 := p6_5 + x5 ^ 6
  set p7_6 := p7_5 + x5 ^ 7; set p8_6 := p8_5 + x5 ^ 8
  set p1_7 := p1_6 + x6; set p2_7 := p2_6 + x6 ^ 2; set p3_7 := p3_6 + x6 ^ 3
  set p4_7 := p4_6 + x6 ^ 4; set p5_7 := p5_6 + x6 ^ 5; set p6_7 := p6_6 + x6 ^ 6
  set p7_7 := p7_6 + x6 ^ 7; set p8_7 := p8_6 + x6 ^ 8
  have hn1 : newton_inv e1_1 0 0 0 0 0 0 0 p1_1 p2_1 p3_1 p4_1 p5_1 p6_1 p7_1 p8_1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [e1_1, p1_1]
    all_goals dsimp only [e1_1, p1_1, p2_1, p3_1, p4_1, p5_1, p6_1, p7_1, p8_1]; ring
  have hn2 : newton_inv e1_2 e2_2 0 0 0 0 0 0 p1_2 p2_2 p3_2 p4_2 p5_2 p6_2 p7_2 p8_2 := by
    convert newton_step e1_1 0 0 0 0 0 0 0 p1_1 p2_1 p3_1 p4_1 p5_1 p6_1 p7_1 p8_1 x1 hn1
      using 2 <;> ring
  have hn3 : newton_inv e1_3 e2_3 e3_3 0 0 0 0 0 p1_3 p2_3 p3_3 p4_3 p5_3 p6_3 p7_3 p8_3 := by
    convert newton_step e1_2 e2_2 0 0 0 0 0 0 p1_2 p2_2 p3_2 p4_2 p5_2 p6_2 p7_2 p8_2 x2 hn2
      using 2 <;> ring
  have hn4 : newton_inv e1_4 e2_4 e3_4 e4_4 0 0 0 0 p1_4 p2_4 p3_4 p4_4 p5_4 p6_4 p7_4 p8_4 := by
    convert newton_step e1_3 e2_3 e3_3 0 0 0 0 0 p1_3 p2_3 p3_3 p4_3 p5_3 p6_3 p7_3 p8_3 x3 hn3
      using 2 <;> ring
  have hn5 : newton_inv e1_5 e2_5 e3_5 e4_5 e5_5 0 0 0 p1_5 p2_5 p3_5 p4_5 p5_5 p6_5 p7_5 p8_5 := by
    convert newton_step e1_4 e2_4 e3_4 e4_4 0 0 0 0 p1_4 p2_4 p3_4 p4_4 p5_4 p6_4 p7_4 p8_4 x4 hn4
      using 2 <;> ring
  have hn6 : newton_inv e1_6 e2_6 e3_6 e4_6 e5_6 e6_6 0 0
      p1_6 p2_6 p3_6 p4_6 p5_6 p6_6 p7_6 p8_6 := by
    convert newton_step e1_5 e2_5 e3_5 e4_5 e5_5 0 0 0
      p1_5 p2_5 p3_5 p4_5 p5_5 p6_5 p7_5 p8_5 x5 hn5 using 2 <;> ring
  have hn7 : newton_inv e1_7 e2_7 e3_7 e4_7 e5_7 e6_7 e7_7 0
      p1_7 p2_7 p3_7 p4_7 p5_7 p6_7 p7_7 p8_7 := by
    convert newton_step e1_6 e2_6 e3_6 e4_6 e5_6 e6_6 0 0
      p1_6 p2_6 p3_6 p4_6 p5_6 p6_6 p7_6 p8_6 x6 hn6 using 2 <;> ring
  obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8⟩ :
      newton_inv e1 e2 e3 e4 e5 e6 e7 e8 (p1_7 + x7) (p2_7 + x7 ^ 2) (p3_7 + x7 ^ 3)
        (p4_7 + x7 ^ 4) (p5_7 + x7 ^ 5) (p6_7 + x7 ^ 6) (p7_7 + x7 ^ 7) (p8_7 + x7 ^ 8) := by
    convert newton_step e1_7 e2_7 e3_7 e4_7 e5_7 e6_7 e7_7 0
      p1_7 p2_7 p3_7 p4_7 p5_7 p6_7 p7_7 p8_7 x7 hn7 using 2; ring
  have hp1 : p1_7 + x7 = 0 := by
    dsimp only [p1_7, p1_6, p1_5, p1_4, p1_3, p1_2, p1_1]; linear_combination hsum
  have hp2' : p2_7 + x7 ^ 2 = p2 := by
    dsimp only [p2_7, p2_6, p2_5, p2_4, p2_3, p2_2, p2_1, p2]
  have hp3' : p3_7 + x7 ^ 3 = p3 := by
    dsimp only [p3_7, p3_6, p3_5, p3_4, p3_3, p3_2, p3_1, p3]
  have hp4' : p4_7 + x7 ^ 4 = p4 := by
    dsimp only [p4_7, p4_6, p4_5, p4_4, p4_3, p4_2, p4_1, p4]
  have hp5' : p5_7 + x7 ^ 5 = p5 := by
    dsimp only [p5_7, p5_6, p5_5, p5_4, p5_3, p5_2, p5_1, p5]
  have hp6' : p6_7 + x7 ^ 6 = p6 := by
    dsimp only [p6_7, p6_6, p6_5, p6_4, p6_3, p6_2, p6_1, p6]
  have hp7' : p7_7 + x7 ^ 7 = p7 := by
    dsimp only [p7_7, p7_6, p7_5, p7_4, p7_3, p7_2, p7_1, p7]
  have hp8' : p8_7 + x7 ^ 8 = p8 := by
    dsimp only [p8_7, p8_6, p8_5, p8_4, p8_3, p8_2, p8_1, p8]
  simp only [hp1, hp2', hp3', hp4', hp5', hp6', hp7', hp8'] at he1 he2 he3 he4 he5 he6 he7 he8
  rw [he1] at he2 he3 he4 he5 he6 he7 he8
  change e1 = 0 at he1
  change 2 * e2 = 0 * 0 - p2 at he2
  change 3 * e3 = e2 * 0 - 0 * p2 + p3 at he3
  change 4 * e4 = e3 * 0 - e2 * p2 + 0 * p3 - p4 at he4
  change 5 * e5 = e4 * 0 - e3 * p2 + e2 * p3 - 0 * p4 + p5 at he5
  change 6 * e6 = e5 * 0 - e4 * p2 + e3 * p3 - e2 * p4 + 0 * p5 - p6 at he6
  change 7 * e7 = e6 * 0 - e5 * p2 + e4 * p3 - e3 * p4 + e2 * p5 - 0 * p6 + p7 at he7
  change 8 * e8 = e7 * 0 - e6 * p2 + e5 * p3 - e4 * p4 + e3 * p5 - e2 * p6 + 0 * p7 - p8 at he8
  have hPQ : P = Polynomial.X ^ 8 + Polynomial.C (-α * e1) * Polynomial.X ^ 7 +
      Polynomial.C (α ^ 2 * e2) * Polynomial.X ^ 6 + Polynomial.C (-α ^ 3 * e3) * Polynomial.X ^ 5 +
      Polynomial.C (α ^ 4 * e4) * Polynomial.X ^ 4 + Polynomial.C (-α ^ 5 * e5) * Polynomial.X ^ 3 +
      Polynomial.C (α ^ 6 * e6) * Polynomial.X ^ 2 + Polynomial.C (-α ^ 7 * e7) * Polynomial.X +
      Polynomial.C (α ^ 8 * e8) := by
    apply Polynomial.funext
    intro z
    have vs0 := vieta_step 0 0 0 0 0 0 0 α x0 z
    have vs1 := vieta_step e1_1 0 0 0 0 0 0 α x1 z
    have vs2 := vieta_step e1_2 e2_2 0 0 0 0 0 α x2 z
    have vs3 := vieta_step e1_3 e2_3 e3_3 0 0 0 0 α x3 z
    have vs4 := vieta_step e1_4 e2_4 e3_4 e4_4 0 0 0 α x4 z
    have vs5 := vieta_step e1_5 e2_5 e3_5 e4_5 e5_5 0 0 α x5 z
    have vs6 := vieta_step e1_6 e2_6 e3_6 e4_6 e5_6 e6_6 0 α x6 z
    have vs7 := vieta_step e1_7 e2_7 e3_7 e4_7 e5_7 e6_7 e7_7 α x7 z
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination
      (z - α * x1) * (z - α * x2) * (z - α * x3) * (z - α * x4) *
        (z - α * x5) * (z - α * x6) * (z - α * x7) * vs0 +
      z * (z - α * x2) * (z - α * x3) * (z - α * x4) * (z - α * x5) *
        (z - α * x6) * (z - α * x7) * vs1 +
      z ^ 2 * (z - α * x3) * (z - α * x4) * (z - α * x5) * (z - α * x6) * (z - α * x7) * vs2 +
      z ^ 3 * (z - α * x4) * (z - α * x5) * (z - α * x6) * (z - α * x7) * vs3 +
      z ^ 4 * (z - α * x5) * (z - α * x6) * (z - α * x7) * vs4 +
      z ^ 5 * (z - α * x6) * (z - α * x7) * vs5 +
      z ^ 6 * (z - α * x7) * vs6 +
      z ^ 7 * vs7
  clear_value e1 e2 e3 e4 e5 e6 e7 e8 p2 p3 p4 p5 p6 p7 p8
  obtain ⟨hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, hq0⟩ :=
    octic_coeff_eq (-α * e1) (α ^ 2 * e2) (-α ^ 3 * e3) (α ^ 4 * e4)
      (-α ^ 5 * e5) (α ^ 6 * e6) (-α ^ 7 * e7) (α ^ 8 * e8)
  rw [hPQ]
  refine ⟨hq8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq7]; linear_combination -α * he1
  · rw [hq6]; linear_combination (1 / 2 : ℂ) * α ^ 2 * he2
  · rw [hq5]; linear_combination -(1 / 3 : ℂ) * α ^ 3 * he3
  · rw [hq4]; linear_combination (1 / 4 : ℂ) * α ^ 4 * (he4 - (1 / 2 : ℂ) * p2 * he2)
  · rw [hq3]; linear_combination
      -(1 / 5 : ℂ) * α ^ 5 * (he5 - (1 / 3 : ℂ) * p2 * he3 + (1 / 2 : ℂ) * p3 * he2)
  · rw [hq2]; linear_combination
      (1 / 6 : ℂ) * α ^ 6 * (he6 - (1 / 4 : ℂ) * p2 * (he4 - (1 / 2 : ℂ) * p2 * he2) +
        (1 / 3 : ℂ) * p3 * he3 - (1 / 2 : ℂ) * p4 * he2)
  · rw [hq1]; linear_combination
      -(1 / 7 : ℂ) * α ^ 7 *
        (he7 - (1 / 5 : ℂ) * p2 * (he5 - (1 / 3 : ℂ) * p2 * he3 + (1 / 2 : ℂ) * p3 * he2) +
          (1 / 4 : ℂ) * p3 * (he4 - (1 / 2 : ℂ) * p2 * he2) -
          (1 / 3 : ℂ) * p4 * he3 + (1 / 2 : ℂ) * p5 * he2)
  · rw [hq0]; linear_combination
      (1 / 8 : ℂ) * α ^ 8 *
        (he8 - (1 / 6 : ℂ) * p2 *
            (he6 - (1 / 4 : ℂ) * p2 * (he4 - (1 / 2 : ℂ) * p2 * he2) +
              (1 / 3 : ℂ) * p3 * he3 - (1 / 2 : ℂ) * p4 * he2) +
          (1 / 5 : ℂ) * p3 * (he5 - (1 / 3 : ℂ) * p2 * he3 + (1 / 2 : ℂ) * p3 * he2) -
          (1 / 4 : ℂ) * p4 * (he4 - (1 / 2 : ℂ) * p2 * he2) +
          (1 / 3 : ℂ) * p5 * he3 - (1 / 2 : ℂ) * p6 * he2)

/-- The resolvent octic $R_v(s) = \prod_{k=0}^7 (s - \sigma_k(v))$ coincides identically with
$R_{K(v)}(s)$ whenever $\Phi_2(v) \ne 0$, $\Phi_3(v) \ne 0$, and $\Phi_5(v) \ne 0$. -/
theorem resolventPolyV_eq_resolventPolyK (v : Fin 7 → ℂ)
    (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0) (h5 : phiInv 5 v ≠ 0) :
    resolventPolyV v = resolventPolyK (quotientParams v) := by
  set x : Fin 8 → ℂ := matrixH.conjTranspose.mulVec v
  set α : ℂ := -8 * phiInv 2 v / phiInv 3 v
  have hsum : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 = 0 := by
    have h := (mem_traceZeroHyperplane8_iff x).mp (fromHyperplaneCoord v).2
    rwa [Fin.sum_univ_eight] at h
  have hP : resolventPolyV v =
      (Polynomial.X - Polynomial.C (α * x 0)) * (Polynomial.X - Polynomial.C (α * x 1)) *
      (Polynomial.X - Polynomial.C (α * x 2)) * (Polynomial.X - Polynomial.C (α * x 3)) *
      (Polynomial.X - Polynomial.C (α * x 4)) * (Polynomial.X - Polynomial.C (α * x 5)) *
      (Polynomial.X - Polynomial.C (α * x 6)) * (Polynomial.X - Polynomial.C (α * x 7)) := by
    simp only [resolventPolyV, Fin.prod_univ_eight, resolventRoot_eq]
    ring
  have hp2 : phiInv 2 v = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
      x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 := by
    simp [phiInv_apply, powerSum8_apply, Fin.sum_univ_eight, x]
  have hp3 : phiInv 3 v = x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + x 3 ^ 3 +
      x 4 ^ 3 + x 5 ^ 3 + x 6 ^ 3 + x 7 ^ 3 := by
    simp [phiInv_apply, powerSum8_apply, Fin.sum_univ_eight, x]
  have hp4 : phiInv 4 v = x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4 +
      x 4 ^ 4 + x 5 ^ 4 + x 6 ^ 4 + x 7 ^ 4 := by
    simp [phiInv_apply, powerSum8_apply, Fin.sum_univ_eight, x]
  have hp5 : phiInv 5 v = x 0 ^ 5 + x 1 ^ 5 + x 2 ^ 5 + x 3 ^ 5 +
      x 4 ^ 5 + x 5 ^ 5 + x 6 ^ 5 + x 7 ^ 5 := by
    simp [phiInv_apply, powerSum8_apply, Fin.sum_univ_eight, x]
  have hp6 : phiInv 6 v = x 0 ^ 6 + x 1 ^ 6 + x 2 ^ 6 + x 3 ^ 6 +
      x 4 ^ 6 + x 5 ^ 6 + x 6 ^ 6 + x 7 ^ 6 := by
    simp [phiInv_apply, powerSum8_apply, Fin.sum_univ_eight, x]
  have hp7 : phiInv 7 v = x 0 ^ 7 + x 1 ^ 7 + x 2 ^ 7 + x 3 ^ 7 +
      x 4 ^ 7 + x 5 ^ 7 + x 6 ^ 7 + x 7 ^ 7 := by
    simp [phiInv_apply, powerSum8_apply, Fin.sum_univ_eight, x]
  have hp8 : phiInv 8 v = x 0 ^ 8 + x 1 ^ 8 + x 2 ^ 8 + x 3 ^ 8 +
      x 4 ^ 8 + x 5 ^ 8 + x 6 ^ 8 + x 7 ^ 8 := by
    simp [phiInv_apply, powerSum8_apply, Fin.sum_univ_eight, x]
  obtain ⟨hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0⟩ :=
    poly_eight_coeff_eq (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) α hsum
  simp only [← hp2, ← hp3, ← hp4, ← hp5, ← hp6, ← hp7, ← hp8] at hc6 hc5 hc4 hc3 hc2 hc1 hc0
  have hK0 : (resolventPolyK (quotientParams v)).coeff 8 = resolventCoeffK 0 (quotientParams v) :=
    resolventPolyK_coeff 0 (quotientParams v)
  have hK1 : (resolventPolyK (quotientParams v)).coeff 7 = resolventCoeffK 1 (quotientParams v) :=
    resolventPolyK_coeff 1 (quotientParams v)
  have hK2 : (resolventPolyK (quotientParams v)).coeff 6 = resolventCoeffK 2 (quotientParams v) :=
    resolventPolyK_coeff 2 (quotientParams v)
  have hK3 : (resolventPolyK (quotientParams v)).coeff 5 = resolventCoeffK 3 (quotientParams v) :=
    resolventPolyK_coeff 3 (quotientParams v)
  have hK4 : (resolventPolyK (quotientParams v)).coeff 4 = resolventCoeffK 4 (quotientParams v) :=
    resolventPolyK_coeff 4 (quotientParams v)
  have hK5 : (resolventPolyK (quotientParams v)).coeff 3 = resolventCoeffK 5 (quotientParams v) :=
    resolventPolyK_coeff 5 (quotientParams v)
  have hK6 : (resolventPolyK (quotientParams v)).coeff 2 = resolventCoeffK 6 (quotientParams v) :=
    resolventPolyK_coeff 6 (quotientParams v)
  have hK7 : (resolventPolyK (quotientParams v)).coeff 1 = resolventCoeffK 7 (quotientParams v) :=
    resolventPolyK_coeff 7 (quotientParams v)
  have hK8 : (resolventPolyK (quotientParams v)).coeff 0 = resolventCoeffK 8 (quotientParams v) :=
    resolventPolyK_coeff 8 (quotientParams v)
  ext m
  rcases Nat.lt_or_ge m 9 with hm | hm
  · interval_cases m
    · rw [hP, hc0, hK8]
      simp [-phiInv_apply, resolventCoeffK, quotientParams, α]
      field_simp [h2, h3]
      ring
    · rw [hP, hc1, hK7]
      simp [-phiInv_apply, resolventCoeffK, quotientParams, α]
      field_simp [h2, h3, h5]
      ring
    · rw [hP, hc2, hK6]
      simp [-phiInv_apply, resolventCoeffK, quotientParams, α]
      field_simp [h2, h3]
      ring
    · rw [hP, hc3, hK5]
      simp [-phiInv_apply, resolventCoeffK, quotientParams, α]
      field_simp [h2, h3]
      ring
    · rw [hP, hc4, hK4]
      simp [-phiInv_apply, resolventCoeffK, quotientParams, α]
      field_simp [h2, h3]
      ring
    · rw [hP, hc5, hK3]
      simp [-phiInv_apply, resolventCoeffK, quotientParams, α]
      field_simp [h2, h3]
      ring
    · rw [hP, hc6, hK2]
      simp [-phiInv_apply, resolventCoeffK, quotientParams, α]
      field_simp [h2, h3]
      ring
    · rw [hP, hc7, hK1]
      simp [resolventCoeffK]
    · rw [hP, hc8, hK0]
      simp [resolventCoeffK]
  · have hdegP : (resolventPolyV v).coeff m = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hm)
      dsimp only [resolventPolyV]
      calc
        (∏ k : Fin 8, (Polynomial.X - Polynomial.C (resolventRoot k v))).natDegree
            ≤ ∑ k : Fin 8, (Polynomial.X - Polynomial.C (resolventRoot k v)).natDegree :=
          Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _k : Fin 8, (1 : ℕ) :=
          Finset.sum_le_sum
            (f := fun k : Fin 8 ↦ (Polynomial.X - Polynomial.C (resolventRoot k v)).natDegree)
            fun k _ ↦ by simp
        _ = 8 := by simp
    have hdegK : (resolventPolyK (quotientParams v)).coeff m = 0 := by
      simp only [resolventPolyK, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hm0 : m ≠ 0 := by omega
      have hm1 : m ≠ 1 := by omega
      have hm2 : m ≠ 2 := by omega
      have hm3 : m ≠ 3 := by omega
      have hm4 : m ≠ 4 := by omega
      have hm5 : m ≠ 5 := by omega
      have hm6 : m ≠ 6 := by omega
      have hm7 : m ≠ 7 := by omega
      have hm8 : m ≠ 8 := by omega
      simp [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8]
    rw [hdegP, hdegK]

/-- Counterexample at $x = (-7, 1, 1, 1, 1, 1, 1, 1) \in \mathcal{H}_x$, $v = H x$, showing that
all five printed formulas for $C_3, C_4, C_6, C_7, C_8$ in `solve.tex:90, 92, 96, 98, 100` disagree
with the corresponding coefficients of $R_v(s)$. -/
theorem erratum_solve_resolventCoeffK :
    let x0 : traceZeroHyperplane8 :=
      ⟨![-7, 1, 1, 1, 1, 1, 1, 1], by
        rw [mem_traceZeroHyperplane8_iff]
        simp [Fin.sum_univ_eight]
        norm_num⟩
    let v : Fin 7 → ℂ := toHyperplaneCoord x0
    let K : Fin 6 → ℂ := quotientParams v
    (resolventPolyV v).coeff 5 ≠ 512 / (3 * K 0 ^ 2) ∧
    (resolventPolyV v).coeff 4 ≠ 512 * (1 - 2 * K 1) / (8 * K 0 ^ 2) ∧
    (resolventPolyV v).coeff 2 ≠ -16384 * (-3 + 8 * K 0 + 18 * K 1 - 24 * K 3) / (9 * K 0 ^ 3) ∧
    (resolventPolyV v).coeff 1 ≠
      262144 * (35 - 70 * K 1 - 84 * K 2 - 120 * K 2 * K 4) / (105 * K 0 ^ 3) ∧
    (resolventPolyV v).coeff 0 ≠
      131072 * (15 - 160 * K 0 + 180 * K 1 + 180 * K 1 ^ 2 +
        384 * K 0 * K 2 + 480 * K 3 - 720 * K 5) / (45 * K 0 ^ 4) := by
  intro x0 v K
  have hp2 : phiInv 2 v = 56 := by
    rw [phiInv_toHyperplaneCoord]; simp [powerSum8_apply, Fin.sum_univ_eight, x0]; norm_num
  have hp3 : phiInv 3 v = -336 := by
    rw [phiInv_toHyperplaneCoord]; simp [powerSum8_apply, Fin.sum_univ_eight, x0]; norm_num
  have hp4 : phiInv 4 v = 2408 := by
    rw [phiInv_toHyperplaneCoord]; simp [powerSum8_apply, Fin.sum_univ_eight, x0]; norm_num
  have hp5 : phiInv 5 v = -16800 := by
    rw [phiInv_toHyperplaneCoord]; simp [powerSum8_apply, Fin.sum_univ_eight, x0]; norm_num
  have hp6 : phiInv 6 v = 117656 := by
    rw [phiInv_toHyperplaneCoord]; simp [powerSum8_apply, Fin.sum_univ_eight, x0]; norm_num
  have hp7 : phiInv 7 v = -823536 := by
    rw [phiInv_toHyperplaneCoord]; simp [powerSum8_apply, Fin.sum_univ_eight, x0]; norm_num
  have hp8 : phiInv 8 v = 5764808 := by
    rw [phiInv_toHyperplaneCoord]; simp [powerSum8_apply, Fin.sum_univ_eight, x0]; norm_num
  have h2 : phiInv 2 v ≠ 0 := by rw [hp2]; norm_num
  have h3 : phiInv 3 v ≠ 0 := by rw [hp3]; norm_num
  have h5 : phiInv 5 v ≠ 0 := by rw [hp5]; norm_num
  have hRv := resolventPolyV_eq_resolventPolyK v h2 h3 h5
  have hk0 : K 0 = 112896 / 175616 := by
    dsimp only [K, quotientParams, paramK1]; rw [hp2, hp3]; norm_num
  have hk1 : K 1 = 2408 / 3136 := by
    dsimp only [K, quotientParams, paramK2]; rw [hp2, hp4]; norm_num
  have hk2 : K 2 = 16800 / 18816 := by
    dsimp only [K, quotientParams, paramK3]; rw [hp2, hp3, hp5]; norm_num
  have hk3 : K 3 = 117656 / 175616 := by
    dsimp only [K, quotientParams, paramK4]; rw [hp2, hp6]; norm_num
  have hk4 : K 4 = 823536 / 940800 := by
    dsimp only [K, quotientParams, paramK5]; rw [hp2, hp5, hp7]; norm_num
  have hk5 : K 5 = 5764808 / 9834496 := by
    dsimp only [K, quotientParams, paramK6]; rw [hp2, hp8]; norm_num
  have hc3 := resolventPolyK_coeff ⟨3, by decide⟩ K
  have hc4 := resolventPolyK_coeff ⟨4, by decide⟩ K
  have hc6 := resolventPolyK_coeff ⟨6, by decide⟩ K
  have hc7 := resolventPolyK_coeff ⟨7, by decide⟩ K
  have hc8 := resolventPolyK_coeff ⟨8, by decide⟩ K
  dsimp only at hc3 hc4 hc6 hc7 hc8
  rw [hRv]
  change (resolventPolyK K).coeff 5 ≠ _ ∧ (resolventPolyK K).coeff 4 ≠ _ ∧
    (resolventPolyK K).coeff 2 ≠ _ ∧ (resolventPolyK K).coeff 1 ≠ _ ∧
    (resolventPolyK K).coeff 0 ≠ _
  rw [hc3, hc4, hc6, hc7, hc8]
  simp only [resolventCoeffK, hk0, hk1, hk2, hk3, hk4, hk5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Section 4.3: Tschirnhaus reduction, inversion, and root ascent -/

/-- The general monic octic polynomial
$p(x) = x^8 + a_1 x^7 + a_2 x^6 + a_3 x^5 + a_4 x^4 + a_5 x^3 + a_6 x^2 + a_7 x + a_8$. -/
noncomputable def generalOctic (a : Fin 8 → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ 8 + ∑ i : Fin 8, Polynomial.C (a i) * Polynomial.X ^ (7 - i.1)

/-- The depressed octic coefficients $(b_2, b_3, b_4, b_5, b_6, b_7, b_8)$ obtained from
$x \mapsto y - a_1 / 8$, with corrected constant term $b_8$. -/
noncomputable def depressedOcticCoeffs (a : Fin 8 → ℂ) : Fin 7 → ℂ :=
  ![(-7 * a 0 ^ 2 + 16 * a 1) / 16,
    (7 * a 0 ^ 3 - 24 * a 0 * a 1 + 32 * a 2) / 32,
    (-105 * a 0 ^ 4 + 480 * a 0 ^ 2 * a 1 - 1280 * a 0 * a 2 + 2048 * a 3) / 2048,
    (7 * a 0 ^ 5 - 40 * a 0 ^ 3 * a 1 + 160 * a 0 ^ 2 * a 2 - 512 * a 0 * a 3 + 1024 * a 4) / 1024,
    (-35 * a 0 ^ 6 + 240 * a 0 ^ 4 * a 1 - 1280 * a 0 ^ 3 * a 2 + 6144 * a 0 ^ 2 * a 3 -
      24576 * a 0 * a 4 + 65536 * a 5) / 65536,
    (3 * a 0 ^ 7 - 24 * a 0 ^ 5 * a 1 + 160 * a 0 ^ 4 * a 2 - 1024 * a 0 ^ 3 * a 3 +
      6144 * a 0 ^ 2 * a 4 - 32768 * a 0 * a 5 + 131072 * a 6) / 131072,
    (-7 * a 0 ^ 8 + 64 * a 0 ^ 6 * a 1 - 512 * a 0 ^ 5 * a 2 + 4096 * a 0 ^ 4 * a 3 -
      32768 * a 0 ^ 3 * a 4 + 262144 * a 0 ^ 2 * a 5 - 2097152 * a 0 * a 6 +
      16777216 * a 7) / 16777216]

/-- The standard $7$-parameter depressed octic
$q(y) = y^8 + b_2 y^6 + b_3 y^5 + b_4 y^4 + b_5 y^3 + b_6 y^2 + b_7 y + b_8$. -/
noncomputable def depressedOctic (b : Fin 7 → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ 8 + ∑ i : Fin 7, Polynomial.C (b i) * Polynomial.X ^ (6 - i.1)

/-- The linear Tschirnhaus shift $x \mapsto y - a_1 / 8$ carries $p(x)$ to $q(y)$ identically. -/
theorem generalOctic_comp_shift (a : Fin 8 → ℂ) :
    (generalOctic a).comp (Polynomial.X - Polynomial.C (a 0 / 8)) =
      depressedOctic (depressedOcticCoeffs a) := by
  apply Polynomial.funext
  intro z
  simp [generalOctic, depressedOctic, depressedOcticCoeffs, Fin.sum_univ_eight,
    Fin.sum_univ_seven]
  ring

/-- Counterexample at $p(x) = x^8 + 1$ ($a_1 = \dots = a_7 = 0, a_8 = 1$) showing that the
printed formula for $b_8$ in `solve.tex:146-150` gives $-7$ instead of the true constant term
$b_8 = 1$. -/
theorem erratum_solve_b8 :
    let a : Fin 8 → ℂ := ![0, 0, 0, 0, 0, 0, 0, 1]
    ((generalOctic a).comp (Polynomial.X - Polynomial.C (a 0 / 8))).coeff 0 ≠
      (-7 / 16777216 : ℂ) * (a 0 ^ 8 + 64 * a 0 ^ 6 * a 1 - 512 * a 0 ^ 5 * a 2 +
        4096 * a 0 ^ 4 * a 3 - 32768 * a 0 ^ 3 * a 4 + 262144 * a 0 ^ 2 * a 5 -
        2097152 * a 0 * a 6 + 16777216 * a 7) := by
  intro a
  rw [generalOctic_comp_shift]
  simp [depressedOctic, depressedOcticCoeffs, a, Fin.sum_univ_seven]
  norm_num

/-- The scaled $\mathcal{S}_8$ resolvent
$\Sigma_{K, \lambda}(y) = \sum_{n=0}^8 \lambda^n C_n(K) y^{8-n}$. -/
noncomputable def sigmaResolvent (K : Fin 6 → ℂ) (lam : ℂ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range 9, Polynomial.C (lam ^ n * resolventCoeffK n K) * Polynomial.X ^ (8 - n)

/-- Relation $\Sigma_{K, \lambda}(y) = \lambda^8 R_K(y / \lambda)$ for $\lambda \ne 0$. -/
theorem sigmaResolvent_eval_eq (K : Fin 6 → ℂ) (lam y : ℂ) (hlam : lam ≠ 0) :
    (sigmaResolvent K lam).eval y = lam ^ 8 * (resolventPolyK K).eval (y / lam) := by
  simp only [sigmaResolvent, resolventPolyK, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Nat.reduceSub, pow_zero, pow_one]
  field_simp [hlam]

/-- Inverse quotient parameters $(K_1(b), \dots, K_6(b))$ solving $b_n = \lambda^n C_n(K)$ for
$b = (b_2, \dots, b_8)$. -/
noncomputable def invertOcticParamsK (b : Fin 7 → ℂ) : Fin 6 → ℂ :=
  ![-9 * b 1 ^ 2 / (8 * b 0 ^ 3),
    (b 0 ^ 2 - 2 * b 2) / (2 * b 0 ^ 2),
    5 * (b 0 * b 1 - b 3) / (6 * b 0 * b 1),
    (2 * b 0 ^ 3 - 3 * b 1 ^ 2 - 6 * b 0 * b 2 + 6 * b 4) / (8 * b 0 ^ 3),
    7 * (b 0 ^ 2 * b 1 - b 1 * b 2 - b 0 * b 3 + b 5) / (10 * b 0 * (b 0 * b 1 - b 3)),
    (b 0 ^ 4 - 4 * b 0 * b 1 ^ 2 - 4 * b 0 ^ 2 * b 2 + 2 * b 2 ^ 2 +
      4 * b 1 * b 3 + 4 * b 0 * b 4 - 4 * b 6) / (8 * b 0 ^ 4)]

/-- Inverse scaling parameter $\lambda(b) = -3 b_3 / (16 b_2)$. -/
noncomputable def invertOcticLambda (b : Fin 7 → ℂ) : ℂ :=
  -3 * b 1 / (16 * b 0)

/-- On the non-degeneracy locus $b_2 \ne 0$, $b_3 \ne 0$, $b_2 b_3 - b_5 \ne 0$, the inverted
resolvent $\Sigma_{K(b), \lambda(b)}(y)$ coincides identically with the depressed octic $q(y)$. -/
theorem sigmaResolvent_invertOctic_eq (b : Fin 7 → ℂ)
    (hb2 : b 0 ≠ 0) (hb3 : b 1 ≠ 0) (hb235 : b 0 * b 1 - b 3 ≠ 0) :
    sigmaResolvent (invertOcticParamsK b) (invertOcticLambda b) = depressedOctic b := by
  have hb235' : b 1 * b 0 - b 3 ≠ 0 := by rwa [mul_comm]
  simp only [sigmaResolvent, depressedOctic, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Fin.sum_univ_seven]
  have hc0 : invertOcticLambda b ^ 0 * resolventCoeffK 0 (invertOcticParamsK b) = 1 := by
    simp [resolventCoeffK]
  have hc1 : invertOcticLambda b ^ 1 * resolventCoeffK 1 (invertOcticParamsK b) = 0 := by
    simp [resolventCoeffK]
  have hc2 : invertOcticLambda b ^ 2 * resolventCoeffK 2 (invertOcticParamsK b) = b 0 := by
    change (-3 * b 1 / (16 * b 0)) ^ 2 * (-32 / (-9 * b 1 ^ 2 / (8 * b 0 ^ 3))) = b 0
    field_simp [hb2, hb3]; ring
  have hc3 : invertOcticLambda b ^ 3 * resolventCoeffK 3 (invertOcticParamsK b) = b 1 := by
    change (-3 * b 1 / (16 * b 0)) ^ 3 * (512 / (3 * (-9 * b 1 ^ 2 / (8 * b 0 ^ 3)))) = b 1
    field_simp [hb2, hb3]; ring
  have hc4 : invertOcticLambda b ^ 4 * resolventCoeffK 4 (invertOcticParamsK b) = b 2 := by
    change (-3 * b 1 / (16 * b 0)) ^ 4 *
      (512 * (1 - 2 * ((b 0 ^ 2 - 2 * b 2) / (2 * b 0 ^ 2))) /
        (-9 * b 1 ^ 2 / (8 * b 0 ^ 3)) ^ 2) = b 2
    field_simp [hb2, hb3]; ring
  have hc5 : invertOcticLambda b ^ 5 * resolventCoeffK 5 (invertOcticParamsK b) = b 3 := by
    change (-3 * b 1 / (16 * b 0)) ^ 5 *
      (16384 * (-5 + 6 * (5 * (b 0 * b 1 - b 3) / (6 * b 0 * b 1))) /
        (15 * (-9 * b 1 ^ 2 / (8 * b 0 ^ 3)) ^ 2)) = b 3
    field_simp [hb2, hb3]; ring
  have hc6 : invertOcticLambda b ^ 6 * resolventCoeffK 6 (invertOcticParamsK b) = b 4 := by
    change (-3 * b 1 / (16 * b 0)) ^ 6 *
      (16384 * (-3 + 8 * (-9 * b 1 ^ 2 / (8 * b 0 ^ 3)) +
        18 * ((b 0 ^ 2 - 2 * b 2) / (2 * b 0 ^ 2)) -
        24 * ((2 * b 0 ^ 3 - 3 * b 1 ^ 2 - 6 * b 0 * b 2 + 6 * b 4) / (8 * b 0 ^ 3))) /
        (9 * (-9 * b 1 ^ 2 / (8 * b 0 ^ 3)) ^ 3)) = b 4
    field_simp [hb2, hb3]; ring
  have hc7 : invertOcticLambda b ^ 7 * resolventCoeffK 7 (invertOcticParamsK b) = b 5 := by
    change (-3 * b 1 / (16 * b 0)) ^ 7 *
      (262144 * (35 - 70 * ((b 0 ^ 2 - 2 * b 2) / (2 * b 0 ^ 2)) -
        84 * (5 * (b 0 * b 1 - b 3) / (6 * b 0 * b 1)) +
        120 * (5 * (b 0 * b 1 - b 3) / (6 * b 0 * b 1)) *
          (7 * (b 0 ^ 2 * b 1 - b 1 * b 2 - b 0 * b 3 + b 5) /
            (10 * b 0 * (b 0 * b 1 - b 3)))) /
        (105 * (-9 * b 1 ^ 2 / (8 * b 0 ^ 3)) ^ 3)) = b 5
    field_simp [hb2, hb3, hb235, hb235']; ring
  have hc8 : invertOcticLambda b ^ 8 * resolventCoeffK 8 (invertOcticParamsK b) = b 6 := by
    change (-3 * b 1 / (16 * b 0)) ^ 8 *
      (131072 * (15 - 160 * (-9 * b 1 ^ 2 / (8 * b 0 ^ 3)) -
        180 * ((b 0 ^ 2 - 2 * b 2) / (2 * b 0 ^ 2)) +
        180 * ((b 0 ^ 2 - 2 * b 2) / (2 * b 0 ^ 2)) ^ 2 +
        384 * (-9 * b 1 ^ 2 / (8 * b 0 ^ 3)) * (5 * (b 0 * b 1 - b 3) / (6 * b 0 * b 1)) +
        480 * ((2 * b 0 ^ 3 - 3 * b 1 ^ 2 - 6 * b 0 * b 2 + 6 * b 4) / (8 * b 0 ^ 3)) -
        720 * ((b 0 ^ 4 - 4 * b 0 * b 1 ^ 2 - 4 * b 0 ^ 2 * b 2 + 2 * b 2 ^ 2 +
          4 * b 1 * b 3 + 4 * b 0 * b 4 - 4 * b 6) / (8 * b 0 ^ 4))) /
        (45 * (-9 * b 1 ^ 2 / (8 * b 0 ^ 3)) ^ 4)) = b 6
    field_simp [hb2, hb3]; ring
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
  simp only [Nat.reduceSub, pow_zero, pow_one, mul_one, Polynomial.C_1, Polynomial.C_0, one_mul,
    zero_mul, add_zero]
  norm_num
  ring

/-- Expanded first non-degeneracy condition $16 b_2 = -7 a_1^2 + 16 a_2$. -/
theorem depressedOctic_b2_eq (a : Fin 8 → ℂ) :
    16 * depressedOcticCoeffs a 0 = -7 * a 0 ^ 2 + 16 * a 1 := by
  change 16 * ((-7 * a 0 ^ 2 + 16 * a 1) / 16) = -7 * a 0 ^ 2 + 16 * a 1
  ring

/-- Expanded second non-degeneracy condition $32 b_3 = 7 a_1^3 - 24 a_1 a_2 + 32 a_3$. -/
theorem depressedOctic_b3_eq (a : Fin 8 → ℂ) :
    32 * depressedOcticCoeffs a 1 = 7 * a 0 ^ 3 - 24 * a 0 * a 1 + 32 * a 2 := by
  change 32 * ((7 * a 0 ^ 3 - 24 * a 0 * a 1 + 32 * a 2) / 32) =
    7 * a 0 ^ 3 - 24 * a 0 * a 1 + 32 * a 2
  ring

/-- Expanded third non-degeneracy condition
$1024 (b_2 b_3 - b_5) = -105 a_1^5 + 600 a_1^3 a_2 - 768 a_1 a_2^2 - 608 a_1^2 a_3 +
1024 a_2 a_3 + 512 a_1 a_4 - 1024 a_5$. -/
theorem depressedOctic_b235_eq (a : Fin 8 → ℂ) :
    1024 * (depressedOcticCoeffs a 0 * depressedOcticCoeffs a 1 - depressedOcticCoeffs a 3) =
      -105 * a 0 ^ 5 + 600 * a 0 ^ 3 * a 1 - 768 * a 0 * a 1 ^ 2 - 608 * a 0 ^ 2 * a 2 +
        1024 * a 1 * a 2 + 512 * a 0 * a 3 - 1024 * a 4 := by
  change 1024 * (((-7 * a 0 ^ 2 + 16 * a 1) / 16) *
    ((7 * a 0 ^ 3 - 24 * a 0 * a 1 + 32 * a 2) / 32) -
    ((7 * a 0 ^ 5 - 40 * a 0 ^ 3 * a 1 + 160 * a 0 ^ 2 * a 2 - 512 * a 0 * a 3 +
      1024 * a 4) / 1024)) = _
  ring

/-- Root ascent: on the non-degeneracy locus $b_2 \ne 0$, $b_3 \ne 0$, $b_2 b_3 - b_5 \ne 0$,
any root $\sigma$ of $R_{K(b)}(s) = 0$ ascends via $x = \lambda(b) \sigma - a_1 / 8$ to a root of
the general octic $p(x) = 0$. -/
theorem root_ascent (a : Fin 8 → ℂ) (σ : ℂ)
    (hb2 : depressedOcticCoeffs a 0 ≠ 0) (hb3 : depressedOcticCoeffs a 1 ≠ 0)
    (hb235 : depressedOcticCoeffs a 0 * depressedOcticCoeffs a 1 - depressedOcticCoeffs a 3 ≠ 0)
    (hroot : (resolventPolyK (invertOcticParamsK (depressedOcticCoeffs a))).eval σ = 0) :
    (generalOctic a).eval (invertOcticLambda (depressedOcticCoeffs a) * σ - a 0 / 8) = 0 := by
  set b := depressedOcticCoeffs a
  set lam := invertOcticLambda b
  have hlam : lam ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hb3) (mul_ne_zero (by norm_num) hb2)
  have hshift := congr_arg (fun P : Polynomial ℂ ↦ P.eval (lam * σ)) (generalOctic_comp_shift a)
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hshift
  rw [hshift, ← sigmaResolvent_invertOctic_eq b hb2 hb3 hb235,
    sigmaResolvent_eval_eq (invertOcticParamsK b) lam (lam * σ) hlam,
    mul_div_cancel_left₀ σ hlam, hroot, mul_zero]

/-- An already-depressed octic ($a_1 = 0$) satisfies `depressedOcticCoeffs (Fin.cases 0 b) = b`. -/
theorem depressedOcticCoeffs_cases_zero (b : Fin 7 → ℂ) :
    depressedOcticCoeffs (Fin.cases 0 b) = b := by
  ext i
  fin_cases i
  · change (-7 * (0 : ℂ) ^ 2 + 16 * b 0) / 16 = b 0; ring
  · change (7 * (0 : ℂ) ^ 3 - 24 * 0 * b 0 + 32 * b 1) / 32 = b 1; ring
  · change (-105 * (0 : ℂ) ^ 4 + 480 * 0 ^ 2 * b 0 - 1280 * 0 * b 1 + 2048 * b 2) / 2048 =
      b 2
    ring
  · change (7 * (0 : ℂ) ^ 5 - 40 * 0 ^ 3 * b 0 + 160 * 0 ^ 2 * b 1 - 512 * 0 * b 2 +
      1024 * b 3) / 1024 = b 3
    ring
  · change (-35 * (0 : ℂ) ^ 6 + 240 * 0 ^ 4 * b 0 - 1280 * 0 ^ 3 * b 1 + 6144 * 0 ^ 2 * b 2 -
      24576 * 0 * b 3 + 65536 * b 4) / 65536 = b 4
    ring
  · change (3 * (0 : ℂ) ^ 7 - 24 * 0 ^ 5 * b 0 + 160 * 0 ^ 4 * b 1 - 1024 * 0 ^ 3 * b 2 +
      6144 * 0 ^ 2 * b 3 - 32768 * 0 * b 4 + 131072 * b 5) / 131072 = b 5
    ring
  · change (-7 * (0 : ℂ) ^ 8 + 64 * 0 ^ 6 * b 0 - 512 * 0 ^ 5 * b 1 + 4096 * 0 ^ 4 * b 2 -
      32768 * 0 ^ 3 * b 3 + 262144 * 0 ^ 2 * b 4 - 2097152 * 0 * b 5 +
      16777216 * b 6) / 16777216 = b 6
    ring

/-- On $\{K_1 \ne 0, K_3 \ne 0\}$, the resolvent-coefficient tuple $(C_2(K), \dots, C_8(K))$
satisfies the non-degeneracy conditions $b_2 \ne 0$, $b_3 \ne 0$, $b_2 b_3 - b_5 \ne 0$ and is
inverted identically by `invertOcticParamsK`. -/
theorem resolventCoeffK_invertOctic (K : Fin 6 → ℂ) (hK0 : K 0 ≠ 0) (hK2 : K 2 ≠ 0) :
    let b : Fin 7 → ℂ := fun i ↦ resolventCoeffK (i.1 + 2) K
    b 0 ≠ 0 ∧ b 1 ≠ 0 ∧ b 0 * b 1 - b 3 ≠ 0 ∧ invertOcticParamsK b = K := by
  intro b
  have hb0 : b 0 = -32 / K 0 := rfl
  have hb1 : b 1 = 512 / (3 * K 0) := rfl
  have hb2 : b 2 = 512 * (1 - 2 * K 1) / K 0 ^ 2 := rfl
  have hb3 : b 3 = 16384 * (-5 + 6 * K 2) / (15 * K 0 ^ 2) := rfl
  have hb4 : b 4 = 16384 * (-3 + 8 * K 0 + 18 * K 1 - 24 * K 3) / (9 * K 0 ^ 3) := rfl
  have hb5 : b 5 =
      262144 * (35 - 70 * K 1 - 84 * K 2 + 120 * K 2 * K 4) / (105 * K 0 ^ 3) := rfl
  have hb6 : b 6 =
      131072 * (15 - 160 * K 0 - 180 * K 1 + 180 * K 1 ^ 2 +
        384 * K 0 * K 2 + 480 * K 3 - 720 * K 5) / (45 * K 0 ^ 4) := rfl
  have hb0_ne : b 0 ≠ 0 := by rw [hb0]; exact div_ne_zero (by norm_num) hK0
  have hb1_ne : b 1 ≠ 0 := by
    rw [hb1]; exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hK0)
  have hb235_val : b 0 * b 1 - b 3 = -32768 * K 2 / (5 * K 0 ^ 2) := by
    rw [hb0, hb1, hb3]; field_simp [hK0]; ring
  have hb235_ne : b 0 * b 1 - b 3 ≠ 0 := by
    rw [hb235_val]
    exact div_ne_zero (mul_ne_zero (by norm_num) hK2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hK0))
  refine ⟨hb0_ne, hb1_ne, hb235_ne, ?_⟩
  ext j
  fin_cases j
  · change -9 * b 1 ^ 2 / (8 * b 0 ^ 3) = K 0
    rw [hb0, hb1]; field_simp [hK0]; ring
  · change (b 0 ^ 2 - 2 * b 2) / (2 * b 0 ^ 2) = K 1
    rw [hb0, hb2]; field_simp [hK0]; ring
  · change 5 * (b 0 * b 1 - b 3) / (6 * b 0 * b 1) = K 2
    rw [hb0, hb1, hb3]; field_simp [hK0]; ring
  · change (2 * b 0 ^ 3 - 3 * b 1 ^ 2 - 6 * b 0 * b 2 + 6 * b 4) / (8 * b 0 ^ 3) = K 3
    rw [hb0, hb1, hb2, hb4]; field_simp [hK0]; ring
  · change 7 * (b 0 ^ 2 * b 1 - b 1 * b 2 - b 0 * b 3 + b 5) /
        (10 * b 0 * (b 0 * b 1 - b 3)) = K 4
    rw [hb235_val, hb0, hb1, hb2, hb3, hb5]; field_simp [hK0, hK2]; ring
  · change (b 0 ^ 4 - 4 * b 0 * b 1 ^ 2 - 4 * b 0 ^ 2 * b 2 + 2 * b 2 ^ 2 +
        4 * b 1 * b 3 + 4 * b 0 * b 4 - 4 * b 6) / (8 * b 0 ^ 4) = K 5
    rw [hb0, hb1, hb2, hb3, hb4, hb6]; field_simp [hK0]; ring

end

end Papers.arxiv_2003_01528
