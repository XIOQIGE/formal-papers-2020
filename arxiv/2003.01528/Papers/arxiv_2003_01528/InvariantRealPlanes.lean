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

public import Papers.arxiv_2003_01528.InvariantLines
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Invariant Planes $\mathcal{L}^2_{280}$, $\mathcal{L}^2_{420}$, and $\mathcal{L}^2_{840}$

Formalizes Section 6 (Figures 7–9, `basinsCol.tex:144-163`) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under standard Lean
axioms.

## Main declarations

- `paramPlane280`, `plane280Step`, `g4MapX_paramPlane280`, `plane280_fixed_and_jacobian`:
  $\mathbf{Z}_2^2$-symmetric affine parametrization of $\mathcal{L}^2_{280}$, rational map
  restriction, superattracting $8$-points at $(\pm 1, 0)$ (2D Fréchet derivative $0$), and
  indifferent fixed points $[3,3,3,3,3,-5,-5,-5]$ at $(0, \pm 1)$ with 2D Jacobian $-I_2$.
- `paramPlane420`, `plane420Step`, `g4MapX_paramPlane420`, `plane420_fixed_and_jacobian`:
  $\mathbf{Z}_2$-symmetric affine parametrization of $\mathcal{L}^2_{420}$, rational map
  restriction, and superattracting fixed points $(\pm 1, 0)$ ($p^8_6, p^8_7$) and $(0, -1)$
  ($q^{28}_{01}$) with 2D Fréchet derivative $0$.
- `paramPlane840`, `plane840Step`, `g4MapX_paramPlane840`, `plane840_fixed_and_jacobian`:
  $\mathbf{Z}_2$-symmetric affine parametrization of $\mathcal{L}^2_{840}$, rational map
  restriction, and superattracting fixed points $(0, 0)$ ($p^8_7$) and $(\pm 1, 1)$
  ($q^{28}_{01}, q^{28}_{23}$) with 2D Fréchet derivative $0$.

## Source correspondence

- `basinsCol.tex:144-150` (Figure 7): `paramPlane280`–`plane280_fixed_and_jacobian`.
- `basinsCol.tex:151-154` (Figure 8): `paramPlane420`–`plane420_fixed_and_jacobian`.
- `basinsCol.tex:155-163` (Figure 9): `paramPlane840`–`plane840_fixed_and_jacobian`.
-/

namespace Papers.arxiv_2003_01528

public section

private lemma hasFDerivAt_pow_coord {f : ℂ × ℂ → ℂ} {L : ℂ × ℂ →L[ℂ] ℂ} {p : ℂ × ℂ}
    (hf : HasFDerivAt f L p) : ∀ n : ℕ,
      HasFDerivAt (fun q : ℂ × ℂ ↦ f q ^ n) (((n : ℂ) * f p ^ (n - 1)) • L) p
  | 0 => by
    simpa using hasFDerivAt_const (1 : ℂ) p
  | n + 1 => by
    have ih := hasFDerivAt_pow_coord hf n
    have hmul := ih.mul hf
    have hfun : (fun q : ℂ × ℂ ↦ f q ^ (n + 1)) = (fun q : ℂ × ℂ ↦ f q ^ n * f q) := by
      ext q; rw [pow_succ]
    rw [hfun]
    convert hmul using 1
    apply ContinuousLinearMap.ext
    intro v
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, FunLike.coe_smul, FunLike.coe_add,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

private lemma hasFDerivAt_xPow (p : ℂ × ℂ) (n : ℕ) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ q.1 ^ n)
      (((n : ℂ) * p.1 ^ (n - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
  hasFDerivAt_pow_coord hasFDerivAt_fst n

private lemma hasFDerivAt_yPow (p : ℂ × ℂ) (n : ℕ) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ q.2 ^ n)
      (((n : ℂ) * p.2 ^ (n - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
  hasFDerivAt_pow_coord hasFDerivAt_snd n

private lemma hasFDerivAt_coordPows (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ q.1 ^ 2)
        (((2 : ℂ) * p.1 ^ 1) • ContinuousLinearMap.fst ℂ ℂ ℂ) p ∧
      HasFDerivAt (fun q : ℂ × ℂ ↦ q.1 ^ 4)
        (((4 : ℂ) * p.1 ^ 3) • ContinuousLinearMap.fst ℂ ℂ ℂ) p ∧
      HasFDerivAt (fun q : ℂ × ℂ ↦ q.2 ^ 2)
        (((2 : ℂ) * p.2 ^ 1) • ContinuousLinearMap.snd ℂ ℂ ℂ) p ∧
      HasFDerivAt (fun q : ℂ × ℂ ↦ q.2 ^ 3)
        (((3 : ℂ) * p.2 ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ) p ∧
      HasFDerivAt (fun q : ℂ × ℂ ↦ q.2 ^ 4)
        (((4 : ℂ) * p.2 ^ 3) • ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
  ⟨hasFDerivAt_xPow p 2, hasFDerivAt_xPow p 4,
   hasFDerivAt_yPow p 2, hasFDerivAt_yPow p 3, hasFDerivAt_yPow p 4⟩

private lemma hasFDerivAt_rat2 {nx ny d : ℂ × ℂ → ℂ} {Lnx Lny Ld : ℂ × ℂ →L[ℂ] ℂ}
    {p : ℂ × ℂ} {L : ℂ × ℂ →L[ℂ] ℂ × ℂ}
    (hnx : HasFDerivAt nx Lnx p) (hny : HasFDerivAt ny Lny p)
    (hd : HasFDerivAt d Ld p) (hd0 : d p ≠ 0)
    (h1 : ∀ u v : ℂ, (Lnx (u, v) * d p - nx p * Ld (u, v)) / d p ^ 2 = (L (u, v)).1)
    (h2 : ∀ u v : ℂ, (Lny (u, v) * d p - ny p * Ld (u, v)) / d p ^ 2 = (L (u, v)).2) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ (nx q / d q, ny q / d q)) L p := by
  have hinv : HasFDerivAt (fun q : ℂ × ℂ ↦ (d q)⁻¹) ((-(d p ^ 2)⁻¹) • Ld) p :=
    (hasDerivAt_inv hd0).comp_hasFDerivAt p hd
  have hq1 : HasFDerivAt (fun q : ℂ × ℂ ↦ nx q / d q)
      (((d p ^ 2)⁻¹ : ℂ) • (d p • Lnx - nx p • Ld)) p := by
    convert hnx.mul hinv using 1
    · ext q; exact div_eq_mul_inv (nx q) (d q)
    · apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      field_simp [hd0]; ring
  have hq2 : HasFDerivAt (fun q : ℂ × ℂ ↦ ny q / d q)
      (((d p ^ 2)⁻¹ : ℂ) • (d p • Lny - ny p • Ld)) p := by
    convert hny.mul hinv using 1
    · ext q; exact div_eq_mul_inv (ny q) (d q)
    · apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      field_simp [hd0]; ring
  convert hq1.prodMk hq2 using 1
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  apply Prod.ext
  · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, FunLike.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← h1 u v]; field_simp [hd0]
  · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, FunLike.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← h2 u v]; field_simp [hd0]

/-! ### 1. Plane $\mathcal{L}^2_{280} \cap \mathcal{R}$ (`basinsCol.tex:144-150`) -/

/-- Affine parametrization
$(x, y) \mapsto (-1-4y, -1-4y, -1-4y, -1+4y, -1+4y, -1+4y, 3+4x, 3-4x)$ of $\mathcal{L}^2_{280}$
placing $p^8_6, p^8_7$ at $(\pm 1, 0)$ and points of type $[3,3,3,3,3,-5,-5,-5]$ at $(0, \pm 1)$
(`basinsCol.tex:144-150`). -/
def paramPlane280 (x y : ℂ) : traceZeroHyperplane8 :=
  ⟨vec8 (-1 - 4 * y) (-1 - 4 * y) (-1 - 4 * y) (-1 + 4 * y) (-1 + 4 * y) (-1 + 4 * y)
      (3 + 4 * x) (3 - 4 * x),
    by rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩

theorem paramPlane280_def :
    paramPlane280 = fun x y ↦
      ⟨vec8 (-1 - 4 * y) (-1 - 4 * y) (-1 - 4 * y) (-1 + 4 * y) (-1 + 4 * y) (-1 + 4 * y)
          (3 + 4 * x) (3 - 4 * x),
        by rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩ := by
  unfold paramPlane280; rfl

@[simp]
theorem paramPlane280_coe_apply (x y : ℂ) (i : Fin 8) :
    (paramPlane280 x y).1 i =
      vec8 (-1 - 4 * y) (-1 - 4 * y) (-1 - 4 * y) (-1 + 4 * y) (-1 + 4 * y) (-1 + 4 * y)
        (3 + 4 * x) (3 - 4 * x) i := by
  unfold paramPlane280; rfl

theorem paramPlane280_mem_hyperplanes (x y : ℂ) :
    paramPlane280 x y ∈
      hyperplane28 0 1 ⊓ hyperplane28 0 2 ⊓ hyperplane28 3 4 ⊓ hyperplane28 3 5 := by
  simp [mem_hyperplane28_iff]

/-- Restricted rational map on $\mathcal{L}^2_{280}$ (`basinsCol.tex:144-150`). -/
noncomputable def plane280Step (p : ℂ × ℂ) : ℂ × ℂ :=
  let d := 11 * p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 - 5 * p.2 ^ 4 - 6 * p.2 ^ 2 + 3
  (4 * p.1 * (9 * p.1 ^ 2 - 3 * p.2 ^ 2 + 5) / d, -8 * p.2 ^ 3 / d)

theorem plane280Step_def :
    plane280Step = fun p ↦
      let d := 11 * p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 - 5 * p.2 ^ 4 - 6 * p.2 ^ 2 + 3
      (4 * p.1 * (9 * p.1 ^ 2 - 3 * p.2 ^ 2 + 5) / d, -8 * p.2 ^ 3 / d) := by
  unfold plane280Step; rfl

@[simp]
theorem plane280Step_apply (x y : ℂ) :
    plane280Step (x, y) =
      let d := 11 * x ^ 4 - 6 * x ^ 2 * y ^ 2 + 42 * x ^ 2 - 5 * y ^ 4 - 6 * y ^ 2 + 3
      (4 * x * (9 * x ^ 2 - 3 * y ^ 2 + 5) / d, -8 * y ^ 3 / d) := by
  unfold plane280Step; rfl

/-- Exact polynomial action of $g_4$ on $\mathcal{L}^2_{280}$ (`basinsCol.tex:144-150`). -/
theorem g4MapX_paramPlane280 (x y : ℂ) :
    let d := 11 * x ^ 4 - 6 * x ^ 2 * y ^ 2 + 42 * x ^ 2 - 5 * y ^ 4 - 6 * y ^ 2 + 3
    let nx := 4 * x * (9 * x ^ 2 - 3 * y ^ 2 + 5)
    let ny := -8 * y ^ 3
    g4MapX (paramPlane280 x y).1 =
      (-3072 : ℂ) •
        vec8 (-d - 4 * ny) (-d - 4 * ny) (-d - 4 * ny)
          (-d + 4 * ny) (-d + 4 * ny) (-d + 4 * ny)
          (3 * d + 4 * nx) (3 * d - 4 * nx) := by
  ext i
  fin_cases i <;>
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, paramPlane280_coe_apply, vec8_def] <;>
    ring

private lemma hasFDerivAt_plane280Step (p : ℂ × ℂ) (L : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hd0 : 11 * p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 - 5 * p.2 ^ 4 -
      6 * p.2 ^ 2 + 3 ≠ 0)
    (h1 : ∀ u v : ℂ,
      let d := 11 * p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 -
        5 * p.2 ^ 4 - 6 * p.2 ^ 2 + 3
      let nx := 4 * p.1 * (9 * p.1 ^ 2 - 3 * p.2 ^ 2 + 5)
      let dnx := (108 * p.1 ^ 2 - 12 * p.2 ^ 2 + 20) * u + (-24 * p.1 * p.2) * v
      let dd := (44 * p.1 ^ 3 - 12 * p.1 * p.2 ^ 2 + 84 * p.1) * u +
        (-12 * p.1 ^ 2 * p.2 - 20 * p.2 ^ 3 - 12 * p.2) * v
      (dnx * d - nx * dd) / d ^ 2 = (L (u, v)).1)
    (h2 : ∀ u v : ℂ,
      let d := 11 * p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 -
        5 * p.2 ^ 4 - 6 * p.2 ^ 2 + 3
      let ny := -8 * p.2 ^ 3
      let dny := (-24 * p.2 ^ 2) * v
      let dd := (44 * p.1 ^ 3 - 12 * p.1 * p.2 ^ 2 + 84 * p.1) * u +
        (-12 * p.1 ^ 2 * p.2 - 20 * p.2 ^ 3 - 12 * p.2) * v
      (dny * d - ny * dd) / d ^ 2 = (L (u, v)).2) :
    HasFDerivAt plane280Step L p := by
  have hx := hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)
  obtain ⟨hx2, hx4, hy2, hy3, hy4⟩ := hasFDerivAt_coordPows p
  have hnx : HasFDerivAt (fun q : ℂ × ℂ ↦ 4 * q.1 * (9 * q.1 ^ 2 - 3 * q.2 ^ 2 + 5)) _ p :=
    (hx.const_mul 4).mul (((hx2.const_mul 9).sub (hy2.const_mul 3)).add (hasFDerivAt_const 5 p))
  have hny : HasFDerivAt (fun q : ℂ × ℂ ↦ -8 * q.2 ^ 3) _ p := hy3.const_mul (-8)
  have hd : HasFDerivAt
      (fun q : ℂ × ℂ ↦ 11 * q.1 ^ 4 - 6 * q.1 ^ 2 * q.2 ^ 2 + 42 * q.1 ^ 2 -
        5 * q.2 ^ 4 - 6 * q.2 ^ 2 + 3) _ p :=
    ((((((hx4.const_mul 11).sub ((hx2.const_mul 6).mul hy2)).add (hx2.const_mul 42)).sub
      (hy4.const_mul 5)).sub (hy2.const_mul 6)).add (hasFDerivAt_const 3 p))
  rw [plane280Step_def]
  refine hasFDerivAt_rat2 hnx hny hd hd0 (fun u v ↦ ?_) (fun u v ↦ ?_)
  · rw [← h1 u v]
    simp; ring
  · rw [← h2 u v]
    simp; ring

/-- Fixed points $(\pm 1, 0)$ (superattracting, 2D Fréchet derivative $0$) and $(0, \pm 1)$ (type
$[3,3,3,3,3,-5,-5,-5]$ with 2D Jacobian $-I_2$) on $\mathcal{L}^2_{280} \cap \mathcal{R}$
(`basinsCol.tex:144-150`). -/
theorem plane280_fixed_and_jacobian :
    paramPlane280 1 0 = -point8 6 ∧ paramPlane280 (-1) 0 = -point8 7 ∧
    (paramPlane280 0 1).1 = vec8 (-5) (-5) (-5) 3 3 3 3 3 ∧
    (paramPlane280 0 (-1)).1 = vec8 3 3 3 (-5) (-5) (-5) 3 3 ∧
    plane280Step (1, 0) = (1, 0) ∧ plane280Step (-1, 0) = (-1, 0) ∧
    plane280Step (0, 1) = (0, 1) ∧ plane280Step (0, -1) = (0, -1) ∧
    HasFDerivAt plane280Step (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) (1, 0) ∧
    HasFDerivAt plane280Step (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) (-1, 0) ∧
    HasFDerivAt plane280Step (-ContinuousLinearMap.id ℂ (ℂ × ℂ)) (0, 1) ∧
    HasFDerivAt plane280Step (-ContinuousLinearMap.id ℂ (ℂ × ℂ)) (0, -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · ext i; fin_cases i <;> simp <;> norm_num
  · ext i; fin_cases i <;> simp <;> norm_num
  · simp [plane280Step]; norm_num
  · simp [plane280Step]; norm_num
  · simp [plane280Step]; norm_num
  · simp [plane280Step]; norm_num
  · exact hasFDerivAt_plane280Step (1, 0) 0 (by norm_num)
      (fun u v ↦ by change _ = 0; ring) (fun u v ↦ by change _ = 0; ring)
  · exact hasFDerivAt_plane280Step (-1, 0) 0 (by norm_num)
      (fun u v ↦ by change _ = 0; ring) (fun u v ↦ by change _ = 0; ring)
  · exact hasFDerivAt_plane280Step (0, 1) (-ContinuousLinearMap.id ℂ (ℂ × ℂ)) (by norm_num)
      (fun u v ↦ by change _ = -u; ring) (fun u v ↦ by change _ = -v; ring)
  · exact hasFDerivAt_plane280Step (0, -1) (-ContinuousLinearMap.id ℂ (ℂ × ℂ)) (by norm_num)
      (fun u v ↦ by change _ = -u; ring) (fun u v ↦ by change _ = -v; ring)

/-! ### 2. Plane $\mathcal{L}^2_{420} \cap \mathcal{R}$ (`basinsCol.tex:151-154`) -/

/-- Affine parametrization
$(x, y) \mapsto (-1+8y, -1+8y, -1-4y, -1-4y, -1-4y, -1-4y, 3+4x, 3-4x)$ of $\mathcal{L}^2_{420}$
placing $p^8_6, p^8_7$ at $(\pm 1, 0)$ and $q^{28}_{01}$ at $(0, -1)$ (`basinsCol.tex:151-154`). -/
def paramPlane420 (x y : ℂ) : traceZeroHyperplane8 :=
  ⟨vec8 (-1 + 8 * y) (-1 + 8 * y) (-1 - 4 * y) (-1 - 4 * y) (-1 - 4 * y) (-1 - 4 * y)
      (3 + 4 * x) (3 - 4 * x),
    by rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩

theorem paramPlane420_def :
    paramPlane420 = fun x y ↦
      ⟨vec8 (-1 + 8 * y) (-1 + 8 * y) (-1 - 4 * y) (-1 - 4 * y) (-1 - 4 * y) (-1 - 4 * y)
          (3 + 4 * x) (3 - 4 * x),
        by rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩ := by
  unfold paramPlane420; rfl

@[simp]
theorem paramPlane420_coe_apply (x y : ℂ) (i : Fin 8) :
    (paramPlane420 x y).1 i =
      vec8 (-1 + 8 * y) (-1 + 8 * y) (-1 - 4 * y) (-1 - 4 * y) (-1 - 4 * y) (-1 - 4 * y)
        (3 + 4 * x) (3 - 4 * x) i := by
  unfold paramPlane420; rfl

theorem paramPlane420_mem_hyperplanes (x y : ℂ) :
    paramPlane420 x y ∈
      hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 2 4 ⊓ hyperplane28 2 5 := by
  simp [mem_hyperplane28_iff]

/-- Restricted rational map on $\mathcal{L}^2_{420}$ (`basinsCol.tex:151-154`). -/
noncomputable def plane420Step (p : ℂ × ℂ) : ℂ × ℂ :=
  let d := 11 * p.1 ^ 4 - 12 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 -
    48 * p.2 ^ 4 + 24 * p.2 ^ 3 - 12 * p.2 ^ 2 + 3
  (4 * p.1 * (9 * p.1 ^ 2 - p.2 ^ 3 - 6 * p.2 ^ 2 + 5) / d,
   -3 * p.2 ^ 2 * (p.1 ^ 2 - 16 * p.2 ^ 2 + 10 * p.2 - 1) / d)

theorem plane420Step_def :
    plane420Step = fun p ↦
      let d := 11 * p.1 ^ 4 - 12 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 -
        48 * p.2 ^ 4 + 24 * p.2 ^ 3 - 12 * p.2 ^ 2 + 3
      (4 * p.1 * (9 * p.1 ^ 2 - p.2 ^ 3 - 6 * p.2 ^ 2 + 5) / d,
       -3 * p.2 ^ 2 * (p.1 ^ 2 - 16 * p.2 ^ 2 + 10 * p.2 - 1) / d) := by
  unfold plane420Step; rfl

@[simp]
theorem plane420Step_apply (x y : ℂ) :
    plane420Step (x, y) =
      let d := 11 * x ^ 4 - 12 * x ^ 2 * y ^ 2 + 42 * x ^ 2 -
        48 * y ^ 4 + 24 * y ^ 3 - 12 * y ^ 2 + 3
      (4 * x * (9 * x ^ 2 - y ^ 3 - 6 * y ^ 2 + 5) / d,
       -3 * y ^ 2 * (x ^ 2 - 16 * y ^ 2 + 10 * y - 1) / d) := by
  unfold plane420Step; rfl

/-- Exact polynomial action of $g_4$ on $\mathcal{L}^2_{420}$ (`basinsCol.tex:151-154`). -/
theorem g4MapX_paramPlane420 (x y : ℂ) :
    let d := 11 * x ^ 4 - 12 * x ^ 2 * y ^ 2 + 42 * x ^ 2 -
      48 * y ^ 4 + 24 * y ^ 3 - 12 * y ^ 2 + 3
    let nx := 4 * x * (9 * x ^ 2 - y ^ 3 - 6 * y ^ 2 + 5)
    let ny := -3 * y ^ 2 * (x ^ 2 - 16 * y ^ 2 + 10 * y - 1)
    g4MapX (paramPlane420 x y).1 =
      (-3072 : ℂ) •
        vec8 (-d + 8 * ny) (-d + 8 * ny) (-d - 4 * ny) (-d - 4 * ny)
          (-d - 4 * ny) (-d - 4 * ny) (3 * d + 4 * nx) (3 * d - 4 * nx) := by
  ext i
  fin_cases i <;>
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, paramPlane420_coe_apply, vec8_def] <;>
    ring

private lemma hasFDerivAt_plane420Step (p : ℂ × ℂ) (L : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hd0 : 11 * p.1 ^ 4 - 12 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 -
      48 * p.2 ^ 4 + 24 * p.2 ^ 3 - 12 * p.2 ^ 2 + 3 ≠ 0)
    (h1 : ∀ u v : ℂ,
      let d := 11 * p.1 ^ 4 - 12 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 -
        48 * p.2 ^ 4 + 24 * p.2 ^ 3 - 12 * p.2 ^ 2 + 3
      let nx := 4 * p.1 * (9 * p.1 ^ 2 - p.2 ^ 3 - 6 * p.2 ^ 2 + 5)
      let dnx := (108 * p.1 ^ 2 - 4 * p.2 ^ 3 - 24 * p.2 ^ 2 + 20) * u +
        (-12 * p.1 * p.2 ^ 2 - 48 * p.1 * p.2) * v
      let dd := (44 * p.1 ^ 3 - 24 * p.1 * p.2 ^ 2 + 84 * p.1) * u +
        (-24 * p.1 ^ 2 * p.2 - 192 * p.2 ^ 3 + 72 * p.2 ^ 2 - 24 * p.2) * v
      (dnx * d - nx * dd) / d ^ 2 = (L (u, v)).1)
    (h2 : ∀ u v : ℂ,
      let d := 11 * p.1 ^ 4 - 12 * p.1 ^ 2 * p.2 ^ 2 + 42 * p.1 ^ 2 -
        48 * p.2 ^ 4 + 24 * p.2 ^ 3 - 12 * p.2 ^ 2 + 3
      let ny := -3 * p.2 ^ 2 * (p.1 ^ 2 - 16 * p.2 ^ 2 + 10 * p.2 - 1)
      let dny := (-6 * p.1 * p.2 ^ 2) * u +
        (-6 * p.1 ^ 2 * p.2 + 192 * p.2 ^ 3 - 90 * p.2 ^ 2 + 6 * p.2) * v
      let dd := (44 * p.1 ^ 3 - 24 * p.1 * p.2 ^ 2 + 84 * p.1) * u +
        (-24 * p.1 ^ 2 * p.2 - 192 * p.2 ^ 3 + 72 * p.2 ^ 2 - 24 * p.2) * v
      (dny * d - ny * dd) / d ^ 2 = (L (u, v)).2) :
    HasFDerivAt plane420Step L p := by
  have hx := hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)
  obtain ⟨hx2, hx4, hy2, hy3, hy4⟩ := hasFDerivAt_coordPows p
  have hnx : HasFDerivAt (fun q : ℂ × ℂ ↦ 4 * q.1 * (9 * q.1 ^ 2 - q.2 ^ 3 - 6 * q.2 ^ 2 + 5))
      _ p :=
    (hx.const_mul 4).mul
      ((((hx2.const_mul 9).sub hy3).sub (hy2.const_mul 6)).add (hasFDerivAt_const 5 p))
  have hny : HasFDerivAt
      (fun q : ℂ × ℂ ↦ -3 * q.2 ^ 2 * (q.1 ^ 2 - 16 * q.2 ^ 2 + 10 * q.2 - 1)) _ p :=
    (hy2.const_mul (-3)).mul
      (((hx2.sub (hy2.const_mul 16)).add (hy.const_mul 10)).sub (hasFDerivAt_const 1 p))
  have hd : HasFDerivAt
      (fun q : ℂ × ℂ ↦ 11 * q.1 ^ 4 - 12 * q.1 ^ 2 * q.2 ^ 2 + 42 * q.1 ^ 2 -
        48 * q.2 ^ 4 + 24 * q.2 ^ 3 - 12 * q.2 ^ 2 + 3) _ p :=
    (((((((hx4.const_mul 11).sub ((hx2.const_mul 12).mul hy2)).add (hx2.const_mul 42)).sub
      (hy4.const_mul 48)).add (hy3.const_mul 24)).sub (hy2.const_mul 12)).add
      (hasFDerivAt_const 3 p))
  rw [plane420Step_def]
  refine hasFDerivAt_rat2 hnx hny hd hd0 (fun u v ↦ ?_) (fun u v ↦ ?_)
  · rw [← h1 u v]
    simp; ring
  · rw [← h2 u v]
    simp; ring

/-- Superattracting fixed points $(\pm 1, 0)$ ($p^8_6, p^8_7$) and $(0, -1)$ ($q^{28}_{01}$) on
$\mathcal{L}^2_{420} \cap \mathcal{R}$ with 2D Fréchet derivative $0$ (`basinsCol.tex:151-154`). -/
theorem plane420_fixed_and_jacobian :
    paramPlane420 1 0 = -point8 6 ∧ paramPlane420 (-1) 0 = -point8 7 ∧
    paramPlane420 0 (-1) = (3 : ℂ) • point28q 0 1 ∧
    plane420Step (1, 0) = (1, 0) ∧ plane420Step (-1, 0) = (-1, 0) ∧
    plane420Step (0, -1) = (0, -1) ∧
    HasFDerivAt plane420Step (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) (1, 0) ∧
    HasFDerivAt plane420Step (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) (-1, 0) ∧
    HasFDerivAt plane420Step (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) (0, -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · simp [plane420Step]; norm_num
  · simp [plane420Step]; norm_num
  · simp [plane420Step]; norm_num
  · exact hasFDerivAt_plane420Step (1, 0) 0 (by norm_num)
      (fun u v ↦ by change _ = 0; ring) (fun u v ↦ by change _ = 0; ring)
  · exact hasFDerivAt_plane420Step (-1, 0) 0 (by norm_num)
      (fun u v ↦ by change _ = 0; ring) (fun u v ↦ by change _ = 0; ring)
  · exact hasFDerivAt_plane420Step (0, -1) 0 (by norm_num)
      (fun u v ↦ by change _ = 0; ring) (fun u v ↦ by change _ = 0; ring)

/-! ### 3. Plane $\mathcal{L}^2_{840} \cap \mathcal{R}$ (`basinsCol.tex:155-162`) -/

/-- Affine parametrization
$(x, y) \mapsto (1-2x-2y, 1-2x-2y, 1+2x-2y, 1+2x-2y, 1, 1, 1, 8y-7)$ of $\mathcal{L}^2_{840}$
placing $p^8_7$ at $(0, 0)$ and $q^{28}_{01}, q^{28}_{23}$ at $(\pm 1, 1)$
(`basinsCol.tex:155-162`). -/
def paramPlane840 (x y : ℂ) : traceZeroHyperplane8 :=
  ⟨vec8 (1 - 2 * x - 2 * y) (1 - 2 * x - 2 * y) (1 + 2 * x - 2 * y) (1 + 2 * x - 2 * y)
      1 1 1 (8 * y - 7),
    by rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩

theorem paramPlane840_def :
    paramPlane840 = fun x y ↦
      ⟨vec8 (1 - 2 * x - 2 * y) (1 - 2 * x - 2 * y) (1 + 2 * x - 2 * y) (1 + 2 * x - 2 * y)
          1 1 1 (8 * y - 7),
        by rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩ := by
  unfold paramPlane840; rfl

@[simp]
theorem paramPlane840_coe_apply (x y : ℂ) (i : Fin 8) :
    (paramPlane840 x y).1 i =
      vec8 (1 - 2 * x - 2 * y) (1 - 2 * x - 2 * y) (1 + 2 * x - 2 * y) (1 + 2 * x - 2 * y)
        1 1 1 (8 * y - 7) i := by
  unfold paramPlane840; rfl

theorem paramPlane840_mem_hyperplanes (x y : ℂ) :
    paramPlane840 x y ∈
      hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 4 5 ⊓ hyperplane28 4 6 := by
  simp [mem_hyperplane28_iff]

/-- Restricted rational map on $\mathcal{L}^2_{840}$ (`basinsCol.tex:155-162`). -/
noncomputable def plane840Step (p : ℂ × ℂ) : ℂ × ℂ :=
  let d := 2 * (p.1 ^ 4 + 3 * p.1 ^ 2 * p.2 ^ 2 + p.1 ^ 2 * p.2 - 2 * p.1 ^ 2 +
    95 * p.2 ^ 4 - 333 * p.2 ^ 3 + 438 * p.2 ^ 2 - 256 * p.2 + 56)
  (p.1 * (10 * p.1 ^ 2 * p.2 - 5 * p.1 ^ 2 + 4 * p.2 ^ 3 - 3 * p.2 ^ 2) / d,
   (2 * p.1 ^ 4 + 11 * p.1 ^ 2 * p.2 ^ 2 - 7 * p.1 ^ 2 * p.2 + p.2 ^ 4 - p.2 ^ 3) / d)

theorem plane840Step_def :
    plane840Step = fun p ↦
      let d := 2 * (p.1 ^ 4 + 3 * p.1 ^ 2 * p.2 ^ 2 + p.1 ^ 2 * p.2 - 2 * p.1 ^ 2 +
        95 * p.2 ^ 4 - 333 * p.2 ^ 3 + 438 * p.2 ^ 2 - 256 * p.2 + 56)
      (p.1 * (10 * p.1 ^ 2 * p.2 - 5 * p.1 ^ 2 + 4 * p.2 ^ 3 - 3 * p.2 ^ 2) / d,
       (2 * p.1 ^ 4 + 11 * p.1 ^ 2 * p.2 ^ 2 - 7 * p.1 ^ 2 * p.2 + p.2 ^ 4 - p.2 ^ 3) / d) := by
  unfold plane840Step; rfl

@[simp]
theorem plane840Step_apply (x y : ℂ) :
    plane840Step (x, y) =
      let d := 2 * (x ^ 4 + 3 * x ^ 2 * y ^ 2 + x ^ 2 * y - 2 * x ^ 2 +
        95 * y ^ 4 - 333 * y ^ 3 + 438 * y ^ 2 - 256 * y + 56)
      (x * (10 * x ^ 2 * y - 5 * x ^ 2 + 4 * y ^ 3 - 3 * y ^ 2) / d,
       (2 * x ^ 4 + 11 * x ^ 2 * y ^ 2 - 7 * x ^ 2 * y + y ^ 4 - y ^ 3) / d) := by
  unfold plane840Step; rfl

/-- Exact polynomial action of $g_4$ on $\mathcal{L}^2_{840}$ (`basinsCol.tex:155-162`). -/
theorem g4MapX_paramPlane840 (x y : ℂ) :
    let d := 2 * (x ^ 4 + 3 * x ^ 2 * y ^ 2 + x ^ 2 * y - 2 * x ^ 2 +
      95 * y ^ 4 - 333 * y ^ 3 + 438 * y ^ 2 - 256 * y + 56)
    let nx := x * (10 * x ^ 2 * y - 5 * x ^ 2 + 4 * y ^ 3 - 3 * y ^ 2)
    let ny := 2 * x ^ 4 + 11 * x ^ 2 * y ^ 2 - 7 * x ^ 2 * y + y ^ 4 - y ^ 3
    g4MapX (paramPlane840 x y).1 =
      (1536 : ℂ) •
        vec8 (d - 2 * nx - 2 * ny) (d - 2 * nx - 2 * ny)
          (d + 2 * nx - 2 * ny) (d + 2 * nx - 2 * ny) d d d (8 * ny - 7 * d) := by
  ext i
  fin_cases i <;>
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, paramPlane840_coe_apply, vec8_def] <;>
    ring

private lemma hasFDerivAt_plane840Step (p : ℂ × ℂ) (L : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hd0 : 2 * (p.1 ^ 4 + 3 * p.1 ^ 2 * p.2 ^ 2 + p.1 ^ 2 * p.2 - 2 * p.1 ^ 2 +
      95 * p.2 ^ 4 - 333 * p.2 ^ 3 + 438 * p.2 ^ 2 - 256 * p.2 + 56) ≠ 0)
    (h1 : ∀ u v : ℂ,
      let d := 2 * (p.1 ^ 4 + 3 * p.1 ^ 2 * p.2 ^ 2 + p.1 ^ 2 * p.2 - 2 * p.1 ^ 2 +
        95 * p.2 ^ 4 - 333 * p.2 ^ 3 + 438 * p.2 ^ 2 - 256 * p.2 + 56)
      let nx := p.1 * (10 * p.1 ^ 2 * p.2 - 5 * p.1 ^ 2 + 4 * p.2 ^ 3 - 3 * p.2 ^ 2)
      let dnx := (30 * p.1 ^ 2 * p.2 - 15 * p.1 ^ 2 + 4 * p.2 ^ 3 - 3 * p.2 ^ 2) * u +
        (10 * p.1 ^ 3 + 12 * p.1 * p.2 ^ 2 - 6 * p.1 * p.2) * v
      let dd := (8 * p.1 ^ 3 + 12 * p.1 * p.2 ^ 2 + 4 * p.1 * p.2 - 8 * p.1) * u +
        (12 * p.1 ^ 2 * p.2 + 2 * p.1 ^ 2 + 760 * p.2 ^ 3 - 1998 * p.2 ^ 2 +
          1752 * p.2 - 512) * v
      (dnx * d - nx * dd) / d ^ 2 = (L (u, v)).1)
    (h2 : ∀ u v : ℂ,
      let d := 2 * (p.1 ^ 4 + 3 * p.1 ^ 2 * p.2 ^ 2 + p.1 ^ 2 * p.2 - 2 * p.1 ^ 2 +
        95 * p.2 ^ 4 - 333 * p.2 ^ 3 + 438 * p.2 ^ 2 - 256 * p.2 + 56)
      let ny := 2 * p.1 ^ 4 + 11 * p.1 ^ 2 * p.2 ^ 2 - 7 * p.1 ^ 2 * p.2 + p.2 ^ 4 - p.2 ^ 3
      let dny := (8 * p.1 ^ 3 + 22 * p.1 * p.2 ^ 2 - 14 * p.1 * p.2) * u +
        (22 * p.1 ^ 2 * p.2 - 7 * p.1 ^ 2 + 4 * p.2 ^ 3 - 3 * p.2 ^ 2) * v
      let dd := (8 * p.1 ^ 3 + 12 * p.1 * p.2 ^ 2 + 4 * p.1 * p.2 - 8 * p.1) * u +
        (12 * p.1 ^ 2 * p.2 + 2 * p.1 ^ 2 + 760 * p.2 ^ 3 - 1998 * p.2 ^ 2 +
          1752 * p.2 - 512) * v
      (dny * d - ny * dd) / d ^ 2 = (L (u, v)).2) :
    HasFDerivAt plane840Step L p := by
  have hx := hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)
  obtain ⟨hx2, hx4, hy2, hy3, hy4⟩ := hasFDerivAt_coordPows p
  have hnx : HasFDerivAt
      (fun q : ℂ × ℂ ↦ q.1 * (10 * q.1 ^ 2 * q.2 - 5 * q.1 ^ 2 + 4 * q.2 ^ 3 - 3 * q.2 ^ 2))
      _ p :=
    hx.mul ((((hx2.const_mul 10).mul hy).sub (hx2.const_mul 5)).add
      (hy3.const_mul 4) |>.sub (hy2.const_mul 3))
  have hny : HasFDerivAt
      (fun q : ℂ × ℂ ↦ 2 * q.1 ^ 4 + 11 * q.1 ^ 2 * q.2 ^ 2 - 7 * q.1 ^ 2 * q.2 +
        q.2 ^ 4 - q.2 ^ 3) _ p :=
    ((((hx4.const_mul 2).add ((hx2.const_mul 11).mul hy2)).sub ((hx2.const_mul 7).mul hy)).add
      hy4).sub hy3
  have hd : HasFDerivAt
      (fun q : ℂ × ℂ ↦ 2 * (q.1 ^ 4 + 3 * q.1 ^ 2 * q.2 ^ 2 + q.1 ^ 2 * q.2 - 2 * q.1 ^ 2 +
        95 * q.2 ^ 4 - 333 * q.2 ^ 3 + 438 * q.2 ^ 2 - 256 * q.2 + 56)) _ p :=
    ((((((((hx4.add ((hx2.const_mul 3).mul hy2)).add (hx2.mul hy)).sub (hx2.const_mul 2)).add
      (hy4.const_mul 95)).sub (hy3.const_mul 333)).add (hy2.const_mul 438)).sub
      (hy.const_mul 256)).add (hasFDerivAt_const 56 p)).const_mul 2
  rw [plane840Step_def]
  refine hasFDerivAt_rat2 hnx hny hd hd0 (fun u v ↦ ?_) (fun u v ↦ ?_)
  · rw [← h1 u v]
    simp; ring
  · rw [← h2 u v]
    simp; ring

/-- Superattracting fixed points $(0, 0)$ ($p^8_7$) and $(\pm 1, 1)$ ($q^{28}_{01}, q^{28}_{23}$)
on $\mathcal{L}^2_{840} \cap \mathcal{R}$ with 2D Fréchet derivative $0$
(`basinsCol.tex:155-162`). -/
theorem plane840_fixed_and_jacobian :
    paramPlane840 0 0 = point8 7 ∧
    paramPlane840 1 1 = point28q 0 1 ∧
    paramPlane840 (-1) 1 = point28q 2 3 ∧
    plane840Step (0, 0) = (0, 0) ∧
    plane840Step (1, 1) = (1, 1) ∧
    plane840Step (-1, 1) = (-1, 1) ∧
    HasFDerivAt plane840Step (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) (0, 0) ∧
    HasFDerivAt plane840Step (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) (1, 1) ∧
    HasFDerivAt plane840Step (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) (-1, 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · simp [plane840Step]
  · simp [plane840Step]; norm_num
  · simp [plane840Step]; norm_num
  · exact hasFDerivAt_plane840Step (0, 0) 0 (by norm_num)
      (fun u v ↦ by change _ = 0; ring) (fun u v ↦ by change _ = 0; ring)
  · exact hasFDerivAt_plane840Step (1, 1) 0 (by norm_num)
      (fun u v ↦ by change _ = 0; ring) (fun u v ↦ by change _ = 0; ring)
  · exact hasFDerivAt_plane840Step (-1, 1) 0 (by norm_num)
      (fun u v ↦ by change _ = 0; ring) (fun u v ↦ by change _ = 0; ring)

end
end Papers.arxiv_2003_01528
