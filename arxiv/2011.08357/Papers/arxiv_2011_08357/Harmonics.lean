module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Papers.arxiv_2011_08357.Superalgebra

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# The `sl_2(ℂ)` Triple, Harmonic Superpolynomials, and Fischer Decomposition

Formalizes the quadratic radial operator `R^2`, the super Laplace operator `∇^2`, their
`sl_2(ℂ)` commutation relations with the Euler operator `E`, commutation of `R^2` with
`osp(1|2n)`, the inductive commutator formula `∇^2 (R^{2t} w)` (`LapRRel`), and the Fischer
decomposition (`FischerDecomp`) of `𝒫^k(ℂ^{1|2n})` from Sections 2 and 5 of Dene Lepine,
*Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
`\frak{osp}(1|2n)`* (`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- `oddCoord₁`, `oddCoord₂`, `rSqPoly`, `rSqOp`, `laplaceOp`, `rSqOp_apply_eq_mul`,
  `laplaceOp_mem_diffConst`, `rSqOp_mem_polyDiffOp`, `rSqPoly_mem_superPolyParityGrading_zero`,
  `rSqOp_isHomogeneous_zero`, `laplaceOp_isHomogeneous_zero`, `rSqOp_mapsTo_homog`,
  `rSqOp_pow_mapsTo_homog`, `laplaceOp_mapsTo_homog`.
- `laplaceOp_comm_rSqOp`, `sl2_bracket_rSq_laplace`, `sl2_bracket_cartan_rSq`,
  `sl2_bracket_cartan_laplace`, `rSqOp_comm_osp`.
- `harmonicSubspace`, `harmonicHomog`, `laplaceOp_rSqOp_apply`, `laplaceOp_rSqOp_pow_apply`,
  `fischer_decomp_and_unique`, `rSqOp_inj_on_homog`, `rSqOp_injective`, `fischer_isInternal`,
  `finrank_superPolyHomog_of_ge`, `superPolyHomog_eq_rSq_of_gt`, `harmonicHomog_eq_bot_of_gt`.

## Source correspondence

- §2 (`lines 211–218`, `228–236`): `rSqOp`, `laplaceOp`, `sl2_bracket_*`, `rSqOp_comm_osp`,
  `harmonicSubspace`, `harmonicHomog`, `fischer_isInternal`, `superPolyHomog_eq_rSq_of_gt`,
  `harmonicHomog_eq_bot_of_gt`; §5 (`lines 967–979`): `laplaceOp_rSqOp_pow_apply`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for the note on `∂_y^2` in
`laplaceOp` (`CdCalculation.tex`, line 211).
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2011_08357

/-! ### Quadratic multiplication `R^2` and super Laplace operator `∇^2` -/

/-- First odd coordinate index `i` in `Fin (2 * n)` (corresponding to `x_{i+1}`). -/
def oddCoord₁ {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨i.val, by omega⟩
/-- Second odd coordinate index `n + i` in `Fin (2 * n)` (corresponding to `x_{i+n+1}`). -/
def oddCoord₂ {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨n + i.val, by omega⟩

@[simp] theorem oddCoord₁_val {n : ℕ} (i : Fin n) : (oddCoord₁ i).val = i.val := rfl
@[simp] theorem oddCoord₂_val {n : ℕ} (i : Fin n) : (oddCoord₂ i).val = n + i.val := rfl
@[simp] theorem oddCoord₁_succ {n : ℕ} (i : Fin n) : (oddCoord₁ i).succ = oddIdx₁ i :=
  Fin.ext (by simp only [Fin.val_succ, oddCoord₁_val, oddIdx₁_val])
@[simp] theorem oddCoord₂_succ {n : ℕ} (i : Fin n) : (oddCoord₂ i).succ = oddIdx₂ i :=
  Fin.ext (by simp only [Fin.val_succ, oddCoord₂_val, oddIdx₂_val])

@[simp] private lemma oddCoord₁_ne_oddCoord₂ {n : ℕ} (i j : Fin n) :
    oddCoord₁ i ≠ oddCoord₂ j := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
@[simp] private lemma oddCoord₂_ne_oddCoord₁ {n : ℕ} (i j : Fin n) :
    oddCoord₂ i ≠ oddCoord₁ j := (oddCoord₁_ne_oddCoord₂ j i).symm
@[simp] private lemma oddCoord₁_inj {n : ℕ} (i j : Fin n) : oddCoord₁ i = oddCoord₁ j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; simpa using this), congrArg _⟩
@[simp] private lemma oddCoord₂_inj {n : ℕ} (i j : Fin n) : oddCoord₂ i = oddCoord₂ j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega), congrArg _⟩

private lemma sum_fin_2n {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    (∑ m : Fin (2 * n), f m) =
      (∑ i : Fin n, f (oddCoord₁ i)) + (∑ i : Fin n, f (oddCoord₂ i)) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (by omega))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; congr 1

private lemma sum_fin_1_2n {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n + 1) → M) :
    (∑ a : Fin (2 * n + 1), f a) =
      f 0 + (∑ i : Fin n, f (oddIdx₁ i)) + (∑ i : Fin n, f (oddIdx₂ i)) := by
  rw [Fin.sum_univ_succ, sum_fin_2n, ← add_assoc]; simp only [oddCoord₁_succ, oddCoord₂_succ]

private lemma derivY_one (n : ℕ) : derivY n 1 = 0 := by rw [← monom_zero_empty, derivY_monom_zero]
private lemma derivX_one (n : ℕ) (j : Fin (2 * n)) : derivX n j 1 = 0 := by
  rw [← monom_zero_empty, derivX_monom_of_notMem (Finset.notMem_empty j)]

/-- Quadratic invariant superpolynomial `y^2 - 2 ∑_{i=1}^n x_{i+n} x_i`. -/
noncomputable def rSqPoly (n : ℕ) : SuperPoly n :=
  genY n * genY n - ∑ i : Fin n, (2 : ℂ) • (genX n (oddCoord₂ i) * genX n (oddCoord₁ i))
theorem rSqPoly_def (n : ℕ) : rSqPoly n =
    genY n * genY n - ∑ i : Fin n, (2 : ℂ) • (genX n (oddCoord₂ i) * genX n (oddCoord₁ i)) := rfl

/-- Operator `R^2` of left multiplication by `y^2 - 2 ∑_{i=1}^n x_{i+n} x_i` on `SuperPoly n`. -/
noncomputable def rSqOp (n : ℕ) : Module.End ℂ (SuperPoly n) :=
  mulY n ∘ₗ mulY n - ∑ i : Fin n, (2 : ℂ) • (mulX n (oddCoord₂ i) ∘ₗ mulX n (oddCoord₁ i))
theorem rSqOp_def (n : ℕ) : rSqOp n = mulY n ∘ₗ mulY n -
    ∑ i : Fin n, (2 : ℂ) • (mulX n (oddCoord₂ i) ∘ₗ mulX n (oddCoord₁ i)) := rfl

/-- Super Laplace operator `∇^2 = ∂_y^2 - 2 ∑_{i=1}^n ∂_{i+n} ∂_i` on `SuperPoly n`. -/
noncomputable def laplaceOp (n : ℕ) : Module.End ℂ (SuperPoly n) :=
  derivY n ∘ₗ derivY n - ∑ i : Fin n, (2 : ℂ) • (derivX n (oddCoord₂ i) ∘ₗ derivX n (oddCoord₁ i))
theorem laplaceOp_def (n : ℕ) : laplaceOp n = derivY n ∘ₗ derivY n -
    ∑ i : Fin n, (2 : ℂ) • (derivX n (oddCoord₂ i) ∘ₗ derivX n (oddCoord₁ i)) := rfl

theorem rSqOp_apply_eq_mul (n : ℕ) (p : SuperPoly n) : rSqOp n p = rSqPoly n * p := by
  simp only [rSqOp_def, rSqPoly_def, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, mulY_apply, mulX_apply, mul_assoc, sub_mul,
    Finset.sum_mul, smul_mul_assoc]

theorem laplaceOp_mem_diffConst (n : ℕ) : laplaceOp n ∈ DiffConst n := by
  have hY : derivY n ∈ DiffConst n := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hX (j : Fin (2 * n)) : derivX n j ∈ DiffConst n :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  exact sub_mem (Subalgebra.mul_mem _ hY hY)
    (Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (hX _) (hX _)) _)

theorem rSqOp_mem_polyDiffOp (n : ℕ) : rSqOp n ∈ PolyDiffOp n :=
  sub_mem (Subalgebra.mul_mem _ (mulY_mem_polyDiffOp n) (mulY_mem_polyDiffOp n))
    (Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.smul_mem _
      (Subalgebra.mul_mem _ (mulX_mem_polyDiffOp n _) (mulX_mem_polyDiffOp n _)) _)

/-- `rSqPoly n` is an even superpolynomial. -/
theorem rSqPoly_mem_superPolyParityGrading_zero (n : ℕ) :
    rSqPoly n ∈ superPolyParityGrading n 0 := by
  refine sub_mem ?_ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
  · simpa only [add_zero] using superPolyParityGrading_mul_mem
      (genY_mem_superPolyParityGrading n) (genY_mem_superPolyParityGrading n)
  · exact (by decide : (1 : ZMod 2) + 1 = 0) ▸ superPolyParityGrading_mul_mem
      (genX_mem_superPolyParityGrading n _) (genX_mem_superPolyParityGrading n _)

/-- `rSqOp n` is an even linear endomorphism of `SuperPoly n`. -/
theorem rSqOp_isHomogeneous_zero (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (rSqOp n)
      (superPolyParityGrading n) (superPolyParityGrading n) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro d p hp
  rw [rSqOp_apply_eq_mul, add_zero, ← zero_add d]
  exact superPolyParityGrading_mul_mem (rSqPoly_mem_superPolyParityGrading_zero n) hp

/-- `laplaceOp n` is an even linear endomorphism of `SuperPoly n`. -/
theorem laplaceOp_isHomogeneous_zero (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (laplaceOp n)
      (superPolyParityGrading n) (superPolyParityGrading n) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro k p hp
  have hY := (TauCeti.LinearMap.isHomogeneous_def.mp (isSuperderivation_derivY n).isHomogeneous)
  have hX (j : Fin (2 * n)) :=
    (TauCeti.LinearMap.isHomogeneous_def.mp (isSuperderivation_derivX n j).isHomogeneous)
  simp only [laplaceOp_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, add_zero]
  refine sub_mem (by simpa only [add_zero] using hY (k + 0) _ (hY k p hp))
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
  exact (by rw [add_assoc, (by decide : (1 : ZMod 2) + 1 = 0), add_zero] : k + 1 + 1 = k) ▸
    hX _ (k + 1) _ (hX _ k p hp)

/-- `rSqOp n` maps homogeneous superpolynomials of degree `k` to degree `k + 2`. -/
theorem rSqOp_mapsTo_homog (n k : ℕ) :
    Set.MapsTo (rSqOp n) (superPolyHomog n k) (superPolyHomog n (k + 2)) := by
  intro p hp; rw [rSqOp_apply_eq_mul, show k + 2 = 2 + k by omega]
  refine superPolyHomog_mul_mem (sub_mem ?_ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ ?_)) hp
  · simpa only [genY_eq_monom, Finset.card_empty, add_zero] using
      superPolyHomog_mul_mem (monom_mem_superPolyHomog n 1 ∅) (monom_mem_superPolyHomog n 1 ∅)
  · simpa only [genX_eq_monom, Finset.card_singleton, zero_add] using superPolyHomog_mul_mem
      (monom_mem_superPolyHomog n 0 {oddCoord₂ i}) (monom_mem_superPolyHomog n 0 {oddCoord₁ i})

/-- `rSqOp n ^ t` maps homogeneous superpolynomials of degree `k` to degree `k + 2 * t`. -/
theorem rSqOp_pow_mapsTo_homog (n k t : ℕ) :
    Set.MapsTo (rSqOp n ^ t) (superPolyHomog n k) (superPolyHomog n (k + 2 * t)) := by
  induction t with
  | zero => intro w hw; simpa using hw
  | succ m ihm =>
    intro w hw; rw [pow_succ', mul_apply_eq_comp, show k + 2 * (m + 1) = (k + 2 * m) + 2 by omega]
    exact rSqOp_mapsTo_homog n (k + 2 * m) (ihm hw)

private lemma rSqOp_pow_succ_apply (n t : ℕ) (u : SuperPoly n) :
    (rSqOp n ^ (t + 1)) u = rSqOp n ((rSqOp n ^ t) u) := by
  rw [pow_succ', mul_apply_eq_comp]

private lemma homogProj_mem (n k : ℕ) (p : SuperPoly n) :
    homogProj n k p ∈ superPolyHomog n k := by
  rw [homogProj_apply]; exact (DirectSum.decompose (superPolyHomog n) p k).2

private lemma linearMap_mapsTo_superPolyHomog {n k m : ℕ} (T : Module.End ℂ (SuperPoly n))
    (hT : ∀ a S, a + S.card = k → T (monom n a S) ∈ superPolyHomog n m) :
    Set.MapsTo T (superPolyHomog n k) (superPolyHomog n m) := fun _ hp ↦
  Submodule.span_induction (by rintro _ ⟨⟨⟨a, S⟩, hdeg⟩, rfl⟩; exact hT a S hdeg) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hp

private lemma linearMap_eq_zero_on_homog {n k : ℕ} (T : Module.End ℂ (SuperPoly n))
    (hT : ∀ a S, a + S.card = k → T (monom n a S) = 0) {p : SuperPoly n}
    (hp : p ∈ superPolyHomog n k) : T p = 0 :=
  Submodule.span_induction (by rintro _ ⟨⟨⟨a, S⟩, hdeg⟩, rfl⟩; exact hT a S hdeg) (map_zero _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hp

/-- `laplaceOp n` maps homogeneous superpolynomials of degree `k + 2` to degree `k`. -/
theorem laplaceOp_mapsTo_homog (n k : ℕ) :
    Set.MapsTo (laplaceOp n) (superPolyHomog n (k + 2)) (superPolyHomog n k) := by
  have hderivY (m : ℕ) : Set.MapsTo (derivY n) (superPolyHomog n (m + 1)) (superPolyHomog n m) :=
    linearMap_mapsTo_superPolyHomog _ fun a S hdeg ↦ by
      rw [derivY_monom]; split_ifs with ha
      · exact zero_mem _
      · exact Submodule.smul_mem _ _
          ((by omega : a - 1 + S.card = m) ▸ monom_mem_superPolyHomog n (a - 1) S)
  have hderivX (j : Fin (2 * n)) (m : ℕ) :
      Set.MapsTo (derivX n j) (superPolyHomog n (m + 1)) (superPolyHomog n m) :=
    linearMap_mapsTo_superPolyHomog _ fun a S hdeg ↦ by
      by_cases hj : j ∈ S
      · rw [derivX_monom_of_mem hj]; have hc := Finset.card_erase_add_one hj
        exact zsmul_mem ((by omega : a + (S.erase j).card = m) ▸
          monom_mem_superPolyHomog n a (S.erase j)) _
      · rw [derivX_monom_of_notMem hj]; exact zero_mem _
  intro p hp
  simp only [laplaceOp_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact sub_mem (hderivY k (hderivY (k + 1) hp)) (Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ (hderivX _ k (hderivX _ (k + 1) hp)))

theorem laplaceOp_eq_zero_of_homog_zero {n : ℕ} {p : SuperPoly n} (hp : p ∈ superPolyHomog n 0) :
    laplaceOp n p = 0 :=
  linearMap_eq_zero_on_homog (laplaceOp n) (fun a S hdeg ↦ by
    have ha : a = 0 := by omega
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst ha; subst hS; rw [monom_zero_empty]; simp [laplaceOp_def, derivY_one, derivX_one]) hp

theorem laplaceOp_eq_zero_of_homog_one {n : ℕ} {p : SuperPoly n} (hp : p ∈ superPolyHomog n 1) :
    laplaceOp n p = 0 :=
  linearMap_eq_zero_on_homog (laplaceOp n) (fun a S hdeg ↦ by
    by_cases ha : a = 0
    · subst ha; obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      simp only [laplaceOp_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, derivY_monom_zero, map_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hj : oddCoord₁ i = j
      · subst hj; rw [derivX_monom_of_mem (Finset.mem_singleton_self _), Finset.erase_singleton,
          monom_zero_empty, map_zsmul, derivX_one, smul_zero, smul_zero]
      · rw [derivX_monom_of_notMem (by simp [hj]), map_zero, smul_zero]
    · have ha1 : a = 1 := by omega
      have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst ha1; subst hS; simp [laplaceOp_def, derivY_one]) hp

/-! ### Superderivatives of `rSqPoly n`, `sl_2(ℂ)` relations, and `osp(1|2n)` invariance -/

private lemma derivY_genY (n : ℕ) : derivY n (genY n) = 1 := by
  rw [genY_eq_monom, derivY_monom_succ]; simp

private lemma derivX_genX (n : ℕ) (r s : Fin (2 * n)) :
    derivX n r (genX n s) = if r = s then 1 else 0 := by
  rw [genX_eq_monom]; by_cases hrs : r = s
  · subst hrs
    have hfilt : ({r} : Finset (Fin (2 * n))).filter (· < r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx ↦ by simp_all
    simp [derivX_monom_of_mem (Finset.mem_singleton_self r), hfilt]
  · simp [hrs, derivX_monom_of_notMem (by simp [hrs] : r ∉ {s})]

private lemma derivX_genY_sq (n : ℕ) (j : Fin (2 * n)) :
    derivX n j (genY n * genY n) = 0 := by
  have h0 : derivX n j (genY n) = 0 := by
    rw [genY_eq_monom, derivX_monom_of_notMem (Finset.notMem_empty j)]
  simpa [h0] using
    (isSuperderivation_derivX n j).leibniz (genY_mem_superPolyParityGrading n) (genY n)

private lemma derivX_genX_pair (n : ℕ) (j : Fin (2 * n)) (k : Fin n) :
    derivX n j (genX n (oddCoord₂ k) * genX n (oddCoord₁ k)) =
      (if j = oddCoord₂ k then genX n (oddCoord₁ k) else 0) -
      (if j = oddCoord₁ k then genX n (oddCoord₂ k) else 0) := by
  have h := (isSuperderivation_derivX n j).leibniz
    (genX_mem_superPolyParityGrading n (oddCoord₂ k)) (genX n (oddCoord₁ k))
  simp only [derivX_genX, Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul,
    ← sub_eq_add_neg] at h
  rw [h]; split_ifs <;> simp

private lemma derivY_rSqPoly (n : ℕ) : derivY n (rSqPoly n) = (2 : ℂ) • genY n := by
  have hY2 : derivY n (genY n * genY n) = (2 : ℂ) • genY n := by
    simpa [derivY_genY, two_smul] using
      (isSuperderivation_derivY n).leibniz (genY_mem_superPolyParityGrading n) (genY n)
  have hX (k : Fin n) : derivY n (genX n (oddCoord₂ k) * genX n (oddCoord₁ k)) = 0 := by
    have h0 (a : Fin (2 * n)) : derivY n (genX n a) = 0 := by rw [genX_eq_monom, derivY_monom_zero]
    simpa [h0] using (isSuperderivation_derivY n).leibniz
      (genX_mem_superPolyParityGrading n (oddCoord₂ k)) (genX n (oddCoord₁ k))
  simp only [rSqPoly_def, map_sub, map_sum, map_smul, hY2, hX, smul_zero,
    Finset.sum_const_zero, sub_zero]

private lemma derivX_oddCoord₁_rSqPoly (n : ℕ) (i : Fin n) :
    derivX n (oddCoord₁ i) (rSqPoly n) = (2 : ℂ) • genX n (oddCoord₂ i) := by
  simp only [rSqPoly_def, map_sub, map_sum, map_smul, derivX_genY_sq, derivX_genX_pair,
    oddCoord₁_ne_oddCoord₂, oddCoord₁_inj, ↓reduceIte, zero_sub, smul_neg, Finset.sum_neg_distrib,
    sub_neg_eq_add, zero_add, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ]

private lemma derivX_oddCoord₂_rSqPoly (n : ℕ) (i : Fin n) :
    derivX n (oddCoord₂ i) (rSqPoly n) = -((2 : ℂ) • genX n (oddCoord₁ i)) := by
  simp only [rSqPoly_def, map_sub, map_sum, map_smul, derivX_genY_sq, derivX_genX_pair,
    oddCoord₂_ne_oddCoord₁, oddCoord₂_inj, ↓reduceIte, sub_zero, zero_sub, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ]

/-- Fundamental commutator `[∇^2, R^2] = 4 E + 2(1 - 2n)` (`CdCalculation.tex`, line 975). -/
theorem laplaceOp_comm_rSqOp (n : ℕ) :
    laplaceOp n * rSqOp n - rSqOp n * laplaceOp n =
      (4 : ℂ) • eulerOp n + (2 - 4 * (n : ℂ)) • (1 : Module.End ℂ (SuperPoly n)) := by
  refine LinearMap.ext fun p ↦ ?_
  have hr := rSqPoly_mem_superPolyParityGrading_zero n
  have hY : derivY n (derivY n (rSqPoly n * p)) - rSqPoly n * derivY n (derivY n p) =
      (4 : ℂ) • (mulY n (derivY n p)) + (2 : ℂ) • p := by
    have h1 (q : SuperPoly n) :
        derivY n (rSqPoly n * q) = (2 : ℂ) • (genY n * q) + rSqPoly n * derivY n q := by
      simpa [derivY_rSqPoly, smul_mul_assoc] using (isSuperderivation_derivY n).leibniz hr q
    have h2 : derivY n (genY n * p) = p + genY n * derivY n p := by
      simpa [derivY_genY] using
        (isSuperderivation_derivY n).leibniz (genY_mem_superPolyParityGrading n) p
    rw [h1 p, map_add, map_smul, h2, h1 (derivY n p), mulY_apply, smul_add,
      show (4 : ℂ) = 2 + 2 by norm_num, add_smul]; abel
  have hX (i : Fin n) :
      (2 : ℂ) • derivX n (oddCoord₂ i) (derivX n (oddCoord₁ i) (rSqPoly n * p)) -
        (2 : ℂ) • (rSqPoly n * derivX n (oddCoord₂ i) (derivX n (oddCoord₁ i) p)) =
      (4 : ℂ) • p - (4 : ℂ) • mulX n (oddCoord₁ i) (derivX n (oddCoord₁ i) p) -
        (4 : ℂ) • mulX n (oddCoord₂ i) (derivX n (oddCoord₂ i) p) := by
    have h1 : derivX n (oddCoord₁ i) (rSqPoly n * p) =
        (2 : ℂ) • (genX n (oddCoord₂ i) * p) + rSqPoly n * derivX n (oddCoord₁ i) p := by
      simpa [derivX_oddCoord₁_rSqPoly, Superalgebra.koszulSign_zero_right, smul_mul_assoc] using
        (isSuperderivation_derivX n (oddCoord₁ i)).leibniz hr p
    have h2 : derivX n (oddCoord₂ i) (genX n (oddCoord₂ i) * p) =
        p - genX n (oddCoord₂ i) * derivX n (oddCoord₂ i) p := by
      have h := (isSuperderivation_derivX n (oddCoord₂ i)).leibniz
        (genX_mem_superPolyParityGrading n (oddCoord₂ i)) p
      rw [derivX_genX] at h; simpa [Superalgebra.koszulSign_one_one, ← sub_eq_add_neg] using h
    have h3 : derivX n (oddCoord₂ i) (rSqPoly n * derivX n (oddCoord₁ i) p) =
        -((2 : ℂ) • (genX n (oddCoord₁ i) * derivX n (oddCoord₁ i) p)) +
          rSqPoly n * derivX n (oddCoord₂ i) (derivX n (oddCoord₁ i) p) := by
      simpa [derivX_oddCoord₂_rSqPoly, Superalgebra.koszulSign_zero_right, neg_mul,
        smul_mul_assoc] using
        (isSuperderivation_derivX n (oddCoord₂ i)).leibniz hr (derivX n (oddCoord₁ i) p)
    rw [← smul_sub, h1, map_add, map_smul, h2, h3, mulX_apply, mulX_apply]
    simp only [smul_sub, smul_add, smul_neg, smul_smul, show (2 : ℂ) * 2 = 4 by norm_num]; abel
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, rSqOp_apply_eq_mul, laplaceOp_def, LinearMap.comp_apply,
    LinearMap.sum_apply, eulerOp_def, mul_sub, Finset.mul_sum, mul_smul_comm]
  rw [sub_sub_sub_comm, hY, ← Finset.sum_sub_distrib]
  simp_rw [hX, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Finset.smul_sum,
    sum_fin_2n n (fun m ↦ mulX n m (derivX n m p)), smul_add, sub_smul, mul_comm (n : ℂ) 4]; abel

private lemma comm_add_scalar_smul {A : Type*} [Ring A] [Algebra ℂ A] (E T : A) (c s : ℂ) :
    (E + c • (1 : A)) * (s • T) - (s • T) * (E + c • (1 : A)) = s • (E * T - T * E) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_comm c s, smul_add, smul_sub]; abel

/-- First `sl_2(ℂ)` relation `[(1/2) R^2, -(1/2) ∇^2] = E + (1 - 2n)/2`
(`CdCalculation.tex`, line 213). -/
theorem sl2_bracket_rSq_laplace (n : ℕ) :
    ((1 / 2 : ℂ) • rSqOp n) * (-(1 / 2 : ℂ) • laplaceOp n) -
      (-(1 / 2 : ℂ) • laplaceOp n) * ((1 / 2 : ℂ) • rSqOp n) =
    eulerOp n + ((1 - 2 * (n : ℂ)) / 2) • (1 : Module.End ℂ (SuperPoly n)) := by
  have h1 : ((1 / 2 : ℂ) • rSqOp n) * (-(1 / 2 : ℂ) • laplaceOp n) -
        (-(1 / 2 : ℂ) • laplaceOp n) * ((1 / 2 : ℂ) • rSqOp n) =
      (1 / 4 : ℂ) • (laplaceOp n * rSqOp n - rSqOp n * laplaceOp n) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    simp only [show (1 / 2 : ℂ) * -(1 / 2 : ℂ) = -(1 / 4 : ℂ) by norm_num,
      show -(1 / 2 : ℂ) * (1 / 2 : ℂ) = -(1 / 4 : ℂ) by norm_num, neg_smul]; abel
  rw [h1, laplaceOp_comm_rSqOp, smul_add, smul_smul, smul_smul,
    show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_smul,
    show (1 / 4 : ℂ) * (2 - 4 * (n : ℂ)) = (1 - 2 * (n : ℂ)) / 2 by ring]

/-- Second `sl_2(ℂ)` relation `[E + (1 - 2n)/2, (1/2) R^2] = R^2`
(`CdCalculation.tex`, line 214). -/
theorem sl2_bracket_cartan_rSq (n : ℕ) :
    (eulerOp n + ((1 - 2 * (n : ℂ)) / 2) • (1 : Module.End ℂ (SuperPoly n))) *
        ((1 / 2 : ℂ) • rSqOp n) -
      ((1 / 2 : ℂ) • rSqOp n) *
        (eulerOp n + ((1 - 2 * (n : ℂ)) / 2) • (1 : Module.End ℂ (SuperPoly n))) =
    rSqOp n := by
  classical
  have heul : eulerOp n * rSqOp n - rSqOp n * eulerOp n = (2 : ℂ) • rSqOp n := by
    refine LinearMap.ext fun p ↦ ?_; rw [← sum_homogProj n p]
    simp only [map_sum, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := homogProj_mem n k p
    rw [eulerOp_apply_of_mem_homog (rSqOp_mapsTo_homog n k hk), eulerOp_apply_of_mem_homog hk,
      map_smul, Nat.cast_add, Nat.cast_ofNat, add_smul, add_sub_cancel_left]
  rw [comm_add_scalar_smul, heul, smul_smul]; norm_num

/-- Third `sl_2(ℂ)` relation `[E + (1 - 2n)/2, -(1/2) ∇^2] = ∇^2`
(`CdCalculation.tex`, line 215). -/
theorem sl2_bracket_cartan_laplace (n : ℕ) :
    (eulerOp n + ((1 - 2 * (n : ℂ)) / 2) • (1 : Module.End ℂ (SuperPoly n))) *
        (-(1 / 2 : ℂ) • laplaceOp n) -
      (-(1 / 2 : ℂ) • laplaceOp n) *
        (eulerOp n + ((1 - 2 * (n : ℂ)) / 2) • (1 : Module.End ℂ (SuperPoly n))) =
    laplaceOp n := by
  classical
  have heul : eulerOp n * laplaceOp n - laplaceOp n * eulerOp n = (-2 : ℂ) • laplaceOp n := by
    refine LinearMap.ext fun p ↦ ?_; rw [← sum_homogProj n p]
    simp only [map_sum, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := homogProj_mem n k p
    rcases k with _ | _ | k
    · rw [eulerOp_apply_of_mem_homog hk, laplaceOp_eq_zero_of_homog_zero hk, map_zero, map_smul,
        laplaceOp_eq_zero_of_homog_zero hk, smul_zero, sub_self, smul_zero]
    · rw [eulerOp_apply_of_mem_homog hk, laplaceOp_eq_zero_of_homog_one hk, map_zero, map_smul,
        laplaceOp_eq_zero_of_homog_one hk, smul_zero, sub_self, smul_zero]
    · rw [eulerOp_apply_of_mem_homog (laplaceOp_mapsTo_homog n k hk),
        eulerOp_apply_of_mem_homog hk, map_smul, ← sub_smul]; congr 1; push_cast; ring
  rw [comm_add_scalar_smul, heul, smul_smul]; norm_num

private lemma coordMul_oddIdx₁ (n : ℕ) (i : Fin n) (p : SuperPoly n) :
    coordMul n (oddIdx₁ i) p = genX n (oddCoord₁ i) * p := by
  rw [← oddCoord₁_succ, coordMul_succ, mulX_apply]

private lemma coordMul_oddIdx₂ (n : ℕ) (i : Fin n) (p : SuperPoly n) :
    coordMul n (oddIdx₂ i) p = genX n (oddCoord₂ i) * p := by
  rw [← oddCoord₂_succ, coordMul_succ, mulX_apply]

private lemma genX_mul_genX_anti (n : ℕ) (a b : Fin (2 * n)) :
    genX n a * genX n b = -(genX n b * genX n a) := by
  simpa [Superalgebra.koszulSign_one_one] using Superalgebra.IsSuperCommutative.mul_comm_koszul
    (genX_mem_superPolyParityGrading n a) (genX_mem_superPolyParityGrading n b)

private lemma genY_mul_genX_comm (n : ℕ) (a : Fin (2 * n)) :
    genY n * genX n a = genX n a * genY n := by
  simpa [Superalgebra.koszulSign_zero_left] using Superalgebra.IsSuperCommutative.mul_comm_koszul
    (genY_mem_superPolyParityGrading n) (genX_mem_superPolyParityGrading n a)

private lemma sum_double_anti {n : ℕ} (f : Fin n → Fin n → SuperPoly n)
    (hanti : ∀ i j, f j i = -f i j) : (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by
  have hswap : (∑ i : Fin n, ∑ j : Fin n, f i j) = -(∑ i : Fin n, ∑ j : Fin n, f i j) := by
    calc (∑ i : Fin n, ∑ j : Fin n, f i j)
        = ∑ j : Fin n, ∑ i : Fin n, f i j := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, -f j i :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hanti]
      _ = -(∑ j : Fin n, ∑ i : Fin n, f j i) := by simp [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) • (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hswap
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) (by simpa using h2)

/-- Every `gl(1|2n)` operator acts as a derivation on products whose left factor is even. -/
private lemma glAction_mul_of_even (n : ℕ)
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) {r : SuperPoly n}
    (hr : r ∈ superPolyParityGrading n 0) (p : SuperPoly n) :
    glAction n M (r * p) = glAction n M r * p + r * glAction n M p := by
  have hderiv (b : Fin (2 * n + 1)) :
      coordDeriv n b (r * p) = coordDeriv n b r * p + r * coordDeriv n b p := by
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩
    · simpa [Superalgebra.koszulSign_zero_right] using (isSuperderivation_derivY n).leibniz hr p
    · simpa [Superalgebra.koszulSign_zero_right] using (isSuperderivation_derivX n i).leibniz hr p
  have hmulR (a : Fin (2 * n + 1)) (q : SuperPoly n) :
      coordMul n a (q * p) = coordMul n a q * p := by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;> simp [mulY_apply, mulX_apply, mul_assoc]
  have hmulL (a : Fin (2 * n + 1)) (q : SuperPoly n) :
      coordMul n a (r * q) = r * coordMul n a q := by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · have hcomm : genY n * r = r * genY n := by
        simpa [Superalgebra.koszulSign_zero_right] using
          Superalgebra.IsSuperCommutative.mul_comm_koszul (genY_mem_superPolyParityGrading n) hr
      simp only [coordMul_zero, mulY_apply, ← mul_assoc, hcomm]
    · have hcomm : genX n i * r = r * genX n i := by
        simpa [Superalgebra.koszulSign_zero_right] using
          Superalgebra.IsSuperCommutative.mul_comm_koszul (genX_mem_superPolyParityGrading n i) hr
      simp only [coordMul_succ, mulX_apply, ← mul_assoc, hcomm]
  rw [glAction_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, hderiv, map_add,
    hmulR, hmulL, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]

/-- The quadratic invariant `rSqPoly n` is annihilated by `osp(1|2n)`. -/
private lemma glAction_rSqPoly_eq_zero (n : ℕ) (X : Osp n) :
    glAction n X.1 (rSqPoly n) = 0 := by
  rcases X with ⟨M, hM⟩
  obtain ⟨h00, h01, h02, h12, h21, h22⟩ := mem_ospSubmodule_iff_entries.mp hM
  rw [glAction_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  have hinner (a : Fin (2 * n + 1)) :
      (∑ b : Fin (2 * n + 1), M a b • coordMul n a (coordDeriv n b (rSqPoly n))) =
        (2 : ℂ) • (M a 0 • coordMul n a (genY n) +
          (∑ k : Fin n, M a (oddIdx₁ k) • coordMul n a (genX n (oddCoord₂ k))) -
          (∑ k : Fin n, M a (oddIdx₂ k) • coordMul n a (genX n (oddCoord₁ k)))) := by
    rw [sum_fin_1_2n]
    simp only [coordDeriv_zero, derivY_rSqPoly, ← oddCoord₁_succ, ← oddCoord₂_succ,
      coordDeriv_succ, derivX_oddCoord₁_rSqPoly, derivX_oddCoord₂_rSqPoly, map_neg, map_smul,
      smul_neg, smul_comm (M a _) (2 : ℂ), ← Finset.smul_sum, Finset.sum_neg_distrib, smul_add,
      sub_eq_add_neg]
  simp_rw [hinner, ← Finset.smul_sum]
  refine (smul_eq_zero_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)).mpr ?_
  rw [sum_fin_1_2n]
  simp only [h00, zero_smul, zero_add, coordMul_zero, mulY_apply, coordMul_oddIdx₁,
    coordMul_oddIdx₂, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hy : (∑ k : Fin n, M 0 (oddIdx₁ k) • (genY n * genX n (oddCoord₂ k))) -
      (∑ k : Fin n, M 0 (oddIdx₂ k) • (genY n * genX n (oddCoord₁ k))) =
    -(∑ i : Fin n, M (oddIdx₂ i) 0 • (genX n (oddCoord₂ i) * genY n)) -
      (∑ i : Fin n, M (oddIdx₁ i) 0 • (genX n (oddCoord₁ i) * genY n)) := by
    simp only [h01, h02, neg_smul, Finset.sum_neg_distrib, genY_mul_genX_comm]
  have hs1 : (∑ i : Fin n, ∑ k : Fin n,
      M (oddIdx₁ i) (oddIdx₂ k) • (genX n (oddCoord₁ i) * genX n (oddCoord₁ k))) = 0 :=
    sum_double_anti _ fun i k ↦ by rw [h12 k i, genX_mul_genX_anti n _ _, smul_neg]
  have hs2 : (∑ i : Fin n, ∑ k : Fin n,
      M (oddIdx₂ i) (oddIdx₁ k) • (genX n (oddCoord₂ i) * genX n (oddCoord₂ k))) = 0 :=
    sum_double_anti _ fun i k ↦ by rw [h21 k i, genX_mul_genX_anti n _ _, smul_neg]
  have hs3 : (∑ i : Fin n, ∑ k : Fin n,
        M (oddIdx₂ i) (oddIdx₂ k) • (genX n (oddCoord₂ i) * genX n (oddCoord₁ k))) =
      (∑ i : Fin n, ∑ k : Fin n,
        M (oddIdx₁ i) (oddIdx₁ k) • (genX n (oddCoord₁ i) * genX n (oddCoord₂ k))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [h22 i k, genX_mul_genX_anti n (oddCoord₂ k) (oddCoord₁ i), neg_smul, smul_neg, neg_neg]
  rw [hy, hs1, hs2, hs3]; abel

/-- Multiplication by `R^2` commutes with the action of `osp(1|2n)`
(`CdCalculation.tex`, line 217). -/
theorem rSqOp_comm_osp (n : ℕ) (X : Osp n) :
    rSqOp n * glAction n X.1 = glAction n X.1 * rSqOp n := by
  refine LinearMap.ext fun p ↦ ?_
  change rSqOp n (glAction n X.1 p) = glAction n X.1 (rSqOp n p)
  rw [rSqOp_apply_eq_mul, rSqOp_apply_eq_mul,
    glAction_mul_of_even n X.1 (rSqPoly_mem_superPolyParityGrading_zero n) p,
    glAction_rSqPoly_eq_zero n X, zero_mul, zero_add]

/-! ### Inductive commutator `∇^2 (R^{2t} w)` (`LapRRel`) and Fischer decomposition -/

/-- Base step `t = 1` of Lemma 5.1 (`LapRRel`):
`∇^2 (R^2 w) = (4k + 2(1 - 2n)) w + R^2 ∇^2 w` for `w ∈ 𝒫^k(V)`
(`CdCalculation.tex`, line 977). -/
theorem laplaceOp_rSqOp_apply {n k : ℕ} {w : SuperPoly n} (hw : w ∈ superPolyHomog n k) :
    laplaceOp n (rSqOp n w) =
      ((4 * (k : ℂ) + 2 * (1 - 2 * (n : ℂ))) • w) + rSqOp n (laplaceOp n w) := by
  have h := LinearMap.congr_fun (laplaceOp_comm_rSqOp n) w
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self, eulerOp_apply_of_mem_homog hw] at h
  rw [eq_add_of_sub_eq h, smul_smul, ← add_smul]; congr 1; ring

/-- Lemma 5.1 (`LapRRel`): for `w ∈ 𝒫^k(V)` and `t : ℕ`,
`∇^2 (R^{2t} w) = 2t (2k + 1 - 2n + 2(t - 1)) R^{2(t-1)} w + R^{2t} ∇^2 w`. -/
theorem laplaceOp_rSqOp_pow_apply {n k : ℕ} {w : SuperPoly n} (hw : w ∈ superPolyHomog n k)
    (t : ℕ) :
    laplaceOp n ((rSqOp n ^ t) w) =
      (2 * (t : ℂ) * (2 * (k : ℂ) + 1 - 2 * (n : ℂ) + 2 * ((t : ℂ) - 1))) •
        ((rSqOp n ^ (t - 1)) w) +
      (rSqOp n ^ t) (laplaceOp n w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rSqOp_pow_succ_apply, laplaceOp_rSqOp_apply (rSqOp_pow_mapsTo_homog n k t hw), ih,
      map_add, map_smul, ← rSqOp_pow_succ_apply]
    rcases t with _ | t
    · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_smul, zero_add, Nat.sub_self, pow_zero,
        one_apply_eq_self]
      congr 1; push_cast; ring
    · simp only [Nat.add_sub_cancel]
      rw [← rSqOp_pow_succ_apply, ← add_assoc, ← add_smul]; congr 1; push_cast; ring

/-- Subspace `ℋ = ker(∇^2)` of harmonic superpolynomials (`CdCalculation.tex`, line 217). -/
noncomputable def harmonicSubspace (n : ℕ) : Submodule ℂ (SuperPoly n) :=
  LinearMap.ker (laplaceOp n)
theorem harmonicSubspace_def (n : ℕ) : harmonicSubspace n = LinearMap.ker (laplaceOp n) := rfl
@[simp] theorem mem_harmonicSubspace_iff {n : ℕ} {p : SuperPoly n} :
    p ∈ harmonicSubspace n ↔ laplaceOp n p = 0 := Iff.rfl

/-- Homogeneous harmonic subspace `ℋ_k = 𝒫^k(V) ∩ ℋ` (`CdCalculation.tex`, line 217). -/
noncomputable def harmonicHomog (n k : ℕ) : Submodule ℂ (SuperPoly n) :=
  superPolyHomog n k ⊓ harmonicSubspace n
theorem harmonicHomog_def (n k : ℕ) :
    harmonicHomog n k = superPolyHomog n k ⊓ harmonicSubspace n := rfl
@[simp] theorem mem_harmonicHomog_iff {n k : ℕ} {p : SuperPoly n} :
    p ∈ harmonicHomog n k ↔ p ∈ superPolyHomog n k ∧ laplaceOp n p = 0 := Iff.rfl

private lemma fischer_coeff_ne_zero (n m t : ℕ) (ht : 1 ≤ t) :
    (2 * (t : ℂ) * (2 * (m : ℂ) + 1 - 2 * (n : ℂ) + 2 * ((t : ℂ) - 1))) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))) fun h0 ↦ ?_
  have hz : (2 * ((m : ℤ) + (t : ℤ)) - 2 * (n : ℤ) - 1 : ℤ) = 0 :=
    Int.cast_eq_zero.mp (show ((2 * ((m : ℤ) + (t : ℤ)) - 2 * (n : ℤ) - 1 : ℤ) : ℂ) = 0 by
      push_cast; rw [← h0]; ring)
  omega

private lemma fischer_cons_props (n k : ℕ) (h0 : SuperPoly n) (h : Fin (k / 2 + 1) → SuperPoly n)
    (hh0 : h0 ∈ harmonicHomog n (k + 2)) (hh : ∀ m, h m ∈ harmonicHomog n (k - 2 * m.val)) :
    let hdiv : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
    let h' : Fin ((k + 2) / 2 + 1) → SuperPoly n := fun j ↦ Fin.cases h0 h (finCongr hdiv j)
    (∀ j, h' j ∈ harmonicHomog n ((k + 2) - 2 * j.val)) ∧
    (∑ j : Fin ((k + 2) / 2 + 1), (rSqOp n ^ j.val) (h' j)) =
      h0 + ∑ m : Fin (k / 2 + 1), (rSqOp n ^ (m.val + 1)) (h m) := by
  have hdiv : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
  refine ⟨fun j ↦ ?_, ?_⟩
  · obtain ⟨j', rfl⟩ := (finCongr hdiv).symm.surjective j
    simp only [Equiv.apply_symm_apply]
    rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨m, rfl⟩
    · simpa only [Fin.cases_zero, finCongr_symm_apply, Fin.val_cast, Fin.val_zero, mul_zero,
        Nat.sub_zero] using hh0
    · rw [Fin.cases_succ, show (k + 2) - 2 * ((finCongr hdiv).symm m.succ).val = k - 2 * m.val by
        simp; omega]; exact hh m
  · rw [← Equiv.sum_comp (finCongr hdiv).symm, Fin.sum_univ_succ]
    simp only [Equiv.apply_symm_apply, Fin.cases_zero, Fin.cases_succ]
    simp only [finCongr_symm_apply, Fin.val_cast, Fin.val_zero, pow_zero, one_apply_eq_self,
      Fin.val_succ]

/-- Simultaneous existence and uniqueness of the Fischer decomposition on `𝒫^k(V)`
(Lemma 2.3, `FischerDecomp`). -/
theorem fischer_decomp_and_unique (n k : ℕ) :
    (∀ u ∈ superPolyHomog n k, ∃ h : Fin (k / 2 + 1) → SuperPoly n,
      (∀ j, h j ∈ harmonicHomog n (k - 2 * j.val)) ∧
      u = ∑ j : Fin (k / 2 + 1), (rSqOp n ^ j.val) (h j)) ∧
    (∀ h : Fin (k / 2 + 1) → SuperPoly n,
      (∀ j, h j ∈ harmonicHomog n (k - 2 * j.val)) →
      (∑ j : Fin (k / 2 + 1), (rSqOp n ^ j.val) (h j)) = 0 → ∀ j, h j = 0) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact ⟨fun u hu ↦ ⟨fun _ ↦ u, fun j ↦ by fin_cases j; exact ⟨hu,
          laplaceOp_eq_zero_of_homog_zero hu⟩, by simp⟩,
        fun h _ hsum j ↦ by fin_cases j; simpa using hsum⟩
    · exact ⟨fun u hu ↦ ⟨fun _ ↦ u, fun j ↦ by fin_cases j; exact ⟨hu,
          laplaceOp_eq_zero_of_homog_one hu⟩, by simp⟩,
        fun h _ hsum j ↦ by fin_cases j; simpa using hsum⟩
    · obtain ⟨ih_ex, ih_un⟩ := ih k (by omega)
      have hdiv : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
      let c : Fin (k / 2 + 1) → ℂ := fun m ↦ 2 * ((m.val + 1 : ℕ) : ℂ) *
        (2 * ((k - 2 * m.val : ℕ) : ℂ) + 1 - 2 * (n : ℂ) + 2 * (((m.val + 1 : ℕ) : ℂ) - 1))
      have hc_ne (m : Fin (k / 2 + 1)) : c m ≠ 0 :=
        fischer_coeff_ne_zero n (k - 2 * m.val) (m.val + 1) (by omega)
      constructor
      · intro u hu
        obtain ⟨g, hg_mem, hg_eq⟩ := ih_ex (laplaceOp n u) (laplaceOp_mapsTo_homog n k hu)
        let h_tail : Fin (k / 2 + 1) → SuperPoly n := fun m ↦ (c m)⁻¹ • g m
        let h0 : SuperPoly n := u - ∑ m : Fin (k / 2 + 1), (rSqOp n ^ (m.val + 1)) (h_tail m)
        have hlap_h0 : laplaceOp n h0 = 0 := by
          simp only [h0, map_sub, map_sum]
          have hterm (m : Fin (k / 2 + 1)) :
              laplaceOp n ((rSqOp n ^ (m.val + 1)) (h_tail m)) = (rSqOp n ^ m.val) (g m) := by
            rw [show (rSqOp n ^ (m.val + 1)) (h_tail m) = (c m)⁻¹ • (rSqOp n ^ (m.val + 1)) (g m)
              from map_smul _ _ _, map_smul, laplaceOp_rSqOp_pow_apply (hg_mem m).1 (m.val + 1),
              (hg_mem m).2, map_zero, add_zero, Nat.add_sub_cancel]
            change (c m)⁻¹ • (c m • (rSqOp n ^ m.val) (g m)) = (rSqOp n ^ m.val) (g m)
            rw [smul_smul, inv_mul_cancel₀ (hc_ne m), one_smul]
          simp_rw [hterm, ← hg_eq, sub_self]
        have hh0_mem : h0 ∈ harmonicHomog n (k + 2) := by
          refine ⟨sub_mem hu (Submodule.sum_mem _ fun m _ ↦ ?_), hlap_h0⟩
          have hdeg : k - 2 * m.val + 2 * (m.val + 1) = k + 2 := by have hm := m.isLt; omega
          have hmem := rSqOp_pow_mapsTo_homog n (k - 2 * m.val) (m.val + 1)
            (Submodule.smul_mem _ (c m)⁻¹ (hg_mem m).1)
          rwa [hdeg] at hmem
        obtain ⟨hmem, heq⟩ := fischer_cons_props n k h0 h_tail hh0_mem
          fun m ↦ Submodule.smul_mem _ (c m)⁻¹ (hg_mem m)
        exact ⟨_, hmem, by rw [heq]; dsimp only [h0]; abel⟩
      · intro h hh_mem hsum
        have hh_succ (m : Fin (k / 2 + 1)) :
            h (Fin.cast hdiv.symm m.succ) ∈ harmonicHomog n (k - 2 * m.val) := by
          have hm := hh_mem (Fin.cast hdiv.symm m.succ)
          rwa [show (k + 2) - 2 * (Fin.cast hdiv.symm m.succ).val = k - 2 * m.val by
            simp; omega] at hm
        have hlap := congrArg (laplaceOp n) hsum
        rw [map_zero, map_sum, ← Equiv.sum_comp (finCongr hdiv).symm, Fin.sum_univ_succ] at hlap
        simp only [finCongr_symm_apply, Fin.val_cast, Fin.val_zero, pow_zero,
          one_apply_eq_self, Fin.val_succ] at hlap
        rw [(hh_mem _).2, zero_add] at hlap
        have hterm (m : Fin (k / 2 + 1)) :
            laplaceOp n ((rSqOp n ^ (m.val + 1)) (h (Fin.cast hdiv.symm m.succ))) =
              (rSqOp n ^ m.val) (c m • h (Fin.cast hdiv.symm m.succ)) := by
          rw [laplaceOp_rSqOp_pow_apply (hh_succ m).1 (m.val + 1), (hh_succ m).2, map_zero,
            add_zero, Nat.add_sub_cancel, map_smul]
        simp_rw [hterm] at hlap
        have htail_zero (m : Fin (k / 2 + 1)) : h (Fin.cast hdiv.symm m.succ) = 0 :=
          smul_right_injective _ (hc_ne m) (by
            simpa using ih_un (fun m ↦ c m • h (Fin.cast hdiv.symm m.succ))
              (fun m ↦ Submodule.smul_mem _ _ (hh_succ m)) hlap m)
        have hh0_zero : h (Fin.cast hdiv.symm 0) = 0 := by
          rw [← Equiv.sum_comp (finCongr hdiv).symm, Fin.sum_univ_succ] at hsum
          simp only [finCongr_symm_apply, Fin.val_cast, Fin.val_zero, pow_zero,
            one_apply_eq_self, Fin.val_succ, htail_zero, map_zero,
            Finset.sum_const_zero, add_zero] at hsum
          exact hsum
        intro j; obtain ⟨j', rfl⟩ := (finCongr hdiv).symm.surjective j
        simp only [finCongr_symm_apply]
        rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨m, rfl⟩
        · exact hh0_zero
        · exact htail_zero m

private lemma fischer_shift_zero (n k : ℕ) (h0 : SuperPoly n) (h : Fin (k / 2 + 1) → SuperPoly n)
    (hh0 : h0 ∈ harmonicHomog n (k + 2)) (hh : ∀ m, h m ∈ harmonicHomog n (k - 2 * m.val))
    (hsum : h0 + ∑ m : Fin (k / 2 + 1), (rSqOp n ^ (m.val + 1)) (h m) = 0) :
    h0 = 0 ∧ ∀ m, h m = 0 := by
  have hdiv : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
  obtain ⟨hmem, heq⟩ := fischer_cons_props n k h0 h hh0 hh
  have hun := (fischer_decomp_and_unique n (k + 2)).2 _ hmem (heq.trans hsum)
  exact ⟨by simpa using hun ((finCongr hdiv).symm 0),
    fun m ↦ by simpa using hun ((finCongr hdiv).symm m.succ)⟩

/-- `rSqOp n` is injective on each homogeneous subspace `superPolyHomog n k`. -/
theorem rSqOp_inj_on_homog (n k : ℕ) {w : SuperPoly n} (hw : w ∈ superPolyHomog n k)
    (hr : rSqOp n w = 0) : w = 0 := by
  obtain ⟨h, hh_mem, hw_eq⟩ := (fischer_decomp_and_unique n k).1 w hw
  have hsum : (0 : SuperPoly n) + ∑ m : Fin (k / 2 + 1), (rSqOp n ^ (m.val + 1)) (h m) = 0 := by
    rw [zero_add]; simp_rw [rSqOp_pow_succ_apply, ← map_sum, ← hw_eq, hr]
  have hm0 := (fischer_shift_zero n k 0 h (zero_mem _) hh_mem hsum).2
  rw [hw_eq]; exact Finset.sum_eq_zero fun m _ ↦ by rw [hm0 m, map_zero]

/-- `rSqOp n` is injective on all of `SuperPoly n`. -/
theorem rSqOp_injective (n : ℕ) : Function.Injective (rSqOp n) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro p hp
  rw [LinearMap.mem_ker] at hp; rw [← sum_homogProj n p]
  refine Finset.sum_eq_zero fun k hk_mem ↦ ?_
  have hk := homogProj_mem n k p
  have hdecomp : DirectSum.decompose (superPolyHomog n) (rSqOp n p) (k + 2) =
      ⟨rSqOp n (homogProj n k p), rSqOp_mapsTo_homog n k hk⟩ := by
    conv_lhs => rw [← sum_homogProj n p, map_sum, DirectSum.decompose_sum]
    rw [DFinsupp.finsetSum_apply]
    have hterm (m : ℕ) :
        DirectSum.decompose (superPolyHomog n) (rSqOp n (homogProj n m p)) (k + 2) =
          if m = k then ⟨rSqOp n (homogProj n k p), rSqOp_mapsTo_homog n k hk⟩ else 0 := by
      rw [DirectSum.decompose_of_mem (superPolyHomog n)
        (rSqOp_mapsTo_homog n m (homogProj_mem n m p))]
      by_cases hmk : m = k
      · subst hmk; simp
      · simp only [hmk, ↓reduceIte]; exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    simp_rw [hterm]; simp [hk_mem]
  have h0 := congrArg Subtype.val hdecomp
  rw [hp, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero] at h0
  exact rSqOp_inj_on_homog n k hk h0.symm

/-- Fischer decomposition (Lemma 2.3, `FischerDecomp`, case `k ≤ 2n + 1`):
`𝒫^k(V)` is the internal direct sum of `R^{2j} ℋ_{k - 2j}` for `0 ≤ j ≤ ⌊k / 2⌋`. -/
theorem fischer_isInternal (n k : ℕ) :
    DirectSum.IsInternal
      (fun j : Fin (k / 2 + 1) ↦
        (Submodule.map (rSqOp n ^ j.val) (harmonicHomog n (k - 2 * j.val))).comap
          (superPolyHomog n k).subtype) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hsum j hj
    have hcoeff (m : Fin (k / 2 + 1)) : ∃ h : SuperPoly n, h ∈ harmonicHomog n (k - 2 * m.val) ∧
        (rSqOp n ^ m.val) h = if m ∈ s then (v m : SuperPoly n) else 0 := by
      by_cases hm : m ∈ s
      · obtain ⟨h, hh, heq⟩ := hv m hm; exact ⟨h, hh, by simp [hm, heq]⟩
      · exact ⟨0, zero_mem _, by simp [hm]⟩
    choose h hh_mem hh_eq using hcoeff
    have hsum' : (∑ m : Fin (k / 2 + 1), (rSqOp n ^ m.val) (h m)) = 0 := by
      simp_rw [hh_eq, Finset.sum_ite_mem, Finset.univ_inter]
      simpa using congrArg Subtype.val hsum
    have hj0 := (fischer_decomp_and_unique n k).2 h hh_mem hsum' j
    ext; have hveq := hh_eq j; simp only [hj, ↓reduceIte, hj0, map_zero] at hveq; exact hveq.symm
  · rw [eq_top_iff]; rintro ⟨u, hu⟩ _
    obtain ⟨h, hh_mem, hu_eq⟩ := (fischer_decomp_and_unique n k).1 u hu
    have hpow_mem (j : Fin (k / 2 + 1)) : (rSqOp n ^ j.val) (h j) ∈ superPolyHomog n k := by
      have hdeg : k - 2 * j.val + 2 * j.val = k := by have hj := j.isLt; omega
      have hmem := rSqOp_pow_mapsTo_homog n (k - 2 * j.val) j.val (hh_mem j).1
      rwa [hdeg] at hmem
    have heq_sub : (⟨u, hu⟩ : ↥(superPolyHomog n k)) =
        ∑ j : Fin (k / 2 + 1), ⟨(rSqOp n ^ j.val) (h j), hpow_mem j⟩ := by ext; simp [hu_eq]
    rw [heq_sub]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j ⟨h j, hh_mem j, rfl⟩

/-- Dimension of `superPolyHomog n m` equals `2^{2n}` whenever `2 * n ≤ m`. -/
theorem finrank_superPolyHomog_of_ge (n m : ℕ) (hm : 2 * n ≤ m) :
    Module.finrank ℂ (superPolyHomog n m) = 2 ^ (2 * n) := by
  rw [Module.finrank_eq_nat_card_basis (superPolyHomogBasis n m)]
  have heq : {q : ℕ × Finset (Fin (2 * n)) // q.1 + q.2.card = m} ≃ Finset (Fin (2 * n)) :=
    { toFun := fun q ↦ q.1.2
      invFun := fun S ↦ ⟨(m - S.card, S), by
        dsimp only; have hs : S.card ≤ 2 * n := le_trans (Finset.card_le_univ S) (by simp); omega⟩
      left_inv := fun ⟨⟨a, S⟩, h⟩ ↦ Subtype.ext (Prod.ext (by dsimp only at h ⊢; omega) rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]

/-- Fischer decomposition (Lemma 2.3, `FischerDecomp`, case `k > 2n + 1`):
`𝒫^k(V) = R^2 𝒫^{k - 2}(V)` whenever `2 * n + 1 < k`. -/
theorem superPolyHomog_eq_rSq_of_gt (n k : ℕ) (hk : 2 * n + 1 < k) :
    superPolyHomog n k = Submodule.map (rSqOp n) (superPolyHomog n (k - 2)) := by
  refine le_antisymm ?_ fun _ ⟨v, hv, h⟩ ↦
    h ▸ (by omega : k - 2 + 2 = k) ▸ rSqOp_mapsTo_homog n _ hv
  let f : ↥(superPolyHomog n (k - 2)) →ₗ[ℂ] ↥(superPolyHomog n k) :=
    (rSqOp n).restrict fun p hp ↦ (by omega : k - 2 + 2 = k) ▸ rSqOp_mapsTo_homog n (k - 2) hp
  have hinj : Function.Injective f := fun _ _ hxy ↦
    Subtype.ext (rSqOp_injective n (congrArg Subtype.val hxy))
  have hfr : Module.finrank ℂ (superPolyHomog n (k - 2)) =
      Module.finrank ℂ (superPolyHomog n k) := by
    rw [finrank_superPolyHomog_of_ge n (k - 2) (by omega),
      finrank_superPolyHomog_of_ge n k (by omega)]
  intro u hu
  obtain ⟨⟨v, hv⟩, hfv⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj ⟨u, hu⟩
  exact ⟨v, hv, congrArg Subtype.val hfv⟩

/-- There are no nonzero harmonic superpolynomials of degree `k > 2n + 1`. -/
theorem harmonicHomog_eq_bot_of_gt (n k : ℕ) (hk : 2 * n + 1 < k) :
    harmonicHomog n k = ⊥ := by
  rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]
  have hu_mem : u ∈ superPolyHomog n k := hu.1
  rw [superPolyHomog_eq_rSq_of_gt n k hk, Submodule.mem_map] at hu_mem
  obtain ⟨v, hv, rfl⟩ := hu_mem
  have hru : rSqOp n v ∈ harmonicHomog n ((k - 2) + 2) := (by omega : k - 2 + 2 = k) ▸ hu
  obtain ⟨h, hh_mem, hv_eq⟩ := (fischer_decomp_and_unique n (k - 2)).1 v hv
  have hsum : -rSqOp n v + ∑ m : Fin ((k - 2) / 2 + 1), (rSqOp n ^ (m.val + 1)) (h m) = 0 := by
    simp_rw [rSqOp_pow_succ_apply, ← map_sum, ← hv_eq, neg_add_cancel]
  exact neg_eq_zero.mp (fischer_shift_zero n (k - 2) (-rSqOp n v) h (neg_mem hru) hh_mem hsum).1

end Papers.arxiv_2011_08357
