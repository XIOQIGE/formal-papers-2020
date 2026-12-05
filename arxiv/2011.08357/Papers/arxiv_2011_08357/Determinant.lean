module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2011_08357.Matrices

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Factorization of `det(M_d)` and Non-Vanishing at `x = n`

Polynomial divisibility, column-reduced matrices `M_{d, s}`, exact linear-factor decomposition of
`det(M_d)` over `ℚ[X]`, and non-vanishing of `det(M_d)(n)` from Section 4 of Dene Lepine,
*Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
`\frak{osp}(1|2n)`* (`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- **Linear divisibility of entry differences**: `halfRootPoly`, `dvd_lambdaEntryPolyRat_sub`,
  `dvd_lambdaEntryPolyRat_sub_of_sum`.
- **Column-reduced matrices `M_{d, s}`**: `partnerNu`, `lambdaEntryPolyS`, `matrixMds`,
  `det_matrixMds`, `dvd_det_matrixMd`.
- **Exact factorization and evaluation at `n`**: `det_matrixMd_eq`,
  `eval_det_matrixMd_rat_nat_ne_zero`, `eval_det_matrixMd_nat_ne_zero`,
  `aeval_det_matrixMd_nat_ne_zero`, `isUnit_det_matrixMd_eval_nat`.

## Source correspondence

- §4 (`lines 604–615`, `FactorLambda`): `dvd_lambdaEntryPolyRat_sub`,
  `dvd_lambdaEntryPolyRat_sub_of_sum`.
- §4 (`lines 656–682`, `Matrixds`, `detMatrixds`): `partnerNu`, `lambdaEntryPolyS`, `matrixMds`,
  `det_matrixMds`, `dvd_det_matrixMd`.
- §4 (`lines 922–940`, `MainTheorem`): `det_matrixMd_eq`, `eval_det_matrixMd_nat_ne_zero`,
  `aeval_det_matrixMd_nat_ne_zero`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2011_08357

/-! ### Linear divisibility of `λ_{μ, ν}(x) - λ_{μ, ν'}(x)` -/

/-- Linear polynomial `X - C (s / 2)` in `ℚ[X]`. -/
noncomputable def halfRootPoly (s : ℕ) : Polynomial ℚ :=
  Polynomial.X - Polynomial.C ((s : ℚ) / 2)

theorem halfRootPoly_def (s : ℕ) :
    halfRootPoly s = Polynomial.X - Polynomial.C ((s : ℚ) / 2) := rfl

theorem halfRootPoly_monic (s : ℕ) : (halfRootPoly s).Monic :=
  Polynomial.monic_X_sub_C _

@[simp]
theorem halfRootPoly_natDegree (s : ℕ) : (halfRootPoly s).natDegree = 1 :=
  Polynomial.natDegree_X_sub_C _

theorem isCoprime_halfRootPoly {s₁ s₂ : ℕ} (h : s₁ ≠ s₂) :
    IsCoprime (halfRootPoly s₁) (halfRootPoly s₂) := by
  have hne : ((s₂ : ℚ) / 2) - ((s₁ : ℚ) / 2) ≠ 0 := by
    intro heq
    have hcast : (s₁ : ℚ) = (s₂ : ℚ) := by linarith
    exact h (Nat.cast_injective hcast)
  refine ⟨Polynomial.C (((s₂ : ℚ) / 2 - (s₁ : ℚ) / 2)⁻¹),
    -Polynomial.C (((s₂ : ℚ) / 2 - (s₁ : ℚ) / 2)⁻¹), ?_⟩
  simp only [halfRootPoly_def]
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, ← map_sub, ← map_mul,
    inv_mul_cancel₀ hne, map_one]

private lemma linearQuadPoly_sub_eq (a b : ℚ) :
    ((2 * Polynomial.X + 1) * Polynomial.C a - Polynomial.C (a ^ 2)) -
      ((2 * Polynomial.X + 1) * Polynomial.C b - Polynomial.C (b ^ 2)) =
    2 * (Polynomial.C a - Polynomial.C b) *
      (Polynomial.X - Polynomial.C ((a + b - 1) / 2)) := by
  have hc : Polynomial.C ((a + b - 1) / 2) =
      (Polynomial.C a + Polynomial.C b - 1) * Polynomial.C (1 / 2 : ℚ) := by
    rw [div_eq_mul_inv, one_div, map_mul, map_sub, map_add, map_one]
  rw [hc, Polynomial.C_pow, Polynomial.C_pow]
  have h2 : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
    rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
  calc
    ((2 * Polynomial.X + 1) * Polynomial.C a - Polynomial.C a ^ 2) -
        ((2 * Polynomial.X + 1) * Polynomial.C b - Polynomial.C b ^ 2)
      = (Polynomial.C a - Polynomial.C b) *
          (2 * Polynomial.X - (Polynomial.C a + Polynomial.C b - 1)) := by ring
    _ = (Polynomial.C a - Polynomial.C b) *
          (2 * Polynomial.X - (Polynomial.C a + Polynomial.C b - 1) *
            (Polynomial.C (1 / 2 : ℚ) * 2)) := by rw [h2, mul_one]
    _ = 2 * (Polynomial.C a - Polynomial.C b) *
          (Polynomial.X - (Polynomial.C a + Polynomial.C b - 1) * Polynomial.C (1 / 2 : ℚ)) := by
          ring

/-- Lemma 4.1 (`FactorLambda`): for `ν ≠ ν'` of the same size,
`X - (ℓ_ν + ℓ_{ν'} - 1) / 2` divides `λ_{μ, ν}(X) - λ_{μ, ν'}(X)` in `ℚ[X]`. -/
theorem dvd_lambdaEntryPolyRat_sub {n : ℕ} (μ ν ν' : ℕ × ℕ)
    (hsz : ν.1 + ν.2 = ν'.1 + ν'.2) :
    (Polynomial.X -
      Polynomial.C (((ellCoeff n ν : ℚ) + (ellCoeff n ν' : ℚ) - 1) / 2)) ∣
        (lambdaEntryPolyRat n μ ν - lambdaEntryPolyRat n μ ν') := by
  have hsz' : (ν.1 : ℚ) + (ν.2 : ℚ) = (ν'.1 : ℚ) + (ν'.2 : ℚ) := by exact_mod_cast hsz
  rw [lambdaEntryPolyRat_eq, lambdaEntryPolyRat_eq, hsz', ← sub_mul]
  refine dvd_mul_of_dvd_left ?_ _
  have hdvd := sub_dvd_pow_sub_pow
    ((2 * Polynomial.X + 1) * Polynomial.C (ellCoeff n ν : ℚ) -
      Polynomial.C ((ellCoeff n ν : ℚ) ^ 2))
    ((2 * Polynomial.X + 1) * Polynomial.C (ellCoeff n ν' : ℚ) -
      Polynomial.C ((ellCoeff n ν' : ℚ) ^ 2)) μ.2
  rw [linearQuadPoly_sub_eq] at hdvd
  exact dvd_trans (dvd_mul_left _ _) hdvd

/-- Corollary of `dvd_lambdaEntryPolyRat_sub` when `ℓ_ν + ℓ_{ν'} = s + 1`. -/
theorem dvd_lambdaEntryPolyRat_sub_of_sum {n s : ℕ} (μ ν ν' : ℕ × ℕ)
    (hsz : ν.1 + ν.2 = ν'.1 + ν'.2) (hsum : ellCoeff n ν + ellCoeff n ν' = s + 1) :
    halfRootPoly s ∣ (lambdaEntryPolyRat n μ ν - lambdaEntryPolyRat n μ ν') := by
  have hcast : ((ellCoeff n ν : ℚ) + (ellCoeff n ν' : ℚ) - 1) / 2 = (s : ℚ) / 2 := by
    have h1 : (ellCoeff n ν : ℚ) + (ellCoeff n ν' : ℚ) = (s : ℚ) + 1 := by exact_mod_cast hsum
    linarith
  simpa only [halfRootPoly_def, ← hcast] using dvd_lambdaEntryPolyRat_sub μ ν ν' hsz

/-! ### Column-reduced matrices `M_{d, s}` and root multiplicity bounds -/

/-- The unique partner `ν' ∈ Λ_{d,n}^*` with `|ν'| = |ν|`, `ℓ_{ν'} < ℓ_ν`, and
`ℓ_ν + ℓ_{ν'} = s + 1`, when one exists. -/
noncomputable def partnerNu (d n s : ℕ) (ν : ℕ × ℕ) : Option (ℕ × ℕ) := by
  classical
  exact if h : ∃ ν' ∈ dualLambdaSet d n,
      ν.1 + ν.2 = ν'.1 + ν'.2 ∧ ellCoeff n ν' < ellCoeff n ν ∧
        ellCoeff n ν + ellCoeff n ν' = s + 1
    then some (Classical.choose h) else none

theorem partnerNu_eq_some_iff {d n s : ℕ} {ν ν' : ℕ × ℕ} :
    partnerNu d n s ν = some ν' ↔
      ν' ∈ dualLambdaSet d n ∧ ν.1 + ν.2 = ν'.1 + ν'.2 ∧
        ellCoeff n ν' < ellCoeff n ν ∧ ellCoeff n ν + ellCoeff n ν' = s + 1 := by
  classical
  simp only [partnerNu]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact Classical.choose_spec h
    · intro h'
      have hc := Classical.choose_spec h
      exact eq_of_partner_eq hc.1 h'.1 hc.2.1 h'.2.1 hc.2.2.2 h'.2.2.2
  · simp only [false_iff]
    intro h'
    exact h ⟨ν', h'⟩

theorem partnerNu_partner_eq_none {d n s : ℕ} {ν ν' : ℕ × ℕ}
    (hp : partnerNu d n s ν = some ν') :
    partnerNu d n s ν' = none := by
  obtain ⟨_, _, hlt, hsum⟩ := partnerNu_eq_some_iff.mp hp
  by_contra hne
  cases h2 : partnerNu d n s ν' with
  | none => exact hne h2
  | some ν'' =>
    obtain ⟨_, _, hlt2, hsum2⟩ := partnerNu_eq_some_iff.mp h2
    omega

/-- Entry `λ_{μ, ν, s}(x) ∈ ℤ[X]` of the column-reduced matrix `M_{d, s}`
(Definition 4.3, `Matrixds`). -/
noncomputable def lambdaEntryPolyS (d n s : ℕ) (μ ν : ℕ × ℕ) : Polynomial ℤ :=
  match partnerNu d n s ν with
  | some ν' => lambdaEntryPoly n μ ν - lambdaEntryPoly n μ ν'
  | none => lambdaEntryPoly n μ ν

/-- Column-reduced polynomial matrix `M_{d, s}` (Definition 4.3, `Matrixds`). -/
noncomputable def matrixMds (d n s : ℕ) :
    Matrix ↥(lambdaSet d n) ↥(dualLambdaSet d n) (Polynomial ℤ) :=
  Matrix.of fun μ ν ↦ lambdaEntryPolyS d n s μ.1 ν.1

@[simp]
theorem matrixMds_apply (d n s : ℕ) (μ : ↥(lambdaSet d n)) (ν : ↥(dualLambdaSet d n)) :
    matrixMds d n s μ ν = lambdaEntryPolyS d n s μ.1 ν.1 := rfl

private lemma det_col_subset_update {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (p : α → Option α)
    (hp : ∀ j j', p j = some j' → p j' = none)
    (S : Finset α) (hS : ∀ j ∈ S, (p j).isSome) :
    (Matrix.of fun i j ↦ if j ∈ S then
      match p j with | some j' => M i j - M i j' | none => M i j
    else M i j).det = M.det := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte]
    rfl
  | insert a S ha ih =>
    have ha_some : (p a).isSome := hS a (Finset.mem_insert_self a S)
    cases hpa : p a with
    | none => simp [hpa] at ha_some
    | some b =>
      have hb_none : p b = none := hp a b hpa
      have hb_not_mem : b ∉ insert a S := by
        intro hb
        have hb_some := hS b hb
        simp [hb_none] at hb_some
      have hab : a ≠ b := fun h ↦ hb_not_mem (h ▸ Finset.mem_insert_self a S)
      have hb_not_S : b ∉ S := fun hb ↦ hb_not_mem (Finset.mem_insert_of_mem hb)
      let M_S : Matrix α α R := Matrix.of fun i j ↦ if j ∈ S then
        match p j with | some j' => M i j - M i j' | none => M i j
      else M i j
      have hM_insert : (Matrix.of fun i j ↦ if j ∈ insert a S then
          match p j with | some j' => M i j - M i j' | none => M i j
        else M i j) = M_S.updateCol a (fun i ↦ M_S i a + (-1 : R) • M_S i b) := by
        ext i j
        simp only [M_S, Matrix.of_apply, Matrix.updateCol_apply, Finset.mem_insert]
        by_cases hja : j = a
        · subst hja
          simp [ha, hb_not_S, hpa, sub_eq_add_neg]
        · simp [hja]
      rw [hM_insert, Matrix.det_updateCol_add_smul_self _ hab,
        ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))]

/-- `det(M_{d, s}) = det(M_d)` (Lemma 4.4, `detMatrixds`, part 1). -/
theorem det_matrixMds (d n s : ℕ) :
    (Matrix.reindex (lambdaEquivDualLambda d n) (Equiv.refl _) (matrixMds d n s)).det =
      (matrixMd d n).det := by
  classical
  let e : ↥(lambdaSet d n) ≃ ↥(dualLambdaSet d n) := lambdaEquivDualLambda d n
  let M₀ : Matrix ↥(dualLambdaSet d n) ↥(dualLambdaSet d n) (Polynomial ℤ) :=
    Matrix.reindex e e (matrixMd d n)
  let Ms : Matrix ↥(dualLambdaSet d n) ↥(dualLambdaSet d n) (Polynomial ℤ) :=
    Matrix.reindex e (Equiv.refl _) (matrixMds d n s)
  have hM₀ : (matrixMd d n).det = M₀.det := (Matrix.det_reindex_self e _).symm
  rw [hM₀]
  suffices Ms.det = M₀.det from this
  let p : ↥(dualLambdaSet d n) → Option ↥(dualLambdaSet d n) := fun ν ↦
    match partnerNu d n s ν.1 with
    | some ν' => if h : ν' ∈ dualLambdaSet d n then some ⟨ν', h⟩ else none
    | none => none
  have hp_none : ∀ ν ν', p ν = some ν' → p ν' = none := by
    intro ν ν' h
    simp only [p] at h ⊢
    cases h1 : partnerNu d n s ν.1 with
    | none => simp [h1] at h
    | some w =>
      have hmem := (partnerNu_eq_some_iff.mp h1).1
      simp only [h1, hmem, ↓reduceDIte, Option.some.injEq] at h
      subst h
      simp [partnerNu_partner_eq_none h1]
  let S : Finset ↥(dualLambdaSet d n) := Finset.univ.filter fun ν ↦ (p ν).isSome
  have hM : Ms = Matrix.of fun μ ν ↦ if ν ∈ S then
      match p ν with | some ν' => M₀ μ ν - M₀ μ ν' | none => M₀ μ ν
    else M₀ μ ν := by
    refine Matrix.ext fun μ ν ↦ ?_
    simp only [Ms, M₀, S, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl,
      Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and, p]
    split_ifs with h
    · cases h1 : partnerNu d n s ν.1 with
      | none => simp [h1] at h
      | some w =>
        have hmem := (partnerNu_eq_some_iff.mp h1).1
        simp [lambdaEntryPolyS, h1, hmem, e]
    · cases h1 : partnerNu d n s ν.1 with
      | none => simp [lambdaEntryPolyS, h1, e]
      | some w =>
        have hmem := (partnerNu_eq_some_iff.mp h1).1
        simp [h1, hmem] at h
  rw [hM]
  convert det_col_subset_update M₀ p hp_none S fun ν hν ↦ (Finset.mem_filter.mp hν).2 using 3
  funext μ ν
  split_ifs <;> cases p ν <;> rfl

private lemma det_dvd_pow_of_col_dvd {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (q : R) (S : Finset α)
    (hS : ∀ j ∈ S, ∀ i : α, q ∣ M i j) :
    q ^ S.card ∣ M.det := by
  classical
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  have hprod : q ^ S.card ∣ ∏ i : α, M (σ i) i := by
    rw [← Finset.prod_mul_prod_compl S]
    refine dvd_mul_of_dvd_left ?_ _
    have hcard : q ^ S.card = ∏ _ ∈ S, q := by simp
    rw [hcard]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j hj ↦ hS j hj (σ j)
  rw [Units.smul_def, zsmul_eq_mul]
  exact dvd_mul_of_dvd_right hprod _

private lemma card_partner_eq_pairCount (d n s : ℕ) :
    (Finset.univ.filter fun ν : ↥(dualLambdaSet d n) ↦ (partnerNu d n s ν.1).isSome).card =
      pairCount d n s := by
  rw [pairCount_def]
  refine Finset.card_bij
    (fun (ν : ↥(dualLambdaSet d n)) (hν : ν ∈ Finset.univ.filter _) ↦
      (ν.1, (partnerNu d n s ν.1).get ((Finset.mem_filter.mp hν).2)))
    (fun ν hν ↦ ?_) (fun ν₁ _ ν₂ _ heq ↦ Subtype.ext (congrArg Prod.fst heq)) (fun p hp ↦ ?_)
  · have hsome := (Finset.mem_filter.mp hν).2
    have hopt : partnerNu d n s ν.1 = some ((partnerNu d n s ν.1).get hsome) :=
      (Option.some_get hsome).symm
    obtain ⟨hmem', hsz, hlt, hsum⟩ := partnerNu_eq_some_iff.mp hopt
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ν.2, hmem'⟩, hsz, hlt, hsum⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hp
    have hopt : partnerNu d n s p.1 = some p.2 :=
      partnerNu_eq_some_iff.mpr ⟨hp.1.2, hp.2.1, hp.2.2.1, hp.2.2.2⟩
    refine ⟨⟨p.1, hp.1.1⟩, ?_, ?_⟩
    · simp [hopt]
    · refine Prod.ext rfl ?_
      simp only [hopt, Option.get_some]

/-- Lemma 4.4 (`detMatrixds`, part 2): `(X - s / 2)^{f(d, s)}` divides `det(M_d)` in
`ℚ[X]` for every `s : ℕ`. -/
theorem dvd_det_matrixMd (d n s : ℕ) :
    halfRootPoly s ^ pairCount d n s ∣ (matrixMd d n).det.map (Int.castRingHom ℚ) := by
  classical
  rw [← det_matrixMds d n s]
  let e : ↥(lambdaSet d n) ≃ ↥(dualLambdaSet d n) := lambdaEquivDualLambda d n
  let M : Matrix ↥(dualLambdaSet d n) ↥(dualLambdaSet d n) (Polynomial ℚ) :=
    (Matrix.reindex e (Equiv.refl _) (matrixMds d n s)).map
      (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hMdet :
      (Matrix.reindex e (Equiv.refl _) (matrixMds d n s)).det.map (Int.castRingHom ℚ) = M.det := by
    change (Polynomial.mapRingHom (Int.castRingHom ℚ))
        (Matrix.reindex e (Equiv.refl _) (matrixMds d n s)).det =
      ((Polynomial.mapRingHom (Int.castRingHom ℚ)).mapMatrix
        (Matrix.reindex e (Equiv.refl _) (matrixMds d n s))).det
    exact RingHom.map_det _ _
  rw [hMdet, ← card_partner_eq_pairCount d n s]
  refine det_dvd_pow_of_col_dvd M (halfRootPoly s) _ fun ν hν μ ↦ ?_
  have hsome := (Finset.mem_filter.mp hν).2
  cases hp : partnerNu d n s ν.1 with
  | none => simp [hp] at hsome
  | some ν' =>
    obtain ⟨_, hsz, _, hsum⟩ := partnerNu_eq_some_iff.mp hp
    have hentry : M μ ν = lambdaEntryPolyRat n (e.symm μ).1 ν.1 -
        lambdaEntryPolyRat n (e.symm μ).1 ν' := by
      simp [M, matrixMds_apply, lambdaEntryPolyS, hp, lambdaEntryPolyRat_def]
    rw [hentry]
    exact dvd_lambdaEntryPolyRat_sub_of_sum (e.symm μ).1 ν.1 ν' hsz hsum

/-! ### Exact factorization of `det(M_d)` and non-vanishing at `x = n` -/

/-- Theorem 4.7 (`MainTheorem`): exact factorization of `det(M_d)` over `ℚ[X]`:
`det(M_d)(X) = det(M_d') * ∏_{s=0}^{2n-2} (X - s / 2)^{f(d, s)}`. -/
theorem det_matrixMd_eq (d n : ℕ) :
    (matrixMd d n).det.map (Int.castRingHom ℚ) =
      Polynomial.C ((matrixMdScalar d n).det : ℚ) *
        ∏ s ∈ Finset.range (2 * n - 1), halfRootPoly s ^ pairCount d n s := by
  let D : Polynomial ℚ := (matrixMd d n).det.map (Int.castRingHom ℚ)
  let P : Polynomial ℚ := ∏ s ∈ Finset.range (2 * n - 1), halfRootPoly s ^ pairCount d n s
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun s _ ↦ (halfRootPoly_monic s).pow _
  have hP_natDeg : P.natDegree = ∑ μ ∈ lambdaSet d n, μ.2 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ ↦ (halfRootPoly_monic s).pow _]
    simp only [Polynomial.natDegree_pow, halfRootPoly_natDegree, mul_one]
    exact sum_pairCount_eq_sum_snd d n
  have hP_dvd : P ∣ D := by
    refine Finset.prod_dvd_of_coprime ?_ fun s _ ↦ dvd_det_matrixMd d n s
    intro s₁ _ s₂ _ hne
    exact (isCoprime_halfRootPoly hne).pow
  obtain ⟨Q, hDQ⟩ := hP_dvd
  have hD_ne : D ≠ 0 := by
    intro h0
    have hlc := congrArg Polynomial.leadingCoeff h0
    have hD_lc : D.leadingCoeff = ((matrixMdScalar d n).det : ℚ) := by
      rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
        leadingCoeff_det_matrixMd, eq_intCast]
    rw [hD_lc, Polynomial.leadingCoeff_zero] at hlc
    exact det_matrixMdScalar_ne_zero d n (Int.cast_eq_zero.mp hlc)
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hDQ ▸ hD_ne)
  have hdeg : D.natDegree = P.natDegree + Q.natDegree := by
    rw [hDQ, Polynomial.natDegree_mul hP_monic.ne_zero hQ_ne]
  have hD_deg : D.natDegree = ∑ μ ∈ lambdaSet d n, μ.2 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      natDegree_det_matrixMd]
  have hQ_deg : Q.natDegree = 0 := by omega
  have hQ_const : Q = Polynomial.C Q.leadingCoeff := by
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
    have hlc : Q.leadingCoeff = Q.coeff 0 := by rw [Polynomial.leadingCoeff, hQ_deg]
    rwa [hlc]
  have hQ_lc : Q.leadingCoeff = ((matrixMdScalar d n).det : ℚ) := by
    have hlc := congrArg Polynomial.leadingCoeff hDQ
    rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      leadingCoeff_det_matrixMd, eq_intCast] at hlc
    exact hlc.symm
  change D = Polynomial.C ((matrixMdScalar d n).det : ℚ) * P
  rw [hDQ, hQ_const, hQ_lc, mul_comm]

/-- Evaluation of `det(M_d)` at `x = n` in `ℚ` is nonzero for all `d, n : ℕ`. -/
theorem eval_det_matrixMd_rat_nat_ne_zero (d n : ℕ) :
    ((matrixMd d n).det.map (Int.castRingHom ℚ)).eval (n : ℚ) ≠ 0 := by
  rw [det_matrixMd_eq d n, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  refine mul_ne_zero ?_ ?_
  · exact Int.cast_ne_zero.mpr (det_matrixMdScalar_ne_zero d n)
  · refine Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    rw [Polynomial.eval_pow]
    refine pow_ne_zero _ ?_
    simp only [halfRootPoly_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hs_lt : (s : ℚ) < 2 * (n : ℚ) := by exact_mod_cast (show s < 2 * n by omega)
    linarith

/-- Evaluation of `det(M_d)` at `x = n` in `ℤ` is nonzero for all `d, n : ℕ`. -/
theorem eval_det_matrixMd_nat_ne_zero (d n : ℕ) :
    (matrixMd d n).det.eval (n : ℤ) ≠ 0 := by
  intro h0
  apply eval_det_matrixMd_rat_nat_ne_zero d n
  have hcast : (n : ℚ) = Int.castRingHom ℚ (n : ℤ) := by simp
  rw [hcast, Polynomial.eval_map_apply]
  simp [h0]

private lemma aeval_int_eq_cast_eval {R : Type*} [CommRing R] (p : Polynomial ℤ) (n : ℕ) :
    Polynomial.aeval (n : R) p = ((p.eval (n : ℤ) : ℤ) : R) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

/-- Evaluation of `det(M_d)` at `x = n` in any characteristic-zero ring `R` is nonzero. -/
theorem aeval_det_matrixMd_nat_ne_zero {R : Type*} [CommRing R] [CharZero R] (d n : ℕ) :
    Polynomial.aeval (n : R) (matrixMd d n).det ≠ 0 := by
  intro h0
  apply eval_det_matrixMd_nat_ne_zero d n
  have hev := aeval_int_eq_cast_eval (R := R) (matrixMd d n).det n
  rw [hev] at h0
  exact Int.cast_eq_zero.mp h0

/-- Over `ℂ`, the evaluated scalar matrix `[(λ_{μ, ν})(n)]` is invertible (`IsUnit` of `det`). -/
theorem isUnit_det_matrixMd_eval_nat (d n : ℕ) :
    IsUnit ((matrixMd d n).map (Polynomial.aeval (n : ℂ)).toRingHom).det := by
  have hdet : ((matrixMd d n).map (Polynomial.aeval (n : ℂ)).toRingHom).det =
      Polynomial.aeval (n : ℂ) (matrixMd d n).det := by
    change ((Polynomial.aeval (n : ℂ)).toRingHom.mapMatrix (matrixMd d n)).det =
      (Polynomial.aeval (n : ℂ)).toRingHom (matrixMd d n).det
    exact (RingHom.map_det _ _).symm
  rw [hdet]
  exact Ne.isUnit (aeval_det_matrixMd_nat_ne_zero (R := ℂ) d n)

end Papers.arxiv_2011_08357
