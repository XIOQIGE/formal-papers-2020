module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_08357.CapelliOperators
public import Papers.arxiv_2011_08357.KnopSahi

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Eigenvalue Formulas for `osp(1|2n)` Capelli Operators

Formalizes the recursive Capelli operator identity, recursive and iterated eigenvalue reduction
formulas, polynomial characterization of harmonic Capelli eigenvalues, harmonic Knop–Sahi formula,
and the explicit eigenvalue theorem for all Capelli operators `D_ν` (`ν ∈ Λ_n^*`) from Section 5
and Theorem 2.6 of Dene Lepine, *Explicit formulas for Eigenvalues of Capelli operators for the
Lie superalgebra `\frak{osp}(1|2n)`* (`CdCalculation.tex`,
`arXiv:2011.08357v1`).

## Main declarations

- **Recursive operator and eigenvalue identities**: `capelliOp_recursion`,
  `capelliEigenvalue_recursive`, `capelliEigenvalue_iterated`.
- **Harmonic eigenvalues and Knop–Sahi identification**: `exists_poly_capelliEigenvalue_harmonic`,
  `capelliEigenvalue_harmonic_eq_knopSahi`, `capelliEigenvalue_harmonic_explicit`.
- **Main eigenvalue theorem (`CapEvalThm`)**: `capelliEigenvalue_explicit`,
  `capelliEigenvalue_eq_knopSahi`.

## Source correspondence

- §5 (`lines 981–998`, `CapRecursion`): `capelliOp_recursion`.
- §5 (`lines 1001–1014`, `CapEvalRecursive`): `capelliEigenvalue_recursive`.
- §5 (`lines 1018–1037`, `RecurEvalEq`): `capelliEigenvalue_iterated`.
- §5 (`lines 1041–1058`, `EigenProperties`): `exists_poly_capelliEigenvalue_harmonic`.
- §5 (`lines 1073–1078`, `CapHarmFormula`): `capelliEigenvalue_harmonic_eq_knopSahi`,
  `capelliEigenvalue_harmonic_explicit`.
- §2 (`lines 278–302`, `CapEvalThm`) and §5 (`lines 1080–1083`): `capelliEigenvalue_explicit`,
  `capelliEigenvalue_eq_knopSahi`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for notes on the local
typographical discrepancies in Section 5 (`CapRecursion` proof line 994, `CapEvalRecursive`
line 1004, and Eq. (5.2) line 1054).
-/

public section

namespace Papers.arxiv_2011_08357

/-! ### Recursive Capelli operator and eigenvalue identities -/

private lemma rSqPoly_mem_superPolyHomog_two (n : ℕ) : rSqPoly n ∈ superPolyHomog n 2 := by
  have h0 : (1 : SuperPoly n) ∈ superPolyHomog n 0 := by
    rw [← monom_zero_empty]
    exact monom_mem_superPolyHomog n 0 ∅
  have h2 := rSqOp_mapsTo_homog n 0 h0
  rwa [rSqOp_apply_eq_mul, mul_one, zero_add] at h2

private lemma rSqOp_eq_mulLeftOp (n : ℕ) : rSqOp n = mulLeftOp n (rSqPoly n) :=
  LinearMap.ext fun p ↦ by rw [rSqOp_apply_eq_mul, mulLeftOp_apply]

private lemma laplaceOp_mem_diffConstHomog_two (n : ℕ) : laplaceOp n ∈ diffConstHomog n 2 := by
  rw [laplaceOp_def]
  refine sub_mem ?_ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
  · rw [← Module.End.mul_eq_comp]
    exact diffConstHomog_mul_mem (derivY_mem_diffConstHomog_one n)
      (derivY_mem_diffConstHomog_one n)
  · rw [← Module.End.mul_eq_comp]
    exact diffConstHomog_mul_mem (derivX_mem_diffConstHomog_one n _)
      (derivX_mem_diffConstHomog_one n _)

private lemma half_sub_ne_zero (a n : ℕ) : (a : ℂ) - ((n : ℂ) + 1 / 2) ≠ 0 := by
  simpa [fallingFact_one] using fallingFact_nat_sub_half_ne_zero a n 1

private lemma two_mul_sub_two_sub_one_ne_zero (a n : ℕ) :
    (2 * (a : ℂ) - 2 * (n : ℂ) - 1) ≠ 0 := by
  have h := half_sub_ne_zero a n
  have heq : 2 * (a : ℂ) - 2 * (n : ℂ) - 1 = 2 * ((a : ℂ) - ((n : ℂ) + 1 / 2)) := by ring
  rw [heq]
  exact mul_ne_zero two_ne_zero h

private lemma laplaceOp_rSqOp_pow_harmonic {n : ℕ} {μ : ℕ × ℕ} (h12 : μ.2 ≤ μ.1)
    {w : SuperPoly n} (hw : w ∈ harmonicHomog n (μ.1 - μ.2)) :
    laplaceOp n ((rSqOp n ^ μ.2) w) =
      (2 * (μ.2 : ℂ) * (2 * (μ.1 : ℂ) - 2 * (n : ℂ) - 1)) • ((rSqOp n ^ (μ.2 - 1)) w) := by
  rw [laplaceOp_rSqOp_pow_apply hw.1 μ.2, hw.2, map_zero, add_zero]
  congr 1
  rw [Nat.cast_sub h12]
  ring

private lemma rSqOp_apply_pow_sub_one {n m : ℕ} (hm : 1 ≤ m) (w : SuperPoly n) :
    rSqOp n ((rSqOp n ^ (m - 1)) w) = (rSqOp n ^ m) w := by
  have heq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  conv_rhs => rw [← heq, pow_succ', mul_apply_eq_comp]

/-- Recursive operator identity `2λ₂(2λ₁ - 2n - 1) D_λ = R² D_{(λ₁-1, λ₂-1)} ∇²` for
`λ ∈ Λ_n^*` with `1 ≤ λ₂`. -/
theorem capelliOp_recursion {n : ℕ} {lam : ℕ × ℕ} (hlam : IsDualLambda n lam) (h2 : 1 ≤ lam.2) :
    (2 * (lam.2 : ℂ) * (2 * (lam.1 : ℂ) - 2 * (n : ℂ) - 1)) •
      (capelliOp n lam : Module.End ℂ (SuperPoly n)) =
    rSqOp n ∘ₗ (capelliOp n (lam.1 - 1, lam.2 - 1) : Module.End ℂ (SuperPoly n)) ∘ₗ
      laplaceOp n := by
  set c : ℂ := 2 * (lam.2 : ℂ) * (2 * (lam.1 : ℂ) - 2 * (n : ℂ) - 1)
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
      (two_mul_sub_two_sub_one_ne_zero lam.1 n)
  set R : Module.End ℂ (SuperPoly n) :=
    rSqOp n ∘ₗ (capelliOp n (lam.1 - 1, lam.2 - 1) : Module.End ℂ (SuperPoly n)) ∘ₗ laplaceOp n
  have hlam12 : lam.2 ≤ lam.1 := hlam.1
  have hR_mem : R ∈ polyDiffHomog n (lam.1 + lam.2) := by
    have hdeg : (lam.1 - 1) + (lam.2 - 1) + 2 = lam.1 + lam.2 := by omega
    have hmem := polyDiffHomog_mul_left_right (rSqPoly_mem_superPolyHomog_two n)
      (capelliOp_mem_polyDiffHomog n (lam.1 - 1, lam.2 - 1)) (laplaceOp_mem_diffConstHomog_two n)
    rw [← rSqOp_eq_mulLeftOp, hdeg] at hmem
    exact hmem
  have hlam' : IsDualLambda n (lam.1 - 1, lam.2 - 1) := hlam.sub_one_mem h2
  have hscaled : c⁻¹ • R = (capelliOp n lam : Module.End ℂ (SuperPoly n)) := by
    refine capelliOp_eq_of_mem_polyDiffHomog (Submodule.smul_mem _ c⁻¹ hR_mem) fun μ hμ v hv ↦ ?_
    have hμ_sub := mem_dualPartSet_iff_sub_le.mp hμ
    obtain ⟨w, hw, rfl⟩ := mem_irredSummand_iff.mp hv
    rw [LinearMap.smul_apply]
    by_cases hμ2 : μ.2 = 0
    · have hne : μ ≠ lam := fun h ↦ by subst h; omega
      have hlapw : laplaceOp n w = 0 := mem_harmonicSubspace_iff.mp hw.2
      rw [capelliOp_apply_mem_irredSummand_ne hlam hμ hne hv]
      simp only [R, LinearMap.comp_apply, hμ2, pow_zero, one_apply_eq_self, hlapw, map_zero,
        smul_zero]
    · have hμ2_pos : 1 ≤ μ.2 := Nat.pos_of_ne_zero hμ2
      have hdiff : (μ.1 - 1) - (μ.2 - 1) = μ.1 - μ.2 := by omega
      have hmem' : (rSqOp n ^ (μ.2 - 1)) w ∈ irredSummand n (μ.1 - 1, μ.2 - 1) := by
        rw [mem_irredSummand_iff]
        exact ⟨w, hdiff.symm ▸ hw, rfl⟩
      have hμ'_part : (μ.1 - 1, μ.2 - 1) ∈ dualPartSet ((lam.1 - 1) + (lam.2 - 1)) n := by
        rw [mem_dualPartSet_iff_sub_le]
        exact ⟨by omega, by omega, by omega⟩
      have hR_eval : R ((rSqOp n ^ μ.2) w) =
          (2 * (μ.2 : ℂ) * (2 * (μ.1 : ℂ) - 2 * (n : ℂ) - 1)) •
            rSqOp n ((capelliOp n (lam.1 - 1, lam.2 - 1) : Module.End ℂ (SuperPoly n))
              ((rSqOp n ^ (μ.2 - 1)) w)) := by
        simp only [R, LinearMap.comp_apply, laplaceOp_rSqOp_pow_harmonic hμ_sub.1 hw, map_smul]
      rw [hR_eval]
      by_cases hμlam : μ = lam
      · subst hμlam
        rw [capelliOp_apply_mem_irredSummand_self hlam hv,
          capelliOp_apply_mem_irredSummand_self hlam' hmem', rSqOp_apply_pow_sub_one h2,
          smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      · have hne' : (μ.1 - 1, μ.2 - 1) ≠ (lam.1 - 1, lam.2 - 1) := by
          intro heq
          apply hμlam
          have h1 := congrArg Prod.fst heq
          have h2' := congrArg Prod.snd heq
          exact Prod.ext (by omega) (by omega)
        rw [capelliOp_apply_mem_irredSummand_ne hlam hμ hμlam hv,
          capelliOp_apply_mem_irredSummand_ne hlam' hμ'_part hne' hmem', map_zero, smul_zero,
          smul_zero]
  calc
    c • (capelliOp n lam : Module.End ℂ (SuperPoly n))
      = c • (c⁻¹ • R) := by rw [hscaled]
    _ = R := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]

/-- Recursive formula for Capelli eigenvalues `c_λ(μ)` when `λ, μ ∈ Λ_n^*` and `1 ≤ λ₂, μ₂`. -/
theorem capelliEigenvalue_recursive {n : ℕ} {lam μ : ℕ × ℕ}
    (hlam : IsDualLambda n lam) (hμ : IsDualLambda n μ)
    (hlam2 : 1 ≤ lam.2) (hμ2 : 1 ≤ μ.2) :
    capelliEigenvalue n lam μ =
      (((μ.2 : ℂ) * ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2))) /
        ((lam.2 : ℂ) * ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2)))) *
        capelliEigenvalue n (lam.1 - 1, lam.2 - 1) (μ.1 - 1, μ.2 - 1) := by
  have hrec := LinearMap.congr_fun (capelliOp_recursion hlam hlam2) (irredHwVec n μ)
  have hμ12 : μ.2 ≤ μ.1 := hμ.1
  have hdiff : (μ.1 - 1) - (μ.2 - 1) = μ.1 - μ.2 := by omega
  have hμ' : IsDualLambda n (μ.1 - 1, μ.2 - 1) := hμ.sub_one_mem hμ2
  have hlap : laplaceOp n (irredHwVec n μ) =
      (2 * (μ.2 : ℂ) * (2 * (μ.1 : ℂ) - 2 * (n : ℂ) - 1)) •
        irredHwVec n (μ.1 - 1, μ.2 - 1) := by
    rw [irredHwVec_def, laplaceOp_rSqOp_pow_harmonic hμ12
      (harmHwVec_mem_harmonicHomog n (μ.1 - μ.2) hμ.2), irredHwVec_def, hdiff]
  have hrSq : rSqOp n (irredHwVec n (μ.1 - 1, μ.2 - 1)) = irredHwVec n μ := by
    rw [irredHwVec_def, irredHwVec_def, hdiff, rSqOp_apply_pow_sub_one hμ2]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply,
    capelliOp_apply_mem_irredSummand hμ (irredHwVec_mem_irredSummand hμ),
    hlap, map_smul,
    capelliOp_apply_mem_irredSummand hμ' (irredHwVec_mem_irredSummand hμ'),
    hrSq, smul_smul] at hrec
  have hsc := smul_left_injective ℂ (irredHwVec_ne_zero n μ) hrec
  have hlam2_ne : (lam.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam1_ne : (lam.1 : ℂ) - ((n : ℂ) + 1 / 2) ≠ 0 := half_sub_ne_zero lam.1 n
  have hden_ne : (lam.2 : ℂ) * ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2)) ≠ 0 :=
    mul_ne_zero hlam2_ne hlam1_ne
  have hsc' :
      4 * ((lam.2 : ℂ) * ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2))) * capelliEigenvalue n lam μ =
        4 * ((μ.2 : ℂ) * ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2))) *
          capelliEigenvalue n (lam.1 - 1, lam.2 - 1) (μ.1 - 1, μ.2 - 1) := by
    calc
      4 * ((lam.2 : ℂ) * ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2))) * capelliEigenvalue n lam μ
        = 2 * (lam.2 : ℂ) * (2 * (lam.1 : ℂ) - 2 * (n : ℂ) - 1) * capelliEigenvalue n lam μ := by
          ring
      _ = 2 * (μ.2 : ℂ) * (2 * (μ.1 : ℂ) - 2 * (n : ℂ) - 1) *
            capelliEigenvalue n (lam.1 - 1, lam.2 - 1) (μ.1 - 1, μ.2 - 1) := hsc
      _ = 4 * ((μ.2 : ℂ) * ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2))) *
            capelliEigenvalue n (lam.1 - 1, lam.2 - 1) (μ.1 - 1, μ.2 - 1) := by ring
  have h4_ne : (4 : ℂ) ≠ 0 := by norm_num
  have hmul :
      ((lam.2 : ℂ) * ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2))) * capelliEigenvalue n lam μ =
        ((μ.2 : ℂ) * ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2))) *
          capelliEigenvalue n (lam.1 - 1, lam.2 - 1) (μ.1 - 1, μ.2 - 1) := by
    apply mul_left_cancel₀ h4_ne
    simpa only [mul_assoc] using hsc'
  rw [div_mul_eq_mul_div]
  exact eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hmul)

private lemma capelliEigenvalue_eq_zero_of_snd_lt {n : ℕ} (m : ℕ) :
    ∀ {lam μ : ℕ × ℕ}, μ.2 = m → IsDualLambda n lam → IsDualLambda n μ → μ.2 < lam.2 →
      capelliEigenvalue n lam μ = 0 := by
  induction m with
  | zero =>
    intro lam μ hμ2 hlam hμ hlt
    have hlam2 : 1 ≤ lam.2 := by omega
    have hμ_sub : μ.1 - 0 ≤ 2 * n + 1 := by have := hμ.2; omega
    have hrec := LinearMap.congr_fun (capelliOp_recursion hlam hlam2) (irredHwVec n μ)
    have hlap0 : laplaceOp n (irredHwVec n μ) = 0 := by
      rw [irredHwVec_def, hμ2, pow_zero, one_apply_eq_self]
      exact mem_harmonicSubspace_iff.mp (harmHwVec_mem_harmonicHomog n (μ.1 - 0) hμ_sub).2
    simp only [LinearMap.smul_apply, LinearMap.comp_apply,
      capelliOp_apply_mem_irredSummand hμ (irredHwVec_mem_irredSummand hμ),
      hlap0, map_zero, smul_smul] at hrec
    have hsc : (2 * (lam.2 : ℂ) * (2 * (lam.1 : ℂ) - 2 * (n : ℂ) - 1)) *
        capelliEigenvalue n lam μ = 0 :=
      smul_left_injective ℂ (irredHwVec_ne_zero n μ) (hrec.trans (zero_smul ℂ _).symm)
    have hc_ne : 2 * (lam.2 : ℂ) * (2 * (lam.1 : ℂ) - 2 * (n : ℂ) - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        (two_mul_sub_two_sub_one_ne_zero lam.1 n)
    exact (mul_eq_zero.mp hsc).resolve_left hc_ne
  | succ m ih =>
    intro lam μ hμ2 hlam hμ hlt
    have hlam2 : 1 ≤ lam.2 := by omega
    have hμ2_pos : 1 ≤ μ.2 := by omega
    rw [capelliEigenvalue_recursive hlam hμ hlam2 hμ2_pos,
      ih (lam := (lam.1 - 1, lam.2 - 1)) (μ := (μ.1 - 1, μ.2 - 1))
        (by dsimp; omega) (hlam.sub_one_mem hlam2) (hμ.sub_one_mem hμ2_pos) (by dsimp; omega),
      mul_zero]

private lemma capelliEigenvalue_iterated_of_le {n : ℕ} (k : ℕ) :
    ∀ {lam μ : ℕ × ℕ}, lam.2 = k → IsDualLambda n lam → IsDualLambda n μ → lam.2 ≤ μ.2 →
      capelliEigenvalue n lam μ =
        (fallingFact (μ.2 : ℂ) lam.2 * fallingFact ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2)) lam.2) /
          ((lam.2.factorial : ℂ) * fallingFact ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2)) lam.2) *
          capelliEigenvalue n (lam.1 - lam.2, 0) (μ.1 - lam.2, μ.2 - lam.2) := by
  induction k with
  | zero =>
    intro lam μ hlam2 hlam _ _
    have hlam_eq : (lam.1 - lam.2, 0) = lam := Prod.ext (by omega) hlam2.symm
    have hμ_eq : (μ.1 - lam.2, μ.2 - lam.2) = μ := Prod.ext (by omega) (by omega)
    rw [hlam_eq, hμ_eq, hlam2]
    simp
  | succ k ih =>
    intro lam μ hlam2 hlam hμ hle
    have hlam2_pos : 1 ≤ lam.2 := by omega
    have hμ2_pos : 1 ≤ μ.2 := by omega
    have hlam1_pos : 1 ≤ lam.1 := le_trans hlam2_pos hlam.1
    have hμ1_pos : 1 ≤ μ.1 := le_trans hμ2_pos hμ.1
    have hih := ih (lam := (lam.1 - 1, lam.2 - 1)) (μ := (μ.1 - 1, μ.2 - 1))
      (by dsimp; omega) (hlam.sub_one_mem hlam2_pos) (hμ.sub_one_mem hμ2_pos) (by dsimp; omega)
    rw [capelliEigenvalue_recursive hlam hμ hlam2_pos hμ2_pos, hih]
    have hpair1 : (lam.1 - 1 - (lam.2 - 1), 0) = (lam.1 - lam.2, 0) := Prod.ext (by omega) rfl
    have hpair2 : (μ.1 - 1 - (lam.2 - 1), μ.2 - 1 - (lam.2 - 1)) =
        (μ.1 - lam.2, μ.2 - lam.2) := Prod.ext (by omega) (by omega)
    dsimp only at hpair1 hpair2 ⊢
    rw [hpair1, hpair2, ← mul_assoc]
    congr 1
    have hff_μ2 : fallingFact (μ.2 : ℂ) lam.2 =
        (μ.2 : ℂ) * fallingFact ((μ.2 - 1 : ℕ) : ℂ) (lam.2 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hlam2_pos]
      rw [fallingFact_succ_left, Nat.cast_sub hμ2_pos, Nat.cast_one]
    have hff_μ1 : fallingFact ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2)) lam.2 =
        ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2)) *
          fallingFact (((μ.1 - 1 : ℕ) : ℂ) - ((n : ℂ) + 1 / 2)) (lam.2 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hlam2_pos]
      rw [fallingFact_succ_left, Nat.cast_sub hμ1_pos, Nat.cast_one]
      ring_nf
    have hff_lam1 : fallingFact ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2)) lam.2 =
        ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2)) *
          fallingFact (((lam.1 - 1 : ℕ) : ℂ) - ((n : ℂ) + 1 / 2)) (lam.2 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hlam2_pos]
      rw [fallingFact_succ_left, Nat.cast_sub hlam1_pos, Nat.cast_one]
      ring_nf
    have hfac : (lam.2.factorial : ℂ) = (lam.2 : ℂ) * ((lam.2 - 1).factorial : ℂ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hlam2_pos]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hlam2_pos, Nat.cast_one]
      ring
    rw [hff_μ2, hff_μ1, hff_lam1, hfac]
    have h1 : (lam.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (lam.1 : ℂ) - ((n : ℂ) + 1 / 2) ≠ 0 := half_sub_ne_zero lam.1 n
    have h3 : ((lam.2 - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : fallingFact (((lam.1 - 1 : ℕ) : ℂ) - ((n : ℂ) + 1 / 2)) (lam.2 - 1) ≠ 0 :=
      fallingFact_nat_sub_half_ne_zero (lam.1 - 1) n (lam.2 - 1)
    field_simp [h1, h2, h3, h4]

/-- Iterated reduction of Capelli eigenvalues `c_λ(μ)` by `l = min(λ₂, μ₂)` steps. -/
theorem capelliEigenvalue_iterated {n : ℕ} {lam μ : ℕ × ℕ}
    (hlam : IsDualLambda n lam) (hμ : IsDualLambda n μ) :
    let l := min lam.2 μ.2
    capelliEigenvalue n lam μ =
      (fallingFact (μ.2 : ℂ) lam.2 * fallingFact ((μ.1 : ℂ) - ((n : ℂ) + 1 / 2)) lam.2) /
        ((lam.2.factorial : ℂ) * fallingFact ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2)) lam.2) *
        capelliEigenvalue n (lam.1 - l, lam.2 - l) (μ.1 - l, μ.2 - l) := by
  dsimp only
  by_cases hlt : μ.2 < lam.2
  · rw [capelliEigenvalue_eq_zero_of_snd_lt μ.2 rfl hlam hμ hlt,
      fallingFact_natCast_eq_zero_of_lt hlt, zero_mul, zero_div, zero_mul]
  · have hle : lam.2 ≤ μ.2 := Nat.le_of_not_lt hlt
    rw [min_eq_left hle, Nat.sub_self]
    exact capelliEigenvalue_iterated_of_le lam.2 rfl hlam hμ hle

/-! ### Harmonic Capelli eigenvalues and Knop–Sahi identification -/

private lemma ellCoeff_quad_eq {n : ℕ} {μ : ℕ × ℕ} (hμ : IsDualLambda n μ) :
    ((μ.1 : ℂ) - (μ.2 : ℂ)) * (2 * (n : ℂ) + 1 + (μ.2 : ℂ) - (μ.1 : ℂ)) =
      (2 * (n : ℂ) + 1) * (ellCoeff n μ : ℂ) - (ellCoeff n μ : ℂ) ^ 2 := by
  have h12 : μ.2 ≤ μ.1 := hμ.1
  have hsub : μ.1 - μ.2 ≤ 2 * n + 1 := hμ.2
  rw [ellCoeff_def]
  by_cases h : μ.1 - μ.2 ≤ 2 * n + 1 - (μ.1 - μ.2)
  · rw [min_eq_left h, Nat.cast_sub h12]
    ring
  · rw [min_eq_right (le_of_not_ge h), Nat.cast_sub hsub, Nat.cast_sub h12]
    push_cast
    ring

private lemma totalDegree_linear_poly_le_one (a b c : ℂ) :
    (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C b * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C c).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  refine max_le ?_ (Nat.zero_le 1)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- Polynomial interpolation characterization of harmonic Capelli eigenvalues `c_ν(μ)` for
`ν ∈ Λ_{n, ℋ}^*`: there exists a symmetric bivariate polynomial of degree at most `|ν|` whose
evaluation at `shiftedPt n μ` reproduces `c_ν(μ)` on `Λ_n^*` and `δ_{μ, ν}` on all partitions
`μ` of size at most `|ν|`. -/
theorem exists_poly_capelliEigenvalue_harmonic {n : ℕ} {ν : ℕ × ℕ} (hν : IsHarmonicIndex n ν) :
    ∃ P : MvPolynomial (Fin 2) ℂ,
      P.IsSymmetric ∧
      P.totalDegree ≤ partSize ν ∧
      (∀ μ : ℕ × ℕ, IsDualLambda n μ →
        MvPolynomial.eval (shiftedPt n μ) P = capelliEigenvalue n ν μ) ∧
      (∀ μ : ℕ × ℕ, IsPartition μ → partSize μ ≤ partSize ν →
        MvPolynomial.eval (shiftedPt n μ) P = if μ = ν then 1 else 0) := by
  have hν_dl : IsDualLambda n ν := hν.isDualLambda
  have hν_mem : ν ∈ dualLambdaSet (partSize ν) n := hν_dl.mem_dualLambdaSet le_rfl
  obtain ⟨a, ha⟩ := exists_coeffs_capelliOp_eq_sum_basisElemUEA hν_mem
  let c : ℂ := (n : ℂ) + 1 / 2
  let f₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.C c
  let f₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 - MvPolynomial.X 0 + MvPolynomial.C c
  let q₁ : MvPolynomial (Fin 2) ℂ := f₁ * f₂
  let q₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c
  let P : MvPolynomial (Fin 2) ℂ :=
    ∑ lam ∈ lambdaSet (partSize ν) n,
      MvPolynomial.C (a lam) * q₁ ^ lam.2 * q₂ ^ (lam.1 - lam.2)
  have hsym : P.IsSymmetric := by
    rw [isSymmetric_iff_swapVars]
    have hq1 : swapVars q₁ = q₁ := by
      simp only [q₁, f₁, f₂, map_mul, map_add, map_sub, swapVars_X_zero, swapVars_X_one,
        swapVars_C, mul_comm]
    have hq2 : swapVars q₂ = q₂ := by
      simp only [q₂, map_add, swapVars_X_zero, swapVars_X_one, swapVars_C]
      ring
    simp only [P, map_sum, map_mul, map_pow, swapVars_C, hq1, hq2]
  have hdeg : P.totalDegree ≤ partSize ν := by
    refine MvPolynomial.totalDegree_finsetSum_le fun lam hlam ↦ ?_
    have hlam_mem := mem_lambdaSet_iff.mp hlam
    have hf1 : f₁.totalDegree ≤ 1 := by
      have heq : f₁ = MvPolynomial.C (1 : ℂ) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (-1 : ℂ) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C c := by
        simp only [f₁, map_one, one_mul, map_neg, neg_mul, sub_eq_add_neg]
      rw [heq]
      exact totalDegree_linear_poly_le_one 1 (-1) c
    have hf2 : f₂.totalDegree ≤ 1 := by
      have heq : f₂ = MvPolynomial.C (-1 : ℂ) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (1 : ℂ) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C c := by
        simp only [f₂, map_one, one_mul, map_neg, neg_mul, sub_eq_add_neg]
        ring
      rw [heq]
      exact totalDegree_linear_poly_le_one (-1) 1 c
    have hq1_deg : q₁.totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul f₁ f₂).trans (Nat.add_le_add hf1 hf2)
    have hq2_deg : q₂.totalDegree ≤ 1 := by
      have heq : q₂ = MvPolynomial.C (1 : ℂ) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (1 : ℂ) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C c := by
        simp only [q₂, map_one, one_mul]
      rw [heq]
      exact totalDegree_linear_poly_le_one 1 1 c
    have hpow1 : (q₁ ^ lam.2).totalDegree ≤ 2 * lam.2 := by
      calc
        (q₁ ^ lam.2).totalDegree ≤ lam.2 * q₁.totalDegree := MvPolynomial.totalDegree_pow q₁ lam.2
        _ ≤ lam.2 * 2 := Nat.mul_le_mul_left lam.2 hq1_deg
        _ = 2 * lam.2 := Nat.mul_comm _ _
    have hpow2 : (q₂ ^ (lam.1 - lam.2)).totalDegree ≤ lam.1 - lam.2 := by
      calc
        (q₂ ^ (lam.1 - lam.2)).totalDegree
          ≤ (lam.1 - lam.2) * q₂.totalDegree := MvPolynomial.totalDegree_pow q₂ (lam.1 - lam.2)
        _ ≤ (lam.1 - lam.2) * 1 := Nat.mul_le_mul_left _ hq2_deg
        _ = lam.1 - lam.2 := Nat.mul_one _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) le_rfl).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hle := Nat.add_le_add hpow1 hpow2
    have hsum : 2 * lam.2 + (lam.1 - lam.2) ≤ partSize ν := by omega
    exact hle.trans hsum
  have heval_dual : ∀ μ : ℕ × ℕ, IsDualLambda n μ →
      MvPolynomial.eval (shiftedPt n μ) P = capelliEigenvalue n ν μ := by
    intro μ hμ
    have hact := congrArg
      (fun D : PolyDiffOp n ↦ (D : Module.End ℂ (SuperPoly n)) (irredHwVec n μ)) ha
    have hcoe_sum :
        ((∑ lam ∈ lambdaSet (partSize ν) n,
          a lam • ueaToPolyDiff n (basisElemUEA n lam) : PolyDiffOp n) :
          Module.End ℂ (SuperPoly n)) =
        ∑ lam ∈ lambdaSet (partSize ν) n,
          a lam • (ueaToPolyDiff n (basisElemUEA n lam) : Module.End ℂ (SuperPoly n)) := by
      change (PolyDiffOp n).val _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun lam _ ↦ rfl
    rw [hcoe_sum, capelliOp_apply_mem_irredSummand hμ (irredHwVec_mem_irredSummand hμ),
      LinearMap.sum_apply] at hact
    have hterm_act : ∀ lam ∈ lambdaSet (partSize ν) n,
        (a lam • (ueaToPolyDiff n (basisElemUEA n lam) : Module.End ℂ (SuperPoly n)))
          (irredHwVec n μ) =
        (a lam * Polynomial.aeval (n : ℂ) (lambdaEntryPoly n lam μ)) • irredHwVec n μ := by
      intro lam _
      rw [LinearMap.smul_apply,
        basisElemUEA_apply_mem_irredSummand hμ (irredHwVec_mem_irredSummand hμ), smul_smul]
    rw [Finset.sum_congr rfl hterm_act, ← Finset.sum_smul] at hact
    have hcap_eq : capelliEigenvalue n ν μ =
        ∑ lam ∈ lambdaSet (partSize ν) n,
          a lam * Polynomial.aeval (n : ℂ) (lambdaEntryPoly n lam μ) :=
      smul_left_injective ℂ (irredHwVec_ne_zero n μ) hact
    rw [hcap_eq]
    simp only [P, map_sum, map_mul, map_pow, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have hq1_eval : MvPolynomial.eval (shiftedPt n μ) q₁ =
        (2 * (n : ℂ) + 1) * (ellCoeff n μ : ℂ) - (ellCoeff n μ : ℂ) ^ 2 := by
      rw [← ellCoeff_quad_eq hμ]
      simp only [q₁, f₁, f₂, c, map_mul, map_add, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, shiftedPt_zero, shiftedPt_one]
      ring
    have hq2_eval : MvPolynomial.eval (shiftedPt n μ) q₂ = (μ.1 : ℂ) + (μ.2 : ℂ) := by
      simp only [q₂, c, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
        shiftedPt_zero, shiftedPt_one]
      ring
    rw [hq1_eval, hq2_eval, aeval_lambdaEntryPoly]
    ring
  refine ⟨P, hsym, hdeg, heval_dual, fun μ hμ_part hμ_le ↦ ?_⟩
  have hν_sz : partSize ν ≤ 2 * n + 1 := by
    rw [partSize_apply, hν.1, add_zero]
    exact hν.2
  have hμ_dl : IsDualLambda n μ :=
    IsDualLambda.of_partSize_le hμ_part (le_trans hμ_le hν_sz)
  rw [heval_dual μ hμ_dl, capelliEigenvalue_eq_kronecker_of_le hν_dl hμ_dl hμ_le]

/-- Identification of harmonic Capelli eigenvalues `c_ν(μ)` (`ν ∈ Λ_{n, ℋ}^*`, `μ ∈ Λ_n^*`)
with the normalized Knop–Sahi interpolation polynomial `P_ν^ρ(μ + ρ) / knopSahiNorm n ν`. -/
theorem capelliEigenvalue_harmonic_eq_knopSahi {n : ℕ} {ν μ : ℕ × ℕ}
    (hν : IsHarmonicIndex n ν) (hμ : IsDualLambda n μ) :
    capelliEigenvalue n ν μ =
      MvPolynomial.eval (shiftedPt n μ) (knopSahiPoly n ν) / knopSahiNorm n ν := by
  obtain ⟨P, hsym, hdeg, heval_dual, heval_kron⟩ := exists_poly_capelliEigenvalue_harmonic hν
  let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (knopSahiNorm n ν) * P
  have hQ : IsKnopSahiPoly n ν Q := by
    refine ⟨(MvPolynomial.IsSymmetric.C _).mul hsym, ?_, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hdeg
    · intro η hη12 hηdeg hηne
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_C,
        heval_kron η hη12 hηdeg, ite_eq_right_iff.mpr fun h ↦ absurd h hηne, mul_zero]
    · rw [MvPolynomial.eval_mul, MvPolynomial.eval_C,
        heval_kron ν hν.isDualLambda.1 le_rfl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  have hQ_eq : Q = knopSahiPoly n ν := hQ.eq_knopSahiPoly hν.isDualLambda.1
  have hevalQ := congrArg (MvPolynomial.eval (shiftedPt n μ)) hQ_eq
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, heval_dual μ hμ] at hevalQ
  exact eq_div_of_mul_eq (knopSahiNorm_ne_zero n ν) (by rw [mul_comm]; exact hevalQ)

/-- Explicit sum formula for harmonic Capelli eigenvalues `c_ν(μ)` (`ν ∈ Λ_{n, ℋ}^*`,
`μ ∈ Λ_n^*`). -/
theorem capelliEigenvalue_harmonic_explicit {n : ℕ} {ν μ : ℕ × ℕ}
    (hν : IsHarmonicIndex n ν) (hμ : IsDualLambda n μ) :
    capelliEigenvalue n ν μ =
      (1 / fallingFact ((n : ℂ) + 1 / 2) ν.1) *
        ∑ i ∈ Finset.range (ν.1 + 1),
          genChoose ((n : ℂ) + 1 / 2) (ν.1 - i) * genChoose ((n : ℂ) + 1 / 2) i *
            fallingFact ((μ.1 : ℂ) - (i : ℂ)) (ν.1 - i) * fallingFact (μ.2 : ℂ) i := by
  rw [capelliEigenvalue_harmonic_eq_knopSahi hν hμ]
  have hν_eq : ν = (ν.1, 0) := Prod.ext rfl hν.1
  conv_lhs => rw [hν_eq]
  rw [knopSahiPoly_zero, eval_knopSahiHarmPoly_div_norm, ← one_div]

/-! ### Main explicit formula for all Capelli eigenvalues -/

/-- Explicit factored formula `c_ν(μ) = a · b` for all Capelli eigenvalues (`ν, μ ∈ Λ_n^*`). -/
theorem capelliEigenvalue_explicit {n : ℕ} {ν μ : ℕ × ℕ}
    (hν : IsDualLambda n ν) (hμ : IsDualLambda n μ) :
    capelliEigenvalue n ν μ = capelliFormulaA n ν μ * capelliFormulaB n ν μ := by
  rw [capelliEigenvalue_iterated hν hμ]
  by_cases hlt : μ.2 < ν.2
  · rw [fallingFact_natCast_eq_zero_of_lt hlt, capelliFormulaA_def,
      fallingFact_natCast_eq_zero_of_lt hlt, zero_mul, zero_div, zero_mul, zero_div, zero_mul]
  · have hle : ν.2 ≤ μ.2 := Nat.le_of_not_lt hlt
    have hν2_μ1 : ν.2 ≤ μ.1 := le_trans hle hμ.1
    rw [min_eq_left hle, Nat.sub_self]
    have hν' : IsHarmonicIndex n (ν.1 - ν.2, 0) := by
      rw [isHarmonicIndex_iff]
      exact ⟨rfl, hν.2⟩
    have hμ' : IsDualLambda n (μ.1 - ν.2, μ.2 - ν.2) := by
      rw [isDualLambda_iff]
      exact ⟨Nat.sub_le_sub_right hμ.1 _, by have := hμ.1; have := hμ.2; omega⟩
    rw [capelliEigenvalue_harmonic_explicit hν' hμ', capelliFormulaA_def, capelliFormulaB_def]
    dsimp only
    have hsum_eq :
        ∑ i ∈ Finset.range (ν.1 - ν.2 + 1),
          genChoose ((n : ℂ) + 1 / 2) (ν.1 - ν.2 - i) * genChoose ((n : ℂ) + 1 / 2) i *
            fallingFact (((μ.1 - ν.2 : ℕ) : ℂ) - (i : ℂ)) (ν.1 - ν.2 - i) *
            fallingFact ((μ.2 - ν.2 : ℕ) : ℂ) i =
        ∑ i ∈ Finset.range (ν.1 - ν.2 + 1),
          genChoose ((n : ℂ) + 1 / 2) (ν.1 - ν.2 - i) * genChoose ((n : ℂ) + 1 / 2) i *
            fallingFact ((μ.1 : ℂ) - (ν.2 : ℂ) - (i : ℂ)) (ν.1 - ν.2 - i) *
            fallingFact ((μ.2 : ℂ) - (ν.2 : ℂ)) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_sub hν2_μ1, Nat.cast_sub hle]
    rw [hsum_eq, ← mul_assoc]
    congr 1
    have h1 : (ν.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : fallingFact ((ν.1 : ℂ) - ((n : ℂ) + 1 / 2)) ν.2 ≠ 0 :=
      fallingFact_nat_sub_half_ne_zero ν.1 n ν.2
    have h3 : fallingFact ((n : ℂ) + 1 / 2) (ν.1 - ν.2) ≠ 0 :=
      fallingFact_nat_add_half_ne_zero n (ν.1 - ν.2)
    field_simp [h1, h2, h3]

/-- Knop–Sahi interpolation formula for all Capelli eigenvalues (`ν, μ ∈ Λ_n^*`):
`c_ν(μ) = P_ν^ρ(μ₁ - n - 1/2, μ₂) / knopSahiNorm n ν`. -/
theorem capelliEigenvalue_eq_knopSahi {n : ℕ} {ν μ : ℕ × ℕ}
    (hν : IsDualLambda n ν) (hμ : IsDualLambda n μ) :
    capelliEigenvalue n ν μ =
      MvPolynomial.eval (shiftedPt n μ) (knopSahiPoly n ν) / knopSahiNorm n ν :=
  (capelliEigenvalue_explicit hν hμ).trans (eval_knopSahiPoly_div_norm n hν.1 μ).symm

end Papers.arxiv_2011_08357
