module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.TrigonometricOperators
public import PaperLib.Analysis.RuijsenaarsMacdonald.EllipticKernel
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Kajihara's Multiple $q$-Hypergeometric Euler Transformation Formula

This module proves Kajihara's multiple $q$-hypergeometric Euler transformation formula in unequal
ranks (`kajihara_euler_transformation`) under standard Lean axioms from the Kajihara--Noumi
multiple elliptic hypergeometric duality theorem (`RuijsenaarsMacdonald.kajiharaNoumi_duality`):

1. **Balanced degree-$r$ trigonometric identity (`kajihara_trig_balanced_degree_eq`)**: lifts
   nonzero multiplicative variables on $(\mathrm{Fin}\,(m + 1), \mathrm{Fin}\,(n + 1))$ with
   $\prod_j a_j = \prod_l b_l$ to additive variables satisfying $\sum_j A_j = \sum_l B_l$.
2. **Unbalanced degree-$r$ convolution identity (`kajihara_trig_degree_eq`)**: adjoins auxiliary
   variables $(\varepsilon, \alpha^{-1})$ and $(\varepsilon, \beta^{-1})$ and lets
   $\varepsilon \to 0$.
3. **Analytic summation (`kajihara_euler_transformation_mul`, `kajihara_euler_transformation`)**:
   combines uniform multi-index norm bounds, Cauchy's analytic $q$-binomial series, and analytic
   continuation to $\|u / \alpha\| < 1 \wedge \|u / \beta\| < 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`, Section 5,
lines 1159--1190, equation (5.24) ).
-/

public section

namespace Papers.arxiv_2012_03135

open Filter Finset RuijsenaarsMacdonald
open scoped BigOperators Topology

/-! ### 1. Kajihara trigonometric summand and balanced degree-$r$ duality -/

/-- Multi-index summand of Kajihara's trigonometric Euler transformation formula for variables
$z : \mathrm{Fin}\,m \to \mathbb{C}$, $w : \mathrm{Fin}\,n \to \mathbb{C}$ and parameters
$a : \mathrm{Fin}\,m \to \mathbb{C}$, $b : \mathrm{Fin}\,n \to \mathbb{C}$ at base $q$. -/
noncomputable def kajiharaTrigTerm (q : ℂ) {m n : ℕ} (z a : Fin m → ℂ) (w b : Fin n → ℂ)
    (μ : Fin m → ℕ) : ℂ :=
  (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (q ^ (μ i) * z i - q ^ (μ j) * z j) / (z i - z j)) *
    (∏ i : Fin m, ∏ j : Fin m,
      TauCeti.qPochhammer (a j * z i / z j) q (μ i) /
        TauCeti.qPochhammer (q * z i / z j) q (μ i)) *
    (∏ i : Fin m, ∏ l : Fin n,
      TauCeti.qPochhammer (z i * w l / b l) q (μ i) / TauCeti.qPochhammer (z i * w l) q (μ i))

/-- Definitional formula for `kajiharaTrigTerm`. -/
theorem kajiharaTrigTerm_def (q : ℂ) {m n : ℕ} (z a : Fin m → ℂ) (w b : Fin n → ℂ)
    (μ : Fin m → ℕ) :
    kajiharaTrigTerm q z a w b μ =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (q ^ (μ i) * z i - q ^ (μ j) * z j) / (z i - z j)) *
        (∏ i : Fin m, ∏ j : Fin m,
          TauCeti.qPochhammer (a j * z i / z j) q (μ i) /
            TauCeti.qPochhammer (q * z i / z j) q (μ i)) *
        (∏ i : Fin m, ∏ l : Fin n,
          TauCeti.qPochhammer (z i * w l / b l) q (μ i) /
            TauCeti.qPochhammer (z i * w l) q (μ i)) := by rfl

/-- At the zero multi-index $\mu = 0$, `kajiharaTrigTerm` evaluates to `1` whenever the coordinates
of $z$ are pairwise distinct. -/
@[simp]
theorem kajiharaTrigTerm_zero (q : ℂ) {m n : ℕ} {z : Fin m → ℂ}
    (hz : ∀ i j : Fin m, i ≠ j → z i ≠ z j) (a : Fin m → ℂ) (w b : Fin n → ℂ) :
    kajiharaTrigTerm q z a w b 0 = 1 := by
  simp only [kajiharaTrigTerm_def, Pi.zero_apply, pow_zero, one_mul, TauCeti.qPochhammer_zero,
    div_one, Finset.prod_const_one, mul_one]
  exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦
    div_self (sub_ne_zero.mpr (hz i j (ne_of_lt (Finset.mem_Ioi.mp hj))))

private lemma trigExp_sum_finset {α : Type*} (s : Finset α) (g : α → ℂ) :
    trigExp (∑ a ∈ s, g a) = ∏ a ∈ s, trigExp (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, trigExp_add, ih]

private lemma sum_Ioi_add_succ {m : ℕ} (μ : Fin (m + 1) → ℕ) :
    (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, (μ i + μ j)) = m * ∑ i : Fin (m + 1), μ i := by
  have htot : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (μ i + μ j)) =
      2 * ((m + 1) * ∑ i : Fin (m + 1), μ i) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      ← Finset.mul_sum]; ring
  have h1 : (∑ x : Fin (m + 1), ∑ y : Fin (m + 1), if x < y then μ x + μ y else 0) =
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, (μ i + μ j) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  have h2 : (∑ x : Fin (m + 1), ∑ y : Fin (m + 1), if y < x then μ y + μ x else 0) =
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, (μ i + μ j) := by rw [Finset.sum_comm, h1]
  have h3 : (∑ x : Fin (m + 1), ∑ y : Fin (m + 1), if x = y then 2 * μ x else 0) =
      2 * ∑ i : Fin (m + 1), μ i := by simp [Finset.mul_sum]
  have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (μ i + μ j)) =
      2 * (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, (μ i + μ j)) + 2 * ∑ i : Fin (m + 1), μ i := by
    have hpt : ∀ i j : Fin (m + 1), μ i + μ j = (if i < j then μ i + μ j else 0) +
        (if j < i then μ j + μ i else 0) + (if i = j then 2 * μ i else 0) := fun i j ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (asymm hlt),
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)]; omega
      · simp only [lt_irrefl, ↓reduceIte]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (asymm hgt),
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt)]; omega
    calc (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (μ i + μ j))
        = (∑ x : Fin (m + 1), ∑ y : Fin (m + 1), if x < y then μ x + μ y else 0) +
          (∑ x : Fin (m + 1), ∑ y : Fin (m + 1), if y < x then μ y + μ x else 0) +
          (∑ x : Fin (m + 1), ∑ y : Fin (m + 1), if x = y then 2 * μ x else 0) := by
          rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j]
          simp only [Finset.sum_add_distrib]
      _ = _ := by rw [h1, h2, h3]; ring
  have hmul : (m + 1) * ∑ i : Fin (m + 1), μ i =
      m * (∑ i : Fin (m + 1), μ i) + ∑ i : Fin (m + 1), μ i := Nat.succ_mul m _
  omega

private lemma kajiharaNoumi_trigTheta_term_eq {m n r : ℕ} (x A : Fin (m + 1) → ℂ)
    (y B : Fin (n + 1) → ℂ) (δ : ℂ) (hbal : ∑ j, A j = ∑ l, B l)
    {μ : Fin (m + 1) → ℕ} (hμ : ∑ i, μ i = r) :
    (diffProd trigTheta (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd trigTheta x) *
        (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
          thetaShiftFac trigTheta (x i - x j + A j) δ (μ i) /
            thetaShiftFac trigTheta (x i - x j + δ) δ (μ i)) *
        (∏ i : Fin (m + 1), ∏ l : Fin (n + 1),
          thetaShiftFac trigTheta (x i + y l - B l) δ (μ i) /
            thetaShiftFac trigTheta (x i + y l) δ (μ i)) =
      trigExp ((r : ℂ) * δ / 2) *
        kajiharaTrigTerm (trigExp δ) (fun i ↦ trigExp (x i)) (fun j ↦ trigExp (A j))
          (fun k ↦ trigExp (y k)) (fun l ↦ trigExp (B l)) μ := by
  have hsum_c : (∑ i : Fin (m + 1), (μ i : ℂ)) = (r : ℂ) := by exact_mod_cast hμ
  have hc_ne : ∀ k : ℕ, (-1 : ℂ) ^ k * trigExp (-((k.choose 2 : ℕ) : ℂ) * δ / 2) ≠ 0 :=
    fun k ↦ mul_ne_zero (pow_ne_zero _ (by norm_num)) (trigExp_ne_zero _)
  let K := kajiharaTrigTerm (trigExp δ) (fun i ↦ trigExp (x i)) (fun j ↦ trigExp (A j))
    (fun k ↦ trigExp (y k)) (fun l ↦ trigExp (B l)) μ
  have h1 : diffProd trigTheta (fun i ↦ x i + (μ i : ℂ) * δ) / diffProd trigTheta x =
      trigExp (-((m : ℂ) * (r : ℂ) * δ) / 2) *
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
          (trigExp δ ^ (μ i) * trigExp (x i) - trigExp δ ^ (μ j) * trigExp (x j)) /
            (trigExp (x i) - trigExp (x j)) := by
    rw [diffProd_def, diffProd_def, ← Finset.prod_div_distrib]
    simp_rw [← Finset.prod_div_distrib]
    have hterm : ∀ i : Fin (m + 1), ∀ j ∈ Finset.Ioi i,
        trigTheta (x i + (μ i : ℂ) * δ - (x j + (μ j : ℂ) * δ)) / trigTheta (x i - x j) =
          trigExp (-(((μ i : ℂ) + (μ j : ℂ)) * δ) / 2) *
            ((trigExp δ ^ (μ i) * trigExp (x i) - trigExp δ ^ (μ j) * trigExp (x j)) /
              (trigExp (x i) - trigExp (x j))) := fun i j _ ↦ by
      rw [trigTheta_sub, trigTheta_sub, trigExp_add, trigExp_add, trigExp_natMul, trigExp_natMul,
        mul_comm (trigExp (x i)), mul_comm (trigExp (x j)), ← div_mul_div_comm, ← trigExp_sub]
      congr 2; ring
    rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hterm i j hj]
    simp_rw [Finset.prod_mul_distrib, ← trigExp_sum_finset]
    congr 1; congr 1
    have hsc := congrArg (Nat.cast (R := ℂ)) (sum_Ioi_add_succ μ)
    rw [hμ] at hsc; push_cast at hsc
    have hlin : (∑ a : Fin (m + 1), ∑ b ∈ Finset.Ioi a, -(((μ a : ℂ) + (μ b : ℂ)) * δ) / 2) =
        -(δ / 2) * ∑ a : Fin (m + 1), ∑ b ∈ Finset.Ioi a, ((μ a : ℂ) + (μ b : ℂ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, hsc]; ring
  have h2 : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      thetaShiftFac trigTheta (x i - x j + A j) δ (μ i) /
        thetaShiftFac trigTheta (x i - x j + δ) δ (μ i)) =
      trigExp ((r : ℂ) * (((m : ℂ) + 1) * δ - ∑ j, A j) / 2) *
        ∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
          TauCeti.qPochhammer (trigExp (A j) * trigExp (x i) / trigExp (x j)) (trigExp δ) (μ i) /
            TauCeti.qPochhammer (trigExp δ * trigExp (x i) / trigExp (x j)) (trigExp δ) (μ i) := by
    have hij : ∀ i j : Fin (m + 1),
        thetaShiftFac trigTheta (x i - x j + A j) δ (μ i) /
          thetaShiftFac trigTheta (x i - x j + δ) δ (μ i) =
        trigExp ((μ i : ℂ) * (δ - A j) / 2) *
          (TauCeti.qPochhammer (trigExp (A j) * trigExp (x i) / trigExp (x j)) (trigExp δ) (μ i) /
            TauCeti.qPochhammer (trigExp δ * trigExp (x i) / trigExp (x j)) (trigExp δ) (μ i)) :=
      fun i j ↦ by
        rw [thetaShiftFac_trigTheta, thetaShiftFac_trigTheta, ← div_mul_div_comm]
        congr 1
        · rw [mul_div_mul_left _ _ (hc_ne (μ i)), ← trigExp_sub]; congr 1; ring
        · congr 2 <;> (rw [trigExp_add, trigExp_sub]; ring)
    rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hij i j]
    simp_rw [Finset.prod_mul_distrib, ← trigExp_sum_finset]
    congr 1; congr 1
    have hinner : ∀ i : Fin (m + 1), (∑ j : Fin (m + 1), (μ i : ℂ) * (δ - A j) / 2) =
        (μ i : ℂ) * (((m : ℂ) + 1) * δ - ∑ j, A j) / 2 := fun i ↦ by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]; push_cast; ring
    simp_rw [hinner, ← Finset.sum_div, ← Finset.sum_mul, hsum_c]
  have h3 : (∏ i : Fin (m + 1), ∏ l : Fin (n + 1),
      thetaShiftFac trigTheta (x i + y l - B l) δ (μ i) /
        thetaShiftFac trigTheta (x i + y l) δ (μ i)) =
      trigExp ((r : ℂ) * (∑ l, B l) / 2) *
        ∏ i : Fin (m + 1), ∏ l : Fin (n + 1),
          TauCeti.qPochhammer (trigExp (x i) * trigExp (y l) / trigExp (B l)) (trigExp δ) (μ i) /
            TauCeti.qPochhammer (trigExp (x i) * trigExp (y l)) (trigExp δ) (μ i) := by
    have hil : ∀ i : Fin (m + 1), ∀ l : Fin (n + 1),
        thetaShiftFac trigTheta (x i + y l - B l) δ (μ i) /
          thetaShiftFac trigTheta (x i + y l) δ (μ i) =
        trigExp ((μ i : ℂ) * B l / 2) *
          (TauCeti.qPochhammer (trigExp (x i) * trigExp (y l) / trigExp (B l)) (trigExp δ) (μ i) /
            TauCeti.qPochhammer (trigExp (x i) * trigExp (y l)) (trigExp δ) (μ i)) := fun i l ↦ by
      rw [thetaShiftFac_trigTheta, thetaShiftFac_trigTheta, ← div_mul_div_comm]
      congr 1
      · rw [mul_div_mul_left _ _ (hc_ne (μ i)), ← trigExp_sub]; congr 1; ring
      · congr 2
        · rw [trigExp_sub, trigExp_add]
        · rw [trigExp_add]
    rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun l _ ↦ hil i l]
    simp_rw [Finset.prod_mul_distrib, ← trigExp_sum_finset]
    congr 1; congr 1
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, hsum_c]
  change _ = trigExp ((r : ℂ) * δ / 2) * K
  rw [h1, h2, h3]
  have hexp : trigExp (-((m : ℂ) * (r : ℂ) * δ) / 2) *
      trigExp ((r : ℂ) * (((m : ℂ) + 1) * δ - ∑ j, A j) / 2) *
      trigExp ((r : ℂ) * (∑ l, B l) / 2) = trigExp ((r : ℂ) * δ / 2) := by
    rw [← trigExp_add, ← trigExp_add, hbal]; congr 1; ring
  convert congrArg (· * K) hexp using 1; dsimp only [K]; rw [kajiharaTrigTerm_def]; ring

/-- **Balanced degree-$r$ trigonometric Kajihara--Noumi duality**: for $m + 1$ variables $z, a$
and $n + 1$ variables $w, b$ with nonzero entries satisfying $\prod_j a_j = \prod_l b_l$ and
nonvanishing denominators up to order $r$, the homogeneous degree-$r$ multi-index sums of
`kajiharaTrigTerm` are symmetric under $(z, a) \leftrightarrow (w, b)$. -/
theorem kajihara_trig_balanced_degree_eq {m n : ℕ} (r : ℕ) {q : ℂ} (hq : q ≠ 0)
    {z a : Fin (m + 1) → ℂ} {w b : Fin (n + 1) → ℂ}
    (hz0 : ∀ i, z i ≠ 0) (ha0 : ∀ j, a j ≠ 0) (hw0 : ∀ k, w k ≠ 0) (hb0 : ∀ l, b l ≠ 0)
    (hbal : ∏ j, a j = ∏ l, b l)
    (hz_inj : ∀ i j, i ≠ j → z i ≠ z j) (hz_q : ∀ i j, ∀ s < r, 1 - q * z i / z j * q ^ s ≠ 0)
    (hw_inj : ∀ k l, k ≠ l → w k ≠ w l) (hw_q : ∀ k l, ∀ s < r, 1 - q * w k / w l * q ^ s ≠ 0)
    (hzw_q : ∀ i l, ∀ s < r, 1 - z i * w l * q ^ s ≠ 0) :
    ∑ μ ∈ (Finset.univ : Finset (Fin (m + 1))).piAntidiag r, kajiharaTrigTerm q z a w b μ =
      ∑ ν ∈ (Finset.univ : Finset (Fin (n + 1))).piAntidiag r, kajiharaTrigTerm q w b z a ν := by
  let c2pi : ℂ := 2 * ↑Real.pi * Complex.I
  have hc2pi : c2pi ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let logLift : ℂ → ℂ := fun c ↦ Complex.log c / c2pi
  let δ := logLift q
  let x : Fin (m + 1) → ℂ := fun i ↦ logLift (z i)
  let y : Fin (n + 1) → ℂ := fun k ↦ logLift (w k)
  let A₀ : Fin (m + 1) → ℂ := fun j ↦ logLift (a j)
  let B : Fin (n + 1) → ℂ := fun l ↦ logLift (b l)
  have hδ : trigExp δ = q := trigExp_log_div q hq
  have hx_exp : (fun i ↦ trigExp (x i)) = z := funext fun i ↦ trigExp_log_div (z i) (hz0 i)
  have hy_exp : (fun k ↦ trigExp (y k)) = w := funext fun k ↦ trigExp_log_div (w k) (hw0 k)
  have hA₀_exp : ∀ j, trigExp (A₀ j) = a j := fun j ↦ trigExp_log_div (a j) (ha0 j)
  have hB_exp : (fun l ↦ trigExp (B l)) = b := funext fun l ↦ trigExp_log_div (b l) (hb0 l)
  have hexp_diff : Complex.exp (c2pi * (∑ j, A₀ j - ∑ l, B l)) = 1 := by
    rw [← trigExp_def, trigExp_sub, trigExp_sum_finset, trigExp_sum_finset]
    simp_rw [hA₀_exp, fun l ↦ congrFun hB_exp l]
    exact div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb0 l) |>.mpr hbal
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_diff
  have hdiff_int : ∑ j, A₀ j - ∑ l, B l = (k : ℂ) :=
    mul_left_cancel₀ hc2pi (by linear_combination hk)
  let A : Fin (m + 1) → ℂ := Function.update A₀ 0 (A₀ 0 - (k : ℂ))
  have hA_exp : (fun j ↦ trigExp (A j)) = a := funext fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp only [A, Function.update_self, trigExp_sub, hA₀_exp 0]
      rw [show (k : ℂ) = (k : ℂ) * 1 by ring, trigExp_intMul, trigExp_def, mul_one,
        Complex.exp_two_pi_mul_I, one_zpow, div_one]
    · simp only [A, Function.update_of_ne hj, hA₀_exp j]
  have hAB_bal : ∑ j, A j = ∑ l, B l := by
    have hup := Finset.sum_update_of_mem (Finset.mem_univ (0 : Fin (m + 1))) A₀ (A₀ 0 - (k : ℂ))
    rw [Finset.sdiff_singleton_eq_erase] at hup
    have htot := Finset.add_sum_erase Finset.univ A₀ (Finset.mem_univ (0 : Fin (m + 1)))
    dsimp only [A]; linear_combination hup + htot + hdiff_int
  have hdu := kajiharaNoumi_duality isHirotaEntire_trigTheta r (x := x) (a := A) (y := y)
    (b := B) (δ := δ) hAB_bal
    (fun i j hij ↦ by
      rw [trigTheta_sub, mul_ne_zero_iff, congrFun hx_exp i, congrFun hx_exp j]
      exact ⟨trigExp_ne_zero _, sub_ne_zero.mpr (hz_inj i j hij)⟩)
    (fun i j s hs ↦ by
      rw [trigTheta_ne_zero_iff, show x i - x j + ((s : ℂ) + 1) * δ =
        δ + (x i - x j) + (s : ℂ) * δ by ring, trigExp_add, trigExp_add, trigExp_sub,
        trigExp_natMul, hδ, congrFun hx_exp i, congrFun hx_exp j]
      intro h1; rw [← mul_div_assoc] at h1; exact hz_q i j s hs (by linear_combination -h1))
    (fun k l hkl ↦ by
      rw [trigTheta_sub, mul_ne_zero_iff, congrFun hy_exp k, congrFun hy_exp l]
      exact ⟨trigExp_ne_zero _, sub_ne_zero.mpr (hw_inj k l hkl)⟩)
    (fun k l s hs ↦ by
      rw [trigTheta_ne_zero_iff, show y k - y l + ((s : ℂ) + 1) * δ =
        δ + (y k - y l) + (s : ℂ) * δ by ring, trigExp_add, trigExp_add, trigExp_sub,
        trigExp_natMul, hδ, congrFun hy_exp k, congrFun hy_exp l]
      intro h1; rw [← mul_div_assoc] at h1; exact hw_q k l s hs (by linear_combination -h1))
    (fun i l s hs ↦ by
      rw [trigTheta_ne_zero_iff, trigExp_add, trigExp_add, trigExp_natMul, hδ,
        congrFun hx_exp i, congrFun hy_exp l]
      intro h1; exact hzw_q i l s hs (by linear_combination -h1))
  have hlhs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (m + 1))).piAntidiag r) rfl
    fun μ hμ ↦ by
      simpa only [hδ, hx_exp, hA_exp, hy_exp, hB_exp] using
        kajiharaNoumi_trigTheta_term_eq x A y B δ hAB_bal (Finset.mem_piAntidiag.mp hμ).1
  have hrhs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n + 1))).piAntidiag r) rfl
    fun ν hν ↦ by
      simpa only [hδ, hx_exp, hA_exp, hy_exp, hB_exp] using
        kajiharaNoumi_trigTheta_term_eq y B x A δ hAB_bal.symm (Finset.mem_piAntidiag.mp hν).1
  rw [hlhs, hrhs, ← Finset.mul_sum, ← Finset.mul_sum] at hdu
  exact mul_left_cancel₀ (trigExp_ne_zero _) hdu

/-! ### 2. Unbalanced degree-$r$ convolution identity via the $(Z, W) \to (0, 0)$ limit -/

private lemma sum_piAntidiag_fin_succ {m : ℕ} (r : ℕ) (F : (Fin (m + 1) → ℕ) → ℂ) :
    ∑ μ ∈ (Finset.univ : Finset (Fin (m + 1))).piAntidiag r, F μ =
      ∑ p ∈ Finset.antidiagonal r,
        ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag p.2,
          F (Fin.snoc (α := fun _ ↦ ℕ) μ p.1) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun μ ↦ ⟨(μ (Fin.last m), ∑ i : Fin m, μ (Fin.castSucc i)), Fin.init μ⟩)
    (fun s ↦ Fin.snoc (α := fun _ ↦ ℕ) s.2 s.1.1)
    (fun μ hμ ↦ ?_) (fun s hs ↦ ?_) (fun μ _ ↦ Fin.snoc_init_self μ)
    (fun s hs ↦ ?_) (fun μ _ ↦ by dsimp only; rw [Fin.snoc_init_self])
  · rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag]
    dsimp only
    refine ⟨?_, by simp [Fin.init_def], fun _ _ ↦ Finset.mem_univ _⟩
    have hsum := (Finset.mem_piAntidiag.mp hμ).1
    rw [Fin.sum_univ_castSucc] at hsum; omega
  · rcases s with ⟨⟨μ₀, l⟩, μ⟩
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag] at hs
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    have h1 : μ₀ + l = r := hs.1
    have h2 : ∑ x : Fin m, μ x = l := hs.2.1
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
  · rcases s with ⟨⟨μ₀, l⟩, μ⟩
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag] at hs
    ext
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, hs.2.1]
    · simp [Fin.init_def, Fin.snoc_castSucc]

private lemma prod_Ioi_castSucc {m : ℕ} (i : Fin m) (g : Fin (m + 1) → ℂ) :
    (∏ j ∈ Finset.Ioi i.castSucc, g j) =
      g (Fin.last m) * ∏ j ∈ Finset.Ioi i, g j.castSucc := by
  have heq : Finset.Ioi i.castSucc =
      insert (Fin.last m) ((Finset.Ioi i).image Fin.castSucc) := by
    ext k; simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [Fin.castSucc_lt_last]
    · simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_injective m).eq_iff]
  have hnotMem : Fin.last m ∉ (Finset.Ioi i).image Fin.castSucc := by simp
  rw [heq, Finset.prod_insert hnotMem,
    Finset.prod_image fun _ _ _ _ h ↦ Fin.castSucc_injective m h]

private lemma tendsto_qPochhammer_of_tendsto_zero {α : Type*} {l : Filter α} {g : α → ℂ}
    (hg : Tendsto g l (nhds 0)) (q : ℂ) (k : ℕ) :
    Tendsto (fun x ↦ TauCeti.qPochhammer (g x) q k) l (nhds 1) := by
  simp_rw [TauCeti.qPochhammer_def]
  have h := tendsto_finsetProd (Finset.range k) (f := fun s x ↦ (1 : ℂ) - g x * q ^ s)
    (a := fun _ ↦ (1 : ℂ)) fun s _ ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hg.mul_const (q ^ s))
  simpa using h

private lemma tendsto_prod_qPochhammer_ratio_zero {ι : Type*} (s : Finset ι)
    {g₁ g₂ : ι → ℂ → ℂ} (hg₁ : ∀ i ∈ s, Tendsto (g₁ i) (nhdsWithin 0 {0}ᶜ) (nhds 0))
    (hg₂ : ∀ i ∈ s, Tendsto (g₂ i) (nhdsWithin 0 {0}ᶜ) (nhds 0)) (q : ℂ) (k : ι → ℕ) :
    Tendsto (fun ε : ℂ ↦ ∏ i ∈ s,
        TauCeti.qPochhammer (g₁ i ε) q (k i) / TauCeti.qPochhammer (g₂ i ε) q (k i))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hp := tendsto_finsetProd s (a := fun _ ↦ (1 : ℂ)) fun i hi ↦ by
    have h1 := tendsto_qPochhammer_of_tendsto_zero (hg₁ i hi) q (k i)
    have h2 := tendsto_qPochhammer_of_tendsto_zero (hg₂ i hi) q (k i)
    simpa only [Pi.div_def, div_one] using h1.div h2 one_ne_zero
  simpa only [Finset.prod_const_one] using hp

private lemma tendsto_kajiharaTrigSum_snoc {m n : ℕ} (r : ℕ) {q : ℂ} (hq0 : q ≠ 0)
    (z a : Fin m → ℂ) (w b : Fin n → ℂ) (hz0 : ∀ i, z i ≠ 0) :
    Tendsto (fun ε : ℂ ↦
        ∑ μ_ext ∈ (Finset.univ : Finset (Fin (m + 1))).piAntidiag r,
          kajiharaTrigTerm q (Fin.snoc (α := fun _ ↦ ℂ) z ε)
            (Fin.snoc (α := fun _ ↦ ℂ) a (∏ j, a j)⁻¹)
            (Fin.snoc (α := fun _ ↦ ℂ) w ε)
            (Fin.snoc (α := fun _ ↦ ℂ) b (∏ l, b l)⁻¹) μ_ext)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ p ∈ Finset.antidiagonal r,
        (TauCeti.qPochhammer (∏ j, a j)⁻¹ q p.1 / TauCeti.qPochhammer q q p.1) *
          ((∏ j, a j)⁻¹ ^ p.2 *
            ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag p.2,
              kajiharaTrigTerm q z a w b μ))) := by
  let α := ∏ j, a j; let β := ∏ l, b l
  let zE (ε : ℂ) : Fin (m + 1) → ℂ := Fin.snoc z ε
  let aE : Fin (m + 1) → ℂ := Fin.snoc a α⁻¹
  let wE (ε : ℂ) : Fin (n + 1) → ℂ := Fin.snoc w ε
  let bE : Fin (n + 1) → ℂ := Fin.snoc b β⁻¹
  change Tendsto (fun ε : ℂ ↦
      ∑ μ_ext ∈ (Finset.univ : Finset (Fin (m + 1))).piAntidiag r,
        kajiharaTrigTerm q (zE ε) aE (wE ε) bE μ_ext) _ _
  simp_rw [sum_piAntidiag_fin_succ r]
  refine tendsto_finsetSum (Finset.antidiagonal r) fun p _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun μ hμ ↦ ?_
  let μE : Fin (m + 1) → ℕ := Fin.snoc μ p.1
  let Pdiff := ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (q ^ (μ i) * z i - q ^ (μ j) * z j) / (z i - z j)
  let Pzz := ∏ i : Fin m, ∏ j : Fin m,
    TauCeti.qPochhammer (a j * z i / z j) q (μ i) / TauCeti.qPochhammer (q * z i / z j) q (μ i)
  let Pzw := ∏ i : Fin m, ∏ l : Fin n,
    TauCeti.qPochhammer (z i * w l / b l) q (μ i) / TauCeti.qPochhammer (z i * w l) q (μ i)
  change Tendsto (fun ε : ℂ ↦ kajiharaTrigTerm q (zE ε) aE (wE ε) bE μE) _ _
  have hμ_sum : ∑ i : Fin m, μ i = p.2 := (Finset.mem_piAntidiag.mp hμ).1
  have hid0 : Tendsto (fun ε : ℂ ↦ ε) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hne0 : ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, ε ≠ 0 := eventually_mem_nhdsWithin
  have hlim1 : Tendsto (fun ε : ℂ ↦ ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
      (q ^ (μE i) * zE ε i - q ^ (μE j) * zE ε j) / (zE ε i - zE ε j))
      (nhdsWithin 0 {0}ᶜ) (nhds (q ^ p.2 * Pdiff)) := by
    have hIoi_last : Finset.Ioi (Fin.last m) = ∅ := by ext j; simp [Fin.le_last]
    have hrew : ∀ ε : ℂ, (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
          (q ^ (μE i) * zE ε i - q ^ (μE j) * zE ε j) / (zE ε i - zE ε j)) =
        (∏ i : Fin m, (q ^ (μ i) * z i - q ^ p.1 * ε) / (z i - ε)) * Pdiff := fun ε ↦ by
      rw [Fin.prod_univ_castSucc, hIoi_last, Finset.prod_empty, mul_one]
      simp_rw [prod_Ioi_castSucc, zE, μE, Fin.snoc_castSucc, Fin.snoc_last,
        Finset.prod_mul_distrib]; rfl
    simp_rw [hrew]; refine (?_ : Tendsto _ _ (nhds (q ^ p.2))).mul_const Pdiff
    rw [← hμ_sum, ← Finset.prod_pow_eq_pow_sum]
    refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
    simpa only [Pi.div_def, mul_zero, sub_zero, mul_div_cancel_right₀ _ (hz0 i)] using
      ((tendsto_const_nhds (x := q ^ (μ i) * z i)).sub (hid0.const_mul (q ^ p.1))).div
        ((tendsto_const_nhds (x := z i)).sub hid0) (by simpa using hz0 i)
  have hlim2 : Tendsto (fun ε : ℂ ↦ ∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      TauCeti.qPochhammer (aE j * zE ε i / zE ε j) q (μE i) /
        TauCeti.qPochhammer (q * zE ε i / zE ε j) q (μE i))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((TauCeti.qPochhammer α⁻¹ q p.1 / TauCeti.qPochhammer q q p.1) *
        ((α⁻¹ * q⁻¹) ^ p.2 * Pzz))) := by
    have hrew : ∀ ε : ℂ, (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
          TauCeti.qPochhammer (aE j * zE ε i / zE ε j) q (μE i) /
            TauCeti.qPochhammer (q * zE ε i / zE ε j) q (μE i)) =
        (TauCeti.qPochhammer (α⁻¹ * ε / ε) q p.1 / TauCeti.qPochhammer (q * ε / ε) q p.1) *
          ((∏ i : Fin m, TauCeti.qPochhammer (α⁻¹ * z i / ε) q (μ i) /
              TauCeti.qPochhammer (q * z i / ε) q (μ i)) *
            (∏ j : Fin m, TauCeti.qPochhammer (a j * ε / z j) q p.1 /
              TauCeti.qPochhammer (q * ε / z j) q p.1) * Pzz) := fun ε ↦ by
      rw [Fin.prod_univ_castSucc]
      simp_rw [Fin.prod_univ_castSucc, zE, aE, μE, Fin.snoc_castSucc, Fin.snoc_last,
        Finset.prod_mul_distrib]; ring
    simp_rw [hrew]
    have hll : Tendsto (fun ε : ℂ ↦
        TauCeti.qPochhammer (α⁻¹ * ε / ε) q p.1 / TauCeti.qPochhammer (q * ε / ε) q p.1)
        (nhdsWithin 0 {0}ᶜ) (nhds (TauCeti.qPochhammer α⁻¹ q p.1 / TauCeti.qPochhammer q q p.1)) :=
      tendsto_const_nhds.congr' (hne0.mono fun ε hε ↦ by
        dsimp only; rw [mul_div_cancel_right₀ _ hε, mul_div_cancel_right₀ _ hε])
    have hil : Tendsto (fun ε : ℂ ↦ ∏ i : Fin m, TauCeti.qPochhammer (α⁻¹ * z i / ε) q (μ i) /
        TauCeti.qPochhammer (q * z i / ε) q (μ i))
        (nhdsWithin 0 {0}ᶜ) (nhds ((α⁻¹ * q⁻¹) ^ p.2)) := by
      rw [← hμ_sum, ← Finset.prod_pow_eq_pow_sum]
      refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
      rw [← show (∏ _s ∈ Finset.range (μ i), (α⁻¹ * q⁻¹)) = (α⁻¹ * q⁻¹) ^ (μ i) by simp]
      simp_rw [TauCeti.qPochhammer_def, ← Finset.prod_div_distrib]
      refine tendsto_finsetProd (Finset.range (μ i)) fun s _ ↦ ?_
      have hcongr : ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ,
          (1 - α⁻¹ * z i / ε * q ^ s) / (1 - q * z i / ε * q ^ s) =
            (ε - α⁻¹ * z i * q ^ s) / (ε - q * z i * q ^ s) := hne0.mono fun ε hε ↦ by
        rw [show 1 - α⁻¹ * z i / ε * q ^ s = (ε - α⁻¹ * z i * q ^ s) / ε by field_simp [hε],
          show 1 - q * z i / ε * q ^ s = (ε - q * z i * q ^ s) / ε by field_simp [hε],
          div_div_div_cancel_right₀ hε]
      have hzne := hz0 i; have hqs := pow_ne_zero s hq0
      have hden_ne : (0 : ℂ) - q * z i * q ^ s ≠ 0 := by
        rw [zero_sub, neg_ne_zero]; exact mul_ne_zero (mul_ne_zero hq0 hzne) hqs
      have hlim_s := (hid0.sub (tendsto_const_nhds (x := α⁻¹ * z i * q ^ s))).div
        (hid0.sub (tendsto_const_nhds (x := q * z i * q ^ s))) hden_ne
      have hval : ((0 : ℂ) - α⁻¹ * z i * q ^ s) / ((0 : ℂ) - q * z i * q ^ s) = α⁻¹ * q⁻¹ := by
        field_simp [hq0, hzne, hqs]; ring
      exact (hval ▸ hlim_s).congr' (hcongr.mono fun _ h ↦ h.symm)
    have hlj := tendsto_prod_qPochhammer_ratio_zero (Finset.univ : Finset (Fin m))
      (fun j _ ↦ by simpa using (hid0.const_mul (a j)).div_const (z j))
      (fun j _ ↦ by simpa using (hid0.const_mul q).div_const (z j)) q (fun _ ↦ p.1)
    simpa only [mul_one] using hll.mul ((hil.mul hlj).mul_const Pzz)
  have hlim3 : Tendsto (fun ε : ℂ ↦ ∏ i : Fin (m + 1), ∏ l : Fin (n + 1),
      TauCeti.qPochhammer (zE ε i * wE ε l / bE l) q (μE i) /
        TauCeti.qPochhammer (zE ε i * wE ε l) q (μE i))
      (nhdsWithin 0 {0}ᶜ) (nhds Pzw) := by
    have hrew : ∀ ε : ℂ, (∏ i : Fin (m + 1), ∏ l : Fin (n + 1),
          TauCeti.qPochhammer (zE ε i * wE ε l / bE l) q (μE i) /
            TauCeti.qPochhammer (zE ε i * wE ε l) q (μE i)) =
        (TauCeti.qPochhammer (ε * ε / β⁻¹) q p.1 / TauCeti.qPochhammer (ε * ε) q p.1) *
          ((∏ i : Fin m, TauCeti.qPochhammer (z i * ε / β⁻¹) q (μ i) /
              TauCeti.qPochhammer (z i * ε) q (μ i)) *
            (∏ l : Fin n, TauCeti.qPochhammer (ε * w l / b l) q p.1 /
              TauCeti.qPochhammer (ε * w l) q p.1) * Pzw) := fun ε ↦ by
      rw [Fin.prod_univ_castSucc]
      simp_rw [Fin.prod_univ_castSucc, zE, wE, bE, μE, Fin.snoc_castSucc, Fin.snoc_last,
        Finset.prod_mul_distrib]; ring
    simp_rw [hrew]
    have hc1 : Tendsto (fun ε : ℂ ↦
        TauCeti.qPochhammer (ε * ε / β⁻¹) q p.1 / TauCeti.qPochhammer (ε * ε) q p.1)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa only [Pi.div_def, div_one] using
        (tendsto_qPochhammer_of_tendsto_zero
          (by simpa only [zero_mul, zero_div] using (hid0.mul hid0).div_const β⁻¹) q p.1).div
        (tendsto_qPochhammer_of_tendsto_zero
          (by simpa only [zero_mul] using hid0.mul hid0) q p.1) one_ne_zero
    have hc2 := tendsto_prod_qPochhammer_ratio_zero (Finset.univ : Finset (Fin m))
      (fun i _ ↦ by simpa only [mul_zero, zero_div] using (hid0.const_mul (z i)).div_const β⁻¹)
      (fun i _ ↦ by simpa only [mul_zero] using hid0.const_mul (z i)) q μ
    have hc3 := tendsto_prod_qPochhammer_ratio_zero (Finset.univ : Finset (Fin n))
      (fun l _ ↦ by simpa only [zero_mul, zero_div] using (hid0.mul_const (w l)).div_const (b l))
      (fun l _ ↦ by simpa only [zero_mul] using hid0.mul_const (w l)) q (fun _ ↦ p.1)
    simpa only [one_mul, mul_one] using hc1.mul ((hc2.mul hc3).mul_const Pzw)
  have hcomb := (hlim1.mul hlim2).mul hlim3
  have hq_inv : q ^ p.2 * q⁻¹ ^ p.2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  have htarget : (q ^ p.2 * Pdiff) *
      ((TauCeti.qPochhammer α⁻¹ q p.1 / TauCeti.qPochhammer q q p.1) * ((α⁻¹ * q⁻¹) ^ p.2 * Pzz)) *
      Pzw = (TauCeti.qPochhammer α⁻¹ q p.1 / TauCeti.qPochhammer q q p.1) *
        (α⁻¹ ^ p.2 * kajiharaTrigTerm q z a w b μ) := by
    rw [kajiharaTrigTerm_def, mul_pow]
    dsimp only [Pdiff, Pzz, Pzw]
    linear_combination (TauCeti.qPochhammer α⁻¹ q p.1 / TauCeti.qPochhammer q q p.1) *
      α⁻¹ ^ p.2 * Pdiff * Pzz * Pzw * hq_inv
  exact htarget ▸ hcomb

private lemma eventually_snoc_inj {m : ℕ} {z : Fin m → ℂ} (hz0 : ∀ i, z i ≠ 0)
    (hz_inj : ∀ i j, i ≠ j → z i ≠ z j) :
    ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, ∀ i j : Fin (m + 1), i ≠ j →
      Fin.snoc (α := fun _ ↦ ℂ) z ε i ≠ Fin.snoc (α := fun _ ↦ ℂ) z ε j := by
  let zE (ε : ℂ) : Fin (m + 1) → ℂ := Fin.snoc z ε
  change ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, ∀ i j : Fin (m + 1), i ≠ j → zE ε i ≠ zE ε j
  have hne_c : ∀ {c : ℂ}, c ≠ 0 → ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, ε ≠ c := fun {c} hc ↦
    nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm hc))
  rw [eventually_all]; intro i; rw [eventually_all]; intro j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp
  · rename_i j₀; simp only [zE, Fin.snoc_last, Fin.snoc_castSucc]
    exact (hne_c (hz0 j₀)).mono fun _ h _ ↦ h
  · rename_i i₀; simp only [zE, Fin.snoc_castSucc, Fin.snoc_last]
    exact (hne_c (hz0 i₀)).mono fun _ h _ ↦ h.symm
  · rename_i i₀ j₀; simp only [zE, Fin.snoc_castSucc, ne_eq, (Fin.castSucc_injective m).eq_iff]
    exact Eventually.of_forall fun _ hij ↦ hz_inj i₀ j₀ hij

private lemma eventually_snoc_q_ne {m r : ℕ} {q : ℂ} (hq0 : q ≠ 0)
    (hq_one : ∀ s < r, 1 - q ^ (s + 1) ≠ 0) {z : Fin m → ℂ} (hz0 : ∀ i, z i ≠ 0)
    (hz_q : ∀ i j, ∀ s < r, 1 - q * z i / z j * q ^ s ≠ 0) :
    ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, ∀ i j : Fin (m + 1), ∀ s : Fin r,
      1 - q * Fin.snoc (α := fun _ ↦ ℂ) z ε i /
        Fin.snoc (α := fun _ ↦ ℂ) z ε j * q ^ (s : ℕ) ≠ 0 := by
  let zE (ε : ℂ) : Fin (m + 1) → ℂ := Fin.snoc z ε
  change ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, ∀ i j : Fin (m + 1), ∀ s : Fin r,
    1 - q * zE ε i / zE ε j * q ^ (s : ℕ) ≠ 0
  have hid0 : Tendsto (fun ε : ℂ ↦ ε) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hne_c : ∀ {c : ℂ}, c ≠ 0 → ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, ε ≠ c := fun {c} hc ↦
    nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm hc))
  have hmul_zero : ∀ c : ℂ, ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, 1 - c * ε ≠ 0 := fun c ↦ by
    have hcont : Tendsto (fun ε : ℂ ↦ 1 - c * ε) (nhdsWithin 0 {0}ᶜ) (nhds (1 - c * 0)) :=
      tendsto_const_nhds.sub (hid0.const_mul c)
    rw [mul_zero, sub_zero] at hcont; exact hcont.eventually_ne one_ne_zero
  rw [eventually_all]; intro i; rw [eventually_all]; intro j; rw [eventually_all]; intro s
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp only [zE, Fin.snoc_last]
    exact eventually_mem_nhdsWithin.mono fun ε (hε : ε ≠ 0) ↦ by
      rw [mul_div_cancel_right₀ _ hε, ← pow_succ']; exact hq_one s s.2
  · rename_i j₀; simp only [zE, Fin.snoc_last, Fin.snoc_castSucc]
    exact (hmul_zero (q * (z j₀)⁻¹ * q ^ (s : ℕ))).mono fun ε h ↦ by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
  · rename_i i₀; simp only [zE, Fin.snoc_castSucc, Fin.snoc_last]
    refine (eventually_mem_nhdsWithin.and
      (hne_c (mul_ne_zero (mul_ne_zero hq0 (hz0 i₀)) (pow_ne_zero (s : ℕ) hq0)))).mono ?_
    rintro ε ⟨hε : ε ≠ 0, hne⟩ h0; apply hne; field_simp [hε] at h0; linear_combination h0
  · rename_i i₀ j₀; simp only [zE, Fin.snoc_castSucc]
    exact Eventually.of_forall fun _ ↦ hz_q i₀ j₀ s s.2

/-- **Unbalanced degree-$r$ convolution identity for Kajihara's Euler transformation**: obtained
by extending $(z, a)$ and $(w, b)$ to $(m + 1, n + 1)$ balanced variables via $(\varepsilon,
\alpha^{-1})$ and $(\varepsilon, \beta^{-1})$ and taking the limit $\varepsilon \to 0$. -/
theorem kajihara_trig_degree_eq {m n : ℕ} (r : ℕ) {q : ℂ} (hq0 : q ≠ 0)
    (hq_one : ∀ s < r, 1 - q ^ (s + 1) ≠ 0) {z a : Fin m → ℂ} {w b : Fin n → ℂ}
    (hz0 : ∀ i, z i ≠ 0) (ha0 : ∀ j, a j ≠ 0) (hw0 : ∀ k, w k ≠ 0) (hb0 : ∀ l, b l ≠ 0)
    (hz_inj : ∀ i j, i ≠ j → z i ≠ z j) (hz_q : ∀ i j, ∀ s < r, 1 - q * z i / z j * q ^ s ≠ 0)
    (hw_inj : ∀ k l, k ≠ l → w k ≠ w l) (hw_q : ∀ k l, ∀ s < r, 1 - q * w k / w l * q ^ s ≠ 0)
    (hzw_q : ∀ i l, ∀ s < r, 1 - z i * w l * q ^ s ≠ 0) :
    ∑ p ∈ Finset.antidiagonal r,
        (TauCeti.qPochhammer (∏ j, a j)⁻¹ q p.1 / TauCeti.qPochhammer q q p.1) *
          ((∏ j, a j)⁻¹ ^ p.2 *
            ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag p.2, kajiharaTrigTerm q z a w b μ) =
      ∑ p ∈ Finset.antidiagonal r,
        (TauCeti.qPochhammer (∏ l, b l)⁻¹ q p.1 / TauCeti.qPochhammer q q p.1) *
          ((∏ l, b l)⁻¹ ^ p.2 *
            ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag p.2, kajiharaTrigTerm q w b z a ν) := by
  let α := ∏ j, a j; let β := ∏ l, b l
  let zE (ε : ℂ) : Fin (m + 1) → ℂ := Fin.snoc z ε
  let aE : Fin (m + 1) → ℂ := Fin.snoc a α⁻¹
  let wE (ε : ℂ) : Fin (n + 1) → ℂ := Fin.snoc w ε
  let bE : Fin (n + 1) → ℂ := Fin.snoc b β⁻¹
  have hα0 : α ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha0 j
  have hβ0 : β ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb0 l
  have hid0 : Tendsto (fun ε : ℂ ↦ ε) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmul_zero : ∀ c : ℂ, ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, 1 - c * ε ≠ 0 := fun c ↦ by
    have hcont : Tendsto (fun ε : ℂ ↦ 1 - c * ε) (nhdsWithin 0 {0}ᶜ) (nhds (1 - c * 0)) :=
      tendsto_const_nhds.sub (hid0.const_mul c)
    rw [mul_zero, sub_zero] at hcont; exact hcont.eventually_ne one_ne_zero
  have hev_zw_q : ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ, ∀ i : Fin (m + 1), ∀ l : Fin (n + 1),
      ∀ s : Fin r, 1 - zE ε i * wE ε l * q ^ (s : ℕ) ≠ 0 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro l; rw [eventually_all]; intro s
    cases i using Fin.lastCases <;> cases l using Fin.lastCases
    · simp only [zE, wE, Fin.snoc_last]
      have hcont : Tendsto (fun ε : ℂ ↦ 1 - ε * ε * q ^ (s : ℕ))
          (nhdsWithin 0 {0}ᶜ) (nhds (1 - 0 * 0 * q ^ (s : ℕ))) :=
        tendsto_const_nhds.sub ((hid0.mul hid0).mul_const _)
      simp only [mul_zero, zero_mul, sub_zero] at hcont; exact hcont.eventually_ne one_ne_zero
    · rename_i l₀; simp only [zE, wE, Fin.snoc_last, Fin.snoc_castSucc]
      exact (hmul_zero (w l₀ * q ^ (s : ℕ))).mono fun ε h ↦ by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
    · rename_i i₀; simp only [zE, wE, Fin.snoc_castSucc, Fin.snoc_last]
      exact (hmul_zero (z i₀ * q ^ (s : ℕ))).mono fun ε h ↦ by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
    · rename_i i₀ l₀; simp only [zE, wE, Fin.snoc_castSucc]
      exact Eventually.of_forall fun _ ↦ hzw_q i₀ l₀ s s.2
  have heq_ev : ∀ᶠ ε : ℂ in nhdsWithin 0 {0}ᶜ,
      ∑ μ_ext ∈ (Finset.univ : Finset (Fin (m + 1))).piAntidiag r,
          kajiharaTrigTerm q (zE ε) aE (wE ε) bE μ_ext =
        ∑ ν_ext ∈ (Finset.univ : Finset (Fin (n + 1))).piAntidiag r,
          kajiharaTrigTerm q (wE ε) bE (zE ε) aE ν_ext := by
    filter_upwards [eventually_mem_nhdsWithin, eventually_snoc_inj hz0 hz_inj,
      eventually_snoc_inj hw0 hw_inj, eventually_snoc_q_ne hq0 hq_one hz0 hz_q,
      eventually_snoc_q_ne hq0 hq_one hw0 hw_q, hev_zw_q]
      with ε (hε : ε ≠ 0) hzi hwi hzq hwq hzwq
    exact kajihara_trig_balanced_degree_eq r hq0
      (fun i ↦ by cases i using Fin.lastCases <;> simp [zE, hε, hz0])
      (fun j ↦ by cases j using Fin.lastCases <;> simp [aE, hα0, ha0])
      (fun k ↦ by cases k using Fin.lastCases <;> simp [wE, hε, hw0])
      (fun l ↦ by cases l using Fin.lastCases <;> simp [bE, hβ0, hb0])
      (by rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          simp [aE, bE, Fin.snoc_castSucc, Fin.snoc_last, α, β, mul_inv_cancel₀ hα0,
            mul_inv_cancel₀ hβ0])
      hzi (fun i j s hs ↦ hzq i j ⟨s, hs⟩) hwi (fun k l s hs ↦ hwq k l ⟨s, hs⟩)
      (fun i l s hs ↦ hzwq i l ⟨s, hs⟩)
  exact tendsto_nhds_unique
    ((tendsto_kajiharaTrigSum_snoc r hq0 z a w b hz0).congr' heq_ev)
    (tendsto_kajiharaTrigSum_snoc r hq0 w b z a hw0)

/-! ### 3. Multi-index convergence and Kajihara's Euler transformation formula -/

private lemma exists_norm_qPochhammer_div_le {q : ℂ} (hq1 : ‖q‖ < 1) (c : ℂ) {d : ℂ}
    (hd : ∀ s : ℕ, 1 - d * q ^ s ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ,
      ‖TauCeti.qPochhammer c q k / TauCeti.qPochhammer d q k‖ ≤ B := by
  have hd' : ∀ s : ℕ, d * q ^ s ≠ 1 := fun s h ↦ hd s (by rw [h, sub_self])
  obtain ⟨B, hB⟩ := (((TauCeti.tendsto_qPochhammer hq1 c).div
    (TauCeti.tendsto_qPochhammer hq1 d)
    (TauCeti.qPochhammerInf_ne_zero hq1 hd')).norm).bddAbove_range
  exact ⟨max B 0, le_max_right _ _, fun k ↦ (hB ⟨k, rfl⟩).trans (le_max_left _ _)⟩

private lemma exists_norm_finsetProd_le {ι α : Type*} (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖f i a‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖∏ i ∈ s, f i a‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_le_one, fun _ ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨B₁, hB₁0, hB₁⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨B₂, hB₂0, hB₂⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨B₁ * B₂, mul_nonneg hB₁0 hB₂0, fun a ↦ ?_⟩
    rw [Finset.prod_insert hi, norm_mul]; exact mul_le_mul (hB₁ a) (hB₂ a) (norm_nonneg _) hB₁0

private lemma exists_norm_kajiharaTrigTerm_le {m n : ℕ} {q : ℂ} (hq1 : ‖q‖ < 1)
    {z : Fin m → ℂ} (a : Fin m → ℂ) {w : Fin n → ℂ} (b : Fin n → ℂ)
    (hz_q : ∀ i j : Fin m, ∀ s : ℕ, 1 - q * z i / z j * q ^ s ≠ 0)
    (hzw_q : ∀ i : Fin m, ∀ l : Fin n, ∀ s : ℕ, 1 - z i * w l * q ^ s ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ : Fin m → ℕ, ‖kajiharaTrigTerm q z a w b μ‖ ≤ M := by
  have hpow : ∀ (c : ℂ) (k : ℕ), ‖q ^ k * c‖ ≤ ‖c‖ := fun c k ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq1.le)
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_finsetProd_le (Finset.univ : Finset (Fin m))
    (fun i (μ : Fin m → ℕ) ↦ ∏ j ∈ Finset.Ioi i,
      (q ^ (μ i) * z i - q ^ (μ j) * z j) / (z i - z j)) fun i _ ↦
    exists_norm_finsetProd_le (Finset.Ioi i) _ fun j _ ↦
      ⟨(‖z i‖ + ‖z j‖) / ‖z i - z j‖, by positivity, fun μ ↦ by
        rw [norm_div]; exact div_le_div_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add (hpow (z i) (μ i)) (hpow (z j) (μ j))))
          (norm_nonneg _)⟩
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_finsetProd_le (Finset.univ : Finset (Fin m))
    (fun i (μ : Fin m → ℕ) ↦ ∏ j : Fin m,
      TauCeti.qPochhammer (a j * z i / z j) q (μ i) /
        TauCeti.qPochhammer (q * z i / z j) q (μ i)) fun i _ ↦
    exists_norm_finsetProd_le Finset.univ _ fun j _ ↦ by
      obtain ⟨C, hC0, hC⟩ := exists_norm_qPochhammer_div_le hq1 (a j * z i / z j) (hz_q i j)
      exact ⟨C, hC0, fun μ ↦ hC (μ i)⟩
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_norm_finsetProd_le (Finset.univ : Finset (Fin m))
    (fun i (μ : Fin m → ℕ) ↦ ∏ l : Fin n,
      TauCeti.qPochhammer (z i * w l / b l) q (μ i) /
        TauCeti.qPochhammer (z i * w l) q (μ i)) fun i _ ↦
    exists_norm_finsetProd_le Finset.univ _ fun l _ ↦ by
      obtain ⟨C, hC0, hC⟩ := exists_norm_qPochhammer_div_le hq1 (z i * w l / b l) (hzw_q i l)
      exact ⟨C, hC0, fun μ ↦ hC (μ i)⟩
  refine ⟨B₁ * B₂ * B₃, by positivity, fun μ ↦ ?_⟩
  rw [kajiharaTrigTerm_def, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (hB₁ μ) (hB₂ μ) (norm_nonneg _) hB₁0) (hB₃ μ)
    (norm_nonneg _) (mul_nonneg hB₁0 hB₂0)

private lemma summable_pow_sum_fin (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun μ : Fin m → ℕ ↦ r ^ (∑ i : Fin m, μ i)) := by
  induction m with
  | zero => exact Summable.of_finite
  | succ m ih =>
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun μ ↦ (μ 0, Fin.tail μ)
        left_inv := fun p ↦ by simp, right_inv := fun μ ↦ Fin.cons_self_tail μ }
    rw [← e.summable_iff]
    refine ((summable_geometric_of_lt_one hr0 hr1).mul_of_nonneg ih
      (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)).congr fun p ↦ ?_
    change r ^ p.1 * r ^ (∑ i : Fin m, p.2 i) = r ^ (∑ i : Fin (m + 1), Fin.cons p.1 p.2 i)
    rw [Fin.sum_univ_succ, Fin.cons_zero, pow_add]; simp

private lemma hasSum_piAntidiag_of_summable {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {f : (Fin m → ℕ) → E} (hf : Summable f) :
    HasSum (fun l : ℕ ↦ ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, f μ)
      (∑' μ : Fin m → ℕ, f μ) := by
  let σ : ((l : ℕ) × {μ : Fin m → ℕ // μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l}) ≃
      (Fin m → ℕ) :=
    { toFun := fun s ↦ s.2.1
      invFun := fun μ ↦ ⟨∑ i, μ i, ⟨μ, Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ mem_univ _⟩⟩⟩
      left_inv := fun ⟨l, ⟨μ, hμ⟩⟩ ↦ by
        have hl : ∑ i, μ i = l := (Finset.mem_piAntidiag.mp hμ).1; subst hl; rfl
      right_inv := fun _ ↦ rfl }
  refine (σ.hasSum_iff.mpr hf.hasSum).sigma fun l ↦ ?_
  change HasSum (fun c : {μ // μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l} ↦ f c.1) _
  simpa only [Finset.sum_coe_sort] using
    (hasSum_fintype fun c : {μ // μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l} ↦ f c.1)

/-- Absolute summability of Kajihara's trigonometric series on the open unit disk $\|v\| < 1$ when
$\|q\| < 1$ and denominators do not vanish. -/
theorem summable_kajiharaTrigTerm {m n : ℕ} {q v : ℂ} (hq1 : ‖q‖ < 1) (hv : ‖v‖ < 1)
    {z : Fin m → ℂ} (a : Fin m → ℂ) {w : Fin n → ℂ} (b : Fin n → ℂ)
    (hz_q : ∀ i j : Fin m, ∀ s : ℕ, 1 - q * z i / z j * q ^ s ≠ 0)
    (hzw_q : ∀ i : Fin m, ∀ l : Fin n, ∀ s : ℕ, 1 - z i * w l * q ^ s ≠ 0) :
    Summable (fun μ : Fin m → ℕ ↦ v ^ (∑ i, μ i) * kajiharaTrigTerm q z a w b μ) := by
  obtain ⟨M, _, hM⟩ := exists_norm_kajiharaTrigTerm_le hq1 a b hz_q hzw_q
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun μ ↦ ?_)
    ((summable_pow_sum_fin m (norm_nonneg v) hv).mul_right M)
  rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (hM μ) (pow_nonneg (norm_nonneg v) _)

/-- Summability of the degree-grouped Kajihara trigonometric series on $\|v\| < 1$. -/
theorem summable_degree_kajiharaTrigTerm {m n : ℕ} {q v : ℂ} (hq1 : ‖q‖ < 1) (hv : ‖v‖ < 1)
    {z : Fin m → ℂ} (a : Fin m → ℂ) {w : Fin n → ℂ} (b : Fin n → ℂ)
    (hz_q : ∀ i j : Fin m, ∀ s : ℕ, 1 - q * z i / z j * q ^ s ≠ 0)
    (hzw_q : ∀ i : Fin m, ∀ l : Fin n, ∀ s : ℕ, 1 - z i * w l * q ^ s ≠ 0) :
    Summable (fun l : ℕ ↦ v ^ l *
      ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, kajiharaTrigTerm q z a w b μ) :=
  (hasSum_piAntidiag_of_summable (summable_kajiharaTrigTerm hq1 hv a b hz_q hzw_q)).summable.congr
    fun l ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ hμ ↦ by rw [(Finset.mem_piAntidiag.mp hμ).1]

/-- Grouping Kajihara's multi-index `tsum` over `Fin m → ℕ` by total degree $l = |\mu|$. -/
theorem tsum_degree_kajiharaTrigTerm {m n : ℕ} {q v : ℂ} (hq1 : ‖q‖ < 1) (hv : ‖v‖ < 1)
    {z : Fin m → ℂ} (a : Fin m → ℂ) {w : Fin n → ℂ} (b : Fin n → ℂ)
    (hz_q : ∀ i j : Fin m, ∀ s : ℕ, 1 - q * z i / z j * q ^ s ≠ 0)
    (hzw_q : ∀ i : Fin m, ∀ l : Fin n, ∀ s : ℕ, 1 - z i * w l * q ^ s ≠ 0) :
    (∑' l : ℕ, v ^ l *
        ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, kajiharaTrigTerm q z a w b μ) =
      ∑' μ : Fin m → ℕ, v ^ (∑ i, μ i) * kajiharaTrigTerm q z a w b μ := by
  rw [← (hasSum_piAntidiag_of_summable
    (summable_kajiharaTrigTerm hq1 hv a b hz_q hzw_q)).tsum_eq]
  refine tsum_congr fun l ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ hμ ↦ by rw [(Finset.mem_piAntidiag.mp hμ).1]

private lemma summable_norm_degree_kajiharaTrigTerm {m n : ℕ} {q : ℂ} (hq1 : ‖q‖ < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : Fin m → ℂ} (a : Fin m → ℂ) {w : Fin n → ℂ} (b : Fin n → ℂ)
    (hz_q : ∀ i j : Fin m, ∀ s : ℕ, 1 - q * z i / z j * q ^ s ≠ 0)
    (hzw_q : ∀ i : Fin m, ∀ l : Fin n, ∀ s : ℕ, 1 - z i * w l * q ^ s ≠ 0) :
    Summable (fun l : ℕ ↦ r ^ l *
      ‖∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, kajiharaTrigTerm q z a w b μ‖) := by
  obtain ⟨M, _, hM⟩ := exists_norm_kajiharaTrigTerm_le hq1 a b hz_q hzw_q
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
    (hasSum_piAntidiag_of_summable ((summable_pow_sum_fin m hr0 hr1).mul_right M)).summable
  calc r ^ l * ‖∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, kajiharaTrigTerm q z a w b μ‖
      ≤ r ^ l * ∑ _μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, M :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ hM μ)) (pow_nonneg hr0 l)
    _ = ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, r ^ (∑ i, μ i) * M := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ hμ ↦ by rw [(Finset.mem_piAntidiag.mp hμ).1]

private lemma differentiableOn_degree_kajiharaSeries {m n : ℕ} {q α : ℂ} (hq1 : ‖q‖ < 1)
    (hα0 : α ≠ 0) {z : Fin m → ℂ} (a : Fin m → ℂ) {w : Fin n → ℂ} (b : Fin n → ℂ)
    (hz_q : ∀ i j : Fin m, ∀ s : ℕ, 1 - q * z i / z j * q ^ s ≠ 0)
    (hzw_q : ∀ i : Fin m, ∀ l : Fin n, ∀ s : ℕ, 1 - z i * w l * q ^ s ≠ 0) :
    DifferentiableOn ℂ (fun u : ℂ ↦ ∑' l : ℕ, (u / α) ^ l *
        ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, kajiharaTrigTerm q z a w b μ)
      (Metric.ball 0 ‖α‖) := by
  let C : ℕ → ℂ := fun l ↦
    ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, kajiharaTrigTerm q z a w b μ
  intro u₀ hu₀
  have hu₀_lt : ‖u₀‖ < ‖α‖ := by simpa using Metric.mem_ball.mp hu₀
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  let ρ : ℝ := (‖u₀‖ + ‖α‖) / 2
  have hρ_gt : ‖u₀‖ < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < ‖α‖ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := (norm_nonneg u₀).trans_lt hρ_gt
  have hsum_dom := summable_norm_degree_kajiharaTrigTerm hq1
    (div_nonneg hρ_pos.le hα_pos.le) ((div_lt_one hα_pos).mpr hρ_lt) a b hz_q hzw_q
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (u : ℂ) ↦ ∑ l ∈ s, (u / α) ^ l * C l)
      (fun u : ℂ ↦ ∑' l : ℕ, (u / α) ^ l * C l) atTop (Metric.ball 0 ρ) :=
    tendstoUniformlyOn_tsum hsum_dom fun l u hu ↦ by
      have hu_le : ‖u‖ ≤ ρ := (by simpa using Metric.mem_ball.mp hu : ‖u‖ < ρ).le
      rw [norm_mul, norm_pow, norm_div]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hu_le hα_pos.le) l)
        (norm_nonneg _)
  have hdiff_ρ := hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun s _ _ ↦ (DifferentiableAt.fun_sum fun l _ ↦
      ((differentiableAt_id.div_const α).pow l).mul
        (differentiableAt_const (C l))).differentiableWithinAt) Metric.isOpen_ball
  exact (hdiff_ρ.differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa using hρ_gt))).differentiableWithinAt

/-- **Cleared-denominator Kajihara Euler transformation formula**: for $0 < \|q\| < 1$, nonzero
variables and parameters with $\alpha = \prod_j a_j$ and $\beta = \prod_l b_l$, nonvanishing
denominators, and any $u \in \mathbb{C}$ satisfying $\|u / \alpha\| < 1$ and $\|u / \beta\| < 1$,
$$(u / \alpha; q)_\infty \sum_{\mu \in \mathbb{N}^m} (u / \alpha)^{|\mu|} K(z, a; w, b; \mu)
= (u / \beta; q)_\infty \sum_{\nu \in \mathbb{N}^n} (u / \beta)^{|\nu|} K(w, b; z, a; \nu).$$ -/
theorem kajihara_euler_transformation_mul {m n : ℕ} {q u : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {z a : Fin m → ℂ} {w b : Fin n → ℂ}
    (hz0 : ∀ i, z i ≠ 0) (ha0 : ∀ j, a j ≠ 0) (hw0 : ∀ k, w k ≠ 0) (hb0 : ∀ l, b l ≠ 0)
    (hz_inj : ∀ i j, i ≠ j → z i ≠ z j) (hz_q : ∀ i j, ∀ s : ℕ, 1 - q * z i / z j * q ^ s ≠ 0)
    (hw_inj : ∀ k l, k ≠ l → w k ≠ w l) (hw_q : ∀ k l, ∀ s : ℕ, 1 - q * w k / w l * q ^ s ≠ 0)
    (hzw_q : ∀ i l, ∀ s : ℕ, 1 - z i * w l * q ^ s ≠ 0)
    (huα : ‖u / ∏ j, a j‖ < 1) (huβ : ‖u / ∏ l, b l‖ < 1) :
    TauCeti.qPochhammerInf (u / ∏ j, a j) q *
        (∑' μ : Fin m → ℕ, (u / ∏ j, a j) ^ (∑ i, μ i) * kajiharaTrigTerm q z a w b μ) =
      TauCeti.qPochhammerInf (u / ∏ l, b l) q *
        (∑' ν : Fin n → ℕ, (u / ∏ l, b l) ^ (∑ k, ν k) * kajiharaTrigTerm q w b z a ν) := by
  let α := ∏ j, a j; let β := ∏ l, b l
  let Cz (l : ℕ) := ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, kajiharaTrigTerm q z a w b μ
  let Cw (l : ℕ) := ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag l, kajiharaTrigTerm q w b z a ν
  have hα0 : α ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha0 j
  have hβ0 : β ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb0 l
  have hzw_symm : ∀ l : Fin n, ∀ i : Fin m, ∀ s : ℕ, 1 - w l * z i * q ^ s ≠ 0 :=
    fun l i s ↦ by rw [mul_comm (w l) (z i)]; exact hzw_q i l s
  rw [← tsum_degree_kajiharaTrigTerm hq1 huα a b hz_q hzw_q,
    ← tsum_degree_kajiharaTrigTerm hq1 huβ b a hw_q hzw_symm]
  change TauCeti.qPochhammerInf (u / α) q * (∑' l : ℕ, (u / α) ^ l * Cz l) =
    TauCeti.qPochhammerInf (u / β) q * (∑' l : ℕ, (u / β) ^ l * Cw l)
  have hq_one : ∀ s : ℕ, 1 - q ^ (s + 1) ≠ 0 := fun s h0 ↦ by
    have hp := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero s)
    rw [← norm_pow, ← sub_eq_zero.mp h0, norm_one] at hp; exact lt_irrefl _ hp
  have hsmall : ∀ u' : ℂ, ‖u'‖ < 1 → ‖u' / α‖ < 1 → ‖u' / β‖ < 1 →
      TauCeti.qPochhammerInf (u' / α) q * (∑' l : ℕ, (u' / α) ^ l * Cz l) =
        TauCeti.qPochhammerInf (u' / β) q * (∑' l : ℕ, (u' / β) ^ l * Cw l) := by
    intro u' hu' hu'α hu'β
    have hcauchy : ∀ {m' n' : ℕ} (z' a' : Fin m' → ℂ) (w' b' : Fin n' → ℂ)
        (hzq' : ∀ i j, ∀ s : ℕ, 1 - q * z' i / z' j * q ^ s ≠ 0)
        (hzwq' : ∀ i l, ∀ s : ℕ, 1 - z' i * w' l * q ^ s ≠ 0), ‖u' / ∏ j, a' j‖ < 1 →
        (TauCeti.qPochhammerInf (u' / ∏ j, a' j) q / TauCeti.qPochhammerInf u' q) *
          (∑' l : ℕ, (u' / ∏ j, a' j) ^ l *
            ∑ μ ∈ (Finset.univ : Finset (Fin m')).piAntidiag l, kajiharaTrigTerm q z' a' w' b' μ) =
        ∑' r : ℕ, u' ^ r * ∑ p ∈ Finset.antidiagonal r,
          (TauCeti.qPochhammer (∏ j, a' j)⁻¹ q p.1 / TauCeti.qPochhammer q q p.1) *
            ((∏ j, a' j)⁻¹ ^ p.2 *
              ∑ μ ∈ (Finset.univ : Finset (Fin m')).piAntidiag p.2,
                kajiharaTrigTerm q z' a' w' b' μ) := by
      intro m' n' z' a' w' b' hzq' hzwq' huv
      let γ := ∏ j, a' j
      have hbin := (hasSum_qBinomialSeries_evalAt (t := γ⁻¹) hq1 hu').tsum_eq
      rw [inv_mul_eq_div] at hbin
      obtain ⟨B, _, hB⟩ := exists_norm_qPochhammer_div_le hq1 γ⁻¹ (fun s ↦ by
        simpa [pow_succ'] using hq_one s)
      have hsum_f : Summable (fun k : ℕ ↦
          ‖TauCeti.qPochhammer γ⁻¹ q k / TauCeti.qPochhammer q q k * u' ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_right (hB k) (pow_nonneg (norm_nonneg u') k))
          ((summable_geometric_of_lt_one (norm_nonneg u') hu').mul_left B)
      have hsum_g : Summable (fun l : ℕ ↦
          ‖(u' / γ) ^ l * ∑ μ ∈ (Finset.univ : Finset (Fin m')).piAntidiag l,
            kajiharaTrigTerm q z' a' w' b' μ‖) := by
        simpa only [norm_mul, norm_pow] using
          summable_norm_degree_kajiharaTrigTerm hq1 (norm_nonneg (u' / γ)) huv a' b' hzq' hzwq'
      rw [← hbin, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_f hsum_g]
      refine tsum_congr fun r ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [div_eq_mul_inv u' γ, mul_pow, ← Finset.mem_antidiagonal.mp hp, pow_add]; ring
    have heq_div : (TauCeti.qPochhammerInf (u' / α) q / TauCeti.qPochhammerInf u' q) *
          (∑' l : ℕ, (u' / α) ^ l * Cz l) =
        (TauCeti.qPochhammerInf (u' / β) q / TauCeti.qPochhammerInf u' q) *
          (∑' l : ℕ, (u' / β) ^ l * Cw l) := by
      rw [hcauchy z a w b hz_q hzw_q hu'α, hcauchy w b z a hw_q hzw_symm hu'β]
      exact tsum_congr fun r ↦ congrArg (u' ^ r * ·) <|
        kajihara_trig_degree_eq r hq0 (fun s _ ↦ hq_one s) hz0 ha0 hw0 hb0
          hz_inj (fun i j s _ ↦ hz_q i j s) hw_inj (fun k l s _ ↦ hw_q k l s)
          (fun i l s _ ↦ hzw_q i l s)
    have hu'_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hu'
    have hmul := congrArg (· * TauCeti.qPochhammerInf u' q) heq_div
    rwa [mul_right_comm, div_mul_cancel₀ _ hu'_ne, mul_right_comm _ _ (TauCeti.qPochhammerInf u' q),
      div_mul_cancel₀ _ hu'_ne] at hmul
  let R : ℝ := min ‖α‖ ‖β‖
  have hR_pos : 0 < R := lt_min (norm_pos_iff.mpr hα0) (norm_pos_iff.mpr hβ0)
  let F_L : ℂ → ℂ := fun w' ↦ TauCeti.qPochhammerInf (w' / α) q * ∑' l : ℕ, (w' / α) ^ l * Cz l
  let F_R : ℂ → ℂ := fun w' ↦ TauCeti.qPochhammerInf (w' / β) q * ∑' l : ℕ, (w' / β) ^ l * Cw l
  have hdiff_L : DifferentiableOn ℂ F_L (Metric.ball 0 R) :=
    (((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.div_const α)).differentiableOn).mul
      ((differentiableOn_degree_kajiharaSeries hq1 hα0 a b hz_q hzw_q).mono
        (Metric.ball_subset_ball (min_le_left _ _)))
  have hdiff_R : DifferentiableOn ℂ F_R (Metric.ball 0 R) :=
    (((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.div_const β)).differentiableOn).mul
      ((differentiableOn_degree_kajiharaSeries hq1 hβ0 b a hw_q hzw_symm).mono
        (Metric.ball_subset_ball (min_le_right _ _)))
  have han : AnalyticOnNhd ℂ (fun w' ↦ F_L w' - F_R w') (Metric.ball 0 R) :=
    (hdiff_L.sub hdiff_R).analyticOnNhd Metric.isOpen_ball
  have hev0 : (fun w' ↦ F_L w' - F_R w') =ᶠ[nhds 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min zero_lt_one hR_pos)] with w' hw'
    have hw'_lt : ‖w'‖ < min 1 R := by simpa using Metric.mem_ball.mp hw'
    have hw'R : ‖w'‖ < R := hw'_lt.trans_le (min_le_right _ _)
    exact sub_eq_zero.mpr (hsmall w' (hw'_lt.trans_le (min_le_left _ _))
      (by rw [norm_div, div_lt_one (norm_pos_iff.mpr hα0)]; exact hw'R.trans_le (min_le_left _ _))
      (by rw [norm_div, div_lt_one (norm_pos_iff.mpr hβ0)]; exact hw'R.trans_le (min_le_right _ _)))
  have hu_mem : u ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff]
    exact ⟨(div_lt_one (norm_pos_iff.mpr hα0)).mp (norm_div u α ▸ huα),
      (div_lt_one (norm_pos_iff.mpr hβ0)).mp (norm_div u β ▸ huβ)⟩
  exact sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball 0 R).isPreconnected (Metric.mem_ball_self hR_pos) hev0 hu_mem)

/-- Degree-grouped formulation of `kajihara_euler_transformation_mul`. -/
theorem kajihara_euler_transformation_degree {m n : ℕ} {q u : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {z a : Fin m → ℂ} {w b : Fin n → ℂ}
    (hz0 : ∀ i, z i ≠ 0) (ha0 : ∀ j, a j ≠ 0) (hw0 : ∀ k, w k ≠ 0) (hb0 : ∀ l, b l ≠ 0)
    (hz_inj : ∀ i j, i ≠ j → z i ≠ z j) (hz_q : ∀ i j, ∀ s : ℕ, 1 - q * z i / z j * q ^ s ≠ 0)
    (hw_inj : ∀ k l, k ≠ l → w k ≠ w l) (hw_q : ∀ k l, ∀ s : ℕ, 1 - q * w k / w l * q ^ s ≠ 0)
    (hzw_q : ∀ i l, ∀ s : ℕ, 1 - z i * w l * q ^ s ≠ 0)
    (huα : ‖u / ∏ j, a j‖ < 1) (huβ : ‖u / ∏ l, b l‖ < 1) :
    TauCeti.qPochhammerInf (u / ∏ j, a j) q *
        (∑' l : ℕ, (u / ∏ j, a j) ^ l *
          ∑ μ ∈ (Finset.univ : Finset (Fin m)).piAntidiag l, kajiharaTrigTerm q z a w b μ) =
      TauCeti.qPochhammerInf (u / ∏ l, b l) q *
        (∑' l : ℕ, (u / ∏ l, b l) ^ l *
          ∑ ν ∈ (Finset.univ : Finset (Fin n)).piAntidiag l, kajiharaTrigTerm q w b z a ν) := by
  have hzw_symm : ∀ l : Fin n, ∀ i : Fin m, ∀ s : ℕ, 1 - w l * z i * q ^ s ≠ 0 :=
    fun l i s ↦ by rw [mul_comm (w l) (z i)]; exact hzw_q i l s
  rw [tsum_degree_kajiharaTrigTerm hq1 huα a b hz_q hzw_q,
    tsum_degree_kajiharaTrigTerm hq1 huβ b a hw_q hzw_symm]
  exact kajihara_euler_transformation_mul hq0 hq1 hz0 ha0 hw0 hb0 hz_inj hz_q hw_inj hw_q
    hzw_q huα huβ

/-- **Kajihara's multiple $q$-hypergeometric Euler transformation formula**: for $0 < \|q\| < 1$,
nonzero variables $z : \mathrm{Fin}\,m \to \mathbb{C}$, $w : \mathrm{Fin}\,n \to \mathbb{C}$ and
parameters $a : \mathrm{Fin}\,m \to \mathbb{C}$, $b : \mathrm{Fin}\,n \to \mathbb{C}$ with
$\alpha = \prod_j a_j$ and $\beta = \prod_l b_l$, nonvanishing denominators, and any $u \in
\mathbb{C}$ satisfying $\|u / \alpha\| < 1$ and $\|u / \beta\| < 1$,
$$\frac{(u / \alpha; q)_\infty}{(u; q)_\infty}
\sum_{\mu \in \mathbb{N}^m} (u / \alpha)^{|\mu|} K(z, a; w, b; \mu)
= \frac{(u / \beta; q)_\infty}{(u; q)_\infty}
\sum_{\nu \in \mathbb{N}^n} (u / \beta)^{|\nu|} K(w, b; z, a; \nu).$$ -/
theorem kajihara_euler_transformation {m n : ℕ} {q u : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {z a : Fin m → ℂ} {w b : Fin n → ℂ}
    (hz0 : ∀ i, z i ≠ 0) (ha0 : ∀ j, a j ≠ 0) (hw0 : ∀ k, w k ≠ 0) (hb0 : ∀ l, b l ≠ 0)
    (hz_inj : ∀ i j, i ≠ j → z i ≠ z j) (hz_q : ∀ i j, ∀ s : ℕ, 1 - q * z i / z j * q ^ s ≠ 0)
    (hw_inj : ∀ k l, k ≠ l → w k ≠ w l) (hw_q : ∀ k l, ∀ s : ℕ, 1 - q * w k / w l * q ^ s ≠ 0)
    (hzw_q : ∀ i l, ∀ s : ℕ, 1 - z i * w l * q ^ s ≠ 0)
    (huα : ‖u / ∏ j, a j‖ < 1) (huβ : ‖u / ∏ l, b l‖ < 1) :
    (TauCeti.qPochhammerInf (u / ∏ j, a j) q / TauCeti.qPochhammerInf u q) *
        (∑' μ : Fin m → ℕ, (u / ∏ j, a j) ^ (∑ i, μ i) * kajiharaTrigTerm q z a w b μ) =
      (TauCeti.qPochhammerInf (u / ∏ l, b l) q / TauCeti.qPochhammerInf u q) *
        (∑' ν : Fin n → ℕ, (u / ∏ l, b l) ^ (∑ k, ν k) * kajiharaTrigTerm q w b z a ν) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact congrArg (· / TauCeti.qPochhammerInf u q)
    (kajihara_euler_transformation_mul hq0 hq1 hz0 ha0 hw0 hb0 hz_inj hz_q hw_inj hw_q hzw_q
      huα huβ)

end Papers.arxiv_2012_03135
