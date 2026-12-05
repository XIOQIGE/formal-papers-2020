module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Virginia Vassilevska Williams,
   "A Refined Laser Method and Faster Matrix Multiplication", arXiv:2010.05846,
   https://arxiv.org/abs/2010.05846, DOI: https://doi.org/10.46298/theoretics.24.21. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05846.TensorValue
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Schönhage Recall, `CslibFrontier` Bridge, Coppersmith–Winograd Rank, and Salem–Spencer Sets

This module formalizes Sections 2.6–2.9 of Alman and Vassilevska Williams (arXiv:2010.05846):

1. **Section 2.6–2.7 exponent bounds & `CslibFrontier` bridge**: Theorem 2.1 (`thm:schonhage`,
   Schönhage's asymptotic sum inequality), `matMulExp_le_three_mul_of_lt_tauValue` (deducing
   `ω ≤ 3 * τ` whenever `asymptoticTriRank F T < tauValue F T τ`), and exact bridges between
   coordinate 3-tensors (`HasTriRankAtMost`, `TriRestrictsTo`, `matMulExp`) and upstream
   `Cslib.Tensor` / `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`.
2. **Section 2.8 Coppersmith–Winograd tensor (`cwTensor`)**: definition, rotational and input-swap
   symmetries, subtensor isomorphism, and exact asymptotic rank `asymptoticTriRank_cwTensor F q =
   q + 2` over arbitrary finite and infinite fields via border-rank interpolation and finite-field
   extensions.
3. **Section 2.9 Salem–Spencer sets (`thm:SS`)**: Behrend's 3AP-free construction in `ZMod M`
   yielding `|A| ≥ M * exp(-C * √(log M))` and `|A| ≥ M ^ (1 - ε)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_05846

open Filter Topology PaperLib PaperLib.PiTensorProduct
open scoped BigOperators

/-! ## Section 1: Schönhage Recall, Value Exponent Bound, and `CslibFrontier` Bridge -/

/-- **Theorem 2.1 (`thm:schonhage`, Schönhage's Asymptotic Sum Inequality)**:
for integers `r > m`, positive dimensions `a_i, b_i, c_i > 0` (`i : Fin m`), if
`asymptoticTriRank F (⨁ i, ⟨a_i, b_i, c_i⟩) ≤ r` and `τ ∈ [2 / 3, 1]` solves
`∑ i, (a_i * b_i * c_i) ^ τ = r`, then `matMulExp F ≤ 3 * τ`. -/
theorem schonhage_asymptotic_sum (F : Type*) [Field F] {m r : ℕ}
    (hmr : m < r) (a b c : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hR : asymptoticTriRank F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) ≤ r)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (2 / 3 : ℝ) 1)
    (hτeq : ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ = (r : ℝ)) :
    matMulExp F ≤ 3 * τ :=
  schonhage_asymptotic_sum_inequality F hmr a b c ha hb hc hR hτ hτeq

private lemma card_le_asymptoticTriRank_triSigmaDirectSum_matMul (F : Type*) [Field F]
    {m : ℕ} (a b c : Fin m → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    (m : ℝ) ≤ asymptoticTriRank F (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) := by
  have hge : ∀ k : ℕ, 1 ≤ k →
      (m : ℝ) ≤ (triRank F (triTensorPow
        (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) k) : ℝ) ^ (k : ℝ)⁻¹ := by
    intro k hk
    let e : Fin (m ^ k) ≃ (Fin k → Fin m) :=
      (Equiv.cast (by simp [Fintype.card_pi, Fintype.card_fin])).trans
        (Fintype.equivFin (Fin k → Fin m)).symm
    have hiso := (triIso_triSigmaDirectSum_reindex
      (fun f : Fin k → Fin m ↦
        matMulTensor F (∏ l, a (f l)) (∏ l, b (f l)) (∏ l, c (f l))) e).trans
      (triIso_triTensorPow_triSigmaDirectSum_matMul F a b c)
    have hrank : m ^ k ≤ triRank F (triTensorPow
        (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) k) := by
      rw [← hiso.triRank_eq]
      calc m ^ k = ∑ _t : Fin (m ^ k), 1 := by simp
        _ ≤ ∑ t : Fin (m ^ k), (∏ l, a (e t l)) * (∏ l, b (e t l)) :=
          Finset.sum_le_sum fun _ _ ↦
            Nat.mul_pos (Finset.prod_pos fun _ _ ↦ ha _) (Finset.prod_pos fun _ _ ↦ hb _)
        _ ≤ triRank F _ := sum_mul_ab_le_triRank _ _ _ (fun _ ↦ Finset.prod_pos fun _ _ ↦ hc _)
    have hcast : ((m : ℝ) ^ k) ≤ (triRank F (triTensorPow
        (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)) k) : ℝ) := by
      exact_mod_cast hrank
    have hpow := Real.rpow_le_rpow (by positivity) hcast (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    have hlhs : ((m : ℝ) ^ k) ^ (k : ℝ)⁻¹ = (m : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
        mul_inv_cancel₀ hk_ne, Real.rpow_one]
    rwa [hlhs] at hpow
  exact ge_of_tendsto (tendsto_asymptoticTriRank F _) (eventually_atTop.mpr ⟨1, hge⟩)

/-- **Value bound on the matrix multiplication exponent** (Section 2.7, via Schönhage's
Asymptotic Sum Inequality): if `asymptoticTriRank F T < tauValue F T τ`, then
`matMulExp F ≤ 3 * τ`. -/
theorem matMulExp_le_three_mul_of_lt_tauValue (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) {τ : ℝ}
    (hlt : asymptoticTriRank F T < tauValue F T τ) :
    matMulExp F ≤ 3 * τ := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  rw [tauValue_eq_sSup] at hlt
  obtain ⟨v, hv_mem, hv_gt⟩ := exists_lt_of_lt_csSup (nonempty_tauValueSet F T τ) hlt
  rw [mem_tauValueSet_iff] at hv_mem
  rcases hv_mem with ⟨n₀, m, hn₀, a, b, c, ha, hb, hc, hres, rfl⟩
  set S := triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i)
  set A := asymptoticTriRank F S
  set B := ∑ i : Fin m, ((a i * b i * c i : ℕ) : ℝ) ^ τ
  have hS_le : A ≤ (asymptoticTriRank F T) ^ (3 * n₀) := by
    have hsym : asymptoticTriRank F (symTensor T) ≤ (asymptoticTriRank F T) ^ 3 := by
      have hiso_sym : TriIso (symTensor T)
          (triKron T (triKron (triRotate T) (triRotate (triRotate T)))) :=
        triIso_iff.mpr ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _,
          fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by
            dsimp only [Equiv.refl_apply]
            rw [symTensor_apply, triKron_apply, triKron_apply,
              triRotate_apply, triRotate_apply, triRotate_apply]⟩
      rw [hiso_sym.asymptoticTriRank_eq]
      calc asymptoticTriRank F (triKron T (triKron (triRotate T) (triRotate (triRotate T))))
          ≤ asymptoticTriRank F T *
              asymptoticTriRank F (triKron (triRotate T) (triRotate (triRotate T))) :=
            asymptoticTriRank_triKron_le F T _
        _ ≤ asymptoticTriRank F T *
              (asymptoticTriRank F (triRotate T) *
                asymptoticTriRank F (triRotate (triRotate T))) :=
            mul_le_mul_of_nonneg_left (asymptoticTriRank_triKron_le F _ _)
              (asymptoticTriRank_nonneg F T)
        _ = (asymptoticTriRank F T) ^ 3 := by
            rw [asymptoticTriRank_triRotate, asymptoticTriRank_triRotate,
              asymptoticTriRank_triRotate]
            ring
    calc A ≤ asymptoticTriRank F (triTensorPow (symTensor T) n₀) :=
          asymptoticTriRank_le_of_triRestrictsTo F hres
      _ = (asymptoticTriRank F (symTensor T)) ^ n₀ :=
          asymptoticTriRank_triTensorPow F (symTensor T) (by omega)
      _ ≤ (asymptoticTriRank F T) ^ (3 * n₀) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (asymptoticTriRank_nonneg F _) hsym n₀
  have hAB : A < B := by
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hpow := pow_lt_pow_left₀ hv_gt (asymptoticTriRank_nonneg F T) (by omega : 3 * n₀ ≠ 0)
    have hrhs : (B ^ (1 / (3 * (n₀ : ℝ)))) ^ (3 * n₀) = B := by
      have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
      rw [← Real.rpow_natCast _ (3 * n₀), ← Real.rpow_mul hB_nn,
        show 1 / (3 * (n₀ : ℝ)) * ((3 * n₀ : ℕ) : ℝ) = 1 by push_cast; field_simp,
        Real.rpow_one]
    rw [hrhs] at hpow; exact hS_le.trans_lt hpow
  have hm_le_A : (m : ℝ) ≤ A := card_le_asymptoticTriRank_triSigmaDirectSum_matMul F a b c ha hb hc
  have hm_pos : 0 < m := by
    by_contra hm0; have hm0' : m = 0 := by omega
    have hB0 : B = 0 := by dsimp only [B]; subst hm0'; simp
    linarith [asymptoticTriRank_nonneg F S]
  have hτ_nn : 0 ≤ τ := by
    by_contra hneg; push Not at hneg
    have hBle : B ≤ (m : ℝ) := by
      calc B ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast Left.one_le_mul (Left.one_le_mul (ha i) (hb i)) (hc i))
              hneg.le).trans_eq (Real.rpow_zero _)
        _ = (m : ℝ) := by simp
    linarith
  have hA_ge1 : (1 : ℝ) ≤ A := le_trans (by exact_mod_cast hm_pos) hm_le_A
  have hBA : 1 < B / A := (one_lt_div (by linarith)).mpr hAB
  obtain ⟨k, hk_gt⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hBA).eventually_gt_atTop (3 : ℝ)).exists
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have hk0' : k = 0 := by omega
    rw [hk0', pow_zero] at hk_gt; linarith
  have hAk_lt : A ^ k + 1 < B ^ k := by
    have hAk_ge1 : (1 : ℝ) ≤ A ^ k := one_le_pow₀ hA_ge1
    rw [div_pow, lt_div_iff₀ (by positivity)] at hk_gt; linarith
  set r : ℕ := ⌊A ^ k⌋₊ + 1
  have hAk_lt_r : A ^ k < (r : ℝ) := by
    dsimp only [r]; push_cast; exact Nat.lt_floor_add_one (A ^ k)
  have hr_lt_Bk : (r : ℝ) < B ^ k := by
    have hfl : (⌊A ^ k⌋₊ : ℝ) ≤ A ^ k := Nat.floor_le (by positivity)
    dsimp only [r]; push_cast; linarith
  let e : Fin (m ^ k) ≃ (Fin k → Fin m) :=
    (Equiv.cast (by simp [Fintype.card_pi, Fintype.card_fin])).trans
      (Fintype.equivFin (Fin k → Fin m)).symm
  let a' : Fin (m ^ k) → ℕ := fun t ↦ ∏ l : Fin k, a (e t l)
  let b' : Fin (m ^ k) → ℕ := fun t ↦ ∏ l : Fin k, b (e t l)
  let c' : Fin (m ^ k) → ℕ := fun t ↦ ∏ l : Fin k, c (e t l)
  have ha' : ∀ t, 0 < a' t := fun _ ↦ Finset.prod_pos fun _ _ ↦ ha _
  have hb' : ∀ t, 0 < b' t := fun _ ↦ Finset.prod_pos fun _ _ ↦ hb _
  have hc' : ∀ t, 0 < c' t := fun _ ↦ Finset.prod_pos fun _ _ ↦ hc _
  have hiso := (triIso_triSigmaDirectSum_reindex
    (fun f : Fin k → Fin m ↦ matMulTensor F (∏ l, a (f l)) (∏ l, b (f l)) (∏ l, c (f l))) e).trans
    (triIso_triTensorPow_triSigmaDirectSum_matMul F a b c)
  have hR_le : asymptoticTriRank F (triSigmaDirectSum fun t ↦ matMulTensor F (a' t) (b' t) (c' t)) ≤
      (r : ℝ) := by
    rw [hiso.asymptoticTriRank_eq, asymptoticTriRank_triTensorPow F S (by omega)]
    exact hAk_lt_r.le
  have hmr : m ^ k < r := by
    have h1 : ((m ^ k : ℕ) : ℝ) < (r : ℝ) := by
      push_cast; exact (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_A k).trans_lt hAk_lt_r
    exact_mod_cast h1
  let g : ℝ → ℝ := fun t ↦ ∑ i : Fin (m ^ k), ((a' i * b' i * c' i : ℕ) : ℝ) ^ t
  have hg_cont : Continuous g := by
    dsimp only [g]
    suffices ∀ s : Finset (Fin (m ^ k)),
        Continuous (fun t : ℝ ↦ ∑ i ∈ s, ((a' i * b' i * c' i : ℕ) : ℝ) ^ t) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine Continuous.add ?_ ih
      have hpos : (0 : ℝ) < ((a' i * b' i * c' i : ℕ) : ℝ) := by
        exact_mod_cast Left.mul_pos (Left.mul_pos (ha' i) (hb' i)) (hc' i)
      have heq : (fun t : ℝ ↦ ((a' i * b' i * c' i : ℕ) : ℝ) ^ t) =
          fun t : ℝ ↦ Real.exp (Real.log ((a' i * b' i * c' i : ℕ) : ℝ) * t) :=
        funext fun t ↦ Real.rpow_def_of_pos hpos t
      change Continuous (fun t : ℝ ↦ ((a' i * b' i * c' i : ℕ) : ℝ) ^ t)
      rw [heq]
      exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hg0 : g 0 = ((m ^ k : ℕ) : ℝ) := by dsimp only [g]; simp
  have hgτ : g τ = B ^ k := by
    dsimp only [g, a', b', c']
    rw [Fintype.sum_equiv e _ (fun f : Fin k → Fin m ↦
        (((∏ l, a (f l)) * (∏ l, b (f l)) * (∏ l, c (f l)) : ℕ) : ℝ) ^ τ) (fun _ ↦ rfl)]
    exact sum_prod_rpow_eq_pow a b c τ
  have hr_mem : (r : ℝ) ∈ Set.Icc (g 0) (g τ) :=
    ⟨by rw [hg0]; exact_mod_cast hmr.le, by rw [hgτ]; exact hr_lt_Bk.le⟩
  obtain ⟨τ', hτ'_mem, hτ'_eq⟩ := intermediate_value_Icc hτ_nn hg_cont.continuousOn hr_mem
  linarith [matMulExp_le_three_mul_of_sum_rpow_eq F hmr a' b' c' ha' hb' hc' hR_le hτ'_eq,
    hτ'_mem.2]

/-- Limit form of the value bound: if `asymptoticTriRank F T < tauValue F T τ'` for all
`τ' > τ`, then `matMulExp F ≤ 3 * τ`. -/
theorem matMulExp_le_three_mul_of_le_tauValue_of_gt (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → F) {τ : ℝ}
    (hgt : ∀ τ' : ℝ, τ < τ' → asymptoticTriRank F T < tauValue F T τ') :
    matMulExp F ≤ 3 * τ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  linarith [matMulExp_le_three_mul_of_lt_tauValue F T (hgt (τ + ε / 3) (by linarith))]

/-- Curried representation of a coordinate 3-tensor `X × Y × Z → R` as an upstream
`Cslib.Tensor R X Y Z`. -/
def toCslibTensor {R X Y Z : Type*} (T : X × Y × Z → R) : Cslib.Tensor R X Y Z :=
  fun x y z ↦ T (x, y, z)

@[simp]
theorem toCslibTensor_apply {R X Y Z : Type*} (T : X × Y × Z → R) (x : X) (y : Y) (z : Z) :
    toCslibTensor T x y z = T (x, y, z) := by rfl

/-- Exact equivalence between `PaperLib.PiTensorProduct.TriRestrictsTo` and upstream
`Cslib.Tensor.IsRestriction`. -/
theorem triRestrictsTo_iff_cslib_isRestriction (R : Type*) [CommSemiring R]
    {X Y Z X' Y' Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T' : X' × Y' × Z' → R) (T : X × Y × Z → R) :
    TriRestrictsTo R T' T ↔ Cslib.Tensor.IsRestriction (toCslibTensor T') (toCslibTensor T) := by
  rw [triRestrictsTo_iff]
  constructor
  · rintro ⟨A, B, C, h⟩
    refine ⟨Matrix.of A, Matrix.of B, Matrix.of (fun z' z ↦ C z z'), ?_⟩
    funext x' y' z'
    simp only [toCslibTensor_apply, Cslib.Tensor.restrict, Matrix.of_apply, h x' y' z']
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  · rintro ⟨α, β, γ, h⟩
    refine ⟨fun x x' ↦ α x x', fun y y' ↦ β y y', fun z z' ↦ γ z' z, fun x' y' z' ↦ ?_⟩
    dsimp only
    have hev := congrFun (congrFun (congrFun h x') y') z'
    simp only [toCslibTensor_apply, Cslib.Tensor.restrict] at hev
    exact hev.symm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Exact equivalence between `PaperLib.PiTensorProduct.HasTriRankAtMost` and upstream
`Cslib.Tensor.Rank`. -/
theorem hasTriRankAtMost_iff_cslib_rank (R : Type*) [CommSemiring R]
    {X Y Z : Type*} (r : ℕ) (T : X × Y × Z → R) :
    HasTriRankAtMost R r T ↔ Cslib.Tensor.Rank r (toCslibTensor T) := by
  rw [hasTriRankAtMost_iff]
  constructor
  · rintro ⟨u, v, w, h⟩
    refine ⟨Matrix.of u, Matrix.of v, Matrix.of (fun z a ↦ w a z), ?_⟩
    funext x y z
    rw [toCslibTensor_apply, h x y z, Cslib.Tensor.restrict_unit]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Matrix.of_apply]
  · rintro ⟨α, β, γ, h⟩
    refine ⟨fun a x ↦ α a x, fun a y ↦ β a y, fun a z ↦ γ z a, fun x y z ↦ ?_⟩
    dsimp only
    have hev := congrFun (congrFun (congrFun h x) y) z
    rw [toCslibTensor_apply, Cslib.Tensor.restrict_unit] at hev
    exact hev.symm.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Upstream arithmetic-circuit matrix multiplication exponent `omega F` is bounded above by the
bilinear tensor rank exponent `matMulExp F`. -/
theorem cslib_omega_le_matMulExp (F : Type*) [Field F] :
    Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F ≤ matMulExp F := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set τ := matMulExp F + ε
  have h2τ : 2 < τ := lt_of_le_of_lt (two_le_matMulExp F) (lt_add_of_pos_right _ hε)
  have hasym_pos : 0 < asymptoticTriRank F (matMulTensor F 2 2 2) :=
    lt_of_lt_of_le (by norm_num) (sq_le_asymptoticTriRank_matMulTensor F 2)
  have hasym_eq : asymptoticTriRank F (matMulTensor F 2 2 2) = (2 : ℝ) ^ matMulExp F := by
    rw [matMulExp_eq_logb_asymptoticTriRank F (le_refl 2)]
    simp only [Nat.cast_ofNat]
    exact (Real.rpow_logb (by norm_num) (by norm_num) hasym_pos).symm
  have hasym_lt : asymptoticTriRank F (matMulTensor F 2 2 2) < (2 : ℝ) ^ τ := by
    rw [hasym_eq]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_of_pos_right _ hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_asymptoticTriRank F (matMulTensor F 2 2 2)).eventually (gt_mem_nhds hasym_lt))
  let k : ℕ := max N 1
  have hk1 : 1 ≤ k := le_max_right N 1
  have hk_lt : (triRank F (triTensorPow (matMulTensor F 2 2 2) k) : ℝ) ^ (k : ℝ)⁻¹ <
      (2 : ℝ) ^ τ := hN k (le_max_left N 1)
  let q : ℕ := 2 ^ k
  have hq2 : 2 ≤ q := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk1)
  have hr_le : (triRank F (matMulTensor F q q q) : ℝ) ≤ (q : ℝ) ^ τ := by
    have hpow := pow_le_pow_left₀ (by positivity) hk_lt.le k
    have hlhs : ((triRank F (triTensorPow (matMulTensor F 2 2 2) k) : ℝ) ^ (k : ℝ)⁻¹) ^ k =
        (triRank F (matMulTensor F q q q) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
        (triIso_matMulTensor_triTensorPow F 2 2 2 k).triRank_eq]
    have hrhs : ((2 : ℝ) ^ τ) ^ k = (q : ℝ) ^ τ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm τ (k : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
      dsimp [q]; norm_cast
    rwa [hlhs, hrhs] at hpow
  have hcslib_matMul : Cslib.Tensor.Rank (triRank F (matMulTensor F q q q))
      (Cslib.Tensor.mm q q q : Cslib.Tensor F _ _ _) := by
    have hrk := (hasTriRankAtMost_iff_cslib_rank F _ _).mp
      (hasTriRankAtMost_triRank F (matMulTensor F q q q))
    have hreidx : (Cslib.Tensor.mm q q q : Cslib.Tensor F _ _ _) =
        Cslib.Tensor.reindex (Equiv.refl _) (Equiv.refl _) (Equiv.prodComm (Fin q) (Fin q))
          (toCslibTensor (matMulTensor F q q q)) := by
      ext ⟨i, j⟩ ⟨j', k'⟩ ⟨i', k''⟩
      by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : k' = k'' <;>
        simp [toCslibTensor_apply, matMulTensor_apply, Cslib.Tensor.mm_apply, h1, h2, h3, eq_comm]
    rw [hreidx]
    exact hrk.reindex _ _ _
  exact Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_le_of_admissibleExponent
    (Cslib.Circuits.Arithmetic.MatrixMultiplication.admissibleExponent_of_rank
      hq2 hcslib_matMul hr_le h2τ)

/-! ## Section 2: Coppersmith–Winograd Tensors and Exact Asymptotic Rank -/

/-- The Coppersmith–Winograd tensor `CW_q` on `Fin (q + 2) × Fin (q + 2) × Fin (q + 2)`:
`x_0 y_0 z_{q+1} + x_0 y_{q+1} z_0 + x_{q+1} y_0 z_0 +
∑_{i=1}^q (x_0 y_i z_i + x_i y_0 z_i + x_i y_i z_0)`. -/
def cwTensor (R : Type*) [Zero R] [One R] (q : ℕ) :
    Fin (q + 2) × Fin (q + 2) × Fin (q + 2) → R := fun p ↦
  let x := p.1.1; let y := p.2.1.1; let z := p.2.2.1
  if (x = 0 ∧ y = 0 ∧ z = q + 1) ∨ (x = 0 ∧ y = q + 1 ∧ z = 0) ∨
     (x = q + 1 ∧ y = 0 ∧ z = 0) ∨
     (x = 0 ∧ 1 ≤ y ∧ y ≤ q ∧ y = z) ∨ (y = 0 ∧ 1 ≤ x ∧ x ≤ q ∧ x = z) ∨
     (z = 0 ∧ 1 ≤ x ∧ x ≤ q ∧ x = y) then 1 else 0

/-- Pointwise evaluation of `cwTensor`. -/
@[simp]
theorem cwTensor_apply (R : Type*) [Zero R] [One R] (q : ℕ) (x y z : Fin (q + 2)) :
    cwTensor R q (x, y, z) =
      if (x.1 = 0 ∧ y.1 = 0 ∧ z.1 = q + 1) ∨ (x.1 = 0 ∧ y.1 = q + 1 ∧ z.1 = 0) ∨
         (x.1 = q + 1 ∧ y.1 = 0 ∧ z.1 = 0) ∨
         (x.1 = 0 ∧ 1 ≤ y.1 ∧ y.1 ≤ q ∧ y.1 = z.1) ∨
         (y.1 = 0 ∧ 1 ≤ x.1 ∧ x.1 ≤ q ∧ x.1 = z.1) ∨
         (z.1 = 0 ∧ 1 ≤ x.1 ∧ x.1 ≤ q ∧ x.1 = y.1) then 1 else 0 := by rfl

/-- `cwTensor` is invariant under cyclic mode rotation. -/
theorem cwTensor_triRotate (R : Type*) [Zero R] [One R] (q : ℕ) :
    triRotate (cwTensor R q) = cwTensor R q := by
  funext ⟨x, y, z⟩
  simp only [triRotate_apply, cwTensor_apply]
  congr 1; exact propext ⟨by rintro (h | h | h | h | h | h) <;> omega,
    by rintro (h | h | h | h | h | h) <;> omega⟩

/-- `cwTensor` is symmetric under swapping the first two modes. -/
theorem cwTensor_swapXY (R : Type*) [Zero R] [One R] (q : ℕ) (x y z : Fin (q + 2)) :
    cwTensor R q (x, y, z) = cwTensor R q (y, x, z) := by
  simp only [cwTensor_apply]
  congr 1; exact propext ⟨by rintro (h | h | h | h | h | h) <;> omega,
    by rintro (h | h | h | h | h | h) <;> omega⟩

/-- The `x = 0, y ∈ {1..q}, z ∈ {1..q}` subtensor of `cwTensor R q` is isomorphic to `⟨1, 1, q⟩`. -/
theorem triIso_cwTensor_subtensor_011 (R : Type*) [Zero R] [One R] (q : ℕ) :
    TriIso (triRestrictSub (cwTensor R q) {x | x.1 = 0} {y | 1 ≤ y.1 ∧ y.1 ≤ q}
        {z | 1 ≤ z.1 ∧ z.1 ≤ q})
      (matMulTensor R 1 1 q) := by
  let e0 : {x : Fin (q + 2) // x.1 = 0} ≃ Fin 1 × Fin 1 :=
    { toFun := fun _ ↦ (0, 0)
      invFun := fun _ ↦ ⟨⟨0, by omega⟩, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext hx.symm)
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  let e1 : {y : Fin (q + 2) // 1 ≤ y.1 ∧ y.1 ≤ q} ≃ Fin 1 × Fin q :=
    { toFun := fun y ↦ (0, ⟨y.1.1 - 1, by omega⟩)
      invFun := fun p ↦
        ⟨⟨p.2.1 + 1, by have := p.2.2; omega⟩, ⟨by dsimp; omega, by have := p.2.2; dsimp; omega⟩⟩
      left_inv := fun ⟨⟨y, hy⟩, h1, h2⟩ ↦ Subtype.ext (Fin.ext (by dsimp at h1 h2 ⊢; omega))
      right_inv := fun ⟨a, ⟨k, hk⟩⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl }
  let e2 : {z : Fin (q + 2) // 1 ≤ z.1 ∧ z.1 ≤ q} ≃ Fin q × Fin 1 :=
    { toFun := fun z ↦ (⟨z.1.1 - 1, by omega⟩, 0)
      invFun := fun p ↦
        ⟨⟨p.1.1 + 1, by have := p.1.2; omega⟩, ⟨by dsimp; omega, by have := p.1.2; dsimp; omega⟩⟩
      left_inv := fun ⟨⟨z, hz⟩, h1, h2⟩ ↦ Subtype.ext (Fin.ext (by dsimp at h1 h2 ⊢; omega))
      right_inv := fun ⟨⟨k, hk⟩, a⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _) }
  rw [triIso_iff]
  refine ⟨e0, e1, e2, fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ↦ ?_⟩
  have hx0 : x.1 = 0 := hx
  rcases hy with ⟨hy1, hyq⟩
  rcases hz with ⟨hz1, hzq⟩
  rw [triRestrictSub_apply, cwTensor_apply, matMulTensor_apply]
  simp only [e0, e1, e2, Equiv.coe_fn_mk, Fin.ext_iff, and_true, true_and]
  congr 1; exact propext ⟨by rintro (h | h | h | h | h | h) <;> omega,
    fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0, hy1, hyq, by omega⟩)))⟩

private lemma le_triRank_of_slice_diag {F : Type*} [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] {T : X × Y × Z → F} (x₀ : X) {k : ℕ}
    (f : Fin k → Y) (g : Fin k → Z)
    (hfg : ∀ a b : Fin k, T (x₀, f a, g b) = if a = b then 1 else 0) :
    k ≤ triRank F T := by
  have hrot : k ≤ triRank F (triRotate T) :=
    le_triRank_of_diag_submatrix f (fun b ↦ (g b, x₀)) fun a b ↦ by
      rw [triRotate_apply]; exact hfg a b
  rwa [triRank_triRotate] at hrot

private lemma pow_le_triRank_cwTensor_pow (F : Type*) [Field F] (q n : ℕ) :
    (q + 2) ^ n ≤ triRank F (triTensorPow (cwTensor F q) n) := by
  let σ : Fin (q + 2) → Fin (q + 2) := fun y ↦
    if y.1 = 0 then ⟨q + 1, by omega⟩ else if y.1 = q + 1 then ⟨0, by omega⟩ else y
  have hσ : ∀ y z : Fin (q + 2),
      cwTensor F q (⟨0, by omega⟩, y, σ z) = if y = z then 1 else 0 := by
    intro y z
    have hy := y.2; have hz := z.2
    dsimp only [σ]
    by_cases hz0 : z.1 = 0
    · rw [ite_eq_left hz0, cwTensor_apply]
      by_cases hy0 : y.1 = 0
      · have hyz : y = z := Fin.ext (by omega)
        rw [ite_eq_left hyz, ite_eq_left]; left; exact ⟨rfl, hy0, rfl⟩
      · have hyz : y ≠ z := fun h ↦ hy0 (by rw [h]; exact hz0)
        rw [ite_eq_right hyz, ite_eq_right]
        rintro (h | h | h | h | h | h) <;> dsimp at h <;> omega
    · rw [ite_eq_right hz0]
      by_cases hzl : z.1 = q + 1
      · rw [ite_eq_left hzl, cwTensor_apply]
        by_cases hyl : y.1 = q + 1
        · have hyz : y = z := Fin.ext (by omega)
          rw [ite_eq_left hyz, ite_eq_left]; right; left; exact ⟨rfl, hyl, rfl⟩
        · have hyz : y ≠ z := fun h ↦ hyl (by rw [h]; exact hzl)
          rw [ite_eq_right hyz, ite_eq_right]
          rintro (h | h | h | h | h | h) <;> dsimp at h <;> omega
      · rw [ite_eq_right hzl, cwTensor_apply]
        by_cases hyz : y = z
        · subst hyz
          rw [ite_eq_left rfl, ite_eq_left]
          right; right; right; left; exact ⟨rfl, by omega, by omega, rfl⟩
        · have hyz_val : y.1 ≠ z.1 := fun h ↦ hyz (Fin.ext h)
          rw [ite_eq_right hyz, ite_eq_right]
          rintro (h | h | h | h | h | h) <;> dsimp at h <;> omega
  let e : Fin ((q + 2) ^ n) ≃ (Fin n → Fin (q + 2)) :=
    (Equiv.cast (by simp [Fintype.card_pi, Fintype.card_fin])).trans
      (Fintype.equivFin (Fin n → Fin (q + 2))).symm
  refine le_triRank_of_slice_diag (fun _ ↦ (⟨0, by omega⟩ : Fin (q + 2)))
    (fun a ↦ e a) (fun b l ↦ σ (e b l)) fun a b ↦ ?_
  rw [triTensorPow_apply]
  simp_rw [hσ]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have hne : e a ≠ e b := fun h ↦ hab (e.injective h)
    have hex : ∃ l : Fin n, e a l ≠ e b l := by
      by_contra hnot; push Not at hnot; exact hne (funext hnot)
    rcases hex with ⟨l₀, hl₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hl₀)

section CWBorderRank

open Polynomial

private noncomputable def cwPolyU (R : Type*) [CommRing R] (q : ℕ) :
    Fin (q + 2) → Fin (q + 2) → R[X] := fun a x ↦
  if a.1 = 0 then
    if x.1 = 0 then 1 else if x.1 ≤ q then X ^ 2 * (1 - C (q : R) * X) else 0
  else if a.1 ≤ q then
    if x.1 = 0 then 1 else if x.1 = a.1 then X else 0
  else
    if x.1 = 0 then 1 else if x.1 = q + 1 then X ^ 3 else 0

private noncomputable def cwPolyC (R : Type*) [CommRing R] (q : ℕ) : Fin (q + 2) → R[X] := fun a ↦
  if a.1 = 0 then -(1 + C (q : R) * X) else if a.1 ≤ q then X else 1

private noncomputable def cwPolyTensor (R : Type*) [CommRing R] (q : ℕ)
    (x y z : Fin (q + 2)) : R[X] :=
  ∑ a : Fin (q + 2), cwPolyC R q a * cwPolyU R q a x * cwPolyU R q a y * cwPolyU R q a z

private lemma cwPolyTensor_natDegree_le (R : Type*) [CommRing R] (q : ℕ)
    (x y z : Fin (q + 2)) : (cwPolyTensor R q x y z).natDegree ≤ 10 := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun a _ ↦ ?_)
  have hC : (cwPolyC R q a).natDegree ≤ 1 := by
    dsimp only [cwPolyC]; split_ifs
    · rw [Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le (q : R) X).trans Polynomial.natDegree_X_le))
    · exact Polynomial.natDegree_X_le
    · simp
  have hU : ∀ w : Fin (q + 2), (cwPolyU R q a w).natDegree ≤ 3 := fun w ↦ by
    dsimp only [cwPolyU]; split_ifs
    · simp
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (X ^ 2 : R[X]).natDegree ≤ 2 := Polynomial.natDegree_X_pow_le 2
      have h2 : (1 - C (q : R) * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le (q : R) X).trans Polynomial.natDegree_X_le))
      omega
    · simp
    · simp
    · exact Polynomial.natDegree_X_le.trans (by omega)
    · simp
    · simp
    · exact Polynomial.natDegree_X_pow_le 3
    · simp
  have h1 : (cwPolyC R q a * cwPolyU R q a x).natDegree ≤ 1 + 3 :=
    Polynomial.natDegree_mul_le.trans (add_le_add hC (hU x))
  have h2 : (cwPolyC R q a * cwPolyU R q a x * cwPolyU R q a y).natDegree ≤ (1 + 3) + 3 :=
    Polynomial.natDegree_mul_le.trans (add_le_add h1 (hU y))
  exact (Polynomial.natDegree_mul_le.trans (add_le_add h2 (hU z))).trans (by omega)

private lemma cwPolyTensor_swapXY (R : Type*) [CommRing R] (q : ℕ) (x y z : Fin (q + 2)) :
    cwPolyTensor R q y x z = cwPolyTensor R q x y z :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma cwPolyTensor_swapYZ (R : Type*) [CommRing R] (q : ℕ) (x y z : Fin (q + 2)) :
    cwPolyTensor R q x z y = cwPolyTensor R q x y z :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma cwTensor_swapYZ (R : Type*) [Zero R] [One R] (q : ℕ) (x y z : Fin (q + 2)) :
    cwTensor R q (x, z, y) = cwTensor R q (x, y, z) := by
  simp only [cwTensor_apply]
  congr 1; exact propext ⟨by rintro (h | h | h | h | h | h) <;> omega,
    by rintro (h | h | h | h | h | h) <;> omega⟩

private lemma cwPolyTensor_coeff_sorted (R : Type*) [CommRing R] (q : ℕ) (x y z : Fin (q + 2))
    (hxy : x.1 ≤ y.1) (hyz : y.1 ≤ z.1) :
    (∀ k < 3, (cwPolyTensor R q x y z).coeff k = 0) ∧
    (cwPolyTensor R q x y z).coeff 3 = cwTensor R q (x, y, z) := by
  have hX4 : ∀ (P : R[X]) (k : ℕ), k ≤ 3 → (X ^ 4 * P).coeff k = 0 := fun P k hk ↦ by
    rw [Polynomial.coeff_X_pow_mul']; simp [show ¬ 4 ≤ k by omega]
  have hX6 : ∀ (P : R[X]) (k : ℕ), k ≤ 3 → (X ^ 6 * P).coeff k = 0 := fun P k hk ↦ by
    rw [Polynomial.coeff_X_pow_mul']; simp [show ¬ 6 ≤ k by omega]
  have hsplit : cwPolyTensor R q x y z =
      -(1 + C (q : R) * X) *
        (if x.1 = 0 then 1 else if x.1 ≤ q then X ^ 2 * (1 - C (q : R) * X) else 0) *
        (if y.1 = 0 then 1 else if y.1 ≤ q then X ^ 2 * (1 - C (q : R) * X) else 0) *
        (if z.1 = 0 then 1 else if z.1 ≤ q then X ^ 2 * (1 - C (q : R) * X) else 0) +
      (if x.1 = 0 then 1 else if x.1 = q + 1 then X ^ 3 else 0) *
        (if y.1 = 0 then 1 else if y.1 = q + 1 then X ^ 3 else 0) *
        (if z.1 = 0 then 1 else if z.1 = q + 1 then X ^ 3 else 0) +
      ∑ i : Fin q,
        X * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
          (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
          (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0) := by
    dsimp only [cwPolyTensor]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (0 : Fin (q + 2)) = ⟨0, by omega⟩ := rfl
    have hlast : Fin.succ (Fin.last q) = ⟨q + 1, by omega⟩ := Fin.ext rfl
    have hmid : ∀ i : Fin q, Fin.succ i.castSucc = ⟨i.1 + 1, by omega⟩ := fun _ ↦ Fin.ext rfl
    simp_rw [h0, hlast, hmid]
    have h0_s : cwPolyC R q ⟨0, by omega⟩ * cwPolyU R q ⟨0, by omega⟩ x *
        cwPolyU R q ⟨0, by omega⟩ y * cwPolyU R q ⟨0, by omega⟩ z =
        -(1 + C (q : R) * X) *
          (if x.1 = 0 then 1 else if x.1 ≤ q then X ^ 2 * (1 - C (q : R) * X) else 0) *
          (if y.1 = 0 then 1 else if y.1 ≤ q then X ^ 2 * (1 - C (q : R) * X) else 0) *
          (if z.1 = 0 then 1 else if z.1 ≤ q then X ^ 2 * (1 - C (q : R) * X) else 0) := by
      simp [cwPolyC, cwPolyU]
    have hl_s : cwPolyC R q ⟨q + 1, by omega⟩ * cwPolyU R q ⟨q + 1, by omega⟩ x *
        cwPolyU R q ⟨q + 1, by omega⟩ y * cwPolyU R q ⟨q + 1, by omega⟩ z =
        (if x.1 = 0 then 1 else if x.1 = q + 1 then X ^ 3 else 0) *
          (if y.1 = 0 then 1 else if y.1 = q + 1 then X ^ 3 else 0) *
          (if z.1 = 0 then 1 else if z.1 = q + 1 then X ^ 3 else 0) := by
      dsimp only [cwPolyC, cwPolyU]; simp [show ¬ q + 1 ≤ q by omega]
    have hm_s : ∀ i : Fin q,
        cwPolyC R q ⟨i.1 + 1, by omega⟩ * cwPolyU R q ⟨i.1 + 1, by omega⟩ x *
          cwPolyU R q ⟨i.1 + 1, by omega⟩ y * cwPolyU R q ⟨i.1 + 1, by omega⟩ z =
        X * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
          (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
          (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0) := fun i ↦ by
      dsimp only [cwPolyC, cwPolyU]; simp [show i.1 + 1 ≤ q by omega]
    rw [h0_s, hl_s, Finset.sum_congr rfl fun i _ ↦ hm_s i]
    ring
  have hsum_single : ∀ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ q) (P : R[X]),
      (∑ i : Fin q, if m = i.1 + 1 then P else 0) = P := fun m hm1 hmq P ↦ by
    rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
    · intro i _ hi
      have hne : m ≠ i.1 + 1 := fun h ↦ hi (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsplit]
  by_cases hzl : z.1 = q + 1
  · have hz_n0 : ¬ z.1 = 0 := by omega
    have hz_nq : ¬ z.1 ≤ q := by omega
    have hmid0 : (∑ i : Fin q,
        (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
          (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
          (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hz_n0, show ¬ z.1 = i.1 + 1 by omega]
    rw [hmid0, add_zero, ite_eq_right hz_n0, ite_eq_right hz_nq, mul_zero, zero_add,
      ite_eq_right hz_n0, ite_eq_left hzl]
    by_cases hy0 : y.1 = 0
    · have hx0 : x.1 = 0 := by omega
      rw [ite_eq_left hx0, ite_eq_left hy0, one_mul, one_mul, cwTensor_apply,
        ite_eq_left (Or.inl ⟨hx0, hy0, hzl⟩)]
      exact ⟨fun k hk ↦ by rw [Polynomial.coeff_X_pow]; exact ite_eq_right (by omega),
        by rw [Polynomial.coeff_X_pow, ite_eq_left rfl]⟩
    · have hcw0 : cwTensor R q (x, y, z) = (0 : R) := by
        rw [cwTensor_apply, ite_eq_right]
        rintro (h | h | h | h | h | h) <;> omega
      rw [hcw0, ite_eq_right hy0]
      by_cases hyl : y.1 = q + 1
      · rw [ite_eq_left hyl]
        by_cases hx0 : x.1 = 0
        · rw [ite_eq_left hx0, one_mul, show (X : R[X]) ^ 3 * X ^ 3 = X ^ 6 by ring]
          exact ⟨fun k hk ↦ by rw [Polynomial.coeff_X_pow]; exact ite_eq_right (by omega),
            by rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]⟩
        · rw [ite_eq_right hx0]
          by_cases hxl : x.1 = q + 1
          · rw [ite_eq_left hxl, show (X : R[X]) ^ 3 * X ^ 3 * X ^ 3 = X ^ 9 by ring]
            exact ⟨fun k hk ↦ by rw [Polynomial.coeff_X_pow]; exact ite_eq_right (by omega),
              by rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]⟩
          · rw [ite_eq_right hxl, zero_mul, zero_mul]
            exact ⟨fun _ _ ↦ Polynomial.coeff_zero _, Polynomial.coeff_zero 3⟩
      · rw [ite_eq_right hyl, mul_zero, zero_mul]
        exact ⟨fun _ _ ↦ Polynomial.coeff_zero _, Polynomial.coeff_zero 3⟩
  · have hzq : z.1 ≤ q := by have := z.2; omega
    have hyq : y.1 ≤ q := le_trans hyz hzq
    have hxq : x.1 ≤ q := le_trans hxy hyq
    by_cases hz0 : z.1 = 0
    · have hy0 : y.1 = 0 := by omega
      have hx0 : x.1 = 0 := by omega
      have hmid : (∑ i : Fin q,
          (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
            (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
            (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) = C (q : R) * X := by
        simp [hx0, hy0, hz0]
      rw [hmid, ite_eq_left hx0, ite_eq_left hx0, ite_eq_left hy0, ite_eq_left hy0,
        ite_eq_left hz0, ite_eq_left hz0, mul_one, mul_one, mul_one, one_mul, one_mul]
      have hzero : -(1 + C (q : R) * X) + 1 + C (q : R) * X = (0 : R[X]) := by ring
      rw [hzero, cwTensor_apply, ite_eq_right (by rintro (h | h | h | h | h | h) <;> omega)]
      exact ⟨fun _ _ ↦ Polynomial.coeff_zero _, Polynomial.coeff_zero 3⟩
    · have hz1 : 1 ≤ z.1 := by omega
      rw [ite_eq_right hz0, ite_eq_left hzq, ite_eq_right hz0, ite_eq_right hzl, mul_zero,
        add_zero]
      by_cases hy0 : y.1 = 0
      · have hx0 : x.1 = 0 := by omega
        have hmid : (∑ i : Fin q,
            (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
              (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
              (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) = X ^ 2 := by
          have hcongr : (∑ i : Fin q,
              (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
                (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
                (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) =
              ∑ i : Fin q, if z.1 = i.1 + 1 then (X ^ 2 : R[X]) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [ite_eq_left hx0, ite_eq_left hy0, ite_eq_right hz0]
              split_ifs <;> ring
          rw [hcongr, hsum_single z.1 hz1 hzq]
        rw [hmid, ite_eq_left hx0, ite_eq_left hy0, mul_one, mul_one]
        have hpol : -(1 + C (q : R) * X) * (X ^ 2 * (1 - C (q : R) * X)) + X ^ 2 =
            X ^ 4 * C ((q : R) ^ 2) := by rw [map_pow]; ring
        rw [hpol, cwTensor_apply, ite_eq_right (by rintro (h | h | h | h | h | h) <;> omega)]
        exact ⟨fun k hk ↦ hX4 _ k (by omega), hX4 _ 3 le_rfl⟩
      · have hy1 : 1 ≤ y.1 := by omega
        rw [ite_eq_right hy0, ite_eq_left hyq]
        by_cases hx0 : x.1 = 0
        · rw [ite_eq_left hx0, mul_one]
          have hterm0 : -(1 + C (q : R) * X) * (X ^ 2 * (1 - C (q : R) * X)) *
              (X ^ 2 * (1 - C (q : R) * X)) =
              X ^ 4 * (-(1 + C (q : R) * X) * (1 - C (q : R) * X) ^ 2) := by ring
          rw [hterm0]
          by_cases hyz_eq : y.1 = z.1
          · have hmid : (∑ i : Fin q,
                (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
                  (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
                  (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) = X ^ 3 := by
              have hcongr : (∑ i : Fin q,
                  (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
                    (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
                    (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) =
                  ∑ i : Fin q, if y.1 = i.1 + 1 then (X ^ 3 : R[X]) else 0 :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [ite_eq_left hx0, ite_eq_right hy0, ite_eq_right hz0, ← hyz_eq]
                  split_ifs <;> ring
              rw [hcongr, hsum_single y.1 hy1 hyq]
            rw [hmid, cwTensor_apply,
              ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0, hy1, hyq, hyz_eq⟩))))]
            exact ⟨fun k hk ↦ by
                rw [Polynomial.coeff_add, hX4 _ k (by omega), Polynomial.coeff_X_pow, zero_add,
                  ite_eq_right (by omega)],
              by rw [Polynomial.coeff_add, hX4 _ 3 le_rfl, Polynomial.coeff_X_pow, zero_add,
                   ite_eq_left rfl]⟩
          · have hmid : (∑ i : Fin q,
                (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
                  (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
                  (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                rw [ite_eq_left hx0, ite_eq_right hy0, ite_eq_right hz0]
                by_cases h1 : y.1 = i.1 + 1
                · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ z.1 = i.1 + 1), mul_zero]
                · rw [ite_eq_right h1, mul_zero, zero_mul]
            rw [hmid, add_zero, cwTensor_apply,
              ite_eq_right (by rintro (h | h | h | h | h | h) <;> omega)]
            exact ⟨fun k hk ↦ hX4 _ k (by omega), hX4 _ 3 le_rfl⟩
        · have hx1 : 1 ≤ x.1 := by omega
          rw [ite_eq_right hx0, ite_eq_left hxq]
          have hterm0 : -(1 + C (q : R) * X) * (X ^ 2 * (1 - C (q : R) * X)) *
              (X ^ 2 * (1 - C (q : R) * X)) * (X ^ 2 * (1 - C (q : R) * X)) =
              X ^ 6 * (-(1 + C (q : R) * X) * (1 - C (q : R) * X) ^ 3) := by ring
          rw [hterm0, cwTensor_apply, ite_eq_right (by rintro (h | h | h | h | h | h) <;> omega)]
          by_cases hxyz : x.1 = y.1 ∧ y.1 = z.1
          · have hmid : (∑ i : Fin q,
                (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
                  (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
                  (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) = X ^ 4 := by
              have hcongr : (∑ i : Fin q,
                  (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
                    (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
                    (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) =
                  ∑ i : Fin q, if x.1 = i.1 + 1 then (X ^ 4 : R[X]) else 0 :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [ite_eq_right hx0, ite_eq_right hy0, ite_eq_right hz0, ← hxyz.2, ← hxyz.1]
                  split_ifs <;> ring
              rw [hcongr, hsum_single x.1 hx1 hxq]
            rw [hmid]
            exact ⟨fun k hk ↦ by
                rw [Polynomial.coeff_add, hX6 _ k (by omega), Polynomial.coeff_X_pow, zero_add,
                  ite_eq_right (by omega)],
              by rw [Polynomial.coeff_add, hX6 _ 3 le_rfl, Polynomial.coeff_X_pow, zero_add,
                   ite_eq_right (by omega)]⟩
          · have hmid : (∑ i : Fin q,
                (X : R[X]) * (if x.1 = 0 then 1 else if x.1 = i.1 + 1 then X else 0) *
                  (if y.1 = 0 then 1 else if y.1 = i.1 + 1 then X else 0) *
                  (if z.1 = 0 then 1 else if z.1 = i.1 + 1 then X else 0)) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                rw [ite_eq_right hx0, ite_eq_right hy0, ite_eq_right hz0]
                by_cases h1 : x.1 = i.1 + 1
                · by_cases h2 : y.1 = i.1 + 1
                  · rw [ite_eq_left h1, ite_eq_left h2,
                      ite_eq_right (by omega : ¬ z.1 = i.1 + 1), mul_zero]
                  · rw [ite_eq_right h2, mul_zero, zero_mul]
                · rw [ite_eq_right h1, mul_zero, zero_mul, zero_mul]
            rw [hmid, add_zero]
            exact ⟨fun k hk ↦ hX6 _ k (by omega), hX6 _ 3 le_rfl⟩

private lemma cwPolyTensor_coeff (R : Type*) [CommRing R] (q : ℕ) (x y z : Fin (q + 2)) :
    (∀ k < 3, (cwPolyTensor R q x y z).coeff k = 0) ∧
    (cwPolyTensor R q x y z).coeff 3 = cwTensor R q (x, y, z) := by
  by_cases hxy : x.1 ≤ y.1
  · by_cases hyz : y.1 ≤ z.1
    · exact cwPolyTensor_coeff_sorted R q x y z hxy hyz
    · by_cases hxz : x.1 ≤ z.1
      · rw [cwPolyTensor_swapYZ R q x z y, cwTensor_swapYZ R q x z y]
        exact cwPolyTensor_coeff_sorted R q x z y hxz (by omega)
      · rw [cwPolyTensor_swapYZ R q x z y, cwTensor_swapYZ R q x z y,
          cwPolyTensor_swapXY R q z x y, cwTensor_swapXY R q x z y]
        exact cwPolyTensor_coeff_sorted R q z x y (by omega) hxy
  · by_cases hxz : x.1 ≤ z.1
    · rw [cwPolyTensor_swapXY R q y x z, cwTensor_swapXY R q x y z]
      exact cwPolyTensor_coeff_sorted R q y x z (by omega) hxz
    · by_cases hyz : y.1 ≤ z.1
      · rw [cwPolyTensor_swapXY R q y x z, cwTensor_swapXY R q x y z,
          cwPolyTensor_swapYZ R q y z x, cwTensor_swapYZ R q y z x]
        exact cwPolyTensor_coeff_sorted R q y z x hyz (by omega)
      · rw [cwPolyTensor_swapXY R q y x z, cwTensor_swapXY R q x y z,
          cwPolyTensor_swapYZ R q y z x, cwTensor_swapYZ R q y z x,
          cwPolyTensor_swapXY R q z y x, cwTensor_swapXY R q y z x]
        exact cwPolyTensor_coeff_sorted R q z y x (by omega) (by omega)

private lemma coeff_prod_of_vanish_below {R : Type*} [CommRing R] {n : ℕ} (P : Fin n → R[X])
    (hvan : ∀ l k, k < 3 → (P l).coeff k = 0) :
    (∏ l : Fin n, P l).coeff (3 * n) = ∏ l : Fin n, (P l).coeff 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show 3 * (n + 1) = 3 + 3 * n by ring]
    have hP0 : ∀ k < 3, (P 0).coeff k = 0 := hvan 0
    have htail : ∀ k < 3 * n, (∏ l : Fin n, P l.succ).coeff k = 0 := by
      clear ih hP0
      induction n with
      | zero => intro k hk; omega
      | succ m ihm =>
        intro k hk
        rw [Fin.prod_univ_succ, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < 3
        · rw [hvan _ ab.1 h1, zero_mul]
        · rw [ihm (fun l ↦ P l.succ) (fun l ↦ hvan l.succ) ab.2 (by omega), mul_zero]
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (3, 3 * n)]
    · rw [ih (fun l ↦ P l.succ) (fun l ↦ hvan l.succ)]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = 3 + 3 * n := Finset.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 < 3
      · rw [hP0 ab.1 h1, zero_mul]
      · have h2 : ab.2 < 3 * n := by
          by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [htail ab.2 h2, mul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : (3, 3 * n).1 + (3, 3 * n).2 = 3 + 3 * n)) h

private lemma triRank_cwTensor_pow_le_of_inj {K : Type*} [Field K] (q n : ℕ)
    (α : Fin (10 * n + 1) → K) (hα : Function.Injective α) :
    HasTriRankAtMost K ((10 * n + 1) * (q + 2) ^ n) (triTensorPow (cwTensor K q) n) := by
  let D := 10 * n + 1
  let V : Matrix (Fin D) (Fin D) K := Matrix.vandermonde α
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hα)
  let W : Matrix (Fin D) (Fin D) K := V⁻¹
  have hWV : W * V = 1 := Matrix.nonsing_inv_mul V hdet
  let j0 : Fin D := ⟨3 * n, by omega⟩
  have hcoeff_ext : ∀ P : K[X], P.natDegree ≤ 10 * n →
      P.coeff (3 * n) = ∑ j : Fin D, W j0 j * P.eval (α j) := fun P hdeg ↦ by
    have heval : ∀ j : Fin D, P.eval (α j) = ∑ k : Fin D, V j k * P.coeff k.1 := fun j ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [V, Matrix.vandermonde_apply, mul_comm]
    simp_rw [heval, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∀ k : Fin D, ∑ j : Fin D, W j0 j * (V j k * P.coeff k.1) =
        (if j0 = k then 1 else 0) * P.coeff k.1 := fun k ↦ by
      have hmul : ∑ j : Fin D, W j0 j * V j k = (W * V) j0 k :=
        (Matrix.mul_apply (M := W) (N := V) (i := j0) (k := k)).symm
      rw [hWV, Matrix.one_apply] at hmul
      calc ∑ j : Fin D, W j0 j * (V j k * P.coeff k.1)
          = (∑ j : Fin D, W j0 j * V j k) * P.coeff k.1 := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (if j0 = k then 1 else 0) * P.coeff k.1 := by rw [hmul]
    simp_rw [hsum]
    rw [Finset.sum_eq_single j0]
    · simp [j0]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ j0) h
  let evalTensor (t : K) : (Fin n → Fin (q + 2)) × (Fin n → Fin (q + 2)) ×
      (Fin n → Fin (q + 2)) → K :=
    fun (x, y, z) ↦ ∏ l : Fin n, (cwPolyTensor K q (x l) (y l) (z l)).eval t
  have hrank_eval : ∀ t : K, HasTriRankAtMost K ((q + 2) ^ n) (evalTensor t) := fun t ↦ by
    let e : Fin ((q + 2) ^ n) ≃ (Fin n → Fin (q + 2)) :=
      (Equiv.cast (by simp [Fintype.card_pi, Fintype.card_fin])).trans
        (Fintype.equivFin (Fin n → Fin (q + 2))).symm
    refine (hasTriRankAtMost_iff K).mpr ⟨fun r x ↦ ∏ l : Fin n,
        (cwPolyC K q (e r l)).eval t * (cwPolyU K q (e r l) (x l)).eval t,
      fun r y ↦ ∏ l : Fin n, (cwPolyU K q (e r l) (y l)).eval t,
      fun r z ↦ ∏ l : Fin n, (cwPolyU K q (e r l) (z l)).eval t, fun x y z ↦ ?_⟩
    dsimp only [evalTensor]
    rw [Fintype.sum_equiv e _ (fun f : Fin n → Fin (q + 2) ↦
        (∏ l, (cwPolyC K q (f l)).eval t * (cwPolyU K q (f l) (x l)).eval t) *
        (∏ l, (cwPolyU K q (f l) (y l)).eval t) *
        (∏ l, (cwPolyU K q (f l) (z l)).eval t)) (fun _ ↦ rfl)]
    have hmerge : ∀ f : Fin n → Fin (q + 2),
        (∏ l, (cwPolyC K q (f l)).eval t * (cwPolyU K q (f l) (x l)).eval t) *
        (∏ l, (cwPolyU K q (f l) (y l)).eval t) * (∏ l, (cwPolyU K q (f l) (z l)).eval t) =
        ∏ l : Fin n, ((cwPolyC K q (f l)).eval t * (cwPolyU K q (f l) (x l)).eval t *
          (cwPolyU K q (f l) (y l)).eval t * (cwPolyU K q (f l) (z l)).eval t) := fun f ↦ by
      simp_rw [← Finset.prod_mul_distrib]
    simp_rw [hmerge]
    rw [← Fintype.prod_sum (fun (l : Fin n) (b : Fin (q + 2)) ↦
      (cwPolyC K q b).eval t * (cwPolyU K q b (x l)).eval t *
        (cwPolyU K q b (y l)).eval t * (cwPolyU K q b (z l)).eval t)]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    dsimp only [cwPolyTensor]
    suffices ∀ s : Finset (Fin (q + 2)),
        (∑ a ∈ s, cwPolyC K q a * cwPolyU K q a (x l) *
          cwPolyU K q a (y l) * cwPolyU K q a (z l)).eval t =
        ∑ a ∈ s, (cwPolyC K q a).eval t * (cwPolyU K q a (x l)).eval t *
          (cwPolyU K q a (y l)).eval t * (cwPolyU K q a (z l)).eval t from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul]
  have heq_lin : ∀ x y z, triTensorPow (cwTensor K q) n (x, y, z) =
      ∑ j : Fin D, W j0 j * evalTensor (α j) (x, y, z) := fun x y z ↦ by
    let P : K[X] := ∏ l : Fin n, cwPolyTensor K q (x l) (y l) (z l)
    have hdeg : P.natDegree ≤ 10 * n := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ l : Fin n, (cwPolyTensor K q (x l) (y l) (z l)).natDegree
          ≤ ∑ _l : Fin n, 10 := Finset.sum_le_sum fun l _ ↦ cwPolyTensor_natDegree_le K q _ _ _
        _ = 10 * n := by simp [mul_comm]
    have hP3 : P.coeff (3 * n) = triTensorPow (cwTensor K q) n (x, y, z) := by
      rw [triTensorPow_apply, coeff_prod_of_vanish_below _ fun l ↦ (cwPolyTensor_coeff K q _ _ _).1]
      exact Finset.prod_congr rfl fun l _ ↦ (cwPolyTensor_coeff K q _ _ _).2
    rw [← hP3, hcoeff_ext P hdeg]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [P, evalTensor]; rw [Polynomial.eval_prod]
  choose u v w hvw using fun t ↦ (hasTriRankAtMost_iff K).mp (hrank_eval t)
  let eAll : Fin (D * (q + 2) ^ n) ≃ Fin D × Fin ((q + 2) ^ n) := finProdFinEquiv.symm
  refine (hasTriRankAtMost_iff K).mpr ⟨fun t x ↦ W j0 (eAll t).1 * u (α (eAll t).1) (eAll t).2 x,
    fun t y ↦ v (α (eAll t).1) (eAll t).2 y,
    fun t z ↦ w (α (eAll t).1) (eAll t).2 z, fun x y z ↦ ?_⟩
  rw [heq_lin x y z, Fintype.sum_equiv eAll _ (fun p : Fin D × Fin ((q + 2) ^ n) ↦
      W j0 p.1 * u (α p.1) p.2 x * v (α p.1) p.2 y * w (α p.1) p.2 z) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hvw (α j) x y z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasTriRankAtMost_descend {F K : Type*} [Field F] [Field K] [Algebra F K]
    {X Y Z : Type*} {d r : ℕ} (b : Module.Basis (Fin d) F K)
    {T : X × Y × Z → F} (hK : HasTriRankAtMost K r (fun p ↦ algebraMap F K (T p))) :
    HasTriRankAtMost F (d ^ 3 * r) T := by
  have hinj : LinearMap.ker (Algebra.linearMap F K) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap F K).injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K) hinj
  have hπ_alg : ∀ c : F, π (algebraMap F K c) = c := fun c ↦
    LinearMap.congr_fun hπ c
  rcases (hasTriRankAtMost_iff K).mp hK with ⟨u, v, w, hT⟩
  let e : Fin (d ^ 3 * r) ≃ ((Fin d × Fin d × Fin d) × Fin r) :=
    (Equiv.cast (congrArg Fin (by simp only [Fintype.card_prod, Fintype.card_fin]; ring))).trans
      (Fintype.equivFin ((Fin d × Fin d × Fin d) × Fin r)).symm
  refine (hasTriRankAtMost_iff F).mpr ⟨fun t x ↦ π (b (e t).1.1 * b (e t).1.2.1 * b (e t).1.2.2) *
      b.repr (u (e t).2 x) (e t).1.1,
    fun t y ↦ b.repr (v (e t).2 y) (e t).1.2.1,
    fun t z ↦ b.repr (w (e t).2 z) (e t).1.2.2, fun x y z ↦ ?_⟩
  rw [← hπ_alg (T (x, y, z)), hT x y z, map_sum,
    Fintype.sum_equiv e _ (fun p : (Fin d × Fin d × Fin d) × Fin r ↦
      (π (b p.1.1 * b p.1.2.1 * b p.1.2.2) * b.repr (u p.2 x) p.1.1) *
        b.repr (v p.2 y) p.1.2.1 * b.repr (w p.2 z) p.1.2.2) (fun _ ↦ rfl),
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hu : u a x = ∑ i : Fin d, b.repr (u a x) i • b i := (b.sum_repr _).symm
  have hv : v a y = ∑ j : Fin d, b.repr (v a y) j • b j := (b.sum_repr _).symm
  have hw : w a z = ∑ k : Fin d, b.repr (w a z) k • b k := (b.sum_repr _).symm
  rw [hu, Finset.sum_mul, Finset.sum_mul, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv, Finset.mul_sum, Finset.sum_mul, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hw, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  ring

private lemma triRank_cwTensor_pow_le_all_fields (F : Type*) [Field F] (q n : ℕ) :
    triRank F (triTensorPow (cwTensor F q) n) ≤
      (10 * n + 1) * (Nat.log 2 (10 * n + 1) + 1) ^ 3 * (q + 2) ^ n := by
  by_cases hInf : Infinite F
  · let α := Infinite.natEmbedding F
    have hr := triRank_cwTensor_pow_le_of_inj (K := F) q n (fun i ↦ α i.1)
      (fun _ _ h ↦ Fin.ext (α.injective h))
    have h1 : 1 ≤ (Nat.log 2 (10 * n + 1) + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    exact ((triRank_le_iff F).mpr hr).trans (by
      calc (10 * n + 1) * (q + 2) ^ n
          = (10 * n + 1) * 1 * (q + 2) ^ n := by ring
        _ ≤ (10 * n + 1) * (Nat.log 2 (10 * n + 1) + 1) ^ 3 * (q + 2) ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
  · have hFin : Finite F := not_infinite_iff_finite.mp hInf
    let _ := Fintype.ofFinite F
    obtain ⟨p, hchar, r, hp_prime, hcardF⟩ := FiniteField.card' F
    have : Fact p.Prime := ⟨hp_prime⟩
    let d := Nat.log 2 (10 * n + 1) + 1
    have hd_ne : NeZero d := ⟨by positivity⟩
    let K := FiniteField.Extension F p d
    let _ : Fintype K := Fintype.ofFinite K
    have hcardK : 10 * n + 1 ≤ Fintype.card K := by
      have hK_eq : Fintype.card K = (Fintype.card F) ^ d := by
        simp only [Fintype.card_eq_nat_card]
        exact FiniteField.natCard_extension F p d
      rw [hK_eq]
      have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (10 * n + 1)).le.trans
        (Nat.pow_le_pow_left h2 d)
    let α : Fin (10 * n + 1) → K := fun i ↦
      (Fintype.equivFin K).symm ⟨i.1, lt_of_lt_of_le i.2 hcardK⟩
    have hα : Function.Injective α := fun i j h ↦ by
      have := (Fintype.equivFin K).symm.injective h
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    have hK := triRank_cwTensor_pow_le_of_inj (K := K) q n α hα
    have hmap : (fun p ↦ algebraMap F K (triTensorPow (cwTensor F q) n p)) =
        triTensorPow (cwTensor K q) n := by
      funext ⟨x, y, z⟩
      simp only [triTensorPow_apply, map_prod, cwTensor_apply]
      exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [← hmap] at hK
    have hfinrank : Module.finrank F K = d := FiniteField.finrank_extension F p d
    let b : Module.Basis (Fin d) F K :=
      (Module.finBasis F K).reindex (Equiv.cast (congrArg Fin hfinrank))
    have hdesc := hasTriRankAtMost_descend b hK
    have hle := (triRank_le_iff F).mpr hdesc
    simpa [d, mul_assoc, mul_left_comm, mul_comm] using hle

end CWBorderRank

/-- **Exact asymptotic rank of the Coppersmith–Winograd tensor** (Section 2.8): for every field
`F` and every `q : ℕ`, `asymptoticTriRank F (cwTensor F q) = q + 2`. -/
theorem asymptoticTriRank_cwTensor (F : Type*) [Field F] (q : ℕ) :
    asymptoticTriRank F (cwTensor F q) = (q + 2 : ℝ) := by
  refine le_antisymm ?_ ?_
  · have hup : ∀ n : ℕ, 1 ≤ n →
        (triRank F (triTensorPow (cwTensor F q) n) : ℝ) ^ (n : ℝ)⁻¹ ≤
          ((10 * (n : ℝ) + 1) ^ (n : ℝ)⁻¹) * (((n : ℝ) + 4) ^ (n : ℝ)⁻¹) ^ 3 * (q + 2 : ℝ) := by
      intro n hn
      have hlog_le : Nat.log 2 (10 * n + 1) + 1 ≤ n + 4 := by
        by_cases hn6 : n ≤ 6
        · interval_cases n <;> decide
        · have hpow : 10 * n + 1 < 2 ^ (n + 4) := by
            induction n, (show 7 ≤ n by omega) using Nat.le_induction with
            | base => decide
            | succ k hk ihk => rw [pow_succ]; omega
          exact Nat.succ_le_succ (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hpow))
      have hnat : triRank F (triTensorPow (cwTensor F q) n) ≤
          (10 * n + 1) * (n + 4) ^ 3 * (q + 2) ^ n :=
        (triRank_cwTensor_pow_le_all_fields F q n).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog_le 3)))
      have hcast : (triRank F (triTensorPow (cwTensor F q) n) : ℝ) ≤
          (10 * (n : ℝ) + 1) * ((n : ℝ) + 4) ^ 3 * (q + 2 : ℝ) ^ n := by exact_mod_cast hnat
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hcast
        (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrhs : ((10 * (n : ℝ) + 1) * ((n : ℝ) + 4) ^ 3 * (q + 2 : ℝ) ^ n) ^ (n : ℝ)⁻¹ =
          ((10 * (n : ℝ) + 1) ^ (n : ℝ)⁻¹) * (((n : ℝ) + 4) ^ (n : ℝ)⁻¹) ^ 3 * (q + 2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast ((n : ℝ) + 4) 3, ← Real.rpow_mul (by positivity),
          mul_comm ((3 : ℕ) : ℝ) (n : ℝ)⁻¹, Real.rpow_mul (by positivity), Real.rpow_natCast,
          ← Real.rpow_natCast (q + 2 : ℝ) n, ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ hn_ne, Real.rpow_one]
      rwa [hrhs] at hpow
    have htend_lin : ∀ c : ℝ, 0 < c →
        Tendsto (fun n : ℕ ↦ (c * (n : ℝ) + 4) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := fun c hc ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun n : ℕ ↦ (c + 4) ^ (n : ℝ)⁻¹ * ((n : ℝ) + 1) ^ (n : ℝ)⁻¹)
          atTop (𝓝 1) from by
          have hc4 : Tendsto (fun n : ℕ ↦ (c + 4) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
            simpa only [Function.comp_def, Real.rpow_zero] using
              (Real.continuousAt_const_rpow (b := (0 : ℝ)) (by linarith : c + 4 ≠ 0)).tendsto.comp
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          simpa only [mul_one] using hc4.mul tendsto_add_one_rpow_inv)
        ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        exact Real.one_le_rpow (by nlinarith) (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with n _
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    have htend10 : Tendsto (fun n : ℕ ↦ (10 * (n : ℝ) + 1) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (htend_lin 10 (by norm_num)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        exact Real.one_le_rpow (by linarith) (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with n _
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have htend4 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [one_mul] using htend_lin 1 one_pos
    have htend_rhs : Tendsto
        (fun n : ℕ ↦ ((10 * (n : ℝ) + 1) ^ (n : ℝ)⁻¹) *
          (((n : ℝ) + 4) ^ (n : ℝ)⁻¹) ^ 3 * (q + 2 : ℝ))
        atTop (𝓝 (1 * 1 ^ 3 * (q + 2 : ℝ))) :=
      (htend10.mul (htend4.pow 3)).mul tendsto_const_nhds
    have hle := le_of_tendsto_of_tendsto (tendsto_asymptoticTriRank F (cwTensor F q)) htend_rhs
      (eventually_atTop.mpr ⟨1, hup⟩)
    simpa using hle
  · refine ge_of_tendsto (tendsto_asymptoticTriRank F (cwTensor F q))
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hcast : ((q + 2 : ℝ) ^ n) ≤ (triRank F (triTensorPow (cwTensor F q) n) : ℝ) := by
      exact_mod_cast pow_le_triRank_cwTensor_pow F q n
    have hpow := Real.rpow_le_rpow (by positivity) hcast (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast (q + 2 : ℝ) n, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hn_ne, Real.rpow_one] at hpow
    exact hpow

/-! ## Section 3: Salem–Spencer Sets in `ZMod M` (`thm:SS`) -/

/-- A subset `A` of `ZMod M` is Salem–Spencer (3AP-free) if `a + b = 2 * c` implies `a = b = c`. -/
def IsSalemSpencer {M : ℕ} (A : Finset (ZMod M)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b = 2 * c → a = b ∧ b = c

/-- Logical characterization of `IsSalemSpencer`. -/
theorem isSalemSpencer_iff {M : ℕ} (A : Finset (ZMod M)) :
    IsSalemSpencer A ↔ ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b = 2 * c → a = b ∧ b = c := by rfl

private lemma map_natCast_isSalemSpencer_of_range {M N : ℕ} (hNM : 2 * N ≤ M + 1) (hN : 1 ≤ N)
    {S : Finset ℕ} (hS : S ⊆ Finset.range N) (hAP : ThreeAPFree (S : Set ℕ)) :
    IsSalemSpencer (S.image (Nat.cast : ℕ → ZMod M)) ∧
    (S.image (Nat.cast : ℕ → ZMod M)).card = S.card := by
  have hM : NeZero M := ⟨by omega⟩
  have hltM : ∀ x ∈ S, x < M := fun x hx ↦ by
    have := Finset.mem_range.mp (hS hx); omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod M) S := fun x hx y hy hxy ↦ by
    have h1 := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (hltM x hx), ZMod.val_natCast_of_lt (hltM y hy)] at h1
  refine ⟨fun a ha b hb c hc heq ↦ ?_, Finset.card_image_of_injOn hinj⟩
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
  have hxB := Finset.mem_range.mp (hS hx)
  have hyB := Finset.mem_range.mp (hS hy)
  have hzB := Finset.mem_range.mp (hS hz)
  have hxy_lt : x + y < M := by omega
  have h2z_lt : 2 * z < M := by omega
  have hval := congrArg ZMod.val heq
  rw [show (x : ZMod M) + (y : ZMod M) = ((x + y : ℕ) : ZMod M) by push_cast; rfl,
    show (2 : ZMod M) * (z : ZMod M) = ((2 * z : ℕ) : ZMod M) by push_cast; rfl,
    ZMod.val_natCast_of_lt hxy_lt, ZMod.val_natCast_of_lt h2z_lt] at hval
  have hxz : x = z := hAP hx hz hy (by omega)
  have hzy : z = y := by omega
  exact ⟨congrArg _ (hxz.trans hzy), congrArg _ hzy.symm⟩

/-- **Salem–Spencer / Behrend theorem in `ZMod M` with explicit subexponential bound**
(Theorem 2.2 / `thm:SS` of Alman–Vassilevska Williams): there exists `C > 0` such that for every
positive integer `M`, there is a 3AP-free subset `A ⊆ ZMod M` of cardinality at least
`M * exp (-C * √(log M))`. -/
theorem exists_threeAPFree_zmod_exp_sqrt_log :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ∃ A : Finset (ZMod M), IsSalemSpencer A ∧
        (M : ℝ) * Real.exp (-C * Real.sqrt (Real.log (M : ℝ))) ≤ (A.card : ℝ) := by
  refine ⟨6, by norm_num, fun M hM ↦ ?_⟩
  by_cases hM4 : 4 ≤ M
  · set N := (M + 1) / 2
    have hN2 : 2 ≤ N := by dsimp only [N]; omega
    have hNM : 2 * N ≤ M + 1 := by dsimp only [N]; omega
    obtain ⟨S, hSsub, hScard, hSAP⟩ := rothNumberNat_spec N
    obtain ⟨hSS, hcard_eq⟩ := map_natCast_isSalemSpencer_of_range hNM (by omega) hSsub hSAP
    refine ⟨S.image (Nat.cast : ℕ → ZMod M), hSS, ?_⟩
    rw [hcard_eq, hScard]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (show M ≤ 2 * N by dsimp only [N]; omega)
    have hN_le_M : (N : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show N ≤ M by dsimp only [N]; omega)
    have hlogM_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
      have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
          _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
              mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
          _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      have hexp1_le4 : Real.exp 1 ≤ 4 := by
        have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
        have hmul := mul_le_mul_of_nonneg_left hquarter (Real.exp_pos 1).le
        linarith
      exact (Real.le_log_iff_exp_le hMpos).mpr
        (hexp1_le4.trans (by exact_mod_cast hM4))
    have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (M : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlogM_ge1
    have hlog2_le1 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp zero_lt_two).mpr
        (by have := Real.add_one_le_exp (1 : ℝ); linarith)
    have hsqrt_mono : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (M : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log hNpos hN_le_M)
    have hexp_le : -6 * Real.sqrt (Real.log (M : ℝ)) ≤
        -Real.log 2 - 4 * Real.sqrt (Real.log (N : ℝ)) := by linarith
    calc (M : ℝ) * Real.exp (-6 * Real.sqrt (Real.log (M : ℝ)))
        ≤ (2 * (N : ℝ)) * Real.exp (-Real.log 2 - 4 * Real.sqrt (Real.log (N : ℝ))) :=
          mul_le_mul hM_le_2N (Real.exp_le_exp.mpr hexp_le) (by positivity) (by positivity)
      _ = (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) := by
          rw [show -Real.log 2 - 4 * Real.sqrt (Real.log (N : ℝ)) =
              -Real.log 2 + (-4 * Real.sqrt (Real.log (N : ℝ))) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two]; ring
      _ ≤ (rothNumberNat N : ℝ) := Behrend.roth_lower_bound
  · refine ⟨{0}, fun a ha b hb c hc _ ↦ by
      simp only [Finset.mem_singleton] at ha hb hc; subst ha; subst hb; subst hc; exact ⟨rfl, rfl⟩,
      ?_⟩
    simp only [Finset.card_singleton, Nat.cast_one]
    rcases eq_or_lt_of_le hM with rfl | hM2
    · simp
    · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hM_le3 : (M : ℝ) ≤ 3 := by exact_mod_cast (by omega : M ≤ 3)
      have hlogM_ge : (1 / 4 : ℝ) ≤ Real.log (M : ℝ) := by
        have h2le : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        have h34 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
          have := Real.add_one_le_exp (-1 / 4 : ℝ); linarith
        have hexp14 : Real.exp (1 / 4) ≤ 2 := by
          have hprod : Real.exp (1 / 4) * Real.exp (-1 / 4) = 1 := by
            rw [← Real.exp_add]; norm_num
          have hmul := mul_le_mul_of_nonneg_left h34 (Real.exp_pos (1 / 4)).le
          linarith
        exact ((Real.le_log_iff_exp_le zero_lt_two).mpr hexp14).trans
          (Real.log_le_log zero_lt_two h2le)
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (M : ℝ)) := by
        have hsq4 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsq4]
        exact Real.sqrt_le_sqrt hlogM_ge
      have hlogM_le3 : Real.log (M : ℝ) ≤ 3 := by
        have h3_le_exp : (3 : ℝ) ≤ Real.exp 3 := by
          have := Real.add_one_le_exp (3 : ℝ); linarith
        exact (Real.log_le_log hM_pos hM_le3).trans
          ((Real.log_le_iff_le_exp (by norm_num)).mpr h3_le_exp)
      calc (M : ℝ) * Real.exp (-6 * Real.sqrt (Real.log (M : ℝ)))
          = Real.exp (Real.log (M : ℝ) - 6 * Real.sqrt (Real.log (M : ℝ))) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hM_pos, neg_mul]
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero

/-- **Subexponential Salem–Spencer corollary**: for every `ε > 0`, for all sufficiently large `M`,
there exists a Salem–Spencer subset `A ⊆ ZMod M` with `M ^ (1 - ε) ≤ A.card`. -/
theorem exists_threeAPFree_zmod_subexponential (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ A : Finset (ZMod M), IsSalemSpencer A ∧ (M : ℝ) ^ (1 - ε) ≤ (A.card : ℝ) := by
  obtain ⟨C, hC_pos, hSS⟩ := exists_threeAPFree_zmod_exp_sqrt_log
  refine ⟨max 2 (Nat.ceil (Real.exp ((C / ε) ^ 2)) + 1), fun M hM ↦ ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
  obtain ⟨A, hA_SS, hA_card⟩ := hSS M (by omega)
  refine ⟨A, hA_SS, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_gt : Real.exp ((C / ε) ^ 2) < (M : ℝ) := by
    have h1 : Real.exp ((C / ε) ^ 2) ≤ (Nat.ceil (Real.exp ((C / ε) ^ 2)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp ((C / ε) ^ 2)) : ℝ) < (M : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp ((C / ε) ^ 2)) < M by
        have := le_trans (le_max_right _ _) hM; omega)
    exact lt_of_le_of_lt h1 h2
  have hlog_gt : (C / ε) ^ 2 < Real.log (M : ℝ) := (Real.lt_log_iff_exp_lt hM_pos).mpr hM_gt
  have hsqrt_gt : C / ε < Real.sqrt (Real.log (M : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C / ε)]
    exact Real.sqrt_lt_sqrt (by positivity) hlog_gt
  have hC_lt : C * Real.sqrt (Real.log (M : ℝ)) ≤ ε * Real.log (M : ℝ) := by
    have h1 : C < ε * Real.sqrt (Real.log (M : ℝ)) := by
      rw [mul_comm]; exact (div_lt_iff₀ hε).mp hsqrt_gt
    have h2 : C * Real.sqrt (Real.log (M : ℝ)) ≤
        (ε * Real.sqrt (Real.log (M : ℝ))) * Real.sqrt (Real.log (M : ℝ)) :=
      mul_le_mul_of_nonneg_right h1.le (Real.sqrt_nonneg _)
    rw [mul_assoc, Real.mul_self_sqrt (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤
      M)))] at h2
    exact h2
  have hpow_le : (M : ℝ) ^ (1 - ε) ≤ (M : ℝ) * Real.exp (-C * Real.sqrt (Real.log (M : ℝ))) := by
    rw [Real.rpow_def_of_pos hM_pos, mul_sub, mul_one, sub_eq_add_neg, Real.exp_add,
      Real.exp_log hM_pos]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM_pos.le
  exact hpow_le.trans hA_card

end Papers.arxiv_2010_05846
