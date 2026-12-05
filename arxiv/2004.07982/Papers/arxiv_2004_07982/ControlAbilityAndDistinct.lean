module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Factors for
   Describing the Control Ability of Linear Discrete-time Systems", arXiv:2004.07982 (v1),
   https://arxiv.org/abs/2004.07982v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07982.VolumeBridge
public import PaperLib.LinearAlgebra.Determinant.PositiveGeneralizedVandermonde

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Control Ability Comparison and Distinct-Eigenvalue Infinite-Time Zonotope Volume

Formalizes Sections 2.2–2.5 of `arXiv:2004.07982v1` (Mingwang Zhao, *"Analytical Factors for
Describing the Control Ability of Linear Discrete-time Systems"*):
1. **Control-ability inclusion & steering time (`la:ab02`)**: `theorem1_nullControlTime_le`,
   `minReachTime`, `theorem1_reachTime_le`, `theorem1_nonvacuity_witness`.
2. **Littlewood–Zhao generalized Vandermonde series**: `summable_abs_genVandermonde`,
   `summable_genVandermonde`, `tsum_genVandermonde_det`, `tsum_abs_genVandermonde_det_of_nonneg`.
3. **Distinct-eigenvalue infinite-time volume & factors (`t30`)**: `volume_zonotopeInf_distinct`,
   `volume_zonotopeInf_distinct_leftEig`, `volume_symmZonotopeInf_distinct`, factor bounds,
   circumscribed hypercube bounds, and `theorem2_witness_fin_two`.

## Source correspondence
* Section 2.2 (`paper04.tex:230-256`): Theorem 1 (, Eq. ):
  `theorem1_nullControlTime_le`, `theorem1_reachTime_le`, `theorem1_nonvacuity_witness`;
  Theorem 2 (, Eq. ): `volume_zonotopeInf_diagonal`,
  `volume_zonotopeInf_distinct`, `volume_zonotopeInf_distinct_leftEig`,
  `volume_symmZonotopeInf_distinct`, `volume_symmZonotopeInf_distinct_leftEig`.
* Sections 2.3–2.5 (`paper04.tex:261-340`, Eqs. `(11)-(13)`): `shapeFactorDistinct_nonneg`,
  `shapeFactorDistinct_pos_of_injective`, `shapeFactorDistinct_le_one`,
  `circumscribedSideDistinct_eq_modal_div`, `abs_coord_le_circumscribedSideDistinct`,
  `circumscribedSideDistinct_mem_symmZonotopeInf`, `volume_symmZonotopeInf_diagonal_le_box`,
  `theorem2_witness_fin_two`.
-/

public section

open scoped ENNReal BigOperators Matrix Polynomial Topology
open MeasureTheory Set Finset

namespace Papers.arxiv_2004_07982

/-! ### 1. Theorem 1: Control-Region Inclusion and Time-Optimal Steering -/

section Theorem1

/-- **Theorem 1 (`la:ab02`, Eq. `eq:abc01`, `paper04.tex:230-243`)**: if systems `(A₁, B₁)` and
`(A₂, B₂)` satisfy `nullControlRegion A₁ B₁ i ⊆ nullControlRegion A₂ B₂ i` for all `i ≤ N`, then
for any `x₀ ∈ nullControlRegion A₁ B₁ N`, system `(A₂, B₂)` steers `x₀` to `0` in at most the
minimum steering time of `(A₁, B₁)` (hence `≤ N`) and retains every admissible horizon `i ≤ N`.
(Strictly generalizes the source hypothesis by omitting global unbounded-input controllability,
which is verified separately on concrete witnesses in `theorem1_nonvacuity_witness`.) -/
theorem theorem1_nullControlTime_le {n r₁ r₂ : ℕ}
    {A₁ : Matrix (Fin n) (Fin n) ℝ} {B₁ : Matrix (Fin n) (Fin r₁) ℝ}
    {A₂ : Matrix (Fin n) (Fin n) ℝ} {B₂ : Matrix (Fin n) (Fin r₂) ℝ}
    {N : ℕ} (hsub : ∀ i ≤ N, nullControlRegion A₁ B₁ i ⊆ nullControlRegion A₂ B₂ i)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ nullControlRegion A₁ B₁ N) :
    minNullControlTime A₂ B₂ x₀ ≤ minNullControlTime A₁ B₁ x₀ ∧
      minNullControlTime A₂ B₂ x₀ ≤ N ∧
      (∀ i ≤ N, x₀ ∈ nullControlRegion A₁ B₁ i → x₀ ∈ nullControlRegion A₂ B₂ i) :=
  let ht₁ := minNullControlTime_le hx₀
  let ht₂ := minNullControlTime_le (hsub _ ht₁ (minNullControlTime_mem ⟨N, hx₀⟩))
  ⟨ht₂, ht₂.trans ht₁, fun i hi hx ↦ hsub i hi hx⟩

/-- Minimum steering horizon required to reach `x` from `0` under `‖u_k‖_∞ ≤ 1`. -/
noncomputable def minReachTime {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) : ℕ :=
  sInf {N : ℕ | x ∈ reachRegion A B N}

/-- Definitional unfolding of `minReachTime`. -/
theorem minReachTime_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) :
    minReachTime A B x = sInf {N : ℕ | x ∈ reachRegion A B N} := (rfl)

/-- Whenever `x` is reachable from `0` in finite time, `minReachTime` achieves reachability. -/
theorem minReachTime_mem {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} (h : ∃ N, x ∈ reachRegion A B N) :
    x ∈ reachRegion A B (minReachTime A B x) :=
  Nat.sInf_mem (s := {N : ℕ | x ∈ reachRegion A B N}) h

/-- Any horizon `N` with `x ∈ reachRegion A B N` bounds `minReachTime A B x`. -/
theorem minReachTime_le {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {N : ℕ} (hN : x ∈ reachRegion A B N) :
    minReachTime A B x ≤ N := Nat.sInf_le hN

/-- Reachability generalization of Theorem 1 (`paper04.tex:246`): inclusion of `reachRegion` up
to horizon `N` implies `minReachTime A₂ B₂ x ≤ minReachTime A₁ B₁ x` (likewise without requiring
global unbounded-input controllability). -/
theorem theorem1_reachTime_le {n r₁ r₂ : ℕ}
    {A₁ : Matrix (Fin n) (Fin n) ℝ} {B₁ : Matrix (Fin n) (Fin r₁) ℝ}
    {A₂ : Matrix (Fin n) (Fin n) ℝ} {B₂ : Matrix (Fin n) (Fin r₂) ℝ}
    {N : ℕ} (hsub : ∀ i ≤ N, reachRegion A₁ B₁ i ⊆ reachRegion A₂ B₂ i)
    {x : Fin n → ℝ} (hx : x ∈ reachRegion A₁ B₁ N) :
    minReachTime A₂ B₂ x ≤ minReachTime A₁ B₁ x ∧
      minReachTime A₂ B₂ x ≤ N ∧
      (∀ i ≤ N, x ∈ reachRegion A₁ B₁ i → x ∈ reachRegion A₂ B₂ i) :=
  let ht₁ := minReachTime_le hx
  let ht₂ := minReachTime_le (hsub _ ht₁ (minReachTime_mem ⟨N, hx⟩))
  ⟨ht₂, ht₂.trans ht₁, fun i hi hxi ↦ hsub i hi hxi⟩

private lemma isControllable_fin_one (a b : ℝ) (hb : b ≠ 0) :
    Matrix.IsControllable !![a] !![b] := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro x
  have hx : !![b] *ᵥ (fun _ : Fin 1 ↦ x 0 / b) = x := by
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, mul_div_cancel₀ _ hb]
  exact hx ▸ Matrix.mulVec_mem_reachableSubmodule !![a] !![b] _

/-- Non-vacuity witness for `theorem1_nullControlTime_le` (`n = 1, r = 1`, `A₁ = A₂ = !![1]`,
`B₁ = !![1]`, `B₂ = !![2]`, `N = 2`, `x₀ = ![(-3 / 2)]`) with strict improvement `1 < 2`. -/
theorem theorem1_nonvacuity_witness :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]; let B₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := !![1]; let B₂ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let x₀ : Fin 1 → ℝ := ![(-3 / 2)]
    Matrix.IsControllable A₁ B₁ ∧ Matrix.IsControllable A₂ B₂ ∧
      (∀ i ≤ 2, nullControlRegion A₁ B₁ i ⊆ nullControlRegion A₂ B₂ i) ∧
      x₀ ∈ nullControlRegion A₁ B₁ 2 ∧
      minNullControlTime A₂ B₂ x₀ < minNullControlTime A₁ B₁ x₀ := by
  intro A₁ B₁ A₂ B₂ x₀
  have hsub : ∀ i ≤ 2, nullControlRegion A₁ B₁ i ⊆ nullControlRegion A₂ B₂ i := by
    intro i _ y hy; obtain ⟨u, hu, htraj⟩ := (mem_nullControlRegion_iff _ _ _ _).mp hy
    refine (mem_nullControlRegion_iff _ _ _ _).mpr ⟨fun k ↦ (1 / 2 : ℝ) • u k, fun k hk ↦ ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [hu k hk]
    · have hs : ∀ k, Matrix.controlTrajectory A₂ B₂ y (fun j ↦ (1 / 2 : ℝ) • u j) k =
          Matrix.controlTrajectory A₁ B₁ y u k := fun k ↦ by
        induction k with | zero => rfl | succ k ih =>
          rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, ih]; congr 1
          ext j; fin_cases j; simp [B₁, B₂, Matrix.mulVec, dotProduct]
      exact (hs i).trans htraj
  have hx₂ : x₀ ∈ nullControlRegion A₁ B₁ 2 := by
    refine (mem_nullControlRegion_iff _ _ _ _).mpr ⟨fun k _ ↦ if k = 0 then 1 else 1 / 2,
      fun k _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        fin_cases j; dsimp only; split_ifs <;> norm_num, ?_⟩
    ext j; fin_cases j; simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
      A₁, B₁, x₀, dotProduct, Matrix.vecHead, Function.comp_apply]; norm_num
  have ht₁ : 2 ≤ minNullControlTime A₁ B₁ x₀ := by
    have hmem := minNullControlTime_mem ⟨2, hx₂⟩
    by_contra hlt; push Not at hlt; interval_cases h : minNullControlTime A₁ B₁ x₀ <;>
      obtain ⟨u, hu, htraj⟩ := (mem_nullControlRegion_iff _ _ _ _).mp hmem <;>
      have h0 := congr_fun htraj 0
    · simp [Matrix.controlTrajectory_zero, x₀] at h0
    · simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, A₁, B₁, x₀,
        dotProduct] at h0
      linarith [(abs_le.mp ((pi_norm_le_iff_of_nonneg zero_le_one).mp
        (hu 0 Nat.zero_lt_one) 0)).2]
  exact ⟨isControllable_fin_one 1 1 one_ne_zero, isControllable_fin_one 1 2 two_ne_zero, hsub,
    hx₂, lt_of_le_of_lt (minNullControlTime_le (N := 1) <| (mem_nullControlRegion_iff _ _ _ _).mpr
      ⟨fun _ _ ↦ 3 / 4, fun _ _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        fin_cases j; norm_num, by
        ext j; fin_cases j; simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
          A₂, B₂, x₀, dotProduct]; norm_num⟩) (by omega)⟩

end Theorem1

/-! ### 2. Littlewood–Zhao Generalized Vandermonde Series Identity -/

section GenVandermondeSeries

private lemma summable_prod_pow_pi {n : ℕ} {c : Fin n → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i < 1) : Summable (fun p : Fin n → ℕ ↦ ∏ i : Fin n, c i ^ p i) := by
  induction n with
  | zero => exact .of_finite
  | succ n ih =>
    have hprod := summable_mul_of_summable_norm (summable_geometric_of_lt_one (hc0 0) (hc1 0)).norm
      (ih (fun i ↦ hc0 i.succ) (fun i ↦ hc1 i.succ)).norm
    rw [← Equiv.summable_iff (Fin.consEquiv (fun _ ↦ ℕ))]
    exact hprod.congr fun ⟨_, _⟩ ↦ by simp [Fin.prod_univ_succ]

private lemma abs_units_intCast_real (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Absolute summability of `(Matrix.genVandermonde x e).det` over `e : Fin n ↪o ℕ` whenever
`∀ i, |x i| < 1`. -/
theorem summable_abs_genVandermonde {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, |x i| < 1) :
    Summable (fun e : Fin n ↪o ℕ ↦ |(Matrix.genVandermonde x e).det|) := by
  classical
  have hpi := summable_prod_pow_pi (fun i ↦ abs_nonneg _) hx
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun e ↦ ?_)
    (summable_sum (s := Finset.univ) fun (σ : Equiv.Perm (Fin n)) _ ↦
      hpi.comp_injective (i := fun (e : Fin n ↪o ℕ) k ↦ e (σ⁻¹ k)) fun _ _ h ↦ by
        ext k; simpa using congr_fun h (σ k))
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  simp_rw [Matrix.genVandermonde_apply, abs_mul, abs_units_intCast_real, one_mul,
    Finset.abs_prod, abs_pow]
  rw [← Equiv.prod_comp σ⁻¹ (fun i ↦ |x (σ i)| ^ e i)]
  exact le_of_eq (Finset.prod_congr rfl fun _ _ ↦ by simp)

/-- Summability of `(Matrix.genVandermonde x e).det` over `e : Fin n ↪o ℕ` whenever
`∀ i, |x i| < 1`. -/
theorem summable_genVandermonde {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, |x i| < 1) :
    Summable (fun e : Fin n ↪o ℕ ↦ (Matrix.genVandermonde x e).det) :=
  (summable_abs_genVandermonde hx).of_abs

private lemma exists_lt_eq_of_not_inj {n : ℕ} {α : Type*} {f : Fin n → α}
    (hf : ¬ Function.Injective f) : ∃ a b : Fin n, a < b ∧ f a = f b := by
  unfold Function.Injective at hf; push Not at hf; obtain ⟨a, b, hab, hne⟩ := hf
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨a, b, h, hab⟩) fun h ↦ ⟨b, a, h, hab.symm⟩
private def kernelProd {n : ℕ} {α : Type*} (K : α → α → ℝ) (w : α → ℝ) (v : Fin n → α) : ℝ :=
  (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, K (v i) (v j)) * ∏ i : Fin n, w (v i)
private lemma kernelProd_eq_zero_of_not_inj {n : ℕ} {α : Type*} {K : α → α → ℝ}
    (hK0 : ∀ a, K a a = 0) (w : α → ℝ) {v : Fin n → α} (hv : ¬ Function.Injective v) :
    kernelProd K w v = 0 := by
  obtain ⟨a, b, hlt, hab⟩ := exists_lt_eq_of_not_inj hv; rw [kernelProd]
  exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a)
    (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hab, hK0]))) _
private lemma succAbove_comp_succAbove_of_lt {k : ℕ} {a b : Fin (k + 2)} (hab : a < b) :
    a.succAbove ∘ (b.pred (Fin.ne_zero_of_lt hab)).succAbove =
      b.succAbove ∘ (a.castPred (Fin.ne_last_of_lt hab)).succAbove := by
  ext j; simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    apply_ite Fin.val, Fin.val_succ, Fin.val_pred, Fin.coe_castPred]; split_ifs <;> omega
private lemma prod_erase_succAbove {d : ℕ} {a b : Fin (d + 1)} {b' : Fin d}
    (hb' : a.succAbove b' = b) (f : Fin (d + 1) → ℝ) :
    (∏ j ∈ Finset.univ.erase b', f (a.succAbove j)) =
      ∏ x ∈ (Finset.univ.erase a).erase b, f x :=
  Finset.prod_bij (fun j _ ↦ a.succAbove j) (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.succAbove_right_injective (h.trans hb'.symm)),
        Finset.mem_erase.mpr ⟨Fin.succAbove_ne a j, Finset.mem_univ _⟩⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun _ hx ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp
      (Finset.mem_erase.mp hx).2).1; ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hx).1
        (hj.symm.trans (h ▸ hb')), Finset.mem_univ _⟩, hj⟩) (fun _ _ ↦ rfl)
private lemma kernelProd_pullOut {k : ℕ} {α : Type*} {K : α → α → ℝ}
    (hswap : ∀ a b, K a b = -K b a) (w : α → ℝ) (v : Fin (k + 1) → α) (s : Fin (k + 1)) :
    kernelProd K w v = (-1 : ℝ) ^ s.1 * w (v s) *
      (∏ j ∈ Finset.univ.erase s, K (v s) (v j)) * kernelProd K w (v ∘ s.succAbove) := by
  classical
  have hinner (i' : Fin k) : (∏ j ∈ Finset.Ioi (s.succAbove i'), K (v (s.succAbove i')) (v j)) =
      (if s.succAbove i' < s then K (v (s.succAbove i')) (v s) else 1) *
        ∏ j' ∈ Finset.Ioi i', K (v (s.succAbove i')) (v (s.succAbove j')) := by
    have hpi : (∏ b ∈ (Finset.Ioi (s.succAbove i')).erase s, K (v (s.succAbove i')) (v b)) =
        ∏ j' ∈ Finset.Ioi i', K (v (s.succAbove i')) (v (s.succAbove j')) :=
      (Finset.prod_bij (fun j' _ ↦ s.succAbove j') (fun j' hj' ↦ Finset.mem_erase.mpr
          ⟨Fin.succAbove_ne s j', Finset.mem_Ioi.mpr (s.succAboveOrderEmb.strictMono
            (Finset.mem_Ioi.mp hj'))⟩) (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
        (fun b hb ↦ by
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hb).1
          exact ⟨j', Finset.mem_Ioi.mpr (s.succAboveOrderEmb.strictMono.lt_iff_lt.mp
            (Finset.mem_Ioi.mp (Finset.mem_erase.mp hb).2)), rfl⟩) fun _ _ ↦ rfl).symm
    split_ifs with hlt
    · rw [← hpi, ← Finset.mul_prod_erase _ _ (Finset.mem_Ioi.mpr hlt)]
    · rw [← hpi, Finset.erase_eq_of_notMem (by simp [hlt]), one_mul]
  have hleft : (∏ i' : Fin k, if s.succAbove i' < s then K (v (s.succAbove i')) (v s) else 1) =
      (-1 : ℝ) ^ s.1 * ∏ a ∈ Finset.Iio s, K (v s) (v a) := by
    have hIio : (∏ i' ∈ Finset.univ.filter (fun i' : Fin k ↦ s.succAbove i' < s),
        K (v (s.succAbove i')) (v s)) = ∏ a ∈ Finset.Iio s, (-1 : ℝ) * K (v s) (v a) :=
      Finset.prod_bij (fun i' _ ↦ s.succAbove i')
        (fun _ hi' ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hi').2)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
        (fun a ha ↦ let ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Finset.mem_Iio.mp ha).ne
          ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi' ▸ Finset.mem_Iio.mp ha⟩, hi'⟩)
        (fun _ _ ↦ by rw [hswap, neg_one_mul])
    rw [← Finset.prod_filter, hIio, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
  have hcomb : (∏ j ∈ Finset.Ioi s, K (v s) (v j)) * ∏ a ∈ Finset.Iio s, K (v s) (v a) =
      ∏ j ∈ Finset.univ.erase s, K (v s) (v j) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (lt_trans (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)).false)]
    exact Finset.prod_congr (Finset.ext fun j ↦ by
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩) fun _ _ ↦ rfl
  rw [kernelProd, Fin.prod_univ_succAbove _ s, Fin.prod_univ_succAbove (fun i ↦ w (v i)) s]
  simp_rw [hinner, Finset.prod_mul_distrib]; rw [hleft]; simp only [kernelProd, Function.comp_apply]
  linear_combination (-1 : ℝ) ^ s.1 * w (v s) *
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, K (v (s.succAbove i)) (v (s.succAbove j))) *
    (∏ i : Fin k, w (v (s.succAbove i))) * hcomb
private lemma kernelProd_pullOut_zero {k : ℕ} {α : Type*} {K : α → α → ℝ}
    (hswap : ∀ a b, K a b = -K b a) (w : α → ℝ) (v : Fin (k + 1) → α) :
    kernelProd K w v =
      w (v 0) * (∏ j : Fin k, K (v 0) (v j.succ)) * kernelProd K w (v ∘ Fin.succ) := by
  have hp : (∏ j ∈ Finset.univ.erase (0 : Fin (k + 1)), K (v 0) (v j)) =
      ∏ j : Fin k, K (v 0) (v j.succ) := (Finset.prod_bij (fun j _ ↦ j.succ)
    (fun _ _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    (fun j hj ↦ ⟨j.pred (Finset.mem_erase.mp hj).1, Finset.mem_univ _, by simp⟩)
    fun _ _ ↦ rfl).symm
  simpa [Fin.succAbove_zero, hp] using kernelProd_pullOut hswap w v 0
private lemma kernelProd_succAbove_eq_zero_of_not_inj {n : ℕ} {α : Type*} {K : α → α → ℝ}
    (hK0 : ∀ a, K a a = 0) (hswap : ∀ a b, K a b = -K b a) (w : α → ℝ) {v : Fin (n + 1) → α}
    (hv_not : ¬ Function.Injective v) (g : Fin (n + 1) → ℝ) (hg : ∀ a b, v a = v b → g a = g b) :
    ∑ s : Fin (n + 1), (-1 : ℝ) ^ s.1 * g s * kernelProd K w (v ∘ s.succAbove) = 0 := by
  obtain ⟨a, b, hlt, hv⟩ := exists_lt_eq_of_not_inj hv_not
  cases n with
  | zero => exact absurd hlt (by omega)
  | succ k =>
    have hzero (s : Fin (k + 2)) (hsa : s ≠ a) (hsb : s ≠ b) :
        kernelProd K w (v ∘ s.succAbove) = 0 := by
      obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hsa.symm
      obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hsb.symm
      exact kernelProd_eq_zero_of_not_inj hK0 w fun hinj ↦ hlt.ne <| by
        rw [← ha', ← hb', @hinj a' b' (by simp only [Function.comp_apply, ha', hb', hv])]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ b⟩), Finset.sum_eq_zero fun s hs ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hs; rw [hzero s hs.2.1 hs.1, mul_zero],
      add_zero, hg a b hv]
    let b' := b.pred (Fin.ne_zero_of_lt hlt); let a' := a.castPred (Fin.ne_last_of_lt hlt)
    have hb'_eq : a.succAbove b' = b := Fin.succAbove_pred_of_lt _ _ hlt
    have ha'_eq : b.succAbove a' = a := Fin.succAbove_castPred_of_lt _ _ hlt
    have hprod_eq : (∏ j ∈ Finset.univ.erase b', K ((v ∘ a.succAbove) b') ((v ∘ a.succAbove) j)) =
        ∏ j ∈ Finset.univ.erase a', K ((v ∘ b.succAbove) a') ((v ∘ b.succAbove) j) := by
      simp only [Function.comp_apply, hb'_eq, ha'_eq]
      rw [prod_erase_succAbove hb'_eq (fun x ↦ K (v b) (v x)),
        prod_erase_succAbove ha'_eq (fun x ↦ K (v a) (v x)), Finset.erase_right_comm, hv]
    have hpow : (-1 : ℝ) ^ a.1 * (-1 : ℝ) ^ b'.1 + (-1 : ℝ) ^ b.1 * (-1 : ℝ) ^ a'.1 = 0 := by
      simp only [b', a', Fin.val_pred, Fin.coe_castPred, ← pow_add]
      rw [show b.1 + a.1 = a.1 + (b.1 - 1) + 1 by omega, pow_succ]; ring
    rw [kernelProd_pullOut hswap w (v ∘ a.succAbove) b',
      kernelProd_pullOut hswap w (v ∘ b.succAbove) a',
      show (v ∘ a.succAbove) ∘ b'.succAbove = (v ∘ b.succAbove) ∘ a'.succAbove from
        congr_arg (v ∘ ·) (succAbove_comp_succAbove_of_lt hlt),
      show w ((v ∘ a.succAbove) b') = w ((v ∘ b.succAbove) a') by
        simp [Function.comp_apply, hb'_eq, ha'_eq, hv], hprod_eq]
    linear_combination (g b * w ((v ∘ b.succAbove) a') *
      (∏ j ∈ Finset.univ.erase a', K ((v ∘ b.succAbove) a') ((v ∘ b.succAbove) j)) *
      kernelProd K w ((v ∘ b.succAbove) ∘ a'.succAbove)) * hpow

private def sgnNat (a b : ℕ) : ℝ := if a < b then 1 else if b < a then -1 else 0
private lemma sgnNat_self (a : ℕ) : sgnNat a a = 0 := by simp [sgnNat]
private lemma sgnNat_swap (a b : ℕ) : sgnNat a b = -sgnNat b a := by
  dsimp only [sgnNat]; split_ifs <;> first | omega | norm_num
private noncomputable def invSign {n : ℕ} (p : Fin n → ℕ) : ℝ := kernelProd sgnNat (fun _ ↦ 1) p
private lemma invSign_two (p : Fin 2 → ℕ) : invSign p = sgnNat (p 0) (p 1) := by
  rw [invSign, kernelProd, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
private lemma abs_invSign_le_one {n : ℕ} (p : Fin n → ℕ) : |invSign p| ≤ 1 := by
  rw [invSign, kernelProd, Finset.prod_const_one, mul_one, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [Finset.abs_prod]; refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  dsimp only [sgnNat]; split_ifs <;> norm_num
private lemma invSign_eq_zero_of_not_inj {n : ℕ} {p : Fin n → ℕ} (hp : ¬ Function.Injective p) :
    invSign p = 0 := kernelProd_eq_zero_of_not_inj sgnNat_self (fun _ ↦ 1) hp

private lemma invSign_eq_sign_of_strictMono_comp {n : ℕ} (e : Fin n ↪o ℕ)
    (σ : Equiv.Perm (Fin n)) : invSign (fun i ↦ e (σ i)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  let v : Fin n → ℝ := fun i ↦ (σ i : ℝ); let v₀ : Fin n → ℝ := fun i ↦ (i : ℝ)
  have hv₀_pos : 0 < (Matrix.vandermonde v₀).det := by
    rw [Matrix.det_vandermonde]; exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      sub_pos.mpr (Nat.cast_lt.mpr (Finset.mem_Ioi.mp hj : i < j))
  have hdet_eq : (Matrix.vandermonde v).det =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.vandermonde v₀).det := by
    rw [show Matrix.vandermonde v = (Matrix.vandermonde v₀).submatrix σ id by
      ext i j; simp [Matrix.vandermonde_apply, v, v₀], Matrix.det_permute]
  have hprod_v : (Matrix.vandermonde v).det =
      invSign (fun i ↦ e (σ i)) * |(Matrix.vandermonde v).det| := by
    rw [Matrix.det_vandermonde, Finset.abs_prod, invSign, kernelProd, Finset.prod_const_one,
      mul_one, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j hj ↦ ?_
    rcases lt_or_gt_of_ne (σ.injective.ne (Finset.mem_Ioi.mp hj : i < j).ne) with hlt | hgt
    · rw [sgnNat, ite_eq_left_iff.mpr fun h ↦ absurd (e.strictMono hlt) h, one_mul,
        abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt : v i < v j))]
    · rw [sgnNat, ite_eq_right_iff.mpr fun h ↦ absurd h (e.strictMono hgt).not_gt,
        ite_eq_left_iff.mpr fun h ↦ absurd (e.strictMono hgt) h, neg_one_mul,
        abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hgt : v j < v i))]; ring
  rw [hdet_eq, abs_mul, abs_units_intCast_real, one_mul, abs_of_pos hv₀_pos] at hprod_v
  exact mul_right_cancel₀ hv₀_pos.ne' hprod_v.symm
private lemma orderEmbedding_eq_of_range_eq {n : ℕ} (f g : Fin n ↪o ℕ)
    (hfg : Set.range f = Set.range g) : f = g := by
  have heq (k : ℕ) (hk : k < n) : f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    induction k using Nat.strong_induction_on with | _ k ih =>
      have hle (u v : Fin n ↪o ℕ) (huv : Set.range u = Set.range v)
          (hu : ∀ j : Fin n, j.1 < k → u j = v j) : u ⟨k, hk⟩ ≤ v ⟨k, hk⟩ := by
        obtain ⟨j, hj⟩ := huv.symm ▸ Set.mem_range_self (⟨k, hk⟩ : Fin n)
        exact hj ▸ u.monotone (not_lt.mp fun hlt ↦ hlt.ne (v.injective ((hu j hlt).symm.trans hj)))
      exact le_antisymm (hle f g hfg fun j hj ↦ ih j.1 hj j.2)
        (hle g f hfg.symm fun j hj ↦ (ih j.1 hj j.2).symm)
  ext i; exact heq i.1 i.2
private lemma summable_norm_invSign_mul_prod {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, |x i| < 1) :
    Summable (fun p : Fin n → ℕ ↦ ‖invSign p * ∏ i : Fin n, x i ^ p i‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (summable_prod_pow_pi (fun i ↦ abs_nonneg _) hx)
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]; simp_rw [abs_pow]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) _)
    (abs_invSign_le_one p)
private lemma hasSum_genVandermonde_invSign {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, |x i| < 1) :
    HasSum (fun p : Fin n → ℕ ↦ invSign p * ∏ i : Fin n, x i ^ p i)
      (∑' e : Fin n ↪o ℕ, (Matrix.genVandermonde x e).det) := by
  classical
  let f : (Fin n → ℕ) → ℝ := fun p ↦ invSign p * ∏ i : Fin n, x i ^ p i
  have hf_sum : Summable f := (summable_norm_invSign_mul_prod x hx).of_norm
  let Φ : (Fin n ↪o ℕ) × Equiv.Perm (Fin n) → (Fin n → ℕ) := fun ⟨e, σ⟩ i ↦ e (σ⁻¹ i)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨e₁, σ₁⟩ ⟨e₂, σ₂⟩ heq
    obtain rfl : e₁ = e₂ := orderEmbedding_eq_of_range_eq e₁ e₂ <| Set.ext fun m ↦ by
      simp only [Set.mem_range]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ₂⁻¹ (σ₁ j), by simpa [Φ, hj] using (congr_fun heq (σ₁ j)).symm⟩,
        fun ⟨j, hj⟩ ↦ ⟨σ₁⁻¹ (σ₂ j), by simpa [Φ, hj] using (congr_fun heq (σ₂ j))⟩⟩
    obtain rfl : σ₁ = σ₂ := Equiv.ext fun j ↦ by
      have hj := congr_fun heq (σ₁ j); simp [Φ] at hj; simpa using congr_arg σ₂ hj.symm
    rfl
  have hsupp : Function.support f ⊆ Set.range Φ := fun p hp ↦ by
    have hinj : Function.Injective p := by
      by_contra hnot; apply hp; simp [f, invSign_eq_zero_of_not_inj hnot]
    exact ⟨(OrderEmbedding.ofStrictMono (p ∘ Tuple.sort p)
      ((Tuple.monotone_sort p).strictMono_of_injective (hinj.comp (Tuple.sort p).injective)),
      Tuple.sort p), by ext i; simp [Φ]⟩
  have hprod_sum : (∑' y : (Fin n ↪o ℕ) × Equiv.Perm (Fin n), f (Φ y)) =
      ∑' e : Fin n ↪o ℕ, (Matrix.genVandermonde x e).det := by
    rw [show (∑' y, f (Φ y)) = ∑' y, (f ∘ Φ) y from rfl,
      (hf_sum.comp_injective hΦ_inj).tsum_prod]
    refine tsum_congr fun e ↦ ?_; rw [tsum_fintype (L := .unconditional _), Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; dsimp only [Function.comp_apply, f, Φ]
    rw [invSign_eq_sign_of_strictMono_comp e σ⁻¹, Equiv.Perm.sign_inv,
      ← Equiv.prod_comp σ (fun i ↦ x i ^ e (σ⁻¹ i))]; simp [Matrix.genVandermonde_apply]
  rw [← hprod_sum, hΦ_inj.tsum_eq hsupp]; exact hf_sum.hasSum
private lemma sum_neg_one_pow_fin_odd (m : ℕ) : (∑ k : Fin (2 * m + 1), (-1 : ℝ) ^ k.1) = 1 := by
  induction m with | zero => simp | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]; simp [ih, pow_add, pow_mul]
private lemma invSign_succAbove_of_inj {n : ℕ} {p : Fin (n + 1) → ℕ} (hp : Function.Injective p)
    (s : Fin (n + 1)) : (-1 : ℝ) ^ s.1 * invSign (p ∘ s.succAbove) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun j ↦ p j < p s)).card * invSign p := by
  have hpull : invSign p = (-1 : ℝ) ^ s.1 * (∏ j ∈ Finset.univ.erase s, sgnNat (p s) (p j)) *
      invSign (p ∘ s.succAbove) := by
    simpa only [invSign, mul_one] using kernelProd_pullOut sgnNat_swap (fun _ ↦ 1) p s
  set c := (Finset.univ.filter (fun j ↦ p j < p s)).card
  have hprod : (∏ j ∈ Finset.univ.erase s, sgnNat (p s) (p j)) = (-1 : ℝ) ^ c := by
    rw [Finset.prod_congr rfl fun j hj ↦ show sgnNat (p s) (p j) =
        if p j < p s then (-1 : ℝ) else 1 from
      (lt_or_gt_of_ne (hp.ne (Finset.mem_erase.mp hj).1)).elim
        (fun h ↦ by simp [sgnNat, h, h.not_gt]) fun h ↦ by simp [sgnNat, h, h.not_gt],
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
      and_true]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hjs ↦ (hjs ▸ h).false, h⟩⟩
  rw [hpull, hprod]; linear_combination -((-1 : ℝ) ^ s.1 * invSign (p ∘ s.succAbove)) *
    (by simp [← pow_add, ← two_mul, pow_mul] : (-1 : ℝ) ^ c * (-1 : ℝ) ^ c = 1)
private lemma card_filter_lt_of_strictMono {n : ℕ} {p : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (hstrict : StrictMono (p ∘ σ)) (k : Fin n) :
    (Finset.univ.filter (fun j ↦ p j < p (σ k))).card = k.1 := by
  have heq : Finset.univ.filter (fun j ↦ p j < p (σ k)) = (Finset.Iio k).image σ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
    exact ⟨fun hlt ↦ ⟨σ⁻¹ j, hstrict.lt_iff_lt.mp (by simpa using hlt), by simp⟩,
      fun ⟨_, hi, hij⟩ ↦ hij ▸ hstrict hi⟩
  rw [heq, Finset.card_image_of_injective _ σ.injective, Fin.card_Iio]
private lemma invSign_odd_sum (m : ℕ) (p : Fin (2 * m + 1) → ℕ) :
    (∑ s : Fin (2 * m + 1), (-1 : ℝ) ^ s.1 * invSign (p ∘ s.succAbove)) = invSign p := by
  by_cases hp : Function.Injective p
  · simp_rw [invSign_succAbove_of_inj hp, ← Finset.sum_mul]; let σ := Tuple.sort p
    have hstrict : StrictMono (p ∘ σ) :=
      (Tuple.monotone_sort p).strictMono_of_injective (hp.comp σ.injective)
    rw [show (∑ s : Fin (2 * m + 1), (-1 : ℝ) ^ (Finset.univ.filter (fun j ↦ p j < p s)).card) =
      1 by rw [← Equiv.sum_comp σ]; simp_rw [card_filter_lt_of_strictMono hstrict]; exact
        sum_neg_one_pow_fin_odd m, one_mul]
  · rw [invSign_eq_zero_of_not_inj hp]
    simpa only [mul_one, invSign] using kernelProd_succAbove_eq_zero_of_not_inj sgnNat_self
      sgnNat_swap (fun _ ↦ 1) hp (fun _ ↦ (1 : ℝ)) fun _ _ _ ↦ rfl
private lemma sum_neg_one_pow_fin_even_split (m c : ℕ) (hc : c ≤ 2 * m + 1) :
    (∑ k : Fin (2 * m + 1), (if k.1 < c then (-1 : ℝ) else 1) * (-1 : ℝ) ^ k.1) = (-1 : ℝ) ^ c := by
  have hlin (k : Fin (2 * m + 1)) : (if k.1 < c then (-1 : ℝ) else 1) * (-1 : ℝ) ^ k.1 =
      (-1 : ℝ) ^ k.1 - 2 * if k.1 < c then (-1 : ℝ) ^ k.1 else 0 := by split_ifs <;> ring
  have hrange (d : ℕ) : (∑ k ∈ Finset.range d, (-1 : ℝ) ^ k) = (1 - (-1 : ℝ) ^ d) / 2 := by
    induction d with | zero => simp | succ d ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have heq : (∑ k : Fin (2 * m + 1), if k.1 < c then (-1 : ℝ) ^ k.1 else 0) =
      ∑ k ∈ Finset.range c, (-1 : ℝ) ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < c then (-1 : ℝ) ^ k else 0) (2 * m + 1),
      ← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_neg_one_pow_fin_odd]
  rw [heq, hrange c]; ring
private lemma sum_neg_one_pow_fin_eq_zero_at (m : ℕ) (k₀ : Fin (2 * m + 1)) :
    (∑ k : Fin (2 * m + 1), (if k.1 < k₀.1 then (-1 : ℝ) else
      if k₀.1 < k.1 then 1 else 0) * (-1 : ℝ) ^ k.1) = 0 := by
  have havg (k : Fin (2 * m + 1)) : (if k.1 < k₀.1 then (-1 : ℝ) else
      if k₀.1 < k.1 then 1 else 0) * (-1 : ℝ) ^ k.1 = ((if k.1 < k₀.1 then (-1 : ℝ) else 1) *
        (-1 : ℝ) ^ k.1 + (if k.1 < k₀.1 + 1 then (-1 : ℝ) else 1) * (-1 : ℝ) ^ k.1) / 2 := by
    split_ifs <;> first | omega | ring
  simp_rw [havg, ← Finset.sum_div, Finset.sum_add_distrib, sum_neg_one_pow_fin_even_split m k₀.1
    (by omega), sum_neg_one_pow_fin_even_split m (k₀.1 + 1) k₀.2, pow_succ]; ring
private lemma invSign_even_sum (m : ℕ) (p : Fin (2 * m + 2) → ℕ) :
    (∑ r : Fin (2 * m + 1), (-1 : ℝ) ^ r.1 * sgnNat (p 0) (p r.succ) *
      invSign (p ∘ Fin.succ ∘ r.succAbove)) = invSign p := by
  let p' : Fin (2 * m + 1) → ℕ := p ∘ Fin.succ
  have hpull0 : invSign p = (∏ r : Fin (2 * m + 1), sgnNat (p 0) (p' r)) * invSign p' := by
    rw [invSign, kernelProd_pullOut_zero sgnNat_swap (fun _ ↦ 1) p, one_mul]; rfl
  by_cases hp' : Function.Injective p'
  · have hstep (r : Fin (2 * m + 1)) : (-1 : ℝ) ^ r.1 * sgnNat (p 0) (p r.succ) *
        invSign (p ∘ Fin.succ ∘ r.succAbove) = sgnNat (p 0) (p' r) *
          (-1 : ℝ) ^ (Finset.univ.filter (fun j ↦ p' j < p' r)).card * invSign p' := by
      have hsub := invSign_succAbove_of_inj hp' r
      dsimp only [p'] at hsub ⊢; simp only [Function.comp_apply, Function.comp_assoc] at hsub ⊢
      linear_combination sgnNat (p 0) (p r.succ) * hsub
    simp_rw [hstep, ← Finset.sum_mul]; rw [hpull0]; congr 1; let σ := Tuple.sort p'
    have hstrict : StrictMono (p' ∘ σ) :=
      (Tuple.monotone_sort p').strictMono_of_injective (hp'.comp σ.injective)
    rw [← Equiv.sum_comp σ, ← Equiv.prod_comp σ]; simp_rw [card_filter_lt_of_strictMono hstrict]
    by_cases hhit : ∃ k₀ : Fin (2 * m + 1), p 0 = p' (σ k₀)
    · obtain ⟨k₀, hk₀⟩ := hhit
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [sgnNat, hk₀])]
      have hterm (k : Fin (2 * m + 1)) : sgnNat (p 0) (p' (σ k)) * (-1 : ℝ) ^ k.1 =
          (if k.1 < k₀.1 then (-1 : ℝ) else if k₀.1 < k.1 then 1 else 0) * (-1 : ℝ) ^ k.1 := by
        rw [hk₀]; rcases lt_trichotomy k k₀ with h | rfl | h
        · have h1 : p' (σ k) < p' (σ k₀) := hstrict h
          simp [sgnNat, h1, h1.not_gt, show k.1 < k₀.1 from h]
        · simp [sgnNat]
        · have h1 : p' (σ k₀) < p' (σ k) := hstrict h
          simp [sgnNat, h1, show k₀.1 < k.1 from h, (show k₀.1 < k.1 from h).not_gt]
      simp_rw [hterm]; exact sum_neg_one_pow_fin_eq_zero_at m k₀
    · push Not at hhit; let S := Finset.univ.filter fun k : Fin (2 * m + 1) ↦ p' (σ k) < p 0
      have hlt_iff (k : Fin (2 * m + 1)) : p' (σ k) < p 0 ↔ k.1 < S.card := by
        refine ⟨fun hk ↦ ?_, fun hkc ↦ ?_⟩
        · simpa [Fin.card_Iic] using Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_le_of_lt (hstrict.monotone (Finset.mem_Iic.mp hi)) hk⟩
        · by_contra hnot; have hgt := lt_of_le_of_ne (not_lt.mp hnot) (hhit k)
          have hck : S.card ≤ (Finset.Iio k).card := Finset.card_le_card fun j hj ↦
            Finset.mem_Iio.mpr (hstrict.lt_iff_lt.mp ((Finset.mem_filter.mp hj).2.trans hgt))
          rw [Fin.card_Iio] at hck; omega
      have hsgn (k : Fin (2 * m + 1)) :
          sgnNat (p 0) (p' (σ k)) = if k.1 < S.card then (-1 : ℝ) else 1 := by
        by_cases hk : k.1 < S.card
        · have h1 := (hlt_iff k).mpr hk; simp [sgnNat, h1, h1.not_gt, hk]
        · have h1 := lt_of_le_of_ne (not_lt.mp ((hlt_iff k).not.mpr hk)) (hhit k)
          simp [sgnNat, h1, hk]
      have hfilter : Finset.univ.filter (fun k : Fin (2 * m + 1) ↦ k.1 < S.card) = S := by
        ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hlt_iff k).symm
      simp_rw [hsgn, sum_neg_one_pow_fin_even_split m S.card
        ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)), Finset.prod_ite,
        Finset.prod_const_one, mul_one, Finset.prod_const, hfilter]
  · rw [hpull0, invSign_eq_zero_of_not_inj hp', mul_zero]
    simpa only [invSign, p', Function.comp_apply, Function.comp_assoc, mul_assoc] using
      kernelProd_succAbove_eq_zero_of_not_inj sgnNat_self sgnNat_swap (fun _ ↦ 1) hp'
        (fun r ↦ sgnNat (p 0) (p' r)) fun _ _ h ↦ congr_arg (sgnNat (p 0)) h

private noncomputable def ratKernel (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  kernelProd (fun a b ↦ (b - a) / (1 - a * b)) (fun a ↦ (1 - a)⁻¹) x
private lemma ratK_self (a : ℝ) : (a - a) / (1 - a * a) = 0 := by simp
private lemma ratK_swap (a b : ℝ) : (b - a) / (1 - a * b) = -((a - b) / (1 - b * a)) := by
  simp only [mul_comm a b, ← neg_div, neg_sub]
private lemma ratKernel_zero (x : Fin 0 → ℝ) : ratKernel 0 x = 1 := by simp [ratKernel, kernelProd]
private lemma ratKernel_two (x : Fin 2 → ℝ) :
    ratKernel 2 x = ((x 1 - x 0) / (1 - x 0 * x 1)) * ((1 - x 0)⁻¹ * (1 - x 1)⁻¹) := by
  rw [ratKernel, kernelProd, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
private lemma ratKernel_eq_zero_of_not_inj {n : ℕ} {x : Fin n → ℝ} (hx : ¬ Function.Injective x) :
    ratKernel n x = 0 := kernelProd_eq_zero_of_not_inj ratK_self _ hx
private lemma ratKernel_pullOut {k : ℕ} (y : Fin (k + 1) → ℝ) (s : Fin (k + 1)) :
    ratKernel (k + 1) y = (-1 : ℝ) ^ s.1 * (1 - y s)⁻¹ *
      (∏ j ∈ Finset.univ.erase s, (y j - y s) / (1 - y s * y j)) *
      ratKernel k (y ∘ s.succAbove) := kernelProd_pullOut ratK_swap _ y s
private lemma ratKernel_pullOut_zero {k : ℕ} (y : Fin (k + 1) → ℝ) :
    ratKernel (k + 1) y = (1 - y 0)⁻¹ * (∏ j : Fin k, (y j.succ - y 0) / (1 - y 0 * y j.succ)) *
      ratKernel k (y ∘ Fin.succ) := kernelProd_pullOut_zero ratK_swap _ y
private lemma ratKernel_succAbove_eq_zero_of_not_inj {n : ℕ} (y : Fin (n + 1) → ℝ)
    (hy_not : ¬ Function.Injective y) (g : Fin (n + 1) → ℝ) (hg : ∀ a b, y a = y b → g a = g b) :
    ∑ s : Fin (n + 1), (-1 : ℝ) ^ s.1 * g s * ratKernel n (y ∘ s.succAbove) = 0 :=
  kernelProd_succAbove_eq_zero_of_not_inj ratK_self ratK_swap _ hy_not g hg

private lemma poly_eq_of_natDegree_lt_of_eval_eq {P Q : ℝ[X]} {S : Finset ℝ}
    (hP : P.natDegree < S.card) (hQ : Q.natDegree < S.card)
    (heval : ∀ a ∈ S, P.eval a = Q.eval a) : P = Q := by
  by_contra hne; have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hle : S.val ≤ (P - Q).roots := (Multiset.le_iff_subset S.nodup).mpr fun a ha ↦ by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, heval a ha, sub_self]
  exact absurd ((Multiset.card_le_card hle).trans (Polynomial.card_roots' _))
    (not_le.mpr ((Polynomial.natDegree_sub_le P Q).trans_lt (max_lt hP hQ)))
private lemma natDegree_prod_le_card {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ j ∈ s, (f j).natDegree ≤ 1) : (∏ j ∈ s, f j).natDegree ≤ s.card :=
  (Polynomial.natDegree_prod_le _ _).trans <| (Finset.sum_le_sum hf).trans_eq (by simp)
private lemma natDegree_prod_mul_C_le {k : ℕ} (f : Fin k → ℝ[X])
    (hf : ∀ j, (f j).natDegree ≤ 1) (c : ℝ) :
    ((∏ j : Fin k, f j) * Polynomial.C c).natDegree ≤ k := by
  have h1 := (natDegree_prod_le_card Finset.univ f fun j _ ↦ hf j).trans_eq (Fintype.card_fin k)
  exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C]; omega)
private lemma natDegree_C_mul_lin_mul_prod_le {k : ℕ} (r : Fin k) (c : ℝ) (L : ℝ[X])
    (hL : L.natDegree ≤ 1) (f : Fin k → ℝ[X]) (hf : ∀ j, (f j).natDegree ≤ 1) :
    (Polynomial.C c * L * ∏ j ∈ Finset.univ.erase r, f j).natDegree ≤ k := by
  have h1 : (Polynomial.C c * L).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, zero_add]; exact hL)
  have h2 := natDegree_prod_le_card (Finset.univ.erase r) f fun j _ ↦ hf j; simp at h2
  have := r.isLt; exact Polynomial.natDegree_mul_le.trans (by omega)
private lemma prod_one_sub_mul_div {ι : Type*} (s : Finset ι) (t : ℝ) (f : ι → ℝ)
    (hf : ∀ j ∈ s, 1 - t * f j ≠ 0) :
    (∏ j ∈ s, (1 - t * f j)) * (∏ j ∈ s, (f j - t) / (1 - t * f j)) = ∏ j ∈ s, (f j - t) := by
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j hj ↦ mul_div_cancel₀ _ (hf j hj)
private lemma prod_one_sub_eq_neg_one_pow {k : ℕ} (f : Fin k → ℝ) :
    (∏ j : Fin k, (1 - f j)) = (-1 : ℝ) ^ k * ∏ j : Fin k, (f j - 1) := by
  rw [Finset.prod_congr rfl fun j _ ↦ show 1 - f j = (-1 : ℝ) * (f j - 1) by ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private lemma prod_one_sub_split {k : ℕ} (z : Fin k → ℝ) (t : ℝ) (r : Fin k) :
    (1 - t) * ∏ j : Fin k, (1 - t * z j) =
      (1 - t) * ((1 - t * z r) * ∏ j ∈ Finset.univ.erase r, (1 - z j * t)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  congr 2; exact Finset.prod_congr rfl fun _ _ ↦ by ring
private lemma mul_ratKernel_pullOut_zero {k : ℕ} (y : Fin (k + 1) → ℝ)
    (hy1 : y 0 ≠ 1) (hy2 : ∀ j : Fin k, y 0 * y j.succ ≠ 1) :
    ((1 - y 0) * ∏ j : Fin k, (1 - y 0 * y j.succ)) * ratKernel (k + 1) y =
      (∏ j : Fin k, (y j.succ - y 0)) * ratKernel k (y ∘ Fin.succ) := by
  rw [ratKernel_pullOut_zero y]
  linear_combination (∏ j : Fin k, (y j.succ - y 0) / (1 - y 0 * y j.succ)) *
    (∏ j : Fin k, (1 - y 0 * y j.succ)) * ratKernel k (y ∘ Fin.succ) *
    mul_inv_cancel₀ (sub_ne_zero.mpr hy1.symm) + ratKernel k (y ∘ Fin.succ) *
    (prod_one_sub_mul_div Finset.univ (y 0) (fun j ↦ y j.succ) fun j _ ↦
      sub_ne_zero.mpr (hy2 j).symm)
private lemma ratKernel_poly_eval_t {k : ℕ} (y : Fin (k + 1) → ℝ)
    (hy1 : y 0 ≠ 1) (hy2 : ∀ j : Fin k, y 0 * y j.succ ≠ 1)
    (hz_inj : Function.Injective (y ∘ Fin.succ)) (hz1 : ∀ j, (y ∘ Fin.succ) j ≠ 1)
    {P_RHS : ℝ[X]} (hdeg_R : P_RHS.natDegree < k + 1)
    (heval : ∀ a ∈ insert (1 : ℝ) (Finset.univ.image (y ∘ Fin.succ)),
      ((∏ j : Fin k, (Polynomial.C ((y ∘ Fin.succ) j) - Polynomial.X)) *
        Polynomial.C (ratKernel k (y ∘ Fin.succ))).eval a = P_RHS.eval a) :
    ((1 - y 0) * ∏ j : Fin k, (1 - y 0 * (y ∘ Fin.succ) j)) * ratKernel (k + 1) y =
      P_RHS.eval (y 0) ∧ (1 - y 0) * ∏ j : Fin k, (1 - y 0 * (y ∘ Fin.succ) j) ≠ 0 := by
  let z := y ∘ Fin.succ
  let P_LHS := (∏ j : Fin k, (Polynomial.C (z j) - Polynomial.X)) * Polynomial.C (ratKernel k z)
  have hS_card : (insert (1 : ℝ) (Finset.univ.image z)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa [z] using hz1),
      Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
  have hdeg_L : P_LHS.natDegree < (insert (1 : ℝ) (Finset.univ.image z)).card := hS_card ▸
    (natDegree_prod_mul_C_le _ (fun _ ↦ by compute_degree!) _).trans_lt (by omega)
  have hDL : ((1 - y 0) * ∏ j : Fin k, (1 - y 0 * z j)) * ratKernel (k + 1) y =
      P_LHS.eval (y 0) := by
    dsimp only [P_LHS, z]
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Function.comp_apply]
    exact mul_ratKernel_pullOut_zero y hy1 hy2
  exact ⟨hDL.trans (congr_arg (Polynomial.eval (y 0))
    (poly_eq_of_natDegree_lt_of_eval_eq hdeg_L (hS_card ▸ hdeg_R) heval)),
    mul_ne_zero (sub_ne_zero.mpr hy1.symm)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hy2 j).symm)⟩
private lemma succAbove_pair_of_ne {d : ℕ} {k r : Fin (d + 2)} {k' r' : Fin (d + 1)}
    (hk' : r.succAbove k' = k) (hr' : k.succAbove r' = r) :
    r.succAbove ∘ k'.succAbove = k.succAbove ∘ r'.succAbove ∧
      (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ k'.1 = -((-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ r'.1) := by
  have hstep {a b : Fin (d + 2)} {a' b' : Fin (d + 1)} (hlt : a < b)
      (ha' : b.succAbove a' = a) (hb' : a.succAbove b' = b) :
      a.succAbove ∘ b'.succAbove = b.succAbove ∘ a'.succAbove ∧
        (-1 : ℝ) ^ a.1 * (-1 : ℝ) ^ b'.1 = -((-1 : ℝ) ^ b.1 * (-1 : ℝ) ^ a'.1) := by
    obtain rfl := Fin.succAbove_right_injective
      (hb'.trans (Fin.succAbove_pred_of_lt _ _ hlt).symm)
    obtain rfl := Fin.succAbove_right_injective
      (ha'.trans (Fin.succAbove_castPred_of_lt _ _ hlt).symm)
    refine ⟨succAbove_comp_succAbove_of_lt hlt, ?_⟩
    simp only [Fin.val_pred, Fin.coe_castPred, ← pow_add]
    rw [show b.1 + a.1 = (a.1 + (b.1 - 1)) + 1 by omega, pow_succ]; ring
  rcases lt_or_gt_of_ne (hr' ▸ Fin.succAbove_ne k r') with hlt | hlt
  · exact hstep hlt hr' hk'
  · have h := hstep hlt hk' hr'; exact ⟨h.1.symm, by linarith⟩
private lemma succAbove_succ_comp {d : ℕ} (y : Fin (d + 2) → ℝ) (j : Fin (d + 1)) :
    (y ∘ j.succ.succAbove) ∘ Fin.succ = (y ∘ Fin.succ) ∘ j.succAbove := by
  ext k; simp only [Function.comp_apply, Fin.succAbove]
  split_ifs with h1 h2 <;> simp_all [Fin.lt_def]; omega
private lemma prod_succ_succAbove {d : ℕ} (y : Fin (d + 2) → ℝ) (j : Fin (d + 1)) (g : ℝ → ℝ) :
    (∏ k : Fin d, g ((y ∘ j.succ.succAbove) k.succ)) = ∏ k ∈ Finset.univ.erase j, g (y k.succ) :=
  Finset.prod_bij (fun k _ ↦ j.succAbove k)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun _ hk ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
      ⟨i, Finset.mem_univ _, hi⟩) fun k _ ↦ congr_arg g (congr_fun (succAbove_succ_comp y j) k)
private lemma ratKernel_even_cancel_of_odd {m : ℕ}
    (hodd : ∀ w : Fin (2 * m + 1) → ℝ, (∀ i, w i ≠ 1) → (∀ i j, w i * w j ≠ 1) →
      ratKernel (2 * m + 1) w = ∑ s : Fin (2 * m + 1),
        (-1 : ℝ) ^ s.1 * (1 - w s)⁻¹ * ratKernel (2 * m) (w ∘ s.succAbove))
    {z : Fin (2 * m + 2) → ℝ} (hz1 : ∀ i, z i ≠ 1) (hz2 : ∀ i j, z i * z j ≠ 1) :
    ∑ s : Fin (2 * m + 2), (-1 : ℝ) ^ s.1 * (1 - z s)⁻¹ *
      ratKernel (2 * m + 1) (z ∘ s.succAbove) = 0 := by
  simp_rw [fun s : Fin (2 * m + 2) ↦
    hodd (z ∘ s.succAbove) (fun _ ↦ hz1 _) (fun _ _ ↦ hz2 _ _), Finset.mul_sum]
  let F (a b : Fin (2 * m + 2)) : ℝ :=
    if hlt : a < b then (-1 : ℝ) ^ a.1 * (-1 : ℝ) ^ (b.1 - 1) * (1 - z a)⁻¹ * (1 - z b)⁻¹ *
      ratKernel (2 * m) ((z ∘ a.succAbove) ∘ (b.pred (Fin.ne_zero_of_lt hlt)).succAbove)
    else if hgt : b < a then (-1 : ℝ) ^ a.1 * (-1 : ℝ) ^ b.1 * (1 - z a)⁻¹ * (1 - z b)⁻¹ *
      ratKernel (2 * m) ((z ∘ a.succAbove) ∘ (b.castPred (Fin.ne_last_of_lt hgt)).succAbove)
    else 0
  have hrow (s : Fin (2 * m + 2)) : (∑ t : Fin (2 * m + 1), (-1 : ℝ) ^ s.1 * (1 - z s)⁻¹ *
      ((-1 : ℝ) ^ t.1 * (1 - (z ∘ s.succAbove) t)⁻¹ *
        ratKernel (2 * m) ((z ∘ s.succAbove) ∘ t.succAbove))) = ∑ b, F s b := by
    rw [Fin.sum_univ_succAbove (F s) s, show F s s = 0 by simp [F], zero_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases lt_or_gt_of_ne (Fin.succAbove_ne s t).symm with hlt | hgt
    · have ht := Fin.succAbove_right_injective (Fin.succAbove_pred_of_lt s (s.succAbove t) hlt)
      simp only [F, hlt, ↓reduceDIte, Function.comp_apply, ht,
        show (s.succAbove t).1 - 1 = t.1 by simpa using congr_arg Fin.val ht]; ring
    · have ht := Fin.succAbove_right_injective
        (Fin.succAbove_castPred_of_lt s (s.succAbove t) hgt)
      simp only [F, not_lt.mpr hgt.le, ↓reduceDIte, hgt, Function.comp_apply, ht,
        show (s.succAbove t).1 = t.1 by simpa using congr_arg Fin.val ht]; ring
  have hskew {x y : Fin (2 * m + 2)} (hlt : x < y) : F x y + F y x = 0 := by
    have hcomp := congr_arg (z ∘ ·) (succAbove_comp_succAbove_of_lt hlt)
    have hpow : (-1 : ℝ) ^ y.1 = -(-1 : ℝ) ^ (y.1 - 1) := by
      nth_rw 1 [show y.1 = (y.1 - 1) + 1 by omega]; rw [pow_succ]; ring
    simp only [F, hlt, ↓reduceDIte, not_lt.mpr hlt.le,
      show (z ∘ x.succAbove) ∘ _ = (z ∘ y.succAbove) ∘ _ from hcomp, hpow]; ring
  have h2 : (∑ p : Fin (2 * m + 2) × Fin (2 * m + 2), F p.1 p.2) +
      (∑ p : Fin (2 * m + 2) × Fin (2 * m + 2), F p.1 p.2) = 0 := by
    conv_lhs => arg 2; rw [← (Equiv.prodComm _ _).sum_comp fun p ↦ F p.1 p.2]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ by
      rcases lt_trichotomy a b with h | rfl | h
      exacts [hskew h, by simp [F], add_comm (F a b) _ ▸ hskew h]
  rw [Finset.sum_congr rfl fun s _ ↦ hrow s]; rw [Fintype.sum_prod_type] at h2; linarith

private lemma ratKernel_odd_step_aux (n : ℕ) (hpow1 : (-1 : ℝ) ^ (n + 1) = 1)
    (hcancel : ∀ w : Fin (n + 1) → ℝ, (∀ i, w i ≠ 1) → (∀ i j, w i * w j ≠ 1) →
      ∑ s : Fin (n + 1), (-1 : ℝ) ^ s.1 * (1 - w s)⁻¹ * ratKernel n (w ∘ s.succAbove) = 0)
    {y : Fin (n + 2) → ℝ} (hy1 : ∀ i, y i ≠ 1) (hy2 : ∀ i j, y i * y j ≠ 1) :
    ratKernel (n + 2) y = ∑ s : Fin (n + 2),
      (-1 : ℝ) ^ s.1 * (1 - y s)⁻¹ * ratKernel (n + 1) (y ∘ s.succAbove) := by
  by_cases hy_inj : Function.Injective y
  · let z := y ∘ Fin.succ; let t := y 0
    have hz_inj := hy_inj.comp (Fin.succ_injective _)
    have hz1 : ∀ i, z i ≠ 1 := fun i ↦ hy1 i.succ
    have hz2 : ∀ i j, z i * z j ≠ 1 := fun i j ↦ hy2 i.succ j.succ
    let P₀ : ℝ[X] := (∏ j : Fin (n + 1), (1 - Polynomial.C (z j) * Polynomial.X)) *
      Polynomial.C (ratKernel (n + 1) z)
    let Pj (j : Fin (n + 1)) : ℝ[X] :=
      Polynomial.C ((-1 : ℝ) ^ (j.1 + 1) * (1 - z j)⁻¹ * ratKernel n (z ∘ j.succAbove)) *
        (1 - Polynomial.C (z j) * Polynomial.X) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.C (z k) - Polynomial.X)
    let P_RHS := P₀ + ∑ j : Fin (n + 1), Pj j
    have hdeg_R : P_RHS.natDegree < n + 2 := (Polynomial.natDegree_add_le _ _).trans_lt <| max_lt
      ((natDegree_prod_mul_C_le _ (fun _ ↦ by compute_degree!) _).trans_lt (by omega))
      ((Polynomial.natDegree_sum_le_of_forall_le Finset.univ (n := n + 1) Pj fun j _ ↦
        natDegree_C_mul_lin_mul_prod_le j _ _ (by compute_degree!) _
          fun _ ↦ by compute_degree!).trans_lt (by omega))
    have hP0_eval (a : ℝ) : P₀.eval a = (∏ j, (1 - z j * a)) * ratKernel (n + 1) z := by
      simp [P₀, Polynomial.eval_prod]
    have hPj_eval (j : Fin (n + 1)) (a : ℝ) : (Pj j).eval a = (-1 : ℝ) ^ (j.1 + 1) * (1 - z j)⁻¹ *
        ratKernel n (z ∘ j.succAbove) * (1 - z j * a) * ∏ k ∈ Finset.univ.erase j, (z k - a) := by
      simp [Pj, Polynomial.eval_prod]
    have hR_eval (a : ℝ) : P_RHS.eval a = P₀.eval a + ∑ j, (Pj j).eval a := by
      simp [P_RHS, Polynomial.eval_finsetSum]
    have heval : ∀ a ∈ insert (1 : ℝ) (Finset.univ.image z),
        ((∏ j : Fin (n + 1), (Polynomial.C (z j) - Polynomial.X)) *
          Polynomial.C (ratKernel (n + 1) z)).eval a = P_RHS.eval a := fun a ha ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X]
      rcases Finset.mem_insert.mp ha with rfl | haz
      · have hterm (j : Fin (n + 1)) : (Pj j).eval 1 = (∏ k : Fin (n + 1), (z k - 1)) *
            ((-1 : ℝ) ^ j.1 * (1 - z j)⁻¹ * ratKernel n (z ∘ j.succAbove)) := by
          rw [hPj_eval, mul_one, pow_succ]
          linear_combination (-1 : ℝ) ^ j.1 * (1 - z j)⁻¹ * ratKernel n (z ∘ j.succAbove) *
            Finset.mul_prod_erase Finset.univ (fun k ↦ z k - 1) (Finset.mem_univ j)
        rw [hR_eval, hP0_eval]; simp_rw [mul_one, hterm, ← Finset.mul_sum, hcancel z hz1 hz2,
          mul_zero, add_zero, prod_one_sub_eq_neg_one_pow z, hpow1, one_mul]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp haz
        have hsum_eq : ∑ j : Fin (n + 1), (Pj j).eval (z k) = (Pj k).eval (z k) :=
          Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hPj_eval, Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (sub_self _), mul_zero]) (by simp)
        have hP0_eq : P₀.eval (z k) = (-1 : ℝ) ^ k.1 * (1 - z k)⁻¹ * (1 - z k * z k) *
            (∏ j ∈ Finset.univ.erase k, (z j - z k)) * ratKernel n (z ∘ k.succAbove) := by
          rw [hP0_eval, ratKernel_pullOut z k, ← Finset.mul_prod_erase Finset.univ
            (fun j ↦ 1 - z j * z k) (Finset.mem_univ k),
            Finset.prod_congr rfl fun j _ ↦ show 1 - z j * z k = 1 - z k * z j by ring]
          linear_combination (-1 : ℝ) ^ k.1 * (1 - z k)⁻¹ * (1 - z k * z k) *
            ratKernel n (z ∘ k.succAbove) * (prod_one_sub_mul_div (Finset.univ.erase k) (z k) z
              fun j _ ↦ sub_ne_zero.mpr (hz2 k j).symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), zero_mul, hR_eval, hsum_eq,
          hPj_eval, hP0_eq, pow_succ]; ring
    obtain ⟨hDL, hD_ne⟩ := ratKernel_poly_eval_t y (hy1 0) (fun j ↦ hy2 0 j.succ)
      hz_inj hz1 hdeg_R heval
    have hDR : ((1 - t) * ∏ j : Fin (n + 1), (1 - t * z j)) * (∑ s : Fin (n + 2),
          (-1 : ℝ) ^ s.1 * (1 - y s)⁻¹ * ratKernel (n + 1) (y ∘ s.succAbove)) = P_RHS.eval t := by
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum, hR_eval t]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have h0_eq : ((1 - t) * ∏ j : Fin (n + 1), (1 - t * z j)) *
            ((1 - y 0)⁻¹ * ratKernel (n + 1) (y ∘ Fin.succ)) = P₀.eval t := by
        rw [hP0_eval t, Finset.prod_congr rfl fun _ _ ↦ show 1 - t * z _ = 1 - z _ * t by ring]
        linear_combination (∏ j : Fin (n + 1), (1 - z j * t)) * ratKernel (n + 1) z *
          mul_inv_cancel₀ (sub_ne_zero.mpr (hy1 0).symm)
      have hj_eq (j : Fin (n + 1)) : ((1 - t) * ∏ j : Fin (n + 1), (1 - t * z j)) *
            ((-1 : ℝ) ^ j.succ.1 * (1 - y j.succ)⁻¹ * ratKernel (n + 1) (y ∘ j.succ.succAbove)) =
          (Pj j).eval t := by
        have h0_sa : (y ∘ j.succ.succAbove) 0 = t := by simp [t, Fin.succAbove, Fin.lt_def]
        have hpull := mul_ratKernel_pullOut_zero (k := n) (y ∘ j.succ.succAbove)
          (h0_sa ▸ hy1 0) fun k ↦ by rw [h0_sa]; exact hy2 0 _
        rw [h0_sa, prod_succ_succAbove y j (fun a ↦ a - t),
          prod_succ_succAbove y j (fun a ↦ 1 - t * a), succAbove_succ_comp] at hpull
        have hpull' : ((1 - t) * ∏ k ∈ Finset.univ.erase j, (1 - z k * t)) *
            ratKernel (n + 1) (y ∘ j.succ.succAbove) =
            (∏ k ∈ Finset.univ.erase j, (z k - t)) * ratKernel n (z ∘ j.succAbove) := by
          dsimp only [z]; simpa only [Function.comp_apply, mul_comm t] using hpull
        rw [prod_one_sub_split z t j, hPj_eval j t, show (j.succ : ℕ) = j.1 + 1 from rfl,
          show y j.succ = z j from rfl]
        linear_combination (-1 : ℝ) ^ (j.1 + 1) * (1 - z j)⁻¹ * (1 - t * z j) * hpull'
      rw [h0_eq, Finset.sum_congr rfl fun j _ ↦ hj_eq j]
    exact mul_left_cancel₀ hD_ne (hDL.trans hDR.symm)
  · rw [ratKernel_eq_zero_of_not_inj hy_inj]
    exact (ratKernel_succAbove_eq_zero_of_not_inj y hy_inj (fun s ↦ (1 - y s)⁻¹)
      fun _ _ h ↦ by rw [h]).symm
private lemma ratKernel_even_step_aux (d : ℕ) (hpow_neg : (-1 : ℝ) ^ (d + 2) = -1)
    (hodd : ∀ w : Fin (d + 2) → ℝ, (∀ i, w i ≠ 1) → (∀ i j, w i * w j ≠ 1) →
      ratKernel (d + 2) w = ∑ s : Fin (d + 2),
        (-1 : ℝ) ^ s.1 * (1 - w s)⁻¹ * ratKernel (d + 1) (w ∘ s.succAbove))
    (hcancel : ∀ w : Fin (d + 1) → ℝ, (∀ i, w i ≠ 1) → (∀ i j, w i * w j ≠ 1) →
      ∑ s : Fin (d + 1), (-1 : ℝ) ^ s.1 * (1 - w s)⁻¹ * ratKernel d (w ∘ s.succAbove) = 0)
    {y : Fin (d + 3) → ℝ} (hy1 : ∀ i, y i ≠ 1) (hy2 : ∀ i j, y i * y j ≠ 1) :
    ratKernel (d + 3) y = ∑ r : Fin (d + 2), (-1 : ℝ) ^ r.1 * ratKernel 2 ![y 0, y r.succ] *
      ratKernel (d + 1) (y ∘ Fin.succ ∘ r.succAbove) := by
  let z := y ∘ Fin.succ; let t := y 0
  by_cases hz_inj : Function.Injective z
  · have hz1 : ∀ i, z i ≠ 1 := fun i ↦ hy1 i.succ
    have hz2 : ∀ i j, z i * z j ≠ 1 := fun i j ↦ hy2 i.succ j.succ
    let Pr (r : Fin (d + 2)) : ℝ[X] :=
      Polynomial.C ((-1 : ℝ) ^ r.1 * (1 - z r)⁻¹ * ratKernel (d + 1) (z ∘ r.succAbove)) *
        (Polynomial.C (z r) - Polynomial.X) *
        ∏ j ∈ Finset.univ.erase r, (1 - Polynomial.C (z j) * Polynomial.X)
    let P_RHS := ∑ r : Fin (d + 2), Pr r
    have hdeg_R : P_RHS.natDegree < d + 3 :=
      (Polynomial.natDegree_sum_le_of_forall_le Finset.univ (n := d + 2) Pr fun r _ ↦
        natDegree_C_mul_lin_mul_prod_le r _ _ (by compute_degree!) _
          fun _ ↦ by compute_degree!).trans_lt (by omega)
    have hPr_eval (r : Fin (d + 2)) (a : ℝ) : (Pr r).eval a = (-1 : ℝ) ^ r.1 * (1 - z r)⁻¹ *
        ratKernel (d + 1) (z ∘ r.succAbove) * (z r - a) *
          ∏ j ∈ Finset.univ.erase r, (1 - z j * a) := by simp [Pr, Polynomial.eval_prod]
    have hR_eval (a : ℝ) : P_RHS.eval a = ∑ r, (Pr r).eval a := by
      simp [P_RHS, Polynomial.eval_finsetSum]
    have heval : ∀ a ∈ insert (1 : ℝ) (Finset.univ.image z),
        ((∏ j : Fin (d + 2), (Polynomial.C (z j) - Polynomial.X)) *
          Polynomial.C (ratKernel (d + 2) z)).eval a = P_RHS.eval a := fun a ha ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X]
      rcases Finset.mem_insert.mp ha with rfl | haz
      · have hterm (r : Fin (d + 2)) : (Pr r).eval 1 = (∏ j : Fin (d + 2), (z j - 1)) *
            ((-1 : ℝ) ^ r.1 * (1 - z r)⁻¹ * ratKernel (d + 1) (z ∘ r.succAbove)) := by
          have hodd_neg := prod_one_sub_eq_neg_one_pow z; rw [hpow_neg] at hodd_neg
          rw [hPr_eval]; simp_rw [mul_one]
          have hgoal : (z r - 1) * ∏ j ∈ Finset.univ.erase r, (1 - z j) =
              ∏ j : Fin (d + 2), (z j - 1) := by
            nlinarith [hodd_neg,
              Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - z j) (Finset.mem_univ r)]
          linear_combination ((-1 : ℝ) ^ r.1 * (1 - z r)⁻¹ *
            ratKernel (d + 1) (z ∘ r.succAbove)) * hgoal
        rw [hR_eval]; simp_rw [hterm, ← Finset.mul_sum, ← hodd z hz1 hz2]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp haz
        have hsum_k : ∑ r : Fin (d + 2), (Pr r).eval (z k) =
            ∑ r' : Fin (d + 1), (Pr (k.succAbove r')).eval (z k) := by
          rw [Fin.sum_univ_succAbove (fun r ↦ (Pr r).eval (z k)) k,
            show (Pr k).eval (z k) = 0 by rw [hPr_eval]; simp, zero_add]
        have hterm (r' : Fin (d + 1)) : (Pr (k.succAbove r')).eval (z k) = -(-1 : ℝ) ^ k.1 *
            (1 - z k)⁻¹ * (1 - z k * z k) * (∏ j ∈ Finset.univ.erase k, (z j - z k)) *
            ((-1 : ℝ) ^ r'.1 * (1 - (z ∘ k.succAbove) r')⁻¹ *
              ratKernel d ((z ∘ k.succAbove) ∘ r'.succAbove)) := by
          let r := k.succAbove r'; have hrk : r ≠ k := Fin.succAbove_ne k r'
          obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hrk.symm
          obtain ⟨hsa, hpow⟩ := succAbove_pair_of_ne hk' rfl
          have h1 : (z r - z k) * ((∏ j ∈ Finset.univ.erase r, (1 - z j * z k)) *
              (∏ j ∈ Finset.univ.erase k',
                ((z ∘ r.succAbove) j - z k) / (1 - z k * (z ∘ r.succAbove) j))) =
              (1 - z k * z k) * ∏ j ∈ Finset.univ.erase k, (z j - z k) := by
            dsimp only [Function.comp_apply]
            rw [← Finset.mul_prod_erase _ (fun j ↦ 1 - z j * z k)
              (Finset.mem_erase.mpr ⟨hrk.symm, Finset.mem_univ k⟩),
              prod_erase_succAbove hk' (fun j ↦ (z j - z k) / (1 - z k * z j)),
              Finset.prod_congr rfl fun _ _ ↦ show 1 - z _ * z k = 1 - z k * z _ by ring,
              mul_assoc (1 - z k * z k),
              prod_one_sub_mul_div _ (z k) z fun j _ ↦ sub_ne_zero.mpr (hz2 k j).symm,
              mul_left_comm, Finset.erase_right_comm,
              Finset.mul_prod_erase (Finset.univ.erase k) (fun j ↦ z j - z k)
                (Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ r⟩)]
          change (Pr r).eval (z k) = _
          rw [hPr_eval, ratKernel_pullOut (z ∘ r.succAbove) k',
            show (z ∘ r.succAbove) k' = z k by simp [hk'],
            show (z ∘ r.succAbove) ∘ k'.succAbove = (z ∘ k.succAbove) ∘ r'.succAbove from
              congr_arg (z ∘ ·) hsa]
          calc _ = ((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ k'.1) * (1 - z k)⁻¹ * ((z r - z k) *
                ((∏ j ∈ Finset.univ.erase r, (1 - z j * z k)) * ∏ j ∈ Finset.univ.erase k',
                  ((z ∘ r.succAbove) j - z k) / (1 - z k * (z ∘ r.succAbove) j))) *
                (1 - z r)⁻¹ * ratKernel d ((z ∘ k.succAbove) ∘ r'.succAbove) := by ring
            _ = _ := by rw [hpow, h1]; dsimp only [r, Function.comp_apply]; ring
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), zero_mul, hR_eval, hsum_k]
        simp_rw [hterm, ← Finset.mul_sum,
          hcancel (z ∘ k.succAbove) (fun i ↦ hz1 _) (fun i j ↦ hz2 _ _), mul_zero]
    obtain ⟨hDL, hD_ne⟩ := ratKernel_poly_eval_t y (hy1 0) (fun j ↦ hy2 0 j.succ)
      hz_inj hz1 hdeg_R heval
    have hDR : ((1 - t) * ∏ j : Fin (d + 2), (1 - t * z j)) * (∑ r : Fin (d + 2),
          (-1 : ℝ) ^ r.1 * ratKernel 2 ![y 0, y r.succ] *
          ratKernel (d + 1) (y ∘ Fin.succ ∘ r.succAbove)) = P_RHS.eval t := by
      rw [Finset.mul_sum, hR_eval t]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hid : (1 - t) * (1 - t)⁻¹ * ((1 - t * z r) * ((z r - t) / (1 - t * z r))) =
          z r - t := by
        rw [mul_inv_cancel₀ (sub_ne_zero.mpr (hy1 0).symm), one_mul,
          mul_div_cancel₀ _ (sub_ne_zero.mpr (hy2 0 r.succ).symm : 1 - t * z r ≠ 0)]
      rw [ratKernel_two, prod_one_sub_split z t r, hPr_eval r t,
        show y ∘ Fin.succ ∘ r.succAbove = z ∘ r.succAbove from rfl]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show y 0 = t from rfl,
        show y r.succ = z r from rfl]
      linear_combination (-1 : ℝ) ^ r.1 * (1 - z r)⁻¹ * ratKernel (d + 1) (z ∘ r.succAbove) *
        (∏ j ∈ Finset.univ.erase r, (1 - z j * t)) * hid
    exact mul_left_cancel₀ hD_ne (hDL.trans hDR.symm)
  · have hy_not : ¬ Function.Injective y := fun hinj ↦ hz_inj (hinj.comp (Fin.succ_injective _))
    rw [ratKernel_eq_zero_of_not_inj hy_not]
    exact (ratKernel_succAbove_eq_zero_of_not_inj z hz_inj (fun r ↦ ratKernel 2 ![y 0, z r])
      fun _ _ h ↦ by rw [h]).symm

private lemma ratKernel_recurrences (n : ℕ) :
    (∀ {m : ℕ}, n = 2 * m + 1 → ∀ y : Fin (2 * m + 1) → ℝ, (∀ i, y i ≠ 1) →
      (∀ i j, y i * y j ≠ 1) → ratKernel (2 * m + 1) y = ∑ s : Fin (2 * m + 1),
        (-1 : ℝ) ^ s.1 * (1 - y s)⁻¹ * ratKernel (2 * m) (y ∘ s.succAbove)) ∧
    (∀ {m : ℕ}, n = 2 * m + 2 → ∀ y : Fin (2 * m + 2) → ℝ, (∀ i, y i ≠ 1) →
      (∀ i j, y i * y j ≠ 1) → ratKernel (2 * m + 2) y = ∑ r : Fin (2 * m + 1),
        (-1 : ℝ) ^ r.1 * ratKernel 2 ![y 0, y r.succ] *
          ratKernel (2 * m) (y ∘ Fin.succ ∘ r.succAbove)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine ⟨?_, ?_⟩
    · rintro m rfl y hy1 hy2; cases m with
      | zero => simp [ratKernel, kernelProd]
      | succ m' =>
        exact ratKernel_odd_step_aux (2 * m' + 1) (by simp [pow_add, pow_mul])
          (fun w hw1 hw2 ↦ ratKernel_even_cancel_of_odd
            ((ih (2 * m' + 1) (by omega)).1 rfl) hw1 hw2) hy1 hy2
    · rintro m rfl y hy1 hy2; cases m with
      | zero => simp [ratKernel_zero, show ![y 0, y 1] = y by ext i; fin_cases i <;> rfl]
      | succ m' =>
        exact ratKernel_even_step_aux (2 * m' + 1) (by simp [pow_add, pow_mul])
          ((ih (2 * (m' + 1) + 1) (by omega)).1 rfl) (fun w hw1 hw2 ↦
            ratKernel_even_cancel_of_odd ((ih (2 * m' + 1) (by omega)).1 rfl) hw1 hw2) hy1 hy2

private noncomputable def minorSum (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑' e : Fin n ↪o ℕ, (Matrix.genVandermonde x e).det
private lemma minorSum_zero (x : Fin 0 → ℝ) : minorSum 0 x = 1 := by
  let E : Unit ≃ (Fin 0 ↪o ℕ) :=
    ⟨fun _ ↦ OrderEmbedding.ofStrictMono Fin.elim0 fun i _ _ ↦ i.elim0, fun _ ↦ (),
      fun _ ↦ rfl, fun _ ↦ RelEmbedding.ext fun i ↦ i.elim0⟩
  rw [minorSum, ← Equiv.tsum_eq E, tsum_fintype (L := .unconditional _)]; simp [Matrix.det_fin_zero]
private lemma minorSum_two {x : Fin 2 → ℝ} (hx : ∀ i, |x i| < 1) :
    minorSum 2 x = ((x 1 - x 0) / (1 - x 0 * x 1)) * ((1 - x 0)⁻¹ * (1 - x 1)⁻¹) := by
  let E : ℕ × ℕ ≃ (Fin 2 ↪o ℕ) :=
    ⟨fun ⟨a, b⟩ ↦ OrderEmbedding.ofStrictMono ![a, a + 1 + b] fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all; omega,
      fun e ↦ (e 0, e 1 - e 0 - 1),
      fun ⟨a, b⟩ ↦ Prod.ext rfl (by change a + 1 + b - a - 1 = b; omega),
      fun e ↦ by
        ext i; fin_cases i
        · rfl
        · have := e.strictMono (by decide : (0 : Fin 2) < 1)
          change e 0 + 1 + (e 1 - e 0 - 1) = e 1; omega⟩
  have h01 : |x 0 * x 1| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), hx 0, hx 1]
  have hf : Summable (fun a : ℕ ↦ ‖(x 0 * x 1) ^ a‖) := (summable_geometric_of_abs_lt_one h01).norm
  have hg (i : Fin 2) : Summable (fun b : ℕ ↦ ‖x i * x i ^ b‖) :=
    ((summable_geometric_of_abs_lt_one (hx i)).mul_left (x i)).norm
  rw [minorSum, ← Equiv.tsum_eq E]
  simp_rw [show ∀ ab : ℕ × ℕ, (Matrix.genVandermonde x (E ab)).det =
      (x 0 * x 1) ^ ab.1 * (x 1 * x 1 ^ ab.2) - (x 0 * x 1) ^ ab.1 * (x 0 * x 0 ^ ab.2) from
    fun ab ↦ by rw [Matrix.det_fin_two]; simp only [Matrix.genVandermonde_apply,
      show E ab 0 = ab.1 from rfl, show E ab 1 = ab.1 + 1 + ab.2 from rfl,
      show ab.1 + 1 + ab.2 = ab.1 + (ab.2 + 1) by omega, pow_add, pow_succ', mul_pow]; ring]
  rw [(summable_mul_of_summable_norm hf (hg 1)).tsum_sub (summable_mul_of_summable_norm hf (hg 0)),
    ← tsum_mul_tsum_of_summable_norm hf (hg 1), ← tsum_mul_tsum_of_summable_norm hf (hg 0)]
  simp_rw [tsum_mul_left, tsum_geometric_of_abs_lt_one h01,
    tsum_geometric_of_abs_lt_one (hx 1), tsum_geometric_of_abs_lt_one (hx 0)]
  have hne (i : Fin 2) : 1 - x i ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_abs_self _) (hx i)).ne'
  field_simp [hne 0, hne 1]; ring
private lemma hasSum_invSign_prod_mul {k : ℕ} {x : Fin k → ℝ} (hx : ∀ i, |x i| < 1)
    {α : Type*} {f : α → ℝ} {S : ℝ} (hf : HasSum f S) (hfn : Summable (fun a ↦ ‖f a‖)) :
    HasSum (fun ap : α × (Fin k → ℕ) ↦ f ap.1 * (invSign ap.2 * ∏ i, x i ^ ap.2 i))
      (S * minorSum k x) := by
  have hg := summable_norm_invSign_mul_prod x hx
  rw [minorSum, ← hf.tsum_eq, ← (hasSum_genVandermonde_invSign hx).tsum_eq,
    tsum_mul_tsum_of_summable_norm hfn hg]
  exact (summable_mul_of_summable_norm hfn hg).hasSum
private lemma minorSum_odd_rec {m : ℕ} {y : Fin (2 * m + 1) → ℝ} (hy : ∀ i, |y i| < 1) :
    minorSum (2 * m + 1) y = ∑ s : Fin (2 * m + 1),
      (-1 : ℝ) ^ s.1 * (1 - y s)⁻¹ * minorSum (2 * m) (y ∘ s.succAbove) := by
  have hterm (s : Fin (2 * m + 1)) : HasSum (fun p : Fin (2 * m + 1) → ℕ ↦
      (-1 : ℝ) ^ s.1 * invSign (p ∘ s.succAbove) * ∏ i, y i ^ p i)
      ((-1 : ℝ) ^ s.1 * (1 - y s)⁻¹ * minorSum (2 * m) (y ∘ s.succAbove)) := by
    have hf : Summable (fun k : ℕ ↦ ‖y s ^ k‖) := (summable_geometric_of_abs_lt_one (hy s)).norm
    rw [mul_assoc ((-1 : ℝ) ^ s.1)]
    refine ((((Fin.insertNthEquiv (fun _ ↦ ℕ) s).symm.hasSum_iff).mpr
      (hasSum_invSign_prod_mul (x := y ∘ s.succAbove) (fun _ ↦ hy _)
        (hasSum_geometric_of_abs_lt_one (hy s)) hf)).const_smul ((-1 : ℝ) ^ s.1)).congr_fun
      fun p ↦ by
        simp only [Function.comp_apply, Fin.insertNthEquiv_symm_apply,
          show s.removeNth p = p ∘ s.succAbove from funext (Fin.removeNth_apply s p), smul_eq_mul]
        rw [Fin.prod_univ_succAbove (fun i ↦ y i ^ p i) s]; ring
  exact (hasSum_genVandermonde_invSign hy).unique ((hasSum_sum (s := Finset.univ)
    fun s _ ↦ hterm s).congr_fun fun p ↦ by rw [← Finset.sum_mul, invSign_odd_sum m p])
private def pairSplitEquiv (m : ℕ) (r : Fin (2 * m + 1)) :
    (Fin 2 → ℕ) × (Fin (2 * m) → ℕ) ≃ (Fin (2 * m + 2) → ℕ) where
  toFun uq := Fin.cons (uq.1 0) (Fin.insertNth r (uq.1 1) uq.2)
  invFun p := (![p 0, p r.succ], p ∘ Fin.succ ∘ r.succAbove)
  left_inv uq := by
    rcases uq with ⟨u, q⟩
    ext i
    · fin_cases i <;> simp
    · simp [Function.comp_def]
  right_inv p := by
    ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i; simp only [Fin.cons_succ]
    rcases eq_or_ne j r with rfl | hne <;> [simp; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne]
    simp
private lemma minorSum_even_rec {m : ℕ} {y : Fin (2 * m + 2) → ℝ} (hy : ∀ i, |y i| < 1) :
    minorSum (2 * m + 2) y = ∑ r : Fin (2 * m + 1), (-1 : ℝ) ^ r.1 *
      minorSum 2 ![y 0, y r.succ] * minorSum (2 * m) (y ∘ Fin.succ ∘ r.succAbove) := by
  have hterm (r : Fin (2 * m + 1)) : HasSum (fun p : Fin (2 * m + 2) → ℕ ↦
      (-1 : ℝ) ^ r.1 * sgnNat (p 0) (p r.succ) * invSign (p ∘ Fin.succ ∘ r.succAbove) *
        ∏ i, y i ^ p i) ((-1 : ℝ) ^ r.1 * minorSum 2 ![y 0, y r.succ] *
      minorSum (2 * m) (y ∘ Fin.succ ∘ r.succAbove)) := by
    let y₂ : Fin 2 → ℝ := ![y 0, y r.succ]; let y' : Fin (2 * m) → ℝ := y ∘ Fin.succ ∘ r.succAbove
    have hy₂ : ∀ a, |y₂ a| < 1 := fun a ↦ by fin_cases a <;> exact hy _
    rw [mul_assoc ((-1 : ℝ) ^ r.1)]
    refine ((((pairSplitEquiv m r).symm.hasSum_iff).mpr (hasSum_invSign_prod_mul (x := y')
      (fun _ ↦ hy _) (hasSum_genVandermonde_invSign hy₂)
      (summable_norm_invSign_mul_prod y₂ hy₂))).const_smul ((-1 : ℝ) ^ r.1)).congr_fun fun p ↦ by
      simp only [Function.comp_apply, pairSplitEquiv, Equiv.coe_fn_symm_mk, invSign_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two, y₂, y', smul_eq_mul]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succAbove (fun j ↦ y j.succ ^ p j.succ) r]; ring
  exact (hasSum_genVandermonde_invSign hy).unique ((hasSum_sum (s := Finset.univ)
    fun r _ ↦ hterm r).congr_fun fun p ↦ by rw [← Finset.sum_mul, invSign_even_sum m p])

/-- Littlewood–Zhao signed generalized Vandermonde series identity:
`∑' e : Fin n ↪o ℕ, (Matrix.genVandermonde x e).det =`
`(∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) / (1 - x i * x j)) * ∏ i, (1 - x i)⁻¹`
for any `x : Fin n → ℝ` with `∀ i, |x i| < 1`. -/
theorem tsum_genVandermonde_det {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, |x i| < 1) :
    (∑' e : Fin n ↪o ℕ, (Matrix.genVandermonde x e).det) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / (1 - x i * x j)) *
        ∏ i : Fin n, (1 - x i)⁻¹ := by
  change minorSum n x = ratKernel n x
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hx1 : ∀ i, x i ≠ 1 := fun i ↦ (lt_of_le_of_lt (le_abs_self _) (hx i)).ne
    have hx2 : ∀ i j, x i * x j ≠ 1 := fun i j ↦ (lt_of_le_of_lt (le_abs_self _)
      (by rw [abs_mul]; nlinarith [abs_nonneg (x i), abs_nonneg (x j), hx i, hx j])).ne
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · cases m with
      | zero => obtain rfl : n = 0 := hm; exact (minorSum_zero x).trans (ratKernel_zero x).symm
      | succ m' =>
        obtain rfl : n = 2 * m' + 2 := by omega
        rw [minorSum_even_rec hx, (ratKernel_recurrences (2 * m' + 2)).2 rfl x hx1 hx2]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [minorSum_two (fun i ↦ by fin_cases i <;> exact hx _), ratKernel_two,
          ih (2 * m') (by omega) (x := x ∘ Fin.succ ∘ r.succAbove) (fun i ↦ hx _)]
    · subst hm; rw [minorSum_odd_rec hx, (ratKernel_recurrences (2 * m + 1)).1 rfl x hx1 hx2]
      exact Finset.sum_congr rfl fun s _ ↦ congr_arg _ (ih (2 * m) (by omega) (fun i ↦ hx _))

private lemma sq_prod_Ioi_eq_prod_ne {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hg : ∀ i j, g i j = g j i) : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j) ^ 2 =
      ∏ p : Fin n × Fin n, if p.1 = p.2 then 1 else g p.1 p.2 := by
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j) =
      ∏ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 1 := by
    rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter, show Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i by
      ext j; simp]
  have h2 : (∏ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 1) =
      ∏ p : Fin n × Fin n, if p.2 < p.1 then g p.1 p.2 else 1 := by
    rw [← Equiv.prod_comp (Equiv.prodComm (Fin n) (Fin n))]
    exact Finset.prod_congr rfl fun ⟨a, b⟩ _ ↦ by simp [hg b a]
  rw [sq, h1]; nth_rw 2 [h2]; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  rcases lt_trichotomy a b with h | rfl | h <;>
    [simp [h, h.ne, h.not_gt]; simp; simp [h, h.ne', h.not_gt]]

/-- Nonnegative-eigenvalue absolute minor series identity for `0 ≤ lam i < 1`:
`∑' e : Fin n ↪o ℕ, |(Matrix.genVandermonde lam e).det| =`
`shapeFactorDistinct lam * ∏ i : Fin n, (1 - lam i)⁻¹`. -/
theorem tsum_abs_genVandermonde_det_of_nonneg {n : ℕ} {lam : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) :
    (∑' e : Fin n ↪o ℕ, |(Matrix.genVandermonde lam e).det|) =
      shapeFactorDistinct lam * ∏ i : Fin n, (1 - lam i)⁻¹ := by
  let σ := Tuple.sort lam; let lam' := lam ∘ σ
  have hmono : Monotone lam' := Tuple.monotone_sort lam
  have h0' : ∀ i, 0 ≤ lam' i := fun i ↦ h0 (σ i); have h1' : ∀ i, lam' i < 1 := fun i ↦ h1 (σ i)
  have hdet_eq (e : Fin n ↪o ℕ) :
      |(Matrix.genVandermonde lam e).det| = (Matrix.genVandermonde lam' e).det := by
    have hsub : Matrix.genVandermonde lam' e = (Matrix.genVandermonde lam e).submatrix σ id :=
      Matrix.ext fun i j ↦ by simp [Matrix.genVandermonde_apply, lam']
    rw [← abs_of_nonneg (Matrix.det_genVandermonde_nonneg h0' hmono e.monotone), hsub,
      Matrix.det_permute, abs_mul, abs_units_intCast_real, one_mul]
  simp_rw [hdet_eq]; rw [tsum_genVandermonde_det fun i ↦ (abs_of_nonneg (h0' i)).symm ▸ h1' i]
  have hprod_nn : 0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam' j - lam' i) / (1 - lam' i * lam' j) :=
    Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦ div_nonneg
      (sub_nonneg.mpr (hmono (Finset.mem_Ioi.mp hj).le))
      (sub_nonneg.mpr (by nlinarith [h0' i, h0' j, h1' i, h1' j]))
  have hshape_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (lam' j - lam' i) / (1 - lam' i * lam' j)) = shapeFactorDistinct lam := by
    rw [← abs_of_nonneg hprod_nn, shapeFactorDistinct_def]; simp only [Finset.abs_prod]
    let f (x : Fin n → ℝ) (i j : Fin n) : ℝ := |(x j - x i) / (1 - x i * x j)|
    have hf_symm (x : Fin n → ℝ) (i j : Fin n) : f x i j = f x j i := by
      simp only [f, abs_div, abs_sub_comm (x j) (x i), mul_comm (x i) (x j)]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [sq_prod_Ioi_eq_prod_ne (f lam') (hf_symm lam'),
      sq_prod_Ioi_eq_prod_ne (f lam) (hf_symm lam)]
    conv_rhs => rw [← Equiv.prod_comp (Equiv.prodCongr σ σ)]
    exact Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ by simp [f, lam', σ.injective.eq_iff]
  rw [hshape_eq, show (∏ i : Fin n, (1 - lam' i)⁻¹) = ∏ i : Fin n, (1 - lam i)⁻¹ from
    Equiv.prod_comp σ (fun i ↦ (1 - lam i)⁻¹)]

end GenVandermondeSeries

/-! ### 3. Theorem 2: Distinct-Eigenvalue Infinite-Time Volume and Factors -/

section DistinctEigenvalues

private lemma genMinorMatrix_diagonal_det {n : ℕ} (lam beta : Fin n → ℝ) (e : Fin n ↪o ℕ) :
    (genMinorMatrix (Matrix.diagonal lam) beta e).det =
      (∏ i : Fin n, beta i) * (Matrix.genVandermonde lam e).det := by
  have hmat : genMinorMatrix (Matrix.diagonal lam) beta e =
      Matrix.diagonal beta * Matrix.genVandermonde lam e := Matrix.ext fun i j ↦ by
    simp [genMinorMatrix_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal,
      Matrix.diagonal_mul, Matrix.genVandermonde_apply, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
private lemma norm_le_sum_abs_fin {n : ℕ} (v : Fin n → ℝ) : ‖v‖ ≤ ∑ i : Fin n, |v i| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦ by
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun j ↦ |v j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
private lemma isUnit_inv_of_isUnit {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P) :
    IsUnit P⁻¹ :=
  have h := (Matrix.isUnit_iff_isUnit_det P).mp hP
  ⟨⟨P⁻¹, P, Matrix.nonsing_inv_mul P h, Matrix.mul_nonsing_inv P h⟩, rfl⟩
private lemma intertwine_of_inv_mul_diag {n : ℕ} {P A D : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P) (hdiag : P⁻¹ * A * P = D) (k : ℕ) : P * D ^ k = A ^ k * P :=
  SemiconjBy.pow_right (by rw [SemiconjBy, ← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]) k
private lemma pow_mulVec_of_diag {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hP : IsUnit P) (hdiag : P⁻¹ * A * P = Matrix.diagonal lam) (k : ℕ) (b : Fin n → ℝ) :
    (A ^ k) *ᵥ b = P *ᵥ ((Matrix.diagonal lam ^ k) *ᵥ (P⁻¹ *ᵥ b)) := by
  simp only [Matrix.mulVec_mulVec]; rw [← Matrix.mul_assoc, intertwine_of_inv_mul_diag hP hdiag k,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP),
    Matrix.mul_one]
private lemma leftEig_inv_diag {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hQ : IsUnit Q) (hQA : Q * A = Matrix.diagonal lam * Q) :
    (Q⁻¹)⁻¹ * A * Q⁻¹ = Matrix.diagonal lam := by
  have h := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [Matrix.nonsing_inv_nonsing_inv Q h, hQA, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q h,
    Matrix.mul_one]

/-- Norm summability of `(Matrix.diagonal lam ^ k) *ᵥ beta` when `∀ i, |lam i| < 1`. -/
theorem summable_norm_pow_mulVec_diagonal {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, |lam i| < 1)
    (beta : Fin n → ℝ) : Summable (fun k : ℕ ↦ ‖(Matrix.diagonal lam ^ k) *ᵥ beta‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (norm_le_sum_abs_fin _).trans_eq <|
      Finset.sum_congr rfl fun i _ ↦ by
        simp [Matrix.diagonal_pow, Matrix.mulVec_diagonal, abs_mul, abs_pow, mul_comm]) <|
    summable_sum (f := fun i k ↦ |beta i| * |lam i| ^ k) fun i _ ↦
      (summable_geometric_of_lt_one (abs_nonneg _) (hlam i)).mul_left _

/-- Absolute summability of diagonal minor determinants when `∀ i, |lam i| < 1`. -/
theorem summable_abs_genMinorMatrix_diagonal {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, |lam i| < 1)
    (beta : Fin n → ℝ) :
    Summable (fun e : Fin n ↪o ℕ ↦ |(genMinorMatrix (Matrix.diagonal lam) beta e).det|) := by
  simp_rw [genMinorMatrix_diagonal_det, abs_mul]
  exact (summable_abs_genVandermonde hlam).mul_left |∏ i : Fin n, beta i|

/-- Diagonal form of Theorem 2 (`t30`, Eq. `eq:as17`): `[0, 1]`-zonotope volume for
`Matrix.diagonal lam` with `0 ≤ lam i < 1`. -/
theorem volume_zonotopeInf_diagonal {n : ℕ} {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i < 1) (beta : Fin n → ℝ) :
    volume (zonotopeInf (Matrix.diagonal lam) beta) = ENNReal.ofReal
      (shapeFactorDistinct lam * ∏ i : Fin n, circumscribedSideDistinct beta lam i) := by
  rw [volume_zonotopeInf_eq_tsum (summable_abs_genMinorMatrix_diagonal
    (fun i ↦ (abs_of_nonneg (h0 i)).symm ▸ h1 i) beta)]
  simp_rw [genMinorMatrix_diagonal_det, abs_mul, tsum_mul_left]
  rw [tsum_abs_genVandermonde_det_of_nonneg h0 h1, Finset.abs_prod]
  congr 1; simp_rw [circumscribedSideDistinct_def, div_eq_mul_inv, Finset.prod_mul_distrib]; ring

/-- Real-valued diagonal form of Theorem 2 (`t30`, Eq. `eq:as17`). -/
theorem toReal_volume_zonotopeInf_diagonal {n : ℕ} {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i < 1) (beta : Fin n → ℝ) :
    (volume (zonotopeInf (Matrix.diagonal lam) beta)).toReal =
      shapeFactorDistinct lam * ∏ i : Fin n, circumscribedSideDistinct beta lam i := by
  rw [volume_zonotopeInf_diagonal h0 h1 beta, ENNReal.toReal_ofReal]
  simp_rw [circumscribedSideDistinct_def, shapeFactorDistinct_def]
  exact mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (sub_nonneg.mpr (h1 i).le))

/-- Diagonal `[-1, 1]`-zonotope volume scaling by `2 ^ n` relative to Eq. `eq:as17`. -/
theorem volume_symmZonotopeInf_diagonal {n : ℕ} {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i < 1) (beta : Fin n → ℝ) :
    volume (symmZonotopeInf (Matrix.diagonal lam) beta) = ENNReal.ofReal ((2 : ℝ) ^ n *
      (shapeFactorDistinct lam * ∏ i : Fin n, circumscribedSideDistinct beta lam i)) := by
  rw [volume_symmZonotopeInf_eq (summable_norm_pow_mulVec_diagonal
      (fun i ↦ (abs_of_nonneg (h0 i)).symm ▸ h1 i) beta),
    volume_zonotopeInf_diagonal h0 h1 beta, ← ENNReal.ofReal_mul (by positivity)]

/-- Norm summability of `(A ^ k) *ᵥ b` when `P⁻¹ * A * P = Matrix.diagonal lam` and
`∀ i, |lam i| < 1`. -/
theorem summable_norm_pow_mulVec_of_diagonal {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hP : IsUnit P) (hdiag : P⁻¹ * A * P = Matrix.diagonal lam)
    (hlam : ∀ i, |lam i| < 1) (b : Fin n → ℝ) : Summable (fun k : ℕ ↦ ‖(A ^ k) *ᵥ b‖) :=
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ⟨P.mulVecLin, LinearMap.continuous_of_finiteDimensional _⟩
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ (pow_mulVec_of_diag hP hdiag k b).symm ▸ L.le_opNorm _)
    ((summable_norm_pow_mulVec_diagonal hlam (P⁻¹ *ᵥ b)).mul_left ‖L‖)

/-- Absolute summability of minor determinants of `(A, b)` when `P⁻¹ * A * P = Matrix.diagonal lam`
and `∀ i, |lam i| < 1`. -/
theorem summable_abs_genMinorMatrix_of_diagonal {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hP : IsUnit P) (hdiag : P⁻¹ * A * P = Matrix.diagonal lam)
    (hlam : ∀ i, |lam i| < 1) (b : Fin n → ℝ) :
    Summable (fun e : Fin n ↪o ℕ ↦ |(genMinorMatrix A b e).det|) := by
  have heq (e : Fin n ↪o ℕ) :
      genMinorMatrix A b e = P * genMinorMatrix (Matrix.diagonal lam) (P⁻¹ *ᵥ b) e := by
    ext i j; rw [genMinorMatrix_apply, pow_mulVec_of_diag hP hdiag (e j) b]
    simp [genMinorMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp_rw [heq, Matrix.det_mul, abs_mul]
  exact (summable_abs_genMinorMatrix_diagonal hlam (P⁻¹ *ᵥ b)).mul_left |P.det|

/-- **Theorem 2 (`t30`, Eq. `eq:as17`, `paper04.tex:251-256`)** in similarity-matrix form for
`P⁻¹ * A * P = Matrix.diagonal lam` (`IsUnit P`, `0 ≤ lam i < 1`). -/
theorem volume_zonotopeInf_distinct {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hP : IsUnit P) (hdiag : P⁻¹ * A * P = Matrix.diagonal lam) (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i < 1) (b : Fin n → ℝ) :
    volume (zonotopeInf A b) = ENNReal.ofReal (|P.det| *
      (shapeFactorDistinct lam * ∏ i : Fin n, circumscribedSideDistinct (P⁻¹ *ᵥ b) lam i)) := by
  have him := image_mulVecLin_zonotopeInf hP (by simpa using intertwine_of_inv_mul_diag hP hdiag 1)
    (P⁻¹ *ᵥ b)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP),
    Matrix.one_mulVec] at him
  rw [← him, volume_image_mulVecLin, volume_zonotopeInf_diagonal h0 h1 (P⁻¹ *ᵥ b),
    ← ENNReal.ofReal_mul (abs_nonneg _)]

/-- Real-valued Theorem 2 (`t30`, Eq. `eq:as17`) in similarity-matrix form. -/
theorem toReal_volume_zonotopeInf_distinct {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hP : IsUnit P) (hdiag : P⁻¹ * A * P = Matrix.diagonal lam)
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (b : Fin n → ℝ) :
    (volume (zonotopeInf A b)).toReal = |P.det| *
      (shapeFactorDistinct lam * ∏ i : Fin n, circumscribedSideDistinct (P⁻¹ *ᵥ b) lam i) := by
  rw [volume_zonotopeInf_distinct hP hdiag h0 h1 b, ENNReal.toReal_ofReal]
  simp_rw [circumscribedSideDistinct_def, shapeFactorDistinct_def]
  exact mul_nonneg (abs_nonneg _) <| mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (sub_nonneg.mpr (h1 i).le))

/-- Infinite-time `[-1, 1]`-zonotope volume for diagonalizable `A` with `0 ≤ lam i < 1`,
exhibiting the `2 ^ n` factor relative to Eq. `eq:as17`. -/
theorem volume_symmZonotopeInf_distinct {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hP : IsUnit P) (hdiag : P⁻¹ * A * P = Matrix.diagonal lam)
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (b : Fin n → ℝ) :
    volume (symmZonotopeInf A b) = ENNReal.ofReal ((2 : ℝ) ^ n * (|P.det| *
      (shapeFactorDistinct lam * ∏ i : Fin n, circumscribedSideDistinct (P⁻¹ *ᵥ b) lam i))) := by
  rw [volume_symmZonotopeInf_eq (summable_norm_pow_mulVec_of_diagonal hP hdiag
      (fun i ↦ (abs_of_nonneg (h0 i)).symm ▸ h1 i) b),
    volume_zonotopeInf_distinct hP hdiag h0 h1 b, ← ENNReal.ofReal_mul (by positivity)]

/-- **Theorem 2 (`t30`, Eq. `eq:as17`, `paper04.tex:251-256`)** in left-eigenvector form for
`Q * A = Matrix.diagonal lam * Q` (`IsUnit Q`, `P := Q⁻¹`). -/
theorem volume_zonotopeInf_distinct_leftEig {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hQ : IsUnit Q) (hQA : Q * A = Matrix.diagonal lam * Q)
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (b : Fin n → ℝ) :
    volume (zonotopeInf A b) = ENNReal.ofReal |(Q⁻¹).det *
      (∏ j₁ : Fin n, ∏ j₂ ∈ Finset.Ioi j₁, (lam j₂ - lam j₁) / (1 - lam j₁ * lam j₂)) *
      ∏ i : Fin n, (Q i ⬝ᵥ b) / (1 - lam i)| := by
  rw [volume_zonotopeInf_distinct (isUnit_inv_of_isUnit hQ) (leftEig_inv_diag hQ hQA) h0 h1 b,
    Matrix.nonsing_inv_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ),
    shapeFactorDistinct_def]
  have hside : (∏ i : Fin n, circumscribedSideDistinct (Q *ᵥ b) lam i) =
      |∏ i : Fin n, (Q i ⬝ᵥ b) / (1 - lam i)| := by
    rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [circumscribedSideDistinct_def, abs_div, abs_of_pos (sub_pos.mpr (h1 i))]; rfl
  congr 1; rw [hside, ← abs_mul, ← abs_mul]; congr 1; ring

/-- Left-eigenvector `[-1, 1]`-zonotope volume for `Q * A = Matrix.diagonal lam * Q` with
`2 ^ n` scaling relative to Eq. `eq:as17`. -/
theorem volume_symmZonotopeInf_distinct_leftEig {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hQ : IsUnit Q) (hQA : Q * A = Matrix.diagonal lam * Q)
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (b : Fin n → ℝ) :
    volume (symmZonotopeInf A b) = ENNReal.ofReal ((2 : ℝ) ^ n * |(Q⁻¹).det *
      (∏ j₁ : Fin n, ∏ j₂ ∈ Finset.Ioi j₁, (lam j₂ - lam j₁) / (1 - lam j₁ * lam j₂)) *
      ∏ i : Fin n, (Q i ⬝ᵥ b) / (1 - lam i)|) := by
  rw [volume_symmZonotopeInf_eq (summable_norm_pow_mulVec_of_diagonal (isUnit_inv_of_isUnit hQ)
      (leftEig_inv_diag hQ hQA) (fun i ↦ (abs_of_nonneg (h0 i)).symm ▸ h1 i) b),
    volume_zonotopeInf_distinct_leftEig hQ hQA h0 h1 b, ← ENNReal.ofReal_mul (by positivity)]

/-- Nonnegativity of `shapeFactorDistinct` (Eq. (11)). -/
theorem shapeFactorDistinct_nonneg {n : ℕ} (lam : Fin n → ℝ) : 0 ≤ shapeFactorDistinct lam := by
  rw [shapeFactorDistinct_def]; exact abs_nonneg _

/-- Positivity of `shapeFactorDistinct` for pairwise distinct `lam i ∈ [0, 1)`. -/
theorem shapeFactorDistinct_pos_of_injective {n : ℕ} {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i < 1) (hinj : Function.Injective lam) : 0 < shapeFactorDistinct lam := by
  rw [shapeFactorDistinct_def, abs_pos]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    div_ne_zero (sub_ne_zero.mpr (hinj.ne (Finset.mem_Ioi.mp hj).ne'))
      (sub_ne_zero.mpr (ne_of_gt (by nlinarith [h0 i, h0 j, h1 i, h1 j])))

/-- Upper bound `shapeFactorDistinct lam ≤ 1` for `0 ≤ lam i < 1`. -/
theorem shapeFactorDistinct_le_one {n : ℕ} {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i < 1) : shapeFactorDistinct lam ≤ 1 := by
  rw [shapeFactorDistinct_def, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [Finset.abs_prod]; refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  have hden : 0 < 1 - lam i * lam j := by nlinarith [h0 i, h0 j, h1 i, h1 j]
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  exact abs_le.mpr ⟨by nlinarith [h0 i, h0 j, h1 i, h1 j], by nlinarith [h0 i, h0 j, h1 i, h1 j]⟩

/-- Decomposition `F_{2,i} = F_{3,i} / (1 - lam i)` between Eqs. (12) and (13). -/
theorem circumscribedSideDistinct_eq_modal_div {n : ℕ} (beta lam : Fin n → ℝ) (i : Fin n) :
    circumscribedSideDistinct beta lam i = modalControllabilityDistinct beta i / (1 - lam i) := by
  rw [circumscribedSideDistinct_def, modalControllabilityDistinct_def]

/-- Coordinate bound (`paper04.tex:338`): `|x i| ≤ circumscribedSideDistinct beta lam i` on
`symmZonotopeInf (Matrix.diagonal lam) beta`. -/
theorem abs_coord_le_circumscribedSideDistinct {n : ℕ} {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i < 1) {beta x : Fin n → ℝ}
    (hx : x ∈ symmZonotopeInf (Matrix.diagonal lam) beta) (i : Fin n) :
    |x i| ≤ circumscribedSideDistinct beta lam i := by
  obtain ⟨c, hc, hsum⟩ := (mem_symmZonotopeInf_iff _ _).mp hx
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * (lam i ^ k * beta i))
      Filter.atTop (nhds (x i)) := by
    simpa [Function.comp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_pow,
      Matrix.mulVec_diagonal, Pi.pow_apply] using
      (continuous_apply i).continuousAt.tendsto.comp hsum.tendsto_sum_nat
  refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htend)
    (Filter.Eventually.of_forall fun N ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    ((Finset.sum_mul (Finset.range N) (fun k ↦ lam i ^ k) |beta i|).symm.trans_le ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (h0 i) k)]
    exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg (h0 i) k) (abs_nonneg _)) (hc k)
  · rw [circumscribedSideDistinct_def, div_eq_mul_inv, mul_comm |beta i|,
      ← tsum_geometric_of_lt_one (h0 i) (h1 i)]
    exact mul_le_mul_of_nonneg_right ((summable_geometric_of_lt_one (h0 i) (h1 i)).sum_le_tsum
      (Finset.range N) fun k _ ↦ pow_nonneg (h0 i) k) (abs_nonneg _)

/-- Attainability of the circumscribed box half-side `F_{2,i}` (`paper04.tex:338`). -/
theorem circumscribedSideDistinct_mem_symmZonotopeInf {n : ℕ} {lam : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (beta : Fin n → ℝ) (i : Fin n) :
    ∃ x ∈ symmZonotopeInf (Matrix.diagonal lam) beta,
      x i = circumscribedSideDistinct beta lam i := by
  let c₀ : ℝ := if 0 ≤ beta i then 1 else -1
  have hsum := ((summable_norm_pow_mulVec_diagonal (fun j ↦ (abs_of_nonneg (h0 j)).symm ▸ h1 j)
    beta).of_norm.hasSum).const_smul c₀
  refine ⟨_, (mem_symmZonotopeInf_iff _ _).mpr
    ⟨fun _ ↦ c₀, fun _ ↦ by dsimp only [c₀]; split_ifs <;> norm_num, hsum⟩, ?_⟩
  have hcb : c₀ * beta i = |beta i| := by
    dsimp only [c₀]; split_ifs with hb <;>
      [rw [one_mul, abs_of_nonneg hb]; rw [neg_one_mul, abs_of_neg (lt_of_not_ge hb)]]
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (c₀ * beta i) * lam i ^ k)
      Filter.atTop (nhds ((c₀ • ∑' k : ℕ, Matrix.diagonal lam ^ k *ᵥ beta) i)) := by
    simpa [Function.comp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_pow,
      Matrix.mulVec_diagonal, Pi.pow_apply, mul_comm (lam i ^ _) (beta i), ← mul_assoc] using
      (continuous_apply i).continuousAt.tendsto.comp hsum.tendsto_sum_nat
  refine tendsto_nhds_unique ht1 ?_
  simpa [hcb, circumscribedSideDistinct_def, div_eq_mul_inv] using
    ((hasSum_geometric_of_lt_one (h0 i) (h1 i)).mul_left (c₀ * beta i)).tendsto_sum_nat

/-- Circumscribed hypercube volume bound (`paper04.tex:338`):
`(volume (symmZonotopeInf (Matrix.diagonal lam) beta)).toReal ≤ ∏ i, 2 * F_{2,i}`. -/
theorem volume_symmZonotopeInf_diagonal_le_box {n : ℕ} {lam : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (beta : Fin n → ℝ) :
    (volume (symmZonotopeInf (Matrix.diagonal lam) beta)).toReal ≤
      ∏ i : Fin n, (2 * circumscribedSideDistinct beta lam i) := by
  let box : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦
    Set.Icc (-circumscribedSideDistinct beta lam i) (circumscribedSideDistinct beta lam i)
  have hvol_box : volume box =
      ∏ i : Fin n, ENNReal.ofReal (2 * circumscribedSideDistinct beta lam i) := by
    change (Measure.pi fun _ ↦ volume) box = _; rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul]
  have hsub : symmZonotopeInf (Matrix.diagonal lam) beta ⊆ box := fun x hx i _ ↦
    abs_le.mp (abs_coord_le_circumscribedSideDistinct h0 h1 hx i)
  refine (ENNReal.toReal_mono (hvol_box ▸ ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
    (measure_mono hsub)).trans_eq ?_
  rw [hvol_box, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (by
    rw [circumscribedSideDistinct_def]
    exact mul_nonneg zero_le_two (div_nonneg (abs_nonneg _) (sub_nonneg.mpr (h1 i).le)))

/-- Non-vacuity witness for Theorem 2 (`n = 2`, `lam = ![2/5, 9/10]`, `beta = ![1, 1]`,
Fig. 2(a)): `F₁ = 25/32`, `F₂ = 5/3, 10`, volumes `625/48` and `625/12`, and `0 < volume`. -/
theorem theorem2_witness_fin_two :
    let lam : Fin 2 → ℝ := ![2 / 5, 9 / 10]
    let beta : Fin 2 → ℝ := ![1, 1]
    shapeFactorDistinct lam = 25 / 32 ∧
      circumscribedSideDistinct beta lam 0 = 5 / 3 ∧
      circumscribedSideDistinct beta lam 1 = 10 ∧
      (volume (zonotopeInf (Matrix.diagonal lam) beta)).toReal = 625 / 48 ∧
      (volume (symmZonotopeInf (Matrix.diagonal lam) beta)).toReal = 625 / 12 ∧
      0 < volume (symmZonotopeInf (Matrix.diagonal lam) beta) := by
  intro lam beta
  have h0 : ∀ i, 0 ≤ lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have h1 : ∀ i, lam i < 1 := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hF1 : shapeFactorDistinct lam = 25 / 32 := by
    rw [shapeFactorDistinct_def, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ by decide]; norm_num [lam]
  have hF2 : circumscribedSideDistinct beta lam 0 = 5 / 3 ∧
      circumscribedSideDistinct beta lam 1 = 10 := by
    norm_num [circumscribedSideDistinct_def, lam, beta]
  have hvol1 :
      volume (symmZonotopeInf (Matrix.diagonal lam) beta) = ENNReal.ofReal (625 / 12) := by
    rw [volume_symmZonotopeInf_diagonal h0 h1 beta, Fin.prod_univ_two, hF1, hF2.1, hF2.2]; norm_num
  exact ⟨hF1, hF2.1, hF2.2, by
    rw [toReal_volume_zonotopeInf_diagonal h0 h1 beta, Fin.prod_univ_two, hF1, hF2.1, hF2.2]
    norm_num, by rw [hvol1, ENNReal.toReal_ofReal (by norm_num)],
    hvol1 ▸ ENNReal.ofReal_pos.mpr (by norm_num)⟩

end DistinctEigenvalues

end Papers.arxiv_2004_07982
