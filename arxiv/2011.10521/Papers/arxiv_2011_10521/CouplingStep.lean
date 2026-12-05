module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weina Wang, Qiaomin Xie, Mor
   Harchol-Balter, "Zero Queueing for Multi-Server Jobs", arXiv:2011.10521 (v2),
   https://arxiv.org/abs/2011.10521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10521.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Uniformized One-Step Coupling Kernel (`arXiv:2011.10521v2`)

This module constructs the one-step uniformized transition coupling `(uStep, yStep)` on
`List (Fin K) × (Fin K → ℕ)` driven by a mark `θ ∈ (0, 1]`, proves its measurability and
marginal transition law `unifKernel (qRate Q) Q.unifRate`, and establishes pathwise count
coupling `classCount (uStep Q u θ) = yStep Q y θ` below capacity saturation.

## Main declarations

* `arrLo`, `arrHi`, `depCapRate`, `depLo`, `depHi`, `auxDepRate`: disjoint arrival and auxiliary
  departure subintervals partitioning `(0, 1]` at uniformization rate `Q.unifRate`.
* `inServiceIndices`, `uStep`, `yStep`, `coupledStep`: coupled one-step transition maps for the
  FCFS ordered list `u` and the auxiliary `M/M/(n / m_i)` queue-length vector `y`.
* `arrStep`, `auxDepStep`: one-step arrival and auxiliary departure indicators.
* `coupledStep_snd_eq_classCount`: exact one-step coupling invariance under `∑ i, m_i * y_i ≤ n`.
* `map_uStep_eq_unifKernel`, `map_coupledStep_fst_eq_unifKernel`: exact marginal distribution
  match with `unifKernel (qRate Q) Q.unifRate`.

## Source correspondence

* Section 6.1--6.2 (`process-level.tex`, coupled uniformization jump rates for `X^(n)` and
  `Y^(n)`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2011_10521

/-! ### 1. Disjoint Arrival/Departure Subintervals and Auxiliary Rates -/

/-- `volume.restrict (Ioc 0 1)` is a probability measure representing a uniform `(0, 1]` mark. -/
theorem isProbabilityMeasure_unitIoc :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩

/-- Left endpoint of the class-`i` arrival subinterval in `(0, 1]`. -/
def arrLo {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : ℝ :=
  (∑ j ∈ Finset.Iio i, Q.arrivalRate j) / Q.unifRate

/-- Unfolding lemma for `arrLo`. -/
theorem arrLo_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    arrLo Q i = (∑ j ∈ Finset.Iio i, Q.arrivalRate j) / Q.unifRate := by
  simp only [arrLo]

/-- Right endpoint of the class-`i` arrival subinterval in `(0, 1]`. -/
def arrHi {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : ℝ :=
  arrLo Q i + Q.arrivalRate i / Q.unifRate

/-- Unfolding lemma for `arrHi`. -/
theorem arrHi_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    arrHi Q i = arrLo Q i + Q.arrivalRate i / Q.unifRate := by
  simp only [arrHi]

/-- Maximum class-`i` departure rate `μ_i * (n / m_i)` in the auxiliary system. -/
def depCapRate {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : ℝ :=
  Q.mu i * ((Q.n : ℝ) / (Q.m i : ℝ))

/-- Unfolding lemma for `depCapRate`. -/
theorem depCapRate_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    depCapRate Q i = Q.mu i * ((Q.n : ℝ) / (Q.m i : ℝ)) := by
  simp only [depCapRate]

/-- Positivity of `depCapRate Q i`. -/
theorem depCapRate_pos {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    0 < depCapRate Q i := by
  rw [depCapRate_def]
  exact mul_pos (Q.mu_pos i) (div_pos (Nat.cast_pos.mpr Q.n_pos) (Nat.cast_pos.mpr (Q.m_pos i)))

/-- Left endpoint of the class-`i` departure block in `(0, 1]`. -/
def depLo {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : ℝ :=
  (Q.lam + ∑ j ∈ Finset.Iio i, depCapRate Q j) / Q.unifRate

/-- Unfolding lemma for `depLo`. -/
theorem depLo_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    depLo Q i = (Q.lam + ∑ j ∈ Finset.Iio i, depCapRate Q j) / Q.unifRate := by
  simp only [depLo]

/-- Right endpoint of the class-`i` departure block in `(0, 1]`. -/
def depHi {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : ℝ :=
  depLo Q i + depCapRate Q i / Q.unifRate

/-- Unfolding lemma for `depHi`. -/
theorem depHi_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    depHi Q i = depLo Q i + depCapRate Q i / Q.unifRate := by
  simp only [depHi]

/-- State-dependent class-`i` departure rate `μ_i * min (c, n / m_i)` in the auxiliary
`M/M/(n / m_i)` queue. -/
def auxDepRate {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (c : ℕ) : ℝ :=
  Q.mu i * min (c : ℝ) ((Q.n : ℝ) / (Q.m i : ℝ))

/-- Unfolding lemma for `auxDepRate`. -/
theorem auxDepRate_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    auxDepRate Q i = fun c : ℕ ↦ Q.mu i * min (c : ℝ) ((Q.n : ℝ) / (Q.m i : ℝ)) := by
  ext c
  simp only [auxDepRate]

/-- Pointwise evaluation of `auxDepRate`. -/
@[simp]
theorem auxDepRate_apply {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (c : ℕ) :
    auxDepRate Q i c = Q.mu i * min (c : ℝ) ((Q.n : ℝ) / (Q.m i : ℝ)) := by
  simp only [auxDepRate]

/-- Nonnegativity of `depCapRate Q i`. -/
theorem depCapRate_nonneg {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    0 ≤ depCapRate Q i :=
  mul_nonneg (Q.mu_pos i).le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Nonnegativity of `auxDepRate Q i c`. -/
theorem auxDepRate_nonneg {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (c : ℕ) :
    0 ≤ auxDepRate Q i c :=
  mul_nonneg (Q.mu_pos i).le
    (le_min (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

/-- The auxiliary departure rate never exceeds the capacity rate `depCapRate Q i`. -/
theorem auxDepRate_le_depCapRate {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (c : ℕ) :
    auxDepRate Q i c ≤ depCapRate Q i :=
  mul_le_mul_of_nonneg_left (min_le_right _ _) (Q.mu_pos i).le

/-- The auxiliary departure rate vanishes when there are zero jobs (`c = 0`). -/
theorem auxDepRate_zero {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    auxDepRate Q i 0 = 0 := by
  simp [auxDepRate_apply, div_nonneg]

/-- Positivity characterization for `auxDepRate`. -/
theorem auxDepRate_pos_iff {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (c : ℕ) :
    0 < auxDepRate Q i c ↔ 0 < c := by
  rw [auxDepRate_apply, mul_pos_iff_of_pos_left (Q.mu_pos i), lt_min_iff]
  have hdiv : 0 < (Q.n : ℝ) / (Q.m i : ℝ) :=
    div_pos (Nat.cast_pos.mpr Q.n_pos) (Nat.cast_pos.mpr (Q.m_pos i))
  simp [hdiv]

/-- Below capacity `m_i * c ≤ n`, `auxDepRate Q i c` simplifies to `μ_i * c`. -/
theorem auxDepRate_eq_mul_of_le {K : ℕ} (Q : MultiServerFCFS K) {i : Fin K} {c : ℕ}
    (hle : Q.m i * c ≤ Q.n) : auxDepRate Q i c = Q.mu i * (c : ℝ) := by
  rw [auxDepRate_apply, min_eq_left]
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Q.m_pos i)), mul_comm]
  exact_mod_cast hle

private lemma finset_insert_Iio_eq_Iic {K : ℕ} (i : Fin K) :
    insert i (Finset.Iio i) = Finset.Iic i := by
  ext j
  simp [le_iff_eq_or_lt]

/-- Nonnegativity of `arrLo Q i`. -/
theorem arrLo_nonneg {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : 0 ≤ arrLo Q i :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ Q.arrivalRate_nonneg j) Q.unifRate_pos.le

private lemma arrHi_eq_sum_Iic {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    arrHi Q i = (∑ j ∈ Finset.Iic i, Q.arrivalRate j) / Q.unifRate := by
  rw [arrHi, arrLo, ← add_div, add_comm (∑ j ∈ Finset.Iio i, Q.arrivalRate j),
    ← Finset.sum_insert Finset.notMem_Iio_self, finset_insert_Iio_eq_Iic]

private lemma arrHi_le_lam_div {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    arrHi Q i ≤ Q.lam / Q.unifRate := by
  rw [arrHi_eq_sum_Iic, ← Q.sum_arrivalRate]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_univ_sum_of_nonneg fun j ↦ Q.arrivalRate_nonneg j) Q.unifRate_pos.le

private lemma arrHi_le_arrLo_of_lt {K : ℕ} (Q : MultiServerFCFS K) {i j : Fin K} (hij : i < j) :
    arrHi Q i ≤ arrLo Q j := by
  rw [arrHi_eq_sum_Iic, arrLo]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Iio.mpr
      ((Finset.mem_Iic.mp hk).trans_lt hij)) fun k _ _ ↦ Q.arrivalRate_nonneg k)
    Q.unifRate_pos.le

/-- Strict monotonicity `arrLo Q i < arrHi Q i`. -/
theorem arrLo_lt_arrHi {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    arrLo Q i < arrHi Q i := by
  rw [arrHi, lt_add_iff_pos_right]
  exact div_pos (Q.arrivalRate_pos i) Q.unifRate_pos

private lemma sum_depCapRate_eq {K : ℕ} (Q : MultiServerFCFS K) :
    Q.lam + ∑ i : Fin K, depCapRate Q i = Q.unifRate := by
  simp only [depCapRate, ← Q.unifRate_def]

private lemma lam_div_le_depLo {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    Q.lam / Q.unifRate ≤ depLo Q i := by
  rw [depLo]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ depCapRate_nonneg Q j)) Q.unifRate_pos.le

private lemma depHi_eq_sum_Iic {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    depHi Q i = (Q.lam + ∑ j ∈ Finset.Iic i, depCapRate Q j) / Q.unifRate := by
  rw [depHi, depLo, ← add_div, ← finset_insert_Iio_eq_Iic,
    Finset.sum_insert Finset.notMem_Iio_self]
  ring

private lemma depHi_le_one {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) : depHi Q i ≤ 1 := by
  rw [depHi_eq_sum_Iic, div_le_one Q.unifRate_pos, ← sum_depCapRate_eq Q]
  exact add_le_add_right (Finset.sum_le_univ_sum_of_nonneg fun j ↦ depCapRate_nonneg Q j) _

private lemma depHi_le_depLo_of_lt {K : ℕ} (Q : MultiServerFCFS K) {i j : Fin K} (hij : i < j) :
    depHi Q i ≤ depLo Q j := by
  rw [depHi_eq_sum_Iic, depLo]
  exact div_le_div_of_nonneg_right
    (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt hij))
      fun k _ _ ↦ depCapRate_nonneg Q k) _) Q.unifRate_pos.le

/-- Every arrival subinterval lies inside `(0, 1]`. -/
theorem Ioc_arr_subset_Ioc_unit {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    Set.Ioc (arrLo Q i) (arrHi Q i) ⊆ Set.Ioc 0 1 := by
  refine Set.Ioc_subset_Ioc (arrLo_nonneg Q i) ?_
  exact (arrHi_le_lam_div Q i).trans ((div_le_one Q.unifRate_pos).mpr Q.lam_lt_unifRate.le)

/-- Every departure block lies inside `(0, 1]`. -/
theorem Ioc_dep_subset_Ioc_unit {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    Set.Ioc (depLo Q i) (depHi Q i) ⊆ Set.Ioc 0 1 :=
  Set.Ioc_subset_Ioc
    ((div_nonneg Q.lam_pos.le Q.unifRate_pos.le).trans (lam_div_le_depLo Q i)) (depHi_le_one Q i)

/-- Distinct class arrival intervals are disjoint. -/
theorem Ioc_arr_disjoint {K : ℕ} (Q : MultiServerFCFS K) {i j : Fin K} (hij : i ≠ j) :
    Disjoint (Set.Ioc (arrLo Q i) (arrHi Q i)) (Set.Ioc (arrLo Q j) (arrHi Q j)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.Ioc_disjoint_Ioc_of_le (arrHi_le_arrLo_of_lt Q h)
  · exact (Set.Ioc_disjoint_Ioc_of_le (arrHi_le_arrLo_of_lt Q h)).symm

/-- Distinct class departure blocks are disjoint. -/
theorem Ioc_dep_disjoint {K : ℕ} (Q : MultiServerFCFS K) {i j : Fin K} (hij : i ≠ j) :
    Disjoint (Set.Ioc (depLo Q i) (depHi Q i)) (Set.Ioc (depLo Q j) (depHi Q j)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.Ioc_disjoint_Ioc_of_le (depHi_le_depLo_of_lt Q h)
  · exact (Set.Ioc_disjoint_Ioc_of_le (depHi_le_depLo_of_lt Q h)).symm

/-- Arrival intervals are disjoint from all departure blocks. -/
theorem Ioc_arr_disjoint_dep {K : ℕ} (Q : MultiServerFCFS K) (i j : Fin K) :
    Disjoint (Set.Ioc (arrLo Q i) (arrHi Q i)) (Set.Ioc (depLo Q j) (depHi Q j)) :=
  Set.Ioc_disjoint_Ioc_of_le ((arrHi_le_lam_div Q i).trans (lam_div_le_depLo Q j))

/-- The state-dependent auxiliary departure endpoint lies within `[depLo, depHi]`. -/
theorem depLo_add_auxDepRate_le_depHi {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (c : ℕ) :
    depLo Q i + auxDepRate Q i c / Q.unifRate ≤ depHi Q i := by
  rw [depHi]
  exact add_le_add_right
    (div_le_div_of_nonneg_right (auxDepRate_le_depCapRate Q i c) Q.unifRate_pos.le) _

private lemma depLo_add_inService_le_depHi {K : ℕ} (Q : MultiServerFCFS K)
    (u : List (Fin K)) (i : Fin K) :
    depLo Q i + (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate) ≤ depHi Q i := by
  rw [depHi, depCapRate]
  have hle : (inServiceCount Q u i : ℝ) * Q.mu i ≤ Q.mu i * ((Q.n : ℝ) / (Q.m i : ℝ)) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (inServiceCount_le_div Q u i) (Q.mu_pos i).le
  have hdiv : (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate) =
      ((inServiceCount Q u i : ℝ) * Q.mu i) / Q.unifRate := by ring
  rw [hdiv]
  exact add_le_add_right (div_le_div_of_nonneg_right hle Q.unifRate_pos.le) _

/-! ### 2. Coupled One-Step Transitions and Count Coupling -/

/-- Ordered list of in-service positions `k < (servicePrefix Q u).length` of class `i`. -/
def inServiceIndices {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (i : Fin K) :
    List (Fin (servicePrefix Q u).length) :=
  (List.finRange (servicePrefix Q u).length).filter (fun k ↦ (servicePrefix Q u)[k] == i)

private lemma filter_finRange_length {K : ℕ} :
    ∀ (w : List (Fin K)) (i : Fin K),
      ((List.finRange w.length).filter (fun k ↦ w[k] == i)).length = w.count i
  | [], i => by simp
  | a :: rest, i => by
    change ((List.finRange (rest.length + 1)).filter
      (fun k : Fin (rest.length + 1) ↦ (a :: rest)[k] == i)).length = (a :: rest).count i
    rw [List.finRange_succ, List.filter_cons]
    have hmap : ((List.finRange rest.length).map Fin.succ).filter
        (fun k : Fin (rest.length + 1) ↦ (a :: rest)[k] == i) =
        ((List.finRange rest.length).filter (fun k : Fin rest.length ↦ rest[k] == i)).map
          Fin.succ := by
      rw [List.filter_map]
      rfl
    have hhead : ((a :: rest)[(0 : Fin (rest.length + 1))] == i) = (a == i) := rfl
    rw [hhead, List.count_cons]
    by_cases hai : (a == i) = true
    · simp only [hai, ↓reduceIte, List.length_cons, hmap, List.length_map,
        filter_finRange_length rest i]
    · simp only [hai, Bool.false_eq_true, ↓reduceIte, hmap, List.length_map,
        filter_finRange_length rest i, add_zero]

/-- The number of in-service indices of class `i` equals `inServiceCount Q u i`. -/
theorem inServiceIndices_length {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (i : Fin K) :
    (inServiceIndices Q u i).length = inServiceCount Q u i := by
  dsimp only [inServiceIndices]
  rw [inServiceCount_apply]
  exact filter_finRange_length (servicePrefix Q u) i

private lemma inServiceIndices_nodup {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K))
    (i : Fin K) : (inServiceIndices Q u i).Nodup :=
  (List.nodup_finRange _).filter _

private lemma getElem_inServiceIndices_get {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K))
    (i : Fin K) (r : Fin (inServiceIndices Q u i).length) :
    (servicePrefix Q u)[(inServiceIndices Q u i)[r]] = i := by
  have hmem := List.getElem_mem r.2
  dsimp only [inServiceIndices] at hmem
  rw [List.mem_filter] at hmem
  exact beq_iff_eq.mp hmem.2

private lemma mem_inServiceIndices_iff {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K))
    (i : Fin K) (k : Fin (servicePrefix Q u).length) :
    k ∈ inServiceIndices Q u i ↔ (servicePrefix Q u)[k] = i := by
  simp [inServiceIndices, List.mem_filter, List.mem_finRange, beq_iff_eq]

private lemma servicePrefix_length_le {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    (servicePrefix Q u).length ≤ u.length := by
  have h := congrArg List.length (servicePrefix_append_queuedList Q u)
  rw [List.length_append] at h
  omega

private lemma getElem_servicePrefix_eq {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K))
    (k : Fin (servicePrefix Q u).length) :
    (servicePrefix Q u)[k.1] = u[k.1]'(k.2.trans_le (servicePrefix_length_le Q u)) := by
  have hp : servicePrefix Q u <+: u := ⟨queuedList Q u, servicePrefix_append_queuedList Q u⟩
  exact hp.getElem k.2

private lemma mem_Ioc_add_mul_iff {a d θ : ℝ} (hd : 0 < d) (N : ℕ) :
    θ ∈ Set.Ioc a (a + (N : ℝ) * d) ↔
      ∃ r : Fin N, θ ∈ Set.Ioc (a + (r.1 : ℝ) * d) (a + ((r.1 : ℝ) + 1) * d) := by
  constructor
  · rintro ⟨ha, hhi⟩
    let q : ℝ := (θ - a) / d
    have hq_pos : 0 < q := div_pos (sub_pos.mpr ha) hd
    have hq_le : q ≤ (N : ℝ) := (div_le_iff₀ hd).mpr (by linarith)
    have hceil_pos : 0 < Nat.ceil q := Nat.ceil_pos.mpr hq_pos
    have hceil_le : Nat.ceil q ≤ N := Nat.ceil_le.mpr hq_le
    let rNat : ℕ := Nat.ceil q - 1
    have hr_lt : rNat < N := by omega
    have hr_succ : rNat + 1 = Nat.ceil q := by omega
    have hr_lt_q : (rNat : ℝ) < q := Nat.lt_ceil.mp (by omega)
    have hq_le_succ : q ≤ (rNat : ℝ) + 1 := by
      have : (Nat.ceil q : ℝ) = ((rNat + 1 : ℕ) : ℝ) := congrArg Nat.cast hr_succ.symm
      push_cast at this
      rw [← this]
      exact Nat.le_ceil q
    refine ⟨⟨rNat, hr_lt⟩, ?_, ?_⟩
    · have := (lt_div_iff₀ hd).mp hr_lt_q
      linarith
    · have := (div_le_iff₀ hd).mp hq_le_succ
      linarith
  · rintro ⟨r, hlo, hhi⟩
    have hr0 : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg _
    have hr1 : (r.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast r.2
    refine ⟨by nlinarith, ?_⟩
    nlinarith

private lemma Ioc_slice_disjoint {a d : ℝ} (hd : 0 < d) {N : ℕ} {r₁ r₂ : Fin N}
    (hne : r₁ ≠ r₂) :
    Disjoint (Set.Ioc (a + (r₁.1 : ℝ) * d) (a + ((r₁.1 : ℝ) + 1) * d))
      (Set.Ioc (a + (r₂.1 : ℝ) * d) (a + ((r₂.1 : ℝ) + 1) * d)) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · refine Set.Ioc_disjoint_Ioc_of_le ?_
    have : (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) := by exact_mod_cast h
    nlinarith
  · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
    have : (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) := by exact_mod_cast h
    nlinarith

/-- One-step coupled update of the ordered FCFS state `u : List (Fin K)` under mark `θ : ℝ`. -/
def uStep {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (θ : ℝ) : List (Fin K) := by
  classical
  exact match (List.finRange K).find? (fun i ↦ θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i)) with
  | some i => u ++ [i]
  | none =>
    match (List.finRange K).find? (fun i ↦
        θ ∈ Set.Ioc (depLo Q i)
          (depLo Q i + (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate))) with
    | some i =>
      let ks := inServiceIndices Q u i
      match (List.finRange ks.length).find? (fun r ↦
          θ ∈ Set.Ioc (depLo Q i + (r.1 : ℝ) * (Q.mu i / Q.unifRate))
            (depLo Q i + ((r.1 : ℝ) + 1) * (Q.mu i / Q.unifRate))) with
      | some r => u.eraseIdx (ks[r].1)
      | none => u
    | none => u

/-- One-step coupled update of the auxiliary queue-length vector `y : Fin K → ℕ` under mark
`θ : ℝ`. -/
def yStep {K : ℕ} (Q : MultiServerFCFS K) (y : Fin K → ℕ) (θ : ℝ) : Fin K → ℕ := by
  classical
  exact match (List.finRange K).find? (fun i ↦ θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i)) with
  | some i => Function.update y i (y i + 1)
  | none =>
    match (List.finRange K).find? (fun i ↦
        θ ∈ Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate)) with
    | some i => Function.update y i (y i - 1)
    | none => y

/-- Coupled one-step uniformized transition on `(u, y) ∈ List (Fin K) × (Fin K → ℕ)` with mark
`θ : ℝ`. -/
def coupledStep {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (y : Fin K → ℕ)
    (θ : ℝ) : List (Fin K) × (Fin K → ℕ) :=
  (uStep Q u θ, yStep Q y θ)

/-- Unfolding lemma for `coupledStep`. -/
theorem coupledStep_def {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (y : Fin K → ℕ)
    (θ : ℝ) : coupledStep Q u y θ = (uStep Q u θ, yStep Q y θ) := by
  simp only [coupledStep]

/-- Indicator of a class-`i` arrival at mark `θ`. -/
def arrStep {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (θ : ℝ) : ℕ := by
  classical exact if θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i) then 1 else 0

/-- Unfolding lemma for `arrStep`. -/
theorem arrStep_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (θ : ℝ) :
    arrStep Q i θ = by classical exact if θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i) then 1 else 0 := by
  classical
  simp only [arrStep]

/-- Indicator of a class-`i` departure in the auxiliary queue at state `y` and mark `θ`. -/
def auxDepStep {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (y : Fin K → ℕ) (θ : ℝ) : ℕ := by
  classical
  exact if θ ∈ Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate) then 1 else 0

/-- Unfolding lemma for `auxDepStep`. -/
theorem auxDepStep_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (y : Fin K → ℕ) (θ : ℝ) :
    auxDepStep Q i y θ = by
      classical
      exact if θ ∈ Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate)
        then 1 else 0 := by
  classical
  simp only [auxDepStep]

/-- Arrival-branch characterization of `uStep`. -/
theorem uStep_of_mem_arr {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) {i : Fin K}
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i)) :
    uStep Q u θ = u ++ [i] := by
  classical
  unfold uStep
  rcases hfind : (List.finRange K).find? _ with _ | j
  · exact absurd hθ (by
      have hm := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simpa using hm)
  · have hj : θ ∈ Set.Ioc (arrLo Q j) (arrHi Q j) := by
      simpa using List.find?_some hfind
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (Ioc_arr_disjoint Q hne) hj hθ
    subst hji
    rfl

/-- Arrival-branch characterization of `yStep`. -/
theorem yStep_of_mem_arr {K : ℕ} (Q : MultiServerFCFS K) (y : Fin K → ℕ) {i : Fin K}
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i)) :
    yStep Q y θ = Function.update y i (y i + 1) := by
  classical
  unfold yStep
  rcases hfind : (List.finRange K).find? _ with _ | j
  · exact absurd hθ (by
      have hm := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simpa using hm)
  · have hj : θ ∈ Set.Ioc (arrLo Q j) (arrHi Q j) := by
      simpa using List.find?_some hfind
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (Ioc_arr_disjoint Q hne) hj hθ
    subst hji
    rfl

/-- Departure-slice characterization of `uStep`. -/
theorem uStep_of_mem_depSlice {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K))
    {i : Fin K} (r : Fin (inServiceIndices Q u i).length) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (depLo Q i + (r.1 : ℝ) * (Q.mu i / Q.unifRate))
      (depLo Q i + ((r.1 : ℝ) + 1) * (Q.mu i / Q.unifRate))) :
    uStep Q u θ = u.eraseIdx ((inServiceIndices Q u i)[r].1) := by
  classical
  have hμ : 0 < Q.mu i / Q.unifRate := div_pos (Q.mu_pos i) Q.unifRate_pos
  have hmem_block : θ ∈ Set.Ioc (depLo Q i)
      (depLo Q i + (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate)) := by
    rw [← inServiceIndices_length Q u i, mem_Ioc_add_mul_iff hμ]
    exact ⟨r, hθ⟩
  have hmem_full : θ ∈ Set.Ioc (depLo Q i) (depHi Q i) :=
    ⟨hmem_block.1, hmem_block.2.trans (depLo_add_inService_le_depHi Q u i)⟩
  unfold uStep
  rcases harr : (List.finRange K).find? _ with _ | j
  · rcases hdep : (List.finRange K).find? _ with _ | j
    · exact absurd hmem_block (by
        have hm := List.find?_eq_none.mp hdep i (List.mem_finRange i)
        simpa [inServiceCount_apply] using hm)
    · have hj_block : θ ∈ Set.Ioc (depLo Q j)
          (depLo Q j + (inServiceCount Q u j : ℝ) * (Q.mu j / Q.unifRate)) := by
        simpa [inServiceCount_apply] using List.find?_some hdep
      have hj_full : θ ∈ Set.Ioc (depLo Q j) (depHi Q j) :=
        ⟨hj_block.1, hj_block.2.trans (depLo_add_inService_le_depHi Q u j)⟩
      have hji : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (Ioc_dep_disjoint Q hne) hj_full hmem_full
      subst hji
      dsimp only
      rcases hslice : (List.finRange (inServiceIndices Q u j).length).find? _ with _ | r'
      · exact absurd hθ (by
          have hm := List.find?_eq_none.mp hslice r (List.mem_finRange r)
          simpa using hm)
      · have hr'_mem : θ ∈ Set.Ioc (depLo Q j + (r'.1 : ℝ) * (Q.mu j / Q.unifRate))
            (depLo Q j + ((r'.1 : ℝ) + 1) * (Q.mu j / Q.unifRate)) := by
          simpa using List.find?_some hslice
        have hr_eq : r' = r := by
          by_contra hne
          exact Set.disjoint_left.mp (Ioc_slice_disjoint hμ hne) hr'_mem hθ
        subst hr_eq
        rfl
  · have hj : θ ∈ Set.Ioc (arrLo Q j) (arrHi Q j) := by
      simpa using List.find?_some harr
    exact absurd hmem_full (Set.disjoint_left.mp (Ioc_arr_disjoint_dep Q j i) hj)

/-- Departure-branch characterization of `yStep`. -/
theorem yStep_of_mem_dep {K : ℕ} (Q : MultiServerFCFS K) (y : Fin K → ℕ) {i : Fin K}
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate)) :
    yStep Q y θ = Function.update y i (y i - 1) := by
  classical
  have hfull : θ ∈ Set.Ioc (depLo Q i) (depHi Q i) :=
    ⟨hθ.1, hθ.2.trans (depLo_add_auxDepRate_le_depHi Q i (y i))⟩
  unfold yStep
  rcases harr : (List.finRange K).find? _ with _ | j
  · rcases hdep : (List.finRange K).find? _ with _ | j
    · exact absurd hθ (by
        have hm := List.find?_eq_none.mp hdep i (List.mem_finRange i)
        simpa [auxDepRate_apply] using hm)
    · have hj_block : θ ∈ Set.Ioc (depLo Q j)
          (depLo Q j + auxDepRate Q j (y j) / Q.unifRate) := by
        simpa [auxDepRate_apply] using List.find?_some hdep
      have hj_full : θ ∈ Set.Ioc (depLo Q j) (depHi Q j) :=
        ⟨hj_block.1, hj_block.2.trans (depLo_add_auxDepRate_le_depHi Q j (y j))⟩
      have hji : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (Ioc_dep_disjoint Q hne) hj_full hfull
      subst hji
      rfl
  · have hj : θ ∈ Set.Ioc (arrLo Q j) (arrHi Q j) := by
      simpa using List.find?_some harr
    exact absurd hfull (Set.disjoint_left.mp (Ioc_arr_disjoint_dep Q j i) hj)

/-- Null-step characterization of `uStep`. -/
theorem uStep_eq_self_of_outside {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K))
    {θ : ℝ}
    (harr : ∀ i : Fin K, θ ∉ Set.Ioc (arrLo Q i) (arrHi Q i))
    (hdep : ∀ i : Fin K,
      θ ∉ Set.Ioc (depLo Q i) (depLo Q i + (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate))) :
    uStep Q u θ = u := by
  classical
  unfold uStep
  rcases ha : (List.finRange K).find? _ with _ | j
  · rcases hd : (List.finRange K).find? _ with _ | j
    · rfl
    · have hj : θ ∈ Set.Ioc (depLo Q j)
          (depLo Q j + (inServiceCount Q u j : ℝ) * (Q.mu j / Q.unifRate)) := by
        simpa [inServiceCount_apply] using List.find?_some hd
      exact absurd hj (hdep j)
  · have hj : θ ∈ Set.Ioc (arrLo Q j) (arrHi Q j) := by
      simpa using List.find?_some ha
    exact absurd hj (harr j)

/-- Null-step characterization of `yStep`. -/
theorem yStep_eq_self_of_outside {K : ℕ} (Q : MultiServerFCFS K) (y : Fin K → ℕ)
    {θ : ℝ}
    (harr : ∀ i : Fin K, θ ∉ Set.Ioc (arrLo Q i) (arrHi Q i))
    (hdep : ∀ i : Fin K,
      θ ∉ Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate)) :
    yStep Q y θ = y := by
  classical
  unfold yStep
  rcases ha : (List.finRange K).find? _ with _ | j
  · rcases hd : (List.finRange K).find? _ with _ | j
    · rfl
    · have hj : θ ∈ Set.Ioc (depLo Q j) (depLo Q j + auxDepRate Q j (y j) / Q.unifRate) := by
        simpa [auxDepRate_apply] using List.find?_some hd
      exact absurd hj (hdep j)
  · have hj : θ ∈ Set.Ioc (arrLo Q j) (arrHi Q j) := by
      simpa using List.find?_some ha
    exact absurd hj (harr j)

private lemma count_eraseIdx_eq {α : Type*} [DecidableEq α] :
    ∀ (u : List α) (k : ℕ) (hk : k < u.length) (j : α),
      (u.eraseIdx k).count j = if u[k] = j then u.count j - 1 else u.count j
  | [], _, hk, _ => by simp at hk
  | a :: rest, 0, _, j => by
    simp only [List.eraseIdx_zero, List.tail_cons, List.getElem_cons_zero, List.count_cons,
      beq_iff_eq]
    by_cases haj : a = j <;> simp [haj]
  | a :: rest, k + 1, hk, j => by
    have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
    rw [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.count_cons,
      count_eraseIdx_eq rest k hk' j, List.count_cons]
    by_cases haj : a = j <;> by_cases hkj : rest[k] = j
    · have hpos : 0 < rest.count j := List.count_pos_iff.mpr (hkj ▸ List.getElem_mem hk')
      simp [haj, hkj]
      omega
    · simp [haj, hkj]
    · simp [haj, hkj]
    · simp [haj, hkj]

private lemma classCount_append_singleton {K : ℕ} (u : List (Fin K)) (i : Fin K) :
    classCount (u ++ [i]) = Function.update (classCount u) i (classCount u i + 1) := by
  ext j
  simp only [classCount_apply, List.count_append, List.count_singleton, Function.update_apply,
    beq_iff_eq]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma classCount_eraseIdx {K : ℕ} (u : List (Fin K)) {k : ℕ} (hk : k < u.length) :
    classCount (u.eraseIdx k) =
      Function.update (classCount u) (u[k]) (classCount u (u[k]) - 1) := by
  ext j
  simp only [classCount_apply, Function.update_apply]
  rw [count_eraseIdx_eq u k hk j]
  by_cases h : j = u[k]
  · simp [h]
  · simp [h, Ne.symm h]

/-- Pathwise coupling invariance for `coupledStep`: when `y = classCount u` and total server
demand satisfies `∑ i, m_i * y_i ≤ n`, all jobs are in service and `(coupledStep Q u y θ).2`
agrees identically with `classCount (coupledStep Q u y θ).1`. -/
theorem coupledStep_snd_eq_classCount {K : ℕ} (Q : MultiServerFCFS K)
    {u : List (Fin K)} {y : Fin K → ℕ} (hy : classCount u = y)
    (hcap : ∑ i : Fin K, Q.m i * y i ≤ Q.n) (θ : ℝ) :
    (coupledStep Q u y θ).2 = classCount (coupledStep Q u y θ).1 := by
  rw [coupledStep_def]
  have htot : totalServers Q.m u ≤ Q.n := by
    rw [← sum_mul_count_eq_totalServers]
    simpa [← hy] using hcap
  have hsp : servicePrefix Q u = u := servicePrefix_eq_self_of_totalServers_le Q htot
  have hin : ∀ i : Fin K, inServiceCount Q u i = y i := fun i ↦ by
    rw [inServiceCount_apply, hsp, ← classCount_apply, hy]
  have hm_le : ∀ i : Fin K, Q.m i * y i ≤ Q.n := fun i ↦
    (Finset.single_le_sum (f := fun j ↦ Q.m j * y j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans hcap
  have hrate_eq : ∀ i : Fin K,
      auxDepRate Q i (y i) / Q.unifRate =
        (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate) := fun i ↦ by
    rw [auxDepRate_eq_mul_of_le Q (hm_le i), hin i]
    ring
  by_cases harr : ∃ i : Fin K, θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i)
  · obtain ⟨i, hi⟩ := harr
    rw [uStep_of_mem_arr Q u hi, yStep_of_mem_arr Q y hi, classCount_append_singleton, hy]
  · push Not at harr
    by_cases hdep : ∃ i : Fin K,
        θ ∈ Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate)
    · obtain ⟨i, hi⟩ := hdep
      have hi' : θ ∈ Set.Ioc (depLo Q i)
          (depLo Q i + ((inServiceIndices Q u i).length : ℝ) * (Q.mu i / Q.unifRate)) := by
        rwa [inServiceIndices_length, ← hrate_eq i]
      obtain ⟨r, hr⟩ := (mem_Ioc_add_mul_iff (div_pos (Q.mu_pos i) Q.unifRate_pos)
        (inServiceIndices Q u i).length).mp hi'
      rw [uStep_of_mem_depSlice Q u r hr, yStep_of_mem_dep Q y hi]
      have hk_lt : (inServiceIndices Q u i)[r].1 < u.length :=
        (inServiceIndices Q u i)[r].2.trans_le (servicePrefix_length_le Q u)
      have hget : u[(inServiceIndices Q u i)[r].1]'hk_lt = i := by
        have hsp_get : (servicePrefix Q u)[(inServiceIndices Q u i)[r].1]'
            (inServiceIndices Q u i)[r].2 = u[(inServiceIndices Q u i)[r].1]'hk_lt :=
          getElem_servicePrefix_eq Q u (inServiceIndices Q u i)[r]
        rw [← hsp_get]
        exact getElem_inServiceIndices_get Q u i r
      rw [classCount_eraseIdx u hk_lt, hget, hy]
    · push Not at hdep
      have hdep_u : ∀ i : Fin K, θ ∉ Set.Ioc (depLo Q i)
          (depLo Q i + (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate)) := fun i ↦ by
        rw [← hrate_eq i]
        exact hdep i
      rw [uStep_eq_self_of_outside Q u harr hdep_u, yStep_eq_self_of_outside Q y harr hdep, hy]

/-! ### 3. Measurability and Exact Transition Kernel Match -/

/-- Currying measurability helper for countable left domain. -/
theorem measurable_uncurry_of_countable_left {α β γ : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ a : α, Measurable (f a)) :
    Measurable (Function.uncurry f) := by
  intro s hs
  have hpre : Function.uncurry f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((f a) ⁻¹' s) := by
    ext ⟨a, b⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hf a hs)

/-- Measurability of evaluating a sequence of random variables at a measurable `ℕ`-valued index. -/
theorem measurable_eval_natIndex {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : α → ℕ → β} (hF : ∀ k : ℕ, Measurable (fun a ↦ F a k))
    {N : α → ℕ} (hN : Measurable N) :
    Measurable (fun a ↦ F a (N a)) := by
  intro s hs
  have hpre : (fun a ↦ F a (N a)) ⁻¹' s = ⋃ k : ℕ, ({a | N a = k} ∩ {a | F a k ∈ s}) := by
    ext a
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (hN (measurableSet_singleton k)).inter (hF k hs)

private lemma measurable_of_countable_preimage_singleton {α β : Type*}
    [MeasurableSpace α] [Countable β] [MeasurableSpace β]
    {f : α → β} (hf : ∀ b : β, MeasurableSet (f ⁻¹' {b})) :
    Measurable f := by
  intro s _
  have hpre : f ⁻¹' s = ⋃ b ∈ s, f ⁻¹' {b} := by
    ext a
    simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ hf b

/-- Measurability of `(u, θ) ↦ uStep Q u θ`. -/
theorem measurable_uStep {K : ℕ} (Q : MultiServerFCFS K) :
    Measurable (Function.uncurry (uStep Q)) := by
  classical
  refine measurable_uncurry_of_countable_left fun u ↦ ?_
  refine measurable_of_countable_preimage_singleton fun v ↦ ?_
  let A (i : Fin K) : Set ℝ := Set.Ioc (arrLo Q i) (arrHi Q i)
  let B (p : Σ i : Fin K, Fin (inServiceIndices Q u i).length) : Set ℝ :=
    Set.Ioc (depLo Q p.1 + (p.2.1 : ℝ) * (Q.mu p.1 / Q.unifRate))
      (depLo Q p.1 + ((p.2.1 : ℝ) + 1) * (Q.mu p.1 / Q.unifRate))
  let D (i : Fin K) : Set ℝ :=
    Set.Ioc (depLo Q i) (depLo Q i + (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate))
  have hpre : (uStep Q u) ⁻¹' {v} =
      (⋃ i ∈ Finset.univ.filter (fun i : Fin K ↦ v = u ++ [i]), A i) ∪
      (⋃ p ∈ (Finset.univ : Finset (Σ i : Fin K, Fin (inServiceIndices Q u i).length)).filter
        (fun p ↦ v = u.eraseIdx ((inServiceIndices Q u p.1)[p.2].1)), B p) ∪
      (if v = u then (⋃ i : Fin K, A i)ᶜ ∩ (⋃ i : Fin K, D i)ᶜ else ∅) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hstep
      by_cases harr : ∃ i : Fin K, θ ∈ A i
      · obtain ⟨i, hi⟩ := harr
        rw [uStep_of_mem_arr Q u hi] at hstep
        exact Or.inl (Or.inl ⟨i, hstep.symm, hi⟩)
      · push Not at harr
        by_cases hdep : ∃ i : Fin K, θ ∈ D i
        · obtain ⟨i, hi⟩ := hdep
          have hi' : θ ∈ Set.Ioc (depLo Q i)
              (depLo Q i + ((inServiceIndices Q u i).length : ℝ) * (Q.mu i / Q.unifRate)) := by
            rwa [inServiceIndices_length]
          obtain ⟨r, hr⟩ := (mem_Ioc_add_mul_iff (div_pos (Q.mu_pos i) Q.unifRate_pos) _).mp hi'
          rw [uStep_of_mem_depSlice Q u r hr] at hstep
          exact Or.inl (Or.inr ⟨⟨i, r⟩, hstep.symm, hr⟩)
        · push Not at hdep
          rw [uStep_eq_self_of_outside Q u harr hdep] at hstep
          right
          split_ifs with hvu
          · simp [harr, hdep]
          · exact absurd hstep.symm hvu
    · rintro ((⟨i, hvi, hi⟩ | ⟨⟨i, r⟩, hvi, hr⟩) | hself)
      · rw [uStep_of_mem_arr Q u hi, hvi]
      · rw [uStep_of_mem_depSlice Q u r hr, hvi]
      · split_ifs at hself with hvu
        · simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hself
          rw [uStep_eq_self_of_outside Q u hself.1 hself.2, hvu]
        · exact hself.elim
  rw [hpre]
  refine ((Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc).union
    (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc)).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc).compl.inter
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc).compl
  · exact MeasurableSet.empty

/-- Measurability of `(y, θ) ↦ yStep Q y θ`. -/
theorem measurable_yStep {K : ℕ} (Q : MultiServerFCFS K) :
    Measurable (Function.uncurry (yStep Q)) := by
  classical
  refine measurable_uncurry_of_countable_left fun y ↦ ?_
  refine measurable_of_countable_preimage_singleton fun y' ↦ ?_
  let A (i : Fin K) : Set ℝ := Set.Ioc (arrLo Q i) (arrHi Q i)
  let D (i : Fin K) : Set ℝ := Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate)
  have hpre : (yStep Q y) ⁻¹' {y'} =
      (⋃ i ∈ Finset.univ.filter (fun i : Fin K ↦ y' = Function.update y i (y i + 1)), A i) ∪
      (⋃ i ∈ Finset.univ.filter (fun i : Fin K ↦ y' = Function.update y i (y i - 1)), D i) ∪
      (if y' = y then (⋃ i : Fin K, A i)ᶜ ∩ (⋃ i : Fin K, D i)ᶜ else ∅) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hstep
      by_cases harr : ∃ i : Fin K, θ ∈ A i
      · obtain ⟨i, hi⟩ := harr
        rw [yStep_of_mem_arr Q y hi] at hstep
        exact Or.inl (Or.inl ⟨i, hstep.symm, hi⟩)
      · push Not at harr
        by_cases hdep : ∃ i : Fin K, θ ∈ D i
        · obtain ⟨i, hi⟩ := hdep
          rw [yStep_of_mem_dep Q y hi] at hstep
          exact Or.inl (Or.inr ⟨i, hstep.symm, hi⟩)
        · push Not at hdep
          rw [yStep_eq_self_of_outside Q y harr hdep] at hstep
          right
          split_ifs with hyy
          · simp [harr, hdep]
          · exact absurd hstep.symm hyy
    · rintro ((⟨i, hyi, hi⟩ | ⟨i, hyi, hi⟩) | hself)
      · rw [yStep_of_mem_arr Q y hi, hyi]
      · rw [yStep_of_mem_dep Q y hi, hyi]
      · split_ifs at hself with hyy
        · simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hself
          rw [yStep_eq_self_of_outside Q y hself.1 hself.2, hyy]
        · exact hself.elim
  rw [hpre]
  refine ((Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc).union
    (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc)).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc).compl.inter
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc).compl
  · exact MeasurableSet.empty

/-- Joint measurability of `((u, y), θ) ↦ coupledStep Q u y θ`. -/
theorem measurable_coupledStep {K : ℕ} (Q : MultiServerFCFS K) :
    Measurable (fun p : (List (Fin K) × (Fin K → ℕ)) × ℝ ↦ coupledStep Q p.1.1 p.1.2 p.2) := by
  have hu : Measurable (fun p : (List (Fin K) × (Fin K → ℕ)) × ℝ ↦ uStep Q p.1.1 p.2) :=
    (measurable_uStep Q).comp (measurable_fst.fst.prodMk measurable_snd)
  have hy : Measurable (fun p : (List (Fin K) × (Fin K → ℕ)) × ℝ ↦ yStep Q p.1.2 p.2) :=
    (measurable_yStep Q).comp (measurable_fst.snd.prodMk measurable_snd)
  simp_rw [coupledStep_def]
  exact hu.prodMk hy

/-- Measurability of `θ ↦ arrStep Q i θ`. -/
theorem measurable_arrStep {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    Measurable (arrStep Q i) := by
  classical
  unfold arrStep
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

/-- Measurability of `(y, θ) ↦ auxDepStep Q i y θ`. -/
theorem measurable_auxDepStep {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) :
    Measurable (fun p : (Fin K → ℕ) × ℝ ↦ auxDepStep Q i p.1 p.2) := by
  change Measurable (Function.uncurry fun y θ ↦ auxDepStep Q i y θ)
  refine measurable_uncurry_of_countable_left (γ := ℕ) fun y ↦ ?_
  classical
  unfold auxDepStep
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

/-- Pushforward of `volume.restrict (Ioc 0 1)` along `uStep Q u` equals
`unifKernel (qRate Q) Q.unifRate u`. -/
theorem map_uStep_eq_unifKernel {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (uStep Q u) =
      unifKernel (qRate Q) Q.unifRate u := by
  let _ := isProbabilityMeasure_unitIoc
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hu_m : Measurable (uStep Q u) :=
    (measurable_uStep Q).comp (measurable_const.prodMk measurable_id)
  have _ : IsProbabilityMeasure (μ₀.map (uStep Q u)) :=
    (Measure.isProbabilityMeasure_map_iff hu_m.aemeasurable).mpr inferInstance
  have _ : IsMarkovKernel (unifKernel (qRate Q) Q.unifRate) :=
    isMarkovKernel_unifKernel (isUniformizableRate_qRate Q)
  change μ₀.map (uStep Q u) = unifKernel (qRate Q) Q.unifRate u
  rw [Measure.ext_iff_singleton]
  have hne : ∀ v : List (Fin K), v ≠ u →
      (μ₀.map (uStep Q u)) {v} = unifKernel (qRate Q) Q.unifRate u {v} := by
    intro v hvu
    rw [Measure.map_apply hu_m (measurableSet_singleton v), unifKernel_apply_singleton,
      unifMatrix_of_ne (qRate Q) Q.unifRate hvu, qRate_apply, add_div, Finset.sum_div,
      Finset.sum_div]
    have hpre_eq : (uStep Q u) ⁻¹' {v} =
        (⋃ i ∈ Finset.univ.filter (fun i : Fin K ↦ v = u ++ [i]),
          Set.Ioc (arrLo Q i) (arrHi Q i)) ∪
        (⋃ p ∈ (Finset.univ : Finset (Σ i : Fin K, Fin (inServiceIndices Q u i).length)).filter
            (fun p ↦ v = u.eraseIdx ((inServiceIndices Q u p.1)[p.2].1)),
          Set.Ioc (depLo Q p.1 + (p.2.1 : ℝ) * (Q.mu p.1 / Q.unifRate))
            (depLo Q p.1 + ((p.2.1 : ℝ) + 1) * (Q.mu p.1 / Q.unifRate))) := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hstep
        by_cases harr : ∃ i : Fin K, θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i)
        · obtain ⟨i, hi⟩ := harr
          rw [uStep_of_mem_arr Q u hi] at hstep
          exact Or.inl ⟨i, hstep.symm, hi⟩
        · push Not at harr
          by_cases hdep : ∃ i : Fin K, θ ∈ Set.Ioc (depLo Q i)
              (depLo Q i + (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate))
          · obtain ⟨i, hi⟩ := hdep
            rw [← inServiceIndices_length Q u i, mem_Ioc_add_mul_iff
              (div_pos (Q.mu_pos i) Q.unifRate_pos)] at hi
            obtain ⟨r, hr⟩ := hi
            rw [uStep_of_mem_depSlice Q u r hr] at hstep
            exact Or.inr ⟨⟨i, r⟩, hstep.symm, hr⟩
          · push Not at hdep
            rw [uStep_eq_self_of_outside Q u harr hdep] at hstep
            exact absurd hstep.symm hvu
      · rintro (⟨i, hvi, hi⟩ | ⟨⟨i, r⟩, hvi, hr⟩)
        · rw [uStep_of_mem_arr Q u hi, hvi]
        · rw [uStep_of_mem_depSlice Q u r hr, hvi]
    have hdisj_arr : PairwiseDisjoint
        (↑(Finset.univ.filter (fun i : Fin K ↦ v = u ++ [i])) : Set (Fin K))
        (fun i ↦ Set.Ioc (arrLo Q i) (arrHi Q i)) :=
      fun _ _ _ _ hij ↦ Ioc_arr_disjoint Q hij
    have hslice_sub : ∀ (i : Fin K) (r : Fin (inServiceIndices Q u i).length),
        Set.Ioc (depLo Q i + (r.1 : ℝ) * (Q.mu i / Q.unifRate))
          (depLo Q i + ((r.1 : ℝ) + 1) * (Q.mu i / Q.unifRate)) ⊆
        Set.Ioc (depLo Q i) (depHi Q i) := fun i r ↦ by
      refine Set.Ioc_subset_Ioc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (Q.mu_pos i).le Q.unifRate_pos.le))) ?_
      have h1 : ((r.1 : ℝ) + 1) * (Q.mu i / Q.unifRate) ≤
            (inServiceCount Q u i : ℝ) * (Q.mu i / Q.unifRate) := by
        rw [← inServiceIndices_length Q u i]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast r.2)
          (div_nonneg (Q.mu_pos i).le Q.unifRate_pos.le)
      exact (add_le_add_right h1 _).trans (depLo_add_inService_le_depHi Q u i)
    have hdisj_dep : PairwiseDisjoint
        (↑((Finset.univ : Finset (Σ i : Fin K, Fin (inServiceIndices Q u i).length)).filter
          (fun p ↦ v = u.eraseIdx ((inServiceIndices Q u p.1)[p.2].1))) :
          Set (Σ i : Fin K, Fin (inServiceIndices Q u i).length))
        (fun p ↦ Set.Ioc (depLo Q p.1 + (p.2.1 : ℝ) * (Q.mu p.1 / Q.unifRate))
          (depLo Q p.1 + ((p.2.1 : ℝ) + 1) * (Q.mu p.1 / Q.unifRate))) := by
      rintro ⟨i₁, r₁⟩ _ ⟨i₂, r₂⟩ _ hne
      by_cases hi : i₁ = i₂
      · subst hi
        have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (congrArg (Sigma.mk i₁) h)
        exact Ioc_slice_disjoint (div_pos (Q.mu_pos i₁) Q.unifRate_pos) hr_ne
      · exact (Ioc_dep_disjoint Q hi).mono (hslice_sub i₁ r₁) (hslice_sub i₂ r₂)
    have hdisj_ad : Disjoint
        (⋃ i ∈ Finset.univ.filter (fun i : Fin K ↦ v = u ++ [i]),
          Set.Ioc (arrLo Q i) (arrHi Q i))
        (⋃ p ∈ (Finset.univ : Finset (Σ i : Fin K, Fin (inServiceIndices Q u i).length)).filter
            (fun p ↦ v = u.eraseIdx ((inServiceIndices Q u p.1)[p.2].1)),
          Set.Ioc (depLo Q p.1 + (p.2.1 : ℝ) * (Q.mu p.1 / Q.unifRate))
            (depLo Q p.1 + ((p.2.1 : ℝ) + 1) * (Q.mu p.1 / Q.unifRate))) := by
      simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      intro ⟨i₂, r⟩ _ i₁ _
      exact (Ioc_arr_disjoint_dep Q i₁ i₂).mono_right (hslice_sub i₂ r)
    rw [hpre_eq,
      measure_union hdisj_ad (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc),
      measure_biUnion_finset hdisj_arr (fun _ _ ↦ measurableSet_Ioc),
      measure_biUnion_finset hdisj_dep (fun _ _ ↦ measurableSet_Ioc)]
    have harr_meas : ∀ i : Fin K,
        μ₀ (Set.Ioc (arrLo Q i) (arrHi Q i)) = ENNReal.ofReal (Q.arrivalRate i / Q.unifRate) := by
      intro i
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_arr_subset_Ioc_unit Q i), Real.volume_Ioc, arrHi,
        add_sub_cancel_left]
    have hdep_meas : ∀ p : Σ i : Fin K, Fin (inServiceIndices Q u i).length,
        μ₀ (Set.Ioc (depLo Q p.1 + (p.2.1 : ℝ) * (Q.mu p.1 / Q.unifRate))
          (depLo Q p.1 + ((p.2.1 : ℝ) + 1) * (Q.mu p.1 / Q.unifRate))) =
          ENNReal.ofReal (Q.mu p.1 / Q.unifRate) := by
      rintro ⟨i, r⟩
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr ((hslice_sub i r).trans (Ioc_dep_subset_Ioc_unit Q i)),
        Real.volume_Ioc]
      congr 1
      ring
    simp_rw [harr_meas, hdep_meas]
    have harr_nn : ∀ i : Fin K,
        0 ≤ (if v = u ++ [i] then Q.arrivalRate i else 0) / Q.unifRate := fun i ↦ by
      split_ifs
      · exact div_nonneg (Q.arrivalRate_nonneg i) Q.unifRate_pos.le
      · simp
    have hdep_nn : ∀ k : Fin (servicePrefix Q u).length,
        0 ≤ (if v = u.eraseIdx k.1 then Q.mu ((servicePrefix Q u)[k]) else 0) / Q.unifRate :=
      fun k ↦ by
        split_ifs
        · exact div_nonneg (Q.mu_pos _).le Q.unifRate_pos.le
        · simp
    have hsum_arr : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ v = u ++ [i]),
        ENNReal.ofReal (Q.arrivalRate i / Q.unifRate) =
        ENNReal.ofReal
          (∑ i : Fin K, (if v = u ++ [i] then Q.arrivalRate i else 0) / Q.unifRate) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ harr_nn i, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    have hsum_dep :
        ∑ p ∈ (Finset.univ : Finset (Σ i : Fin K, Fin (inServiceIndices Q u i).length)).filter
          (fun p ↦ v = u.eraseIdx ((inServiceIndices Q u p.1)[p.2].1)),
          ENNReal.ofReal (Q.mu p.1 / Q.unifRate) =
        ENNReal.ofReal (∑ k : Fin (servicePrefix Q u).length,
          (if v = u.eraseIdx k.1 then Q.mu ((servicePrefix Q u)[k]) else 0) / Q.unifRate) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hdep_nn k, Finset.sum_filter]
      let toFun : (Σ i : Fin K, Fin (inServiceIndices Q u i).length) →
          Fin (servicePrefix Q u).length := fun p ↦ (inServiceIndices Q u p.1)[p.2]
      have hto_inj : Function.Injective toFun := by
        rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
        have hget1 := getElem_inServiceIndices_get Q u i₁ r₁
        have hget2 := getElem_inServiceIndices_get Q u i₂ r₂
        have hi : i₁ = i₂ := by
          rw [← hget1, ← hget2]
          congr 1
        subst hi
        congr 1
        have hval := (inServiceIndices_nodup Q u i₁).getElem_inj_iff.mp heq
        exact Fin.ext hval
      have hto_surj : Function.Surjective toFun := fun k ↦ by
        let i := (servicePrefix Q u)[k]
        have hmem : k ∈ inServiceIndices Q u i := (mem_inServiceIndices_iff Q u i k).mpr rfl
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨i, ⟨r, hr⟩⟩, hget⟩
      let e := Equiv.ofBijective toFun ⟨hto_inj, hto_surj⟩
      have he_eq : ∀ p, e p = (inServiceIndices Q u p.1)[p.2] ∧ (servicePrefix Q u)[e p] = p.1 :=
        fun p ↦ ⟨rfl, getElem_inServiceIndices_get Q u p.1 p.2⟩
      rw [← Equiv.sum_comp e (fun k : Fin (servicePrefix Q u).length ↦ ENNReal.ofReal
        ((if v = u.eraseIdx k.1 then Q.mu (servicePrefix Q u)[k] else 0) / Q.unifRate))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(he_eq p).2, (he_eq p).1]
      split_ifs with h
      · rfl
      · simp
    rw [hsum_arr, hsum_dep, ← ENNReal.ofReal_add
      (Finset.sum_nonneg fun i _ ↦ harr_nn i) (Finset.sum_nonneg fun k _ ↦ hdep_nn k)]
  intro v
  rcases ne_or_eq v u with hvu | rfl
  · exact hne v hvu
  · have hsum_compl : ∀ (ν : Measure (List (Fin K))) [IsProbabilityMeasure ν],
        ν {v} + ∑' w : {w : List (Fin K) // w ≠ v}, ν {w.1} = 1 := fun ν _ ↦ by
      have htot := Measure.tsum_indicator_apply_singleton ν ({v}ᶜ : Set _)
        (measurableSet_singleton v).compl
      have hcompl : ν {v} + ν ({v}ᶜ) = 1 := by
        rw [← measure_union disjoint_compl_right (measurableSet_singleton v).compl,
          Set.union_compl_self, measure_univ]
      rw [← hcompl]
      congr 1
      have hsub : (∑' w : {w : List (Fin K) // w ≠ v}, ν {w.1}) =
          ∑' x : List (Fin K), ({v}ᶜ : Set (List (Fin K))).indicator (fun y ↦ ν {y}) x := by
        rw [← tsum_subtype ({v}ᶜ : Set (List (Fin K))) (fun y ↦ ν {y})]
        rfl
      exact hsub.trans htot
    have hsum1 := hsum_compl (μ₀.map (uStep Q v))
    have hsum2 := hsum_compl (unifKernel (qRate Q) Q.unifRate v)
    have heq_sum :
        ∑' w : {w : List (Fin K) // w ≠ v}, (μ₀.map (uStep Q v)) {w.1} =
        ∑' w : {w : List (Fin K) // w ≠ v}, unifKernel (qRate Q) Q.unifRate v {w.1} :=
      tsum_congr fun w ↦ hne w.1 w.2
    have hfin : ∑' w : {w : List (Fin K) // w ≠ v}, unifKernel (qRate Q) Q.unifRate v {w.1} ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_add_self hsum2)
    rw [heq_sum] at hsum1
    exact (ENNReal.add_left_inj hfin).mp (hsum1.trans hsum2.symm)

/-- Marginal transition law of `(coupledStep Q u y ·).1` under `volume.restrict (Ioc 0 1)`
equals `unifKernel (qRate Q) Q.unifRate u`. -/
theorem map_coupledStep_fst_eq_unifKernel {K : ℕ} (Q : MultiServerFCFS K)
    (u : List (Fin K)) (y : Fin K → ℕ) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (fun θ ↦ (coupledStep Q u y θ).1) =
      unifKernel (qRate Q) Q.unifRate u := by
  simpa only [coupledStep_def] using map_uStep_eq_unifKernel Q u

end Papers.arxiv_2011_10521
