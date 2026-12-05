module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Satoshi
   Handa, Katsuhiro Kamakura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai, "Mixing time
   and simulated annealing for the stochastic cellular automata", arXiv:2007.11287 (v5),
   https://arxiv.org/abs/2007.11287. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_11287.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries

/-!
# Simulated Annealing and Inhomogeneous Ergodicity for Stochastic Cellular Automata

Dobrushin ergodic coefficient contraction, weak and strong ergodicity for time-inhomogeneous
finite Markov chains, monotonicity and telescoping variation of the bivariate SCA equilibrium
measure, and weak convergence of simulated annealing under a logarithmic cooling schedule to the
uniform distribution over Ising ground states, together with order-preserving closeness bounds.

## Main declarations

* `Papers.arxiv_2007_11287.dobrushinErgodicCoeff`: Dobrushin ergodic coefficient $\delta(P)$,
  min-overlap identity `dobrushinErgodicCoeff_eq_one_sub_min`, total-variation contraction
  `tvDistVec_vecMul_sub_le`, and submultiplicativity `dobrushinErgodicCoeff_mul_le`.
* `Papers.arxiv_2007_11287.inhomogTransition`: time-inhomogeneous transition matrix product
  $P_j P_{j+1} \cdots P_n$, weak ergodicity `tendsto_dobrushinErgodicCoeff_inhomogTransition`,
  and strong ergodicity `exists_isProbDist_tendsto_inhomogTransition`.
* `Papers.arxiv_2007_11287.scaJointDist`: bivariate SCA equilibrium law $\mu_\beta(\sigma,\tau)$,
  temperature derivative `hasDerivAt_scaJointDist`, telescoping variation
  `summable_tvDistVec_scaEquilibrium`, equilibrium convergence
  `tendsto_scaEquilibrium_uniformGroundStateDist`, harmonic Dobrushin divergence
  `not_summable_one_sub_dobrushin_coolingSchedule`, and simulated annealing convergence
  `tendsto_inhomog_scaMatrix_uniformGroundStateDist`.
* `Papers.arxiv_2007_11287.hamiltonianRange`, `Papers.arxiv_2007_11287.IsOrderPreservingClose`:
  $\varepsilon$-closeness in the sense of order preservation, sufficient pinning bounds
  `isOrderPreservingClose_of_pinning_ge` and `isOrderPreservingClose_of_literal_lowerbd`, and
  sign-negativity witness `literal_lowerbd_neg_at_zero`.

## Source correspondence

`sca.tex` (`arXiv:2007.11287v5`):
* Eq. (3.1): `dobrushinErgodicCoeff`,
  `dobrushinErgodicCoeff_eq_one_sub_min`.
* Proposition 3.1 (`\label{prp:ergodicity}`, Eqs. 3.2–3.5): `inhomogTransition`,
  `tendsto_dobrushinErgodicCoeff_inhomogTransition`,
  `exists_isProbDist_tendsto_inhomogTransition`.
* Theorem 3.2 (`\label{thm:SAforSCA}`, Eqs. 3.6–3.15): `scaJointDist`, `hasDerivAt_scaJointDist`,
  `summable_tvDistVec_scaEquilibrium`, `tendsto_scaEquilibrium_uniformGroundStateDist`,
  `scaMatrix_ge_exp_neg_coolingConst`, `not_summable_one_sub_dobrushin_coolingSchedule`,
  `tendsto_inhomog_scaMatrix_uniformGroundStateDist`.
* Remark 3.3(iii) (`\label{rmk:SAforSCA}`, Eqs. 3.16–3.17): `hamiltonianRange`,
  `IsOrderPreservingClose`, `isOrderPreservingClose_of_pinning_ge`,
  `isOrderPreservingClose_of_literal_lowerbd`, `literal_lowerbd_neg_at_zero`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2007_11287

private lemma tendsto_finset_sum' {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma prod_le_prod' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (le_trans (hf i (Finset.mem_insert_self i s)) (hfg i (Finset.mem_insert_self i s)))

private lemma tendsto_neg_mul_const_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun b : ℝ ↦ -b * c) atTop atBot := by
  rw [Filter.tendsto_atTop_atBot]
  intro C
  refine ⟨(-C) / c, fun b hb ↦ ?_⟩
  have h1 : -C ≤ b * c := (div_le_iff₀ hc).mp hb
  linarith

section Dobrushin

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Dobrushin ergodic coefficient
$\delta(P) = \max_{x, y} \|P(x, \cdot) - P(y, \cdot)\|_{\mathrm{TV}}$ of a finite transition
matrix. -/
@[expose] noncomputable def dobrushinErgodicCoeff (P : Matrix S S ℝ) : ℝ :=
  univ.sup' univ_nonempty fun p : S × S ↦ tvDistVec (P p.1) (P p.2)

lemma dobrushinErgodicCoeff_def (P : Matrix S S ℝ) :
    dobrushinErgodicCoeff P = univ.sup' univ_nonempty fun p : S × S ↦ tvDistVec (P p.1) (P p.2) :=
  rfl

lemma dobrushinErgodicCoeff_apply (P : Matrix S S ℝ) :
    dobrushinErgodicCoeff P = univ.sup' univ_nonempty fun p : S × S ↦ tvDistVec (P p.1) (P p.2) :=
  rfl

lemma tvDistVec_row_le_dobrushinErgodicCoeff (P : Matrix S S ℝ) (x y : S) :
    tvDistVec (P x) (P y) ≤ dobrushinErgodicCoeff P :=
  le_sup' (fun p : S × S ↦ tvDistVec (P p.1) (P p.2)) (mem_univ (x, y))

lemma dobrushinErgodicCoeff_nonneg (P : Matrix S S ℝ) : 0 ≤ dobrushinErgodicCoeff P := by
  obtain ⟨x⟩ := ‹Nonempty S›
  exact (tvDistVec_self (P x)).symm.trans_le (tvDistVec_row_le_dobrushinErgodicCoeff P x x)

lemma dobrushinErgodicCoeff_le_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    dobrushinErgodicCoeff P ≤ 1 :=
  sup'_le _ _ fun p _ ↦ tvDistVec_le_one ⟨fun τ ↦ hP.nonneg p.1 τ, hP.row_sum p.1⟩
    ⟨fun τ ↦ hP.nonneg p.2 τ, hP.row_sum p.2⟩

/-- Min-overlap representation $\delta(P) = 1 - \min_{x, y} \sum_z \min(P(x, z), P(y, z))$ for a
row-stochastic matrix. -/
theorem dobrushinErgodicCoeff_eq_one_sub_min {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    dobrushinErgodicCoeff P =
      1 - univ.inf' univ_nonempty fun p : S × S ↦ ∑ τ : S, min (P p.1 τ) (P p.2 τ) := by
  let f : S × S → ℝ := fun p ↦ ∑ τ : S, min (P p.1 τ) (P p.2 τ)
  have hrow (p : S × S) : tvDistVec (P p.1) (P p.2) = 1 - f p :=
    tvDistVec_eq_one_sub_sum_min ⟨fun τ ↦ hP.nonneg p.1 τ, hP.row_sum p.1⟩
      ⟨fun τ ↦ hP.nonneg p.2 τ, hP.row_sum p.2⟩
  refine le_antisymm (sup'_le _ _ fun p _ ↦ ?_) ?_
  · rw [hrow p]; exact sub_le_sub_left (inf'_le f (mem_univ p)) 1
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_inf' _ _ fun p _ ↦ ?_
    have hp := tvDistVec_row_le_dobrushinErgodicCoeff P p.1 p.2
    rw [hrow p] at hp; linarith

/-- Total-variation contraction
$\|\mu P - \nu P\|_{\mathrm{TV}} \le \delta(P)\|\mu - \nu\|_{\mathrm{TV}}$ for signed vectors of
equal total mass. -/
theorem tvDistVec_vecMul_sub_le (P : Matrix S S ℝ) {μ ν : S → ℝ}
    (heq : ∑ x : S, μ x = ∑ x : S, ν x) :
    tvDistVec (μ ᵥ* P) (ν ᵥ* P) ≤ dobrushinErgodicCoeff P * tvDistVec μ ν := by
  classical
  let d : S → ℝ := fun x ↦ μ x - ν x
  let A : Finset S := univ.filter fun x ↦ 0 ≤ d x
  have hd_sum : ∑ x : S, d x = 0 := by simp [d, sum_sub_distrib, heq]
  have hAc_sum : ∑ z ∈ Aᶜ, (-d z) = ∑ x ∈ A, d x := by
    rw [sum_neg_distrib]; linarith [sum_add_sum_compl A d]
  have hpos : ∀ x ∈ A, 0 ≤ d x := fun _ hx ↦ (mem_filter.mp hx).2
  have hneg : ∀ z ∈ Aᶜ, 0 ≤ -d z := fun z hz ↦ by
    have hnot : ¬ (0 ≤ d z) := fun h ↦ (mem_compl.mp hz) (mem_filter.mpr ⟨mem_univ z, h⟩)
    linarith
  have htv : tvDistVec μ ν = ∑ x ∈ A, d x := by
    have hsumA : ∑ x ∈ A, |μ x - ν x| = ∑ x ∈ A, d x :=
      sum_congr rfl fun x hx ↦ abs_of_nonneg (hpos x hx)
    have hsumAc : ∑ z ∈ Aᶜ, |μ z - ν z| = ∑ z ∈ Aᶜ, (-d z) :=
      sum_congr rfl fun z hz ↦ by rw [← abs_neg]; exact abs_of_nonneg (hneg z hz)
    rw [tvDistVec_apply, ← sum_add_sum_compl A (fun x ↦ |μ x - ν x|), hsumA, hsumAc, hAc_sum]
    ring
  set M : ℝ := ∑ x ∈ A, d x
  rcases eq_or_lt_of_le (sum_nonneg hpos) with hM0 | hMpos
  · have hμν : μ = ν := funext fun x ↦ sub_eq_zero.mp <| by
      by_cases hx : x ∈ A
      · exact (sum_eq_zero_iff_of_nonneg hpos).mp hM0.symm x hx
      · have := (sum_eq_zero_iff_of_nonneg hneg).mp (hAc_sum.trans hM0.symm) x (mem_compl.mpr hx)
        linarith
    subst hμν; simp
  · have hcoup (y : S) : M * ((μ ᵥ* P) y - (ν ᵥ* P) y) =
        ∑ x ∈ A, ∑ z ∈ Aᶜ, d x * (-d z) * (P x y - P z y) := by
      have hdiff : (μ ᵥ* P) y - (ν ᵥ* P) y =
          (∑ x ∈ A, d x * P x y) - ∑ z ∈ Aᶜ, (-d z) * P z y := by
        simp only [Matrix.vecMul, dotProduct, ← sum_sub_distrib, ← sub_mul]
        rw [← sum_add_sum_compl A (fun x ↦ d x * P x y),
          show ∑ z ∈ Aᶜ, d z * P z y = -∑ z ∈ Aᶜ, (-d z) * P z y by
            rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
        ring
      rw [hdiff, mul_sub]
      have hL : M * ∑ x ∈ A, d x * P x y = ∑ x ∈ A, ∑ z ∈ Aᶜ, d x * (-d z) * P x y := by
        rw [← hAc_sum, mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_comm, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      have hR : M * ∑ z ∈ Aᶜ, (-d z) * P z y = ∑ x ∈ A, ∑ z ∈ Aᶜ, d x * (-d z) * P z y := by
        rw [Finset.sum_comm, mul_sum]; refine sum_congr rfl fun z _ ↦ ?_
        dsimp [M]; rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hL, hR, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ ↦ by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    have hbound : M * tvDistVec (μ ᵥ* P) (ν ᵥ* P) ≤
        M * (dobrushinErgodicCoeff P * tvDistVec μ ν) := by
      calc M * tvDistVec (μ ᵥ* P) (ν ᵥ* P)
          = (1 / 2 : ℝ) * ∑ y : S, |M * ((μ ᵥ* P) y - (ν ᵥ* P) y)| := by
              rw [tvDistVec_apply, mul_left_comm, mul_sum]
              exact congrArg _ (sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_pos hMpos])
        _ ≤ (1 / 2 : ℝ) * ∑ y : S, ∑ x ∈ A, ∑ z ∈ Aᶜ, d x * (-d z) * |P x y - P z y| := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_) (by norm_num)
              rw [hcoup y]
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz ↦ ?_)
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hpos x hx) (hneg z hz))]
        _ = ∑ x ∈ A, ∑ z ∈ Aᶜ, d x * (-d z) * tvDistVec (P x) (P z) := by
              rw [sum_comm]; simp_rw [sum_comm (s := univ) (t := Aᶜ), tvDistVec_apply]
              rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
              rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by rw [← mul_sum]; ring
        _ ≤ ∑ x ∈ A, ∑ z ∈ Aᶜ, d x * (-d z) * dobrushinErgodicCoeff P :=
              sum_le_sum fun x hx ↦ sum_le_sum fun z hz ↦
                mul_le_mul_of_nonneg_left (tvDistVec_row_le_dobrushinErgodicCoeff P x z)
                  (mul_nonneg (hpos x hx) (hneg z hz))
        _ = M * (dobrushinErgodicCoeff P * tvDistVec μ ν) := by
              have h1 : ∑ x ∈ A, ∑ z ∈ Aᶜ, d x * (-d z) * dobrushinErgodicCoeff P =
                  (∑ x ∈ A, d x) * (∑ z ∈ Aᶜ, -d z) * dobrushinErgodicCoeff P := by
                simp_rw [← sum_mul, ← mul_sum]; rw [← sum_mul]
              rw [h1, hAc_sum, htv]; ring
    exact le_of_mul_le_mul_left hbound hMpos

/-- Submultiplicativity $\delta(P Q) \le \delta(P)\,\delta(Q)$ when $P$ is row-stochastic. -/
theorem dobrushinErgodicCoeff_mul_le {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    dobrushinErgodicCoeff (P * Q) ≤ dobrushinErgodicCoeff P * dobrushinErgodicCoeff Q := by
  refine sup'_le _ _ fun p _ ↦ ?_
  have hrow (x : S) : (P * Q) x = (P x) ᵥ* Q := by
    ext y; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hrow, hrow]
  calc tvDistVec ((P p.1) ᵥ* Q) ((P p.2) ᵥ* Q)
      ≤ dobrushinErgodicCoeff Q * tvDistVec (P p.1) (P p.2) :=
        tvDistVec_vecMul_sub_le Q ((hP.row_sum p.1).trans (hP.row_sum p.2).symm)
    _ ≤ dobrushinErgodicCoeff Q * dobrushinErgodicCoeff P :=
        mul_le_mul_of_nonneg_left (tvDistVec_row_le_dobrushinErgodicCoeff P p.1 p.2)
          (dobrushinErgodicCoeff_nonneg Q)
    _ = dobrushinErgodicCoeff P * dobrushinErgodicCoeff Q := mul_comm _ _

end Dobrushin

section InhomogeneousErgodicity

variable {S : Type*} [Fintype S] [DecidableEq S]

private noncomputable def inhomogAux (P : ℕ → Matrix S S ℝ) (j : ℕ) : ℕ → Matrix S S ℝ
  | 0 => 1
  | d + 1 => inhomogAux P j d * P (j + d)

/-- Forward inhomogeneous transition matrix product $P_j P_{j+1} \cdots P_n$. -/
noncomputable def inhomogTransition (P : ℕ → Matrix S S ℝ) (j n : ℕ) : Matrix S S ℝ :=
  inhomogAux P j (n + 1 - j)

lemma inhomogTransition_of_lt (P : ℕ → Matrix S S ℝ) {j n : ℕ} (h : n < j) :
    inhomogTransition P j n = 1 := by
  have h0 : n + 1 - j = 0 := by omega
  unfold inhomogTransition; rw [h0]; rfl

lemma inhomogTransition_succ_right (P : ℕ → Matrix S S ℝ) {j n : ℕ} (h : j ≤ n + 1) :
    inhomogTransition P j (n + 1) = inhomogTransition P j n * P (n + 1) := by
  have h1 : n + 1 + 1 - j = (n + 1 - j) + 1 := by omega
  have h2 : j + (n + 1 - j) = n + 1 := by omega
  unfold inhomogTransition
  rw [h1]
  change inhomogAux P j (n + 1 - j) * P (j + (n + 1 - j)) = _
  rw [h2]

lemma inhomogTransition_split (P : ℕ → Matrix S S ℝ) {j m n : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) :
    inhomogTransition P j n = inhomogTransition P j m * inhomogTransition P (m + 1) n := by
  induction n, hmn using Nat.le_induction with
  | base => rw [inhomogTransition_of_lt P (Nat.lt_succ_self m), Matrix.mul_one]
  | succ k hmk ih =>
    rw [inhomogTransition_succ_right P (by omega), ih,
      inhomogTransition_succ_right P (by omega), Matrix.mul_assoc]

lemma inhomogTransition_self (P : ℕ → Matrix S S ℝ) (j : ℕ) :
    inhomogTransition P j j = P j := by
  have h1 : j + 1 - j = 1 := by omega
  unfold inhomogTransition
  rw [h1]
  change (1 : Matrix S S ℝ) * P (j + 0) = P j
  rw [Nat.add_zero, Matrix.one_mul]

lemma isStochasticMatrix_inhomogTransition {P : ℕ → Matrix S S ℝ}
    (hP : ∀ k, IsStochasticMatrix (P k)) (j n : ℕ) :
    IsStochasticMatrix (inhomogTransition P j n) := by
  by_cases hjn : n < j
  · rw [inhomogTransition_of_lt P hjn]; exact isStochasticMatrix_one
  · push Not at hjn
    induction n, hjn using Nat.le_induction with
    | base => rw [inhomogTransition_self]; exact hP j
    | succ k hjk ih =>
      rw [inhomogTransition_succ_right P (by omega)]; exact ih.mul (hP (k + 1))

lemma dobrushinErgodicCoeff_inhomogTransition_le [Nonempty S] {P : ℕ → Matrix S S ℝ}
    (hP : ∀ k, IsStochasticMatrix (P k)) {j m n : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) :
    dobrushinErgodicCoeff (inhomogTransition P j n) ≤
      dobrushinErgodicCoeff (inhomogTransition P j m) *
        dobrushinErgodicCoeff (inhomogTransition P (m + 1) n) := by
  rw [inhomogTransition_split P hjm hmn]
  exact dobrushinErgodicCoeff_mul_le (isStochasticMatrix_inhomogTransition hP j m)

/-- Weak ergodicity: divergence of $\sum_j (1 - \delta(P_{n_j} \cdots P_{n_{j+1}-1}))$ forces
$\delta(P_j \cdots P_n) \to 0$ as $n \to \infty$. -/
theorem tendsto_dobrushinErgodicCoeff_inhomogTransition [Nonempty S] {P : ℕ → Matrix S S ℝ}
    (hP : ∀ k, IsStochasticMatrix (P k)) {subseq : ℕ → ℕ} (hsub : StrictMono subseq)
    (hsub0 : 1 ≤ subseq 0)
    (hdiv : ¬ Summable fun j ↦
      1 - dobrushinErgodicCoeff (inhomogTransition P (subseq j) (subseq (j + 1) - 1)))
    {j : ℕ} (_hj : 1 ≤ j) :
    Tendsto (fun n ↦ dobrushinErgodicCoeff (inhomogTransition P j n)) atTop (𝓝 0) := by
  obtain ⟨K', hK'⟩ := (hsub.tendsto_atTop.eventually (eventually_ge_atTop j)).exists
  let K := K' + 1
  have hK : j < subseq K := lt_of_le_of_lt hK' (hsub (Nat.lt_succ_self K'))
  let a : ℕ → ℝ := fun m ↦
    dobrushinErgodicCoeff (inhomogTransition P (subseq m) (subseq (m + 1) - 1))
  have ha_nonneg (m : ℕ) : 0 ≤ a m := dobrushinErgodicCoeff_nonneg _
  have ha_le_one (m : ℕ) : a m ≤ 1 :=
    dobrushinErgodicCoeff_le_one (isStochasticMatrix_inhomogTransition hP _ _)
  have hblock (r : ℕ) : ∀ n, subseq (K + r) - 1 ≤ n →
      dobrushinErgodicCoeff (inhomogTransition P j n) ≤ ∏ m ∈ range r, a (K + m) := by
    induction r with
    | zero =>
      intro n _; rw [range_zero, prod_empty]
      exact dobrushinErgodicCoeff_le_one (isStochasticMatrix_inhomogTransition hP j n)
    | succ r ih =>
      intro n hn
      have hpos : 1 ≤ subseq (K + r) := hsub0.trans (hsub.monotone (Nat.zero_le _))
      have hlt : subseq (K + r) < subseq (K + r + 1) := hsub (Nat.lt_succ_self _)
      have hjm : j ≤ subseq (K + r) - 1 := by
        have := lt_of_lt_of_le hK (hsub.monotone (Nat.le_add_right K r)); omega
      have hmn : subseq (K + r) - 1 ≤ subseq (K + r + 1) - 1 := by omega
      have hsplit1 := dobrushinErgodicCoeff_inhomogTransition_le hP (hjm.trans hmn) hn
      have hsplit2 := dobrushinErgodicCoeff_inhomogTransition_le hP hjm hmn
      have heq_idx : subseq (K + r) - 1 + 1 = subseq (K + r) := by omega
      have hsplit2' : dobrushinErgodicCoeff (inhomogTransition P j (subseq (K + r + 1) - 1)) ≤
          dobrushinErgodicCoeff (inhomogTransition P j (subseq (K + r) - 1)) * a (K + r) := by
        have hcongr : dobrushinErgodicCoeff
            (inhomogTransition P (subseq (K + r) - 1 + 1) (subseq (K + r + 1) - 1)) =
            a (K + r) :=
          congrArg (fun idx ↦ dobrushinErgodicCoeff
            (inhomogTransition P idx (subseq (K + r + 1) - 1))) heq_idx
        exact hcongr ▸ hsplit2
      have htail : dobrushinErgodicCoeff (inhomogTransition P (subseq (K + r + 1) - 1 + 1) n) ≤ 1 :=
        dobrushinErgodicCoeff_le_one (isStochasticMatrix_inhomogTransition hP _ _)
      have hih : dobrushinErgodicCoeff (inhomogTransition P j (subseq (K + r) - 1)) ≤
          ∏ m ∈ range r, a (K + m) := ih (subseq (K + r) - 1) le_rfl
      rw [prod_range_succ]
      calc dobrushinErgodicCoeff (inhomogTransition P j n)
          ≤ dobrushinErgodicCoeff (inhomogTransition P j (subseq (K + r + 1) - 1)) * 1 :=
            hsplit1.trans (mul_le_mul_of_nonneg_left htail (dobrushinErgodicCoeff_nonneg _))
        _ ≤ dobrushinErgodicCoeff (inhomogTransition P j (subseq (K + r) - 1)) * a (K + r) := by
            rw [mul_one]; exact hsplit2'
        _ ≤ (∏ m ∈ range r, a (K + m)) * a (K + r) :=
            mul_le_mul_of_nonneg_right hih (ha_nonneg (K + r))
  have hdivK : ¬ Summable fun m ↦ 1 - a (K + m) := by
    intro hs
    have hs' : Summable fun m ↦ 1 - a (m + K) := by simpa [add_comm] using hs
    exact hdiv ((summable_nat_add_iff K).mp hs')
  have hsum_top : Tendsto (fun r ↦ ∑ m ∈ range r, (1 - a (K + m))) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    by_contra hnot
    push Not at hnot
    have hbdd : ∀ r, ∑ m ∈ range r, (1 - a (K + m)) ≤ B := by
      intro r
      obtain ⟨r', hr_ge, hr'⟩ := hnot r
      have hmono : ∑ m ∈ range r, (1 - a (K + m)) ≤ ∑ m ∈ range r', (1 - a (K + m)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hr_ge)
          fun m _ _ ↦ sub_nonneg.mpr (ha_le_one (K + m))
      exact hmono.trans hr'.le
    exact hdivK (summable_of_sum_range_le (fun m ↦ sub_nonneg.mpr (ha_le_one (K + m))) hbdd)
  have hexp_zero : Tendsto (fun r ↦ Real.exp (-∑ m ∈ range r, (1 - a (K + m)))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun r ↦ -∑ m ∈ range r, (1 - a (K + m))) atTop atBot := by
      have h1 := (tendsto_neg_mul_const_atBot zero_lt_one).comp hsum_top
      simpa only [Function.comp_def, mul_one] using h1
    exact Real.tendsto_exp_atBot.comp hneg
  rw [Metric.tendsto_atTop] at hexp_zero ⊢
  intro ε hε
  obtain ⟨r, hr⟩ := hexp_zero ε hε
  refine ⟨subseq (K + r) - 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dobrushinErgodicCoeff_nonneg _)]
  have hprod_le : ∏ m ∈ range r, a (K + m) ≤ Real.exp (-∑ m ∈ range r, (1 - a (K + m))) := by
    calc ∏ m ∈ range r, a (K + m)
        ≤ ∏ m ∈ range r, Real.exp (-(1 - a (K + m))) :=
          prod_le_prod' (range r) (fun m _ ↦ ha_nonneg (K + m)) fun m _ ↦ by
            linarith [Real.add_one_le_exp (-(1 - a (K + m)))]
      _ = Real.exp (-∑ m ∈ range r, (1 - a (K + m))) := by
          rw [← Real.exp_sum, sum_neg_distrib]
  have hr_lt := hr r le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hr_lt
  exact (hblock r n hn).trans_lt (hprod_le.trans_lt hr_lt)

private lemma inhomogTransition_stationary_drift {P : ℕ → Matrix S S ℝ}
    (hP : ∀ k, IsStochasticMatrix (P k)) {π : ℕ → S → ℝ}
    (hstat : ∀ k, IsStationaryMeasure (P k) (π k)) {m n : ℕ} (hmn : m ≤ n) :
    tvDistVec (π m ᵥ* inhomogTransition P (m + 1) n) (π n) ≤
      ∑ k ∈ Ico m n, tvDistVec (π (k + 1)) (π k) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [inhomogTransition_of_lt P (Nat.lt_succ_self m), Matrix.vecMul_one, tvDistVec_self,
      Ico_self, sum_empty]
  | succ k hmk ih =>
    rw [inhomogTransition_succ_right P (by omega), ← Matrix.vecMul_vecMul, sum_Ico_succ_top hmk]
    have hst : π (k + 1) ᵥ* P (k + 1) = π (k + 1) :=
      (isStationaryMeasure_iff (P (k + 1)) (π (k + 1))).mp (hstat (k + 1))
    calc tvDistVec ((π m ᵥ* inhomogTransition P (m + 1) k) ᵥ* P (k + 1)) (π (k + 1))
        = tvDistVec ((π m ᵥ* inhomogTransition P (m + 1) k) ᵥ* P (k + 1))
            (π (k + 1) ᵥ* P (k + 1)) := by rw [hst]
      _ ≤ tvDistVec (π m ᵥ* inhomogTransition P (m + 1) k) (π (k + 1)) :=
          (hP (k + 1)).tvDistVec_vecMul_le _ _
      _ ≤ tvDistVec (π m ᵥ* inhomogTransition P (m + 1) k) (π k) +
            tvDistVec (π k) (π (k + 1)) := tvDistVec_triangle _ _ _
      _ ≤ (∑ i ∈ Ico m k, tvDistVec (π (i + 1)) (π i)) + tvDistVec (π (k + 1)) (π k) := by
          rw [tvDistVec_comm (π k) (π (k + 1))]; gcongr

private lemma exists_Ico_sum_lt {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_sum : Summable f)
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ m, ∑ k ∈ Ico m n, f k < ε := by
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hf_sum.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨M, fun m hm n hmn ↦ ?_⟩
  have hsub : ∑ k ∈ Ico m n, f k = (∑ k ∈ range n, f k) - ∑ k ∈ range m, f k :=
    sum_Ico_eq_sub _ hmn
  have hd := hM n (hm.trans hmn) m hm
  rw [Real.dist_eq, ← hsub, abs_of_nonneg (sum_nonneg fun k _ ↦ hf_nonneg k)] at hd
  exact hd

/-- Strong ergodicity (Proposition 3.1): weak ergodicity together with summable variation of the
instantaneous stationary distributions implies uniform convergence to a limiting distribution
$\pi$. -/
theorem exists_isProbDist_tendsto_inhomogTransition [Nonempty S] {P : ℕ → Matrix S S ℝ}
    (hP : ∀ k, IsStochasticMatrix (P k)) {π : ℕ → S → ℝ}
    (hstat : ∀ k, IsStationaryMeasure (P k) (π k)) (hπ : ∀ k, IsProbDist (π k))
    (hsum : Summable fun n ↦ tvDistVec (π (n + 1)) (π n)) {subseq : ℕ → ℕ}
    (hsub : StrictMono subseq) (hsub0 : 1 ≤ subseq 0)
    (hdiv : ¬ Summable fun j ↦
      1 - dobrushinErgodicCoeff (inhomogTransition P (subseq j) (subseq (j + 1) - 1))) :
    ∃ π_lim : S → ℝ, IsProbDist π_lim ∧
      ∀ j ≥ 1, Tendsto (fun n ↦ sSup {r : ℝ | ∃ μ, IsProbDist μ ∧
        r = tvDistVec (μ ᵥ* inhomogTransition P j n) π_lim}) atTop (𝓝 0) := by
  have hcoord_sum (x : S) : Summable fun n ↦ π (n + 1) x - π n x := by
    refine Summable.of_norm_bounded (hsum.mul_left 2) fun n ↦ ?_
    rw [Real.norm_eq_abs, tvDistVec_apply]
    linarith [single_le_sum (f := fun y : S ↦ |π (n + 1) y - π n y|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ x)]
  let π_lim : S → ℝ := fun x ↦ π 0 x + ∑' n, (π (n + 1) x - π n x)
  have hlim_coord (x : S) : Tendsto (fun n ↦ π n x) atTop (𝓝 (π_lim x)) := by
    have htel (n : ℕ) : π n x = π 0 x + ∑ k ∈ range n, (π (k + 1) x - π k x) := by
      induction n with
      | zero => simp
      | succ k ih => rw [sum_range_succ]; linarith [ih]
    have hfn : (fun n ↦ π n x) = fun n ↦ π 0 x + ∑ k ∈ range n, (π (k + 1) x - π k x) :=
      funext htel
    rw [hfn]
    exact tendsto_const_nhds.add (hcoord_sum x).hasSum.tendsto_sum_nat
  have hπ_lim : IsProbDist π_lim := by
    refine ⟨fun x ↦ ge_of_tendsto' (hlim_coord x) fun n ↦ (hπ n).nonneg x, ?_⟩
    have hsum_lim := tendsto_finset_sum' univ fun x _ ↦ hlim_coord x
    have h1 : (fun n ↦ ∑ x : S, π n x) = fun _ ↦ (1 : ℝ) := funext fun n ↦ (hπ n).sum_eq_one
    rw [h1] at hsum_lim
    exact (tendsto_const_nhds_iff.mp hsum_lim).symm
  have htv_lim : Tendsto (fun n ↦ tvDistVec (π n) π_lim) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = (1 / 2 : ℝ) * ∑ _x : S, |(0 : ℝ)| := by simp
    rw [h0]; simp_rw [tvDistVec_apply]
    refine tendsto_const_nhds.mul (tendsto_finset_sum' univ fun x _ ↦ ?_)
    simpa [sub_self] using ((hlim_coord x).sub (tendsto_const_nhds (x := π_lim x))).abs
  refine ⟨π_lim, hπ_lim, fun j hj ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_Ico_sum_lt (fun _ ↦ tvDistVec_nonneg _ _) hsum
    (by linarith : 0 < ε / 4)
  let m := max j M₀
  have hweak := tendsto_dobrushinErgodicCoeff_inhomogTransition hP hsub hsub0
    hdiv (j := m + 1) (by omega)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hweak (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htv_lim (ε / 4) (by linarith)
  refine ⟨max (m + 1) (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn_m : m + 1 ≤ n := (le_max_left _ _).trans hn
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_N₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let S_n : Set ℝ :=
    {r : ℝ | ∃ μ, IsProbDist μ ∧ r = tvDistVec (μ ᵥ* inhomogTransition P j n) π_lim}
  have hSn_ub : ∀ r ∈ S_n, r ≤ 3 * (ε / 4) := by
    rintro r ⟨μ, hμ, rfl⟩
    let ν := μ ᵥ* inhomogTransition P j m
    have hν : IsProbDist ν := (isStochasticMatrix_inhomogTransition hP j m).vecMul_isProbDist hμ
    have hsplit : μ ᵥ* inhomogTransition P j n = ν ᵥ* inhomogTransition P (m + 1) n := by
      rw [inhomogTransition_split P (le_max_left j M₀) (by omega), ← Matrix.vecMul_vecMul]
    have h1 : tvDistVec (ν ᵥ* inhomogTransition P (m + 1) n)
        (π m ᵥ* inhomogTransition P (m + 1) n) ≤
        dobrushinErgodicCoeff (inhomogTransition P (m + 1) n) := by
      calc tvDistVec (ν ᵥ* inhomogTransition P (m + 1) n) (π m ᵥ* inhomogTransition P (m + 1) n)
          ≤ dobrushinErgodicCoeff (inhomogTransition P (m + 1) n) * tvDistVec ν (π m) :=
            tvDistVec_vecMul_sub_le _ (hν.sum_eq_one.trans (hπ m).sum_eq_one.symm)
        _ ≤ dobrushinErgodicCoeff (inhomogTransition P (m + 1) n) :=
            (mul_le_mul_of_nonneg_left (tvDistVec_le_one hν (hπ m))
              (dobrushinErgodicCoeff_nonneg _)).trans_eq (mul_one _)
    have h1_lt : dobrushinErgodicCoeff (inhomogTransition P (m + 1) n) < ε / 4 := by
      have hd := hN₁ n hn_N₁
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (dobrushinErgodicCoeff_nonneg _)] at hd
    have h2 : tvDistVec (π m ᵥ* inhomogTransition P (m + 1) n) (π n) < ε / 4 :=
      (inhomogTransition_stationary_drift hP hstat (by omega)).trans_lt
        (hM₀ m (le_max_right j M₀) n (by omega))
    have h3 : tvDistVec (π n) π_lim < ε / 4 := by
      have hd := hN₂ n hn_N₂
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tvDistVec_nonneg _ _)] at hd
    rw [hsplit]
    linarith [tvDistVec_triangle (ν ᵥ* inhomogTransition P (m + 1) n)
      (π m ᵥ* inhomogTransition P (m + 1) n) π_lim,
      tvDistVec_triangle (π m ᵥ* inhomogTransition P (m + 1) n) (π n) π_lim]
  have hsSup_nonneg : 0 ≤ sSup S_n :=
    (tvDistVec_nonneg _ _).trans (le_csSup ⟨3 * (ε / 4), hSn_ub⟩ ⟨π_lim, hπ_lim, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsSup_nonneg]
  exact (Real.sSup_le hSn_ub (by linarith)).trans_lt (by linarith)

end InhomogeneousErgodicity

section SimulatedAnnealingSCA

variable {V : Type*} [Fintype V]

/-- Bivariate SCA equilibrium distribution $\mu_\beta(\sigma, \tau) =
e^{-\beta \tilde H(\sigma, \tau)} / Z_{\beta, q}^{\mathrm{SCA}}$. -/
noncomputable def scaJointDist (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ)
    (p : (V → Bool) × (V → Bool)) : ℝ :=
  Real.exp (-β * extendedHamiltonian J h q p.1 p.2) / scaPartition β J h q

lemma scaJointDist_def (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ)
    (p : (V → Bool) × (V → Bool)) :
    scaJointDist β J h q p =
      Real.exp (-β * extendedHamiltonian J h q p.1 p.2) / scaPartition β J h q := by
  unfold scaJointDist; rfl

@[simp]
lemma scaJointDist_apply (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    scaJointDist β J h q (σ, τ) =
      Real.exp (-β * extendedHamiltonian J h q σ τ) / scaPartition β J h q := by
  unfold scaJointDist; rfl

lemma scaJointDist_pos (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (p : (V → Bool) × (V → Bool)) :
    0 < scaJointDist β J h q p :=
  div_pos (Real.exp_pos _) (scaPartition_pos β J h q)

lemma scaJointDist_nonneg (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ)
    (p : (V → Bool) × (V → Bool)) : 0 ≤ scaJointDist β J h q p :=
  (scaJointDist_pos β J h q p).le

lemma sum_scaJointDist_snd [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ)
    (σ : V → Bool) :
    ∑ τ : V → Bool, scaJointDist β J h q (σ, τ) = scaEquilibrium β J h q σ := by
  simp only [scaJointDist_apply, ← sum_div, ← scaWeight_def, scaEquilibrium_def]

lemma sum_scaJointDist_eq_one [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    ∑ p : (V → Bool) × (V → Bool), scaJointDist β J h q p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_scaJointDist_snd, scaEquilibrium_def, ← sum_div, ← scaPartition_def]
  exact div_self (scaPartition_pos β J h q).ne'

/-- Temperature derivative of the bivariate SCA equilibrium distribution
$\mu_\beta(\sigma, \tau)$. -/
theorem hasDerivAt_scaJointDist [DecidableEq V] (J : Matrix V V ℝ) (h q : V → ℝ)
    (p : (V → Bool) × (V → Bool)) (β : ℝ) :
    HasDerivAt (fun b ↦ scaJointDist b J h q p)
      (((∑ p' : (V → Bool) × (V → Bool),
          extendedHamiltonian J h q p'.1 p'.2 * scaJointDist β J h q p') -
        extendedHamiltonian J h q p.1 p.2) * scaJointDist β J h q p) β := by
  have hf : HasDerivAt (fun b ↦ Real.exp (-b * extendedHamiltonian J h q p.1 p.2))
      (-extendedHamiltonian J h q p.1 p.2 *
        Real.exp (-β * extendedHamiltonian J h q p.1 p.2)) β := by
    simpa [mul_comm] using ((hasDerivAt_id β).neg.mul_const (extendedHamiltonian J h q p.1 p.2)).exp
  have hg_eq : (fun b ↦ scaPartition b J h q) =
      fun b ↦ ∑ p' : (V → Bool) × (V → Bool),
        Real.exp (-b * extendedHamiltonian J h q p'.1 p'.2) := by
    ext b; rw [scaPartition_def, Fintype.sum_prod_type]
    exact sum_congr rfl fun σ _ ↦ scaWeight_def b J h q σ
  have hg : HasDerivAt (fun b ↦ scaPartition b J h q)
      (∑ p' : (V → Bool) × (V → Bool),
        -extendedHamiltonian J h q p'.1 p'.2 *
          Real.exp (-β * extendedHamiltonian J h q p'.1 p'.2)) β := by
    rw [hg_eq]
    exact HasDerivAt.fun_sum fun p' _ ↦ by
      simpa [mul_comm] using
        ((hasDerivAt_id β).neg.mul_const (extendedHamiltonian J h q p'.1 p'.2)).exp
  have hZ := (scaPartition_pos β J h q).ne'
  refine (hf.div hg hZ).congr_deriv ?_
  simp only [scaJointDist_def, div_eq_mul_inv, mul_sum]
  have hsumR : (∑ x : (V → Bool) × (V → Bool),
      extendedHamiltonian J h q x.1 x.2 *
        (Real.exp (-β * extendedHamiltonian J h q x.1 x.2) * (scaPartition β J h q)⁻¹)) =
      (∑ x : (V → Bool) × (V → Bool),
        extendedHamiltonian J h q x.1 x.2 * Real.exp (-β * extendedHamiltonian J h q x.1 x.2)) *
        (scaPartition β J h q)⁻¹ := by
    rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsumR, ← mul_sum]
  field_simp [hZ]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  simp_rw [neg_neg]
  rw [add_comm, sub_eq_add_neg]

private noncomputable def minExtendedHamiltonian [DecidableEq V] (J : Matrix V V ℝ)
    (h q : V → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun p : (V → Bool) × (V → Bool) ↦ extendedHamiltonian J h q p.1 p.2

private lemma minExtendedHamiltonian_le [DecidableEq V] (J : Matrix V V ℝ) (h q : V → ℝ)
    (p : (V → Bool) × (V → Bool)) :
    minExtendedHamiltonian J h q ≤ extendedHamiltonian J h q p.1 p.2 :=
  inf'_le _ (mem_univ p)

private lemma exists_minExtendedHamiltonian [DecidableEq V] (J : Matrix V V ℝ) (h q : V → ℝ) :
    ∃ p : (V → Bool) × (V → Bool),
      extendedHamiltonian J h q p.1 p.2 = minExtendedHamiltonian J h q := by
  obtain ⟨p, _, hp⟩ := exists_min_image univ
    (fun p : (V → Bool) × (V → Bool) ↦ extendedHamiltonian J h q p.1 p.2) univ_nonempty
  exact ⟨p, le_antisymm (le_inf' _ _ fun p' _ ↦ hp p' (mem_univ p'))
    (minExtendedHamiltonian_le J h q p)⟩

private lemma monotone_scaJointDist_of_eq_min [DecidableEq V] (J : Matrix V V ℝ) (h q : V → ℝ)
    {p : (V → Bool) × (V → Bool)}
    (hp : extendedHamiltonian J h q p.1 p.2 = minExtendedHamiltonian J h q) :
    Monotone fun b ↦ scaJointDist b J h q p := by
  refine monotone_of_deriv_nonneg
    (fun b ↦ (hasDerivAt_scaJointDist J h q p b).differentiableAt) fun b ↦ ?_
  have hd := (hasDerivAt_scaJointDist J h q p b).deriv
  rw [hd]
  refine mul_nonneg ?_ (scaJointDist_nonneg b J h q p)
  have hge : minExtendedHamiltonian J h q ≤
      ∑ p' : (V → Bool) × (V → Bool),
        extendedHamiltonian J h q p'.1 p'.2 * scaJointDist b J h q p' := by
    calc minExtendedHamiltonian J h q
        = ∑ p' : (V → Bool) × (V → Bool),
            minExtendedHamiltonian J h q * scaJointDist b J h q p' := by
          rw [← mul_sum, sum_scaJointDist_eq_one, mul_one]
      _ ≤ ∑ p' : (V → Bool) × (V → Bool),
            extendedHamiltonian J h q p'.1 p'.2 * scaJointDist b J h q p' :=
          sum_le_sum fun p' _ ↦ mul_le_mul_of_nonneg_right
            (minExtendedHamiltonian_le J h q p') (scaJointDist_nonneg b J h q p')
  linarith

private lemma exists_antitoneOn_scaJointDist_of_gt_min [DecidableEq V] (J : Matrix V V ℝ)
    (h q : V → ℝ) :
    ∃ B : ℝ, ∀ p : (V → Bool) × (V → Bool),
      minExtendedHamiltonian J h q < extendedHamiltonian J h q p.1 p.2 →
        AntitoneOn (fun b ↦ scaJointDist b J h q p) (Set.Ici B) := by
  let m := minExtendedHamiltonian J h q
  let E : (V → Bool) × (V → Bool) → ℝ := fun p ↦ extendedHamiltonian J h q p.1 p.2
  have hexp_tendsto : Tendsto (fun b ↦ ∑ p' : (V → Bool) × (V → Bool),
      (E p' - m) * scaJointDist b J h q p') atTop (𝓝 0) := by
    obtain ⟨p₀, hp₀⟩ := exists_minExtendedHamiltonian J h q
    have hnum_lim : Tendsto (fun b ↦ ∑ p' : (V → Bool) × (V → Bool),
        (E p' - m) * Real.exp (-b * (E p' - m))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _p' : (V → Bool) × (V → Bool), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum' univ fun p' _ ↦ ?_
      rcases eq_or_lt_of_le (minExtendedHamiltonian_le J h q p') with hmin | hgt
      · rw [sub_eq_zero.mpr hmin.symm]
        simp only [zero_mul]
        exact tendsto_const_nhds
      · simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
          (tendsto_neg_mul_const_atBot (sub_pos.mpr hgt)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnum_lim
      (Eventually.of_forall fun b ↦ sum_nonneg fun p' _ ↦
        mul_nonneg (sub_nonneg.mpr (minExtendedHamiltonian_le J h q p'))
          (scaJointDist_nonneg b J h q p')) (Eventually.of_forall fun b ↦ ?_)
    have hden_ge : 1 ≤ ∑ p' : (V → Bool) × (V → Bool), Real.exp (-b * (E p' - m)) := by
      calc (1 : ℝ) = Real.exp (-b * (E p₀ - m)) := by simp [E, m, hp₀]
        _ ≤ ∑ p' : (V → Bool) × (V → Bool), Real.exp (-b * (E p' - m)) :=
            Finset.single_le_sum (f := fun p' : (V → Bool) × (V → Bool) ↦
              Real.exp (-b * (E p' - m))) (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ p₀)
    have hrewrite : ∑ p' : (V → Bool) × (V → Bool), (E p' - m) * scaJointDist b J h q p' =
        (∑ p' : (V → Bool) × (V → Bool), (E p' - m) * Real.exp (-b * (E p' - m))) /
          ∑ p' : (V → Bool) × (V → Bool), Real.exp (-b * (E p' - m)) := by
      rw [sum_div]; refine sum_congr rfl fun p' _ ↦ ?_
      have hfac : Real.exp (-b * E p') = Real.exp (-b * m) * Real.exp (-b * (E p' - m)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpart : scaPartition b J h q =
          Real.exp (-b * m) * ∑ q' : (V → Bool) × (V → Bool), Real.exp (-b * (E q' - m)) := by
        rw [scaPartition_def, Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun σ _ ↦ ?_
        rw [scaWeight_def, mul_sum]
        exact sum_congr rfl fun τ _ ↦ by rw [← Real.exp_add]; congr 1; simp only [E]; ring
      simp only [scaJointDist_def, E, hfac, hpart]
      have hden_pos : 0 < ∑ q' : (V → Bool) × (V → Bool), Real.exp (-b * (E q' - m)) :=
        lt_of_lt_of_le zero_lt_one hden_ge
      field_simp [Real.exp_ne_zero _, hden_pos.ne']
    rw [hrewrite]
    exact div_le_self (sum_nonneg fun p' _ ↦
      mul_nonneg (sub_nonneg.mpr (minExtendedHamiltonian_le J h q p')) (Real.exp_pos _).le) hden_ge
  let nonmin : Finset ((V → Bool) × (V → Bool)) := univ.filter fun p ↦ m < E p
  by_cases hne : nonmin.Nonempty
  · let δ := nonmin.inf' hne fun p ↦ E p - m
    obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hexp_tendsto δ
      ((lt_inf'_iff _).mpr fun p hp ↦ sub_pos.mpr (mem_filter.mp hp).2)
    refine ⟨B, fun p hp ↦ ?_⟩
    have hdiff : DifferentiableOn ℝ (fun b ↦ scaJointDist b J h q p) (Set.Ici B) :=
      fun b _ ↦ (hasDerivAt_scaJointDist J h q p b).differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici B) hdiff.continuousOn
      (hdiff.mono interior_subset) fun b hb ↦ ?_
    rw [(hasDerivAt_scaJointDist J h q p b).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (scaJointDist_nonneg b J h q p)
    have hbd := hB b (le_of_lt (by simpa using hb))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun p' _ ↦
      mul_nonneg (sub_nonneg.mpr (minExtendedHamiltonian_le J h q p'))
        (scaJointDist_nonneg b J h q p'))] at hbd
    have hexp_eq : (∑ p' : (V → Bool) × (V → Bool), E p' * scaJointDist b J h q p') - m =
        ∑ p' : (V → Bool) × (V → Bool), (E p' - m) * scaJointDist b J h q p' := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, sum_scaJointDist_eq_one, mul_one]
    have hδ_le : δ ≤ E p - m := inf'_le _ (mem_filter.mpr ⟨mem_univ p, hp⟩)
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun p hp ↦ ?_⟩
    have hmem : p ∈ nonmin := mem_filter.mpr ⟨mem_univ p, hp⟩
    rw [hne] at hmem
    exact (notMem_empty p hmem).elim

/-- Telescoping summability of total-variation steps $\sum_t \|\pi_{\beta_{t+1}, q}^{\mathrm{SCA}} -
\pi_{\beta_t, q}^{\mathrm{SCA}}\|_{\mathrm{TV}} < \infty$ for any monotone cooling sequence
$\beta_t \to \infty$. -/
theorem summable_tvDistVec_scaEquilibrium [DecidableEq V] {β : ℕ → ℝ} (hβ_mono : Monotone β)
    (hβ_top : Tendsto β atTop atTop) (J : Matrix V V ℝ) (h q : V → ℝ) :
    Summable fun t : ℕ ↦
      tvDistVec (scaEquilibrium (β (t + 1)) J h q) (scaEquilibrium (β t) J h q) := by
  obtain ⟨B, hB⟩ := exists_antitoneOn_scaJointDist_of_gt_min J h q
  obtain ⟨n, hn⟩ := (hβ_top.eventually (eventually_ge_atTop B)).exists
  have hpair_sum (p : (V → Bool) × (V → Bool)) :
      Summable fun t : ℕ ↦ |scaJointDist (β (t + 1)) J h q p - scaJointDist (β t) J h q p| := by
    rw [← summable_nat_add_iff n]
    refine summable_of_sum_range_le (c := 1) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    rcases eq_or_lt_of_le (minExtendedHamiltonian_le J h q p) with hmin | hgt
    · have hmono := monotone_scaJointDist_of_eq_min J h q hmin.symm
      simp_rw [fun k ↦ abs_of_nonneg (sub_nonneg.mpr (hmono (hβ_mono (Nat.le_succ (k + n)))))]
      have htel : ∑ k ∈ range N,
          (scaJointDist (β (k + n + 1)) J h q p - scaJointDist (β (k + n)) J h q p) =
          scaJointDist (β (N + n)) J h q p - scaJointDist (β n) J h q p := by
        induction N with | zero => simp | succ k ih => rw [sum_range_succ, ih]; ring_nf
      rw [htel]
      have hle1 : scaJointDist (β (N + n)) J h q p ≤ 1 := by
        rw [← sum_scaJointDist_eq_one (β (N + n)) J h q]
        exact Finset.single_le_sum (fun p' _ ↦ scaJointDist_nonneg (β (N + n)) J h q p')
          (mem_univ p)
      linarith [scaJointDist_nonneg (β n) J h q p]
    · have hant := hB p hgt
      have habs (k : ℕ) :
          |scaJointDist (β (k + n + 1)) J h q p - scaJointDist (β (k + n)) J h q p| =
            scaJointDist (β (k + n)) J h q p - scaJointDist (β (k + n + 1)) J h q p := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr
          (hant (hn.trans (hβ_mono (by omega))) (hn.trans (hβ_mono (by omega)))
            (hβ_mono (Nat.le_succ _))))
      simp_rw [habs]
      have htel : ∑ k ∈ range N,
          (scaJointDist (β (k + n)) J h q p - scaJointDist (β (k + n + 1)) J h q p) =
          scaJointDist (β n) J h q p - scaJointDist (β (N + n)) J h q p := by
        induction N with | zero => simp | succ k ih => rw [sum_range_succ, ih]; ring_nf
      rw [htel]
      have hle1 : scaJointDist (β n) J h q p ≤ 1 := by
        rw [← sum_scaJointDist_eq_one (β n) J h q]
        exact Finset.single_le_sum (fun p' _ ↦ scaJointDist_nonneg (β n) J h q p') (mem_univ p)
      linarith [scaJointDist_nonneg (β (N + n)) J h q p]
  refine Summable.of_nonneg_of_le (fun _ ↦ tvDistVec_nonneg _ _) (fun t ↦ ?_)
    ((summable_sum (s := univ) fun p _ ↦ hpair_sum p).mul_left (1 / 2 : ℝ))
  rw [tvDistVec_apply, Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦ ?_) (by norm_num)
  rw [← sum_scaJointDist_snd, ← sum_scaJointDist_snd, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- Convergence of the SCA stationary distribution $\pi_{\beta_t, q}^{\mathrm{SCA}}$ to the
uniform ground-state distribution $\pi_\infty^{\mathrm{G}}$ as $\beta_t \to \infty$ whenever
each ground state has a positive equal fiber of extended-Hamiltonian minimizers. -/
theorem tendsto_scaEquilibrium_uniformGroundStateDist [DecidableEq V] {β : ℕ → ℝ}
    (hβ : Tendsto β atTop atTop) (J : Matrix V V ℝ) (h q : V → ℝ) {F : ℕ} (hF : 0 < F)
    (hmin : ∀ σ : V → Bool,
      (univ.filter fun τ : V → Bool ↦
        extendedHamiltonian J h q σ τ =
          univ.inf' univ_nonempty fun p : (V → Bool) × (V → Bool) ↦
            extendedHamiltonian J h q p.1 p.2).card =
        if σ ∈ groundStates J h then F else 0) :
    Tendsto (fun t ↦ tvDistVec (scaEquilibrium (β t) J h q) (uniformGroundStateDist J h))
      atTop (𝓝 0) := by
  let m := minExtendedHamiltonian J h q
  let W : ℝ → (V → Bool) → ℝ := fun b σ ↦
    ∑ τ : V → Bool, Real.exp (-b * (extendedHamiltonian J h q σ τ - m))
  have hW_lim (σ : V → Bool) :
      Tendsto (fun b ↦ W b σ) atTop (𝓝 (if σ ∈ groundStates J h then (F : ℝ) else 0)) := by
    let M_σ : Finset (V → Bool) := univ.filter fun τ ↦ extendedHamiltonian J h q σ τ = m
    have hsplit (b : ℝ) : W b σ = (M_σ.card : ℝ) +
        ∑ τ ∈ M_σᶜ, Real.exp (-b * (extendedHamiltonian J h q σ τ - m)) := by
      dsimp [W]; rw [← sum_add_sum_compl M_σ]; congr 1
      have hsum1 : ∑ τ ∈ M_σ, Real.exp (-b * (extendedHamiltonian J h q σ τ - m)) =
          ∑ _τ ∈ M_σ, (1 : ℝ) :=
        sum_congr rfl fun τ hτ ↦ by simp [(mem_filter.mp hτ).2]
      rw [hsum1, sum_const, nsmul_eq_mul, mul_one]
    have hcard_eq : (M_σ.card : ℝ) = if σ ∈ groundStates J h then (F : ℝ) else 0 := by
      have hfeq : M_σ = univ.filter fun τ : V → Bool ↦
          extendedHamiltonian J h q σ τ =
            univ.inf' univ_nonempty fun p : (V → Bool) × (V → Bool) ↦
              extendedHamiltonian J h q p.1 p.2 := rfl
      rw [hfeq, hmin σ]; split_ifs <;> simp
    have hcompl_lim : Tendsto
        (fun b ↦ ∑ τ ∈ M_σᶜ, Real.exp (-b * (extendedHamiltonian J h q σ τ - m))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _τ ∈ M_σᶜ, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum' M_σᶜ fun τ hτ ↦ ?_
      have hne : extendedHamiltonian J h q σ τ ≠ m := fun heq ↦
        (mem_compl.mp hτ) (mem_filter.mpr ⟨mem_univ τ, heq⟩)
      have hpos : 0 < extendedHamiltonian J h q σ τ - m :=
        sub_pos.mpr (lt_of_le_of_ne (minExtendedHamiltonian_le J h q (σ, τ)) (Ne.symm hne))
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_mul_const_atBot hpos)
    simp_rw [hsplit, hcard_eq]
    simpa using tendsto_const_nhds.add hcompl_lim
  have hZ_lim : Tendsto (fun b ↦ ∑ σ : V → Bool, W b σ) atTop
      (𝓝 (((groundStates J h).card : ℝ) * (F : ℝ))) := by
    have hsum_eq : ∑ σ : V → Bool, (if σ ∈ groundStates J h then (F : ℝ) else 0) =
        ((groundStates J h).card : ℝ) * (F : ℝ) := by
      rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    rw [← hsum_eq]
    exact tendsto_finset_sum' univ fun σ _ ↦ hW_lim σ
  have hZ_ne : ((groundStates J h).card : ℝ) * (F : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (groundStates_card_pos J h).ne') (Nat.cast_ne_zero.mpr hF.ne')
  have heq_lim (σ : V → Bool) :
      Tendsto (fun b ↦ scaEquilibrium b J h q σ) atTop (𝓝 (uniformGroundStateDist J h σ)) := by
    have hrew (b : ℝ) : scaEquilibrium b J h q σ = W b σ / ∑ σ' : V → Bool, W b σ' := by
      rw [scaEquilibrium_def, scaPartition_def]
      have hW_rel (η : V → Bool) : scaWeight b J h q η = Real.exp (-b * m) * W b η := by
        rw [scaWeight_def, mul_sum]
        exact sum_congr rfl fun τ _ ↦ by rw [← Real.exp_add]; congr 1; ring
      simp_rw [hW_rel, ← mul_sum]
      exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
    have hlim_val : (if σ ∈ groundStates J h then (F : ℝ) else 0) /
        (((groundStates J h).card : ℝ) * (F : ℝ)) = uniformGroundStateDist J h σ := by
      by_cases hσ : σ ∈ groundStates J h
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ hnot, uniformGroundStateDist_of_mem hσ]
        have hF_ne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.ne'
        field_simp [hF_ne]
      · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hσ, uniformGroundStateDist_of_notMem hσ,
          zero_div]
    simp_rw [hrew]; rw [← hlim_val]
    exact (hW_lim σ).div hZ_lim hZ_ne
  have h0 : (0 : ℝ) = (1 / 2 : ℝ) * ∑ _σ : V → Bool, |(0 : ℝ)| := by simp
  rw [h0]; simp_rw [tvDistVec_apply]
  refine tendsto_const_nhds.mul (tendsto_finset_sum' univ fun σ _ ↦ ?_)
  have hsub_lim : Tendsto (fun t ↦ scaEquilibrium (β t) J h q σ - uniformGroundStateDist J h σ)
      atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using
      ((heq_lim σ).comp hβ).sub (tendsto_const_nhds (x := uniformGroundStateDist J h σ))
  simpa using hsub_lim.abs

/-- Uniform transition lower bound
$P_{\beta, q}^{\mathrm{SCA}}(\sigma, \tau) \ge e^{-\beta \Gamma} / 2^{|V|}$. -/
theorem scaMatrix_ge_exp_neg_coolingConst {J : Matrix V V ℝ} (hJ : J.IsSymm) {β : ℝ} (hβ : 0 ≤ β)
    {h q : V → ℝ} (hq : ∀ x, 0 ≤ q x) (σ τ : V → Bool) :
    Real.exp (-β * coolingConst J h q) / (2 : ℝ) ^ Fintype.card V ≤ scaMatrix β J h q σ τ := by
  rw [scaMatrix_eq_prod hJ]
  have hprod_eq : Real.exp (-β * coolingConst J h q) / (2 : ℝ) ^ Fintype.card V =
      ∏ x : V, (Real.exp (-β * coolingSiteConst J h q x) / 2) := by
    rw [prod_div_distrib, prod_const, card_univ, ← Real.exp_sum, coolingConst_apply, mul_sum]
  rw [hprod_eq]
  refine prod_le_prod' univ (fun _ _ ↦ by positivity) fun x _ ↦ ?_
  let u := cavityField J h σ x + q x * isingSpin (σ x)
  have hu_le : |u| ≤ coolingSiteConst J h q x := by
    dsimp [u]
    rw [coolingSiteConst_apply, cavityField_apply]
    calc |∑ y : V, J x y * isingSpin (σ y) + h x + q x * isingSpin (σ x)|
        ≤ |∑ y : V, J x y * isingSpin (σ y) + h x| + |q x * isingSpin (σ x)| := abs_add_le _ _
      _ ≤ (|∑ y : V, J x y * isingSpin (σ y)| + |h x|) + |q x * isingSpin (σ x)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (∑ y : V, |J x y * isingSpin (σ y)|) + |h x| + |q x * isingSpin (σ x)| := by
          gcongr; exact abs_sum_le_sum_abs _ _
      _ = q x + |h x| + ∑ y : V, |J x y| := by
          simp_rw [abs_mul, abs_isingSpin, mul_one, abs_of_nonneg (hq x)]; ring
  have hnum : Real.exp (-(β / 2) * |u|) ≤ Real.exp ((β / 2) * u * isingSpin (τ x)) := by
    refine Real.exp_le_exp.mpr ?_
    cases τ x
    · simp only [isingSpin_false, mul_neg_one]; nlinarith [le_abs_self u]
    · simp only [isingSpin_true, mul_one]; nlinarith [neg_le_of_abs_le (le_refl |u|)]
  have hden : 2 * Real.cosh ((β / 2) * u) ≤ 2 * Real.exp ((β / 2) * |u|) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp ((β / 2) * u) ≤ Real.exp ((β / 2) * |u|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self u) (by positivity))
    have h2 : Real.exp (-((β / 2) * u)) ≤ Real.exp ((β / 2) * |u|) :=
      Real.exp_le_exp.mpr (by nlinarith [neg_le_of_abs_le (le_refl |u|)])
    linarith
  have hsite : Real.exp (-β * |u|) / 2 ≤
      Real.exp ((β / 2) * u * isingSpin (τ x)) / (2 * Real.cosh ((β / 2) * u)) := by
    have hcosh_pos : 0 < 2 * Real.cosh ((β / 2) * u) := by linarith [Real.cosh_pos ((β / 2) * u)]
    calc Real.exp (-β * |u|) / 2
        = Real.exp (-(β / 2) * |u|) / (2 * Real.exp ((β / 2) * |u|)) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          calc Real.exp (-β * |u|) * (2 * Real.exp ((β / 2) * |u|))
              = 2 * (Real.exp (-β * |u|) * Real.exp ((β / 2) * |u|)) := by ring
            _ = 2 * Real.exp (-β * |u| + (β / 2) * |u|) := by rw [← Real.exp_add]
            _ = 2 * Real.exp (-(β / 2) * |u|) := by congr 2; ring
            _ = Real.exp (-(β / 2) * |u|) * 2 := mul_comm _ _
      _ ≤ Real.exp ((β / 2) * u * isingSpin (τ x)) / (2 * Real.cosh ((β / 2) * u)) :=
          div_le_div₀ (Real.exp_pos _).le hnum hcosh_pos hden
  exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)).trans hsite

/-- Dobrushin gap lower bound $1 - \delta(P_{\beta, q}^{\mathrm{SCA}}) \ge e^{-\beta \Gamma}$. -/
theorem exp_neg_coolingConst_le_one_sub_dobrushin [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) {β : ℝ} (hβ : 0 ≤ β) {h q : V → ℝ} (hq : ∀ x, 0 ≤ q x) :
    Real.exp (-β * coolingConst J h q) ≤ 1 - dobrushinErgodicCoeff (scaMatrix β J h q) := by
  rw [dobrushinErgodicCoeff_eq_one_sub_min (isStochasticMatrix_scaMatrix β J h q), sub_sub_cancel]
  refine le_inf' _ _ fun p _ ↦ ?_
  calc Real.exp (-β * coolingConst J h q)
      = ∑ _τ : V → Bool, Real.exp (-β * coolingConst J h q) / (2 : ℝ) ^ Fintype.card V := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        field_simp
    _ ≤ ∑ τ : V → Bool, min (scaMatrix β J h q p.1 τ) (scaMatrix β J h q p.2 τ) :=
        sum_le_sum fun τ _ ↦ le_min
          (scaMatrix_ge_exp_neg_coolingConst hJ hβ hq p.1 τ)
          (scaMatrix_ge_exp_neg_coolingConst hJ hβ hq p.2 τ)

/-- Harmonic divergence $\sum_{t=1}^\infty (1 - \delta(P_{\beta_t, q}^{\mathrm{SCA}})) = \infty$
under the logarithmic cooling schedule $\beta_t = \log t / \Gamma$. -/
theorem not_summable_one_sub_dobrushin_coolingSchedule [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) {h q : V → ℝ} (hq : ∀ x, 0 ≤ q x) (hΓ : 0 < coolingConst J h q) :
    ¬ Summable fun t : ℕ ↦
      1 - dobrushinErgodicCoeff (scaMatrix (coolingSchedule (coolingConst J h q) t) J h q) := by
  intro hs
  have hinv : Summable fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
      ((summable_nat_add_iff 1).mpr hs)
    have ht1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos t)
    have hβ_nonneg : 0 ≤ coolingSchedule (coolingConst J h q) (t + 1) := by
      rw [coolingSchedule_apply]; exact div_nonneg (Real.log_nonneg ht1) hΓ.le
    have hexp_eq : ((t + 1 : ℕ) : ℝ)⁻¹ =
        Real.exp (-coolingSchedule (coolingConst J h q) (t + 1) * coolingConst J h q) := by
      rw [coolingSchedule_apply]
      have harg : -(Real.log ((t + 1 : ℕ) : ℝ) / coolingConst J h q) * coolingConst J h q =
          -Real.log ((t + 1 : ℕ) : ℝ) := by field_simp [hΓ.ne']
      rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
    rw [hexp_eq]
    exact exp_neg_coolingConst_le_one_sub_dobrushin hJ hβ_nonneg hq
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv)

/-- Simulated annealing convergence (Theorem 3.2): under the logarithmic cooling schedule
$\beta_t = \log t / \Gamma$, the inhomogeneous SCA chain converges uniformly over all initial
distributions to the uniform ground-state distribution $\pi_\infty^{\mathrm{G}}$. -/
theorem tendsto_inhomog_scaMatrix_uniformGroundStateDist [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) {h q : V → ℝ} (hq : ∀ x, 0 ≤ q x) (hΓ : 0 < coolingConst J h q)
    {F : ℕ} (hF : 0 < F)
    (hmin : ∀ σ : V → Bool,
      (univ.filter fun τ : V → Bool ↦
        extendedHamiltonian J h q σ τ =
          univ.inf' univ_nonempty fun p : (V → Bool) × (V → Bool) ↦
            extendedHamiltonian J h q p.1 p.2).card =
        if σ ∈ groundStates J h then F else 0)
    {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun t ↦ sSup {r : ℝ | ∃ μ, IsProbDist μ ∧
      r = tvDistVec
        (μ ᵥ* inhomogTransition (fun k ↦ scaMatrix (coolingSchedule (coolingConst J h q) k) J h q)
          j t)
        (uniformGroundStateDist J h)}) atTop (𝓝 0) := by
  let Γ := coolingConst J h q
  let β : ℕ → ℝ := coolingSchedule Γ
  let P : ℕ → Matrix (V → Bool) (V → Bool) ℝ := fun k ↦ scaMatrix (β k) J h q
  let π : ℕ → (V → Bool) → ℝ := fun k ↦ scaEquilibrium (β k) J h q
  have hβ_mono : Monotone β := coolingSchedule_monotone hΓ.le
  have hβ_top : Tendsto β atTop atTop := by
    change Tendsto (fun t : ℕ ↦ coolingSchedule Γ t) atTop atTop
    simp_rw [coolingSchedule_apply]
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hΓ
  have hP : ∀ k, IsStochasticMatrix (P k) := fun k ↦ isStochasticMatrix_scaMatrix (β k) J h q
  have hstat : ∀ k, IsStationaryMeasure (P k) (π k) :=
    fun k ↦ isStationaryMeasure_scaMatrix hJ (β k) h q
  have hπ : ∀ k, IsProbDist (π k) := fun k ↦ isProbDist_scaEquilibrium (β k) J h q
  have hsum : Summable fun n ↦ tvDistVec (π (n + 1)) (π n) :=
    summable_tvDistVec_scaEquilibrium hβ_mono hβ_top J h q
  have hdiv : ¬ Summable fun k ↦
      1 - dobrushinErgodicCoeff (inhomogTransition P (k + 1) ((k + 1 + 1) - 1)) := by
    have hstep (k : ℕ) : inhomogTransition P (k + 1) ((k + 1 + 1) - 1) = P (k + 1) := by
      rw [show (k + 1 + 1) - 1 = k + 1 by omega, inhomogTransition_self]
    simp_rw [hstep]
    exact fun hs ↦ not_summable_one_sub_dobrushin_coolingSchedule hJ hq hΓ
      ((summable_nat_add_iff 1).mp (by simpa [add_comm] using hs))
  obtain ⟨π_lim, hπ_lim, hstrong⟩ := exists_isProbDist_tendsto_inhomogTransition hP hstat hπ hsum
    (subseq := fun k ↦ k + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1) le_rfl hdiv
  have heq_lim : π_lim = uniformGroundStateDist J h := by
    have hgs := tendsto_scaEquilibrium_uniformGroundStateDist hβ_top J h q hF hmin
    have hpi_lim : Tendsto (fun m ↦ tvDistVec (π m) π_lim) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_Ico_sum_lt (fun _ ↦ tvDistVec_nonneg _ _) hsum
        (by linarith : 0 < ε / 3)
      refine ⟨max 1 M, fun m hm ↦ ?_⟩
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hstrong m ((le_max_left 1 M).trans hm))
        (ε / 3) (by linarith)
      let n := max m N
      have hdrift : ∑ k ∈ Ico m n, tvDistVec (π (k + 1)) (π k) < ε / 3 :=
        hM m ((le_max_right 1 M).trans hm) n (le_max_left m N)
      have h0 : tvDistVec (π m) (π n) < ε / 3 := by
        have htri0 : ∀ r, m ≤ r →
            tvDistVec (π m) (π r) ≤ ∑ k ∈ Ico m r, tvDistVec (π (k + 1)) (π k) := by
          intro r hmr
          induction r, hmr using Nat.le_induction with
          | base => rw [tvDistVec_self, Ico_self, sum_empty]
          | succ k hmk ih =>
            rw [sum_Ico_succ_top hmk, tvDistVec_comm (π (k + 1)) (π k)]
            exact (tvDistVec_triangle (π m) (π k) (π (k + 1))).trans (by gcongr)
        exact (htri0 n (le_max_left m N)).trans_lt hdrift
      have h1 : tvDistVec (π m ᵥ* inhomogTransition P m n) (π n) < ε / 3 := by
        have hstep1 : inhomogTransition P m n = P m * inhomogTransition P (m + 1) n := by
          have h := inhomogTransition_split P (j := m) (m := m) (n := n) le_rfl (le_max_left m N)
          rwa [inhomogTransition_self] at h
        rw [hstep1, ← Matrix.vecMul_vecMul,
          (isStationaryMeasure_iff (P m) (π m)).mp (hstat m)]
        exact (inhomogTransition_stationary_drift hP hstat (le_max_left m N)).trans_lt hdrift
      have h2 : tvDistVec (π m ᵥ* inhomogTransition P m n) π_lim < ε / 3 := by
        let S_n := {r : ℝ | ∃ μ, IsProbDist μ ∧ r = tvDistVec (μ ᵥ* inhomogTransition P m n) π_lim}
        have hbd : BddAbove S_n := ⟨1, fun r hr ↦ by
          obtain ⟨μ, hμ, rfl⟩ := hr
          exact tvDistVec_le_one
            ((isStochasticMatrix_inhomogTransition hP m n).vecMul_isProbDist hμ) hπ_lim⟩
        have hle : tvDistVec (π m ᵥ* inhomogTransition P m n) π_lim ≤ sSup S_n :=
          le_csSup hbd ⟨π m, hπ m, rfl⟩
        have hd := hN n (le_max_right m N)
        have hs_nonneg : 0 ≤ sSup S_n := (tvDistVec_nonneg _ _).trans hle
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nonneg] at hd
        exact hle.trans_lt hd
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tvDistVec_nonneg _ _)]
      have htri1 := tvDistVec_triangle (π m) (π n) π_lim
      have htri2 := tvDistVec_triangle (π n) (π m ᵥ* inhomogTransition P m n) π_lim
      have h1' : tvDistVec (π n) (π m ᵥ* inhomogTransition P m n) < ε / 3 := by
        rw [tvDistVec_comm]; exact h1
      linarith
    have hzero : tvDistVec π_lim (uniformGroundStateDist J h) = 0 := by
      refine le_antisymm ?_ (tvDistVec_nonneg _ _)
      have hle_m (m : ℕ) : tvDistVec π_lim (uniformGroundStateDist J h) ≤
          tvDistVec (π m) π_lim +
            tvDistVec (scaEquilibrium (β m) J h q) (uniformGroundStateDist J h) := by
        calc tvDistVec π_lim (uniformGroundStateDist J h)
            ≤ tvDistVec π_lim (π m) + tvDistVec (π m) (uniformGroundStateDist J h) :=
              tvDistVec_triangle _ _ _
          _ = tvDistVec (π m) π_lim +
                tvDistVec (scaEquilibrium (β m) J h q) (uniformGroundStateDist J h) := by
              rw [tvDistVec_comm π_lim (π m)]
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds
        (by simpa only [add_zero] using hpi_lim.add hgs) hle_m
    exact tvDistVec_eq_zero_iff.mp hzero
  rw [← heq_lim]
  exact hstrong j hj

end SimulatedAnnealingSCA

section OrderPreservingCloseness

variable {V : Type*} [Fintype V]

/-- Range $R_H = \max_{\sigma, \tau} |H(\sigma) - H(\tau)|$ of an Ising Hamiltonian. -/
noncomputable def hamiltonianRange [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) : ℝ :=
  univ.sup' univ_nonempty
    fun p : (V → Bool) × (V → Bool) ↦ |isingHamiltonian J h p.1 - isingHamiltonian J h p.2|

lemma hamiltonianRange_def [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) :
    hamiltonianRange J h =
      univ.sup' univ_nonempty
        fun p : (V → Bool) × (V → Bool) ↦ |isingHamiltonian J h p.1 - isingHamiltonian J h p.2| :=
  by unfold hamiltonianRange; rfl

lemma abs_isingHamiltonian_sub_le_hamiltonianRange [DecidableEq V] (J : Matrix V V ℝ)
    (h : V → ℝ) (σ τ : V → Bool) :
    |isingHamiltonian J h σ - isingHamiltonian J h τ| ≤ hamiltonianRange J h := by
  rw [hamiltonianRange_def]
  exact le_sup'
    (fun p : (V → Bool) × (V → Bool) ↦ |isingHamiltonian J h p.1 - isingHamiltonian J h p.2|)
    (mem_univ (σ, τ))

lemma hamiltonianRange_nonneg [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) :
    0 ≤ hamiltonianRange J h := by
  have h0 := abs_isingHamiltonian_sub_le_hamiltonianRange J h (fun _ ↦ false) (fun _ ↦ false)
  rwa [sub_self, abs_zero] at h0

/-- The SCA equilibrium measure $\pi_{\beta, q}^{\mathrm{SCA}}$ is $\varepsilon$-close to the
Gibbs distribution in the sense of order preservation if
$\pi_{\beta, q}^{\mathrm{SCA}}(\sigma) \ge \pi_{\beta, q}^{\mathrm{SCA}}(\tau)$ implies
$H(\sigma) \le H(\tau) + \varepsilon R_H$. -/
@[expose] def IsOrderPreservingClose [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ)
    (ε : ℝ) : Prop :=
  ∀ σ τ : V → Bool,
    scaEquilibrium β J h q τ ≤ scaEquilibrium β J h q σ →
      isingHamiltonian J h σ ≤ isingHamiltonian J h τ + ε * hamiltonianRange J h

lemma isOrderPreservingClose_def [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ)
    (ε : ℝ) :
    IsOrderPreservingClose β J h q ε =
      (∀ σ τ : V → Bool,
        scaEquilibrium β J h q τ ≤ scaEquilibrium β J h q σ →
          isingHamiltonian J h σ ≤ isingHamiltonian J h τ + ε * hamiltonianRange J h) :=
  rfl

@[simp]
lemma isOrderPreservingClose_iff [DecidableEq V] {β : ℝ} {J : Matrix V V ℝ} {h q : V → ℝ}
    {ε : ℝ} :
    IsOrderPreservingClose β J h q ε ↔
      ∀ σ τ : V → Bool,
        scaEquilibrium β J h q τ ≤ scaEquilibrium β J h q σ →
          isingHamiltonian J h σ ≤ isingHamiltonian J h τ + ε * hamiltonianRange J h :=
  Iff.rfl

private lemma abs_cavityField_le (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) :
    |cavityField J h σ x| ≤ |h x| + ∑ y : V, |J x y| := by
  rw [cavityField_apply]
  calc |∑ y : V, J x y * isingSpin (σ y) + h x|
      ≤ |∑ y : V, J x y * isingSpin (σ y)| + |h x| := abs_add_le _ _
    _ ≤ (∑ y : V, |J x y * isingSpin (σ y)|) + |h x| := by gcongr; exact abs_sum_le_sum_abs _ _
    _ = |h x| + ∑ y : V, |J x y| := by simp_rw [abs_mul, abs_isingSpin, mul_one]; ring

/-- Sufficient pinning lower bound guaranteeing $\varepsilon$-closeness in the sense of order
preservation. -/
theorem isOrderPreservingClose_of_pinning_ge [Nonempty V] [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm)
    {β : ℝ} (hβ : 0 < β) {h q : V → ℝ} {ε : ℝ} (hε : 0 < ε) (hR : 0 < hamiltonianRange J h)
    (hq : ∀ x : V,
      |h x| + ∑ y : V, |J x y| +
        (1 / β) * Real.log ((Fintype.card V : ℝ) / (β * ε * hamiltonianRange J h)) ≤ q x) :
    IsOrderPreservingClose β J h q ε := by
  intro σ τ hle
  have hw_le : scaWeight β J h q τ ≤ scaWeight β J h q σ := by
    rw [scaEquilibrium_def, scaEquilibrium_def] at hle
    exact (div_le_div_iff_of_pos_right (scaPartition_pos β J h q)).mp hle
  have hdiag_τ : Real.exp (-β * (isingHamiltonian J h τ - (1 / 2 : ℝ) * ∑ x : V, q x)) ≤
      scaWeight β J h q τ := by
    rw [← extendedHamiltonian_diag J h q τ, scaWeight_def]
    exact Finset.single_le_sum
      (f := fun η : V → Bool ↦ Real.exp (-β * extendedHamiltonian J h q τ η))
      (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ τ)
  have hdiag_σ : Real.exp (-β * (isingHamiltonian J h σ - (1 / 2 : ℝ) * ∑ x : V, q x)) =
      ∏ x : V, (Real.exp ((β / 2) * h x * isingSpin (σ x)) *
        Real.exp ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (σ x))) := by
    rw [← extendedHamiltonian_diag J h q σ, extendedHamiltonian_eq_cavity hJ h q σ σ]
    simp_rw [← Real.exp_add]; rw [← Real.exp_sum]; congr 1
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hupper_σ : scaWeight β J h q σ ≤
      Real.exp (-β * (isingHamiltonian J h σ - (1 / 2 : ℝ) * ∑ x : V, q x)) *
        Real.exp (β * ε * hamiltonianRange J h) := by
    rw [scaWeight_eq_prod hJ, hdiag_σ]
    have hexp_prod : Real.exp (β * ε * hamiltonianRange J h) =
        ∏ _x : V, Real.exp (β * ε * hamiltonianRange J h / (Fintype.card V : ℝ)) := by
      rw [← Real.exp_sum, sum_const, card_univ, nsmul_eq_mul]; congr 1
      have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp [hcard_ne]
    rw [hexp_prod, ← prod_mul_distrib]
    have hsite_bound : ∀ x ∈ univ,
        2 * Real.exp ((β / 2) * h x * isingSpin (σ x)) *
          Real.cosh ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x))) ≤
        (Real.exp ((β / 2) * h x * isingSpin (σ x)) *
          Real.exp ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (σ x))) *
          Real.exp (β * ε * hamiltonianRange J h / (Fintype.card V : ℝ)) := by
      intro x _
      let u := cavityField J h σ x + q x * isingSpin (σ x)
      let a := (β / 2) * u * isingSpin (σ x)
      have hcosh_eq : 2 * Real.cosh ((β / 2) * u) = Real.exp a * (1 + Real.exp (-2 * a)) := by
        have hcases : 2 * Real.cosh ((β / 2) * u) = Real.exp a + Real.exp (-a) := by
          cases hσx : σ x
          · simp only [a, hσx, isingSpin_false, mul_neg_one, neg_neg]
            rw [Real.cosh_eq, add_comm]; ring
          · simp only [a, hσx, isingSpin_true, mul_one]; rw [Real.cosh_eq]; ring
        rw [hcases, mul_add, mul_one, ← Real.exp_add]; congr 2; ring
      have hexp_bd : Real.exp (-2 * a) ≤ β * ε * hamiltonianRange J h / (Fintype.card V : ℝ) := by
        have huσ : u * isingSpin (σ x) = q x + cavityField J h σ x * isingSpin (σ x) := by
          calc (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (σ x)
              = q x * isingSpin (σ x) ^ 2 + cavityField J h σ x * isingSpin (σ x) := by ring
            _ = q x + cavityField J h σ x * isingSpin (σ x) := by rw [isingSpin_sq, mul_one]
        have hcav_bd : -(|h x| + ∑ y : V, |J x y|) ≤ cavityField J h σ x * isingSpin (σ x) := by
          have h1 := neg_abs_le (cavityField J h σ x * isingSpin (σ x))
          rw [abs_mul, abs_isingSpin, mul_one] at h1
          linarith [abs_cavityField_le J h σ x]
        have hdiff : (1 / β) * Real.log ((Fintype.card V : ℝ) / (β * ε * hamiltonianRange J h)) ≤
            q x - (|h x| + ∑ y : V, |J x y|) := by linarith [hq x]
        have hmul := mul_le_mul_of_nonneg_left hdiff hβ.le
        rw [show β * ((1 / β) * Real.log ((Fintype.card V : ℝ) / (β * ε * hamiltonianRange J h))) =
            Real.log ((Fintype.card V : ℝ) / (β * ε * hamiltonianRange J h)) by
          field_simp [hβ.ne']] at hmul
        have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
        calc Real.exp (-2 * a)
            ≤ Real.exp (-Real.log ((Fintype.card V : ℝ) / (β * ε * hamiltonianRange J h))) := by
              refine Real.exp_le_exp.mpr ?_
              have h2a : -2 * a = -(β * (u * isingSpin (σ x))) := by dsimp [a]; ring
              rw [h2a, huσ]; nlinarith
          _ = β * ε * hamiltonianRange J h / (Fintype.card V : ℝ) := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have h1a : 1 + Real.exp (-2 * a) ≤
          Real.exp (β * ε * hamiltonianRange J h / (Fintype.card V : ℝ)) := by
        linarith [Real.add_one_le_exp (β * ε * hamiltonianRange J h / (Fintype.card V : ℝ))]
      calc 2 * Real.exp ((β / 2) * h x * isingSpin (σ x)) * Real.cosh ((β / 2) * u)
          = Real.exp ((β / 2) * h x * isingSpin (σ x)) * (2 * Real.cosh ((β / 2) * u)) := by ring
        _ = Real.exp ((β / 2) * h x * isingSpin (σ x)) * Real.exp a * (1 + Real.exp (-2 * a)) := by
            rw [hcosh_eq]; ring
        _ ≤ Real.exp ((β / 2) * h x * isingSpin (σ x)) * Real.exp a *
              Real.exp (β * ε * hamiltonianRange J h / (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left h1a (by positivity)
    exact prod_le_prod' univ (fun _ _ ↦ by positivity) hsite_bound
  have hcomb : Real.exp (-β * (isingHamiltonian J h τ - (1 / 2 : ℝ) * ∑ x : V, q x)) ≤
      Real.exp (-β * (isingHamiltonian J h σ - (1 / 2 : ℝ) * ∑ x : V, q x) +
        β * ε * hamiltonianRange J h) := by
    rw [Real.exp_add]; exact hdiag_τ.trans (hw_le.trans hupper_σ)
  have hexp_le := Real.exp_le_exp.mp hcomb
  nlinarith

/-- Literal pinning lower bound from Remark 3.3(iii): when
$q_x \ge |h_x| + \sum_y |J_{x,y}| +
  \frac{1}{\beta}\log\frac{2|V|(|h_x|+\sum_y |J_{x,y}|)}{\varepsilon R_H}$,
$\pi_{\beta, q}^{\mathrm{SCA}}$ is $\varepsilon$-close in the sense of order preservation. -/
theorem isOrderPreservingClose_of_literal_lowerbd [Nonempty V] [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm)
    {β : ℝ} (hβ : 0 < β) {h q : V → ℝ} {ε : ℝ} (hε : 0 < ε) (hR : 0 < hamiltonianRange J h)
    (hq : ∀ x : V,
      |h x| + ∑ y : V, |J x y| +
        (1 / β) * Real.log (2 * (Fintype.card V : ℝ) * (|h x| + ∑ y : V, |J x y|) /
          (ε * hamiltonianRange J h)) ≤ q x) :
    IsOrderPreservingClose β J h q ε := by
  intro σ τ hle
  have hw_le : scaWeight β J h q τ ≤ scaWeight β J h q σ := by
    rw [scaEquilibrium_def, scaEquilibrium_def] at hle
    exact (div_le_div_iff_of_pos_right (scaPartition_pos β J h q)).mp hle
  let siteW : (V → Bool) → V → ℝ := fun η x ↦
    2 * Real.exp ((β / 2) * h x * isingSpin (η x)) *
      Real.cosh ((β / 2) * (cavityField J h η x + q x * isingSpin (η x)))
  have hsite_fac (η : V → Bool) (x : V) :
      siteW η x =
        Real.exp ((β / 2) *
          (h x * isingSpin (η x) + cavityField J h η x * isingSpin (η x) + q x)) *
          (1 + Real.exp (-β * (q x + cavityField J h η x * isingSpin (η x)))) := by
    dsimp [siteW]
    let z := (β / 2) * (cavityField J h η x * isingSpin (η x) + q x)
    have hcosh : 2 * Real.cosh ((β / 2) * (cavityField J h η x + q x * isingSpin (η x))) =
        Real.exp z * (1 + Real.exp (-2 * z)) := by
      have harg : 2 * Real.cosh ((β / 2) * (cavityField J h η x + q x * isingSpin (η x))) =
          Real.exp z + Real.exp (-z) := by
        cases hηx : η x
        · simp only [z, hηx, isingSpin_false, mul_neg_one]
          rw [show (β / 2) * (cavityField J h η x + -q x) =
            -((β / 2) * (-cavityField J h η x + q x)) by ring, Real.cosh_neg, Real.cosh_eq]
          ring
        · simp only [z, hηx, isingSpin_true, mul_one]; rw [Real.cosh_eq]; ring
      rw [harg, mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    rw [show 2 * Real.exp ((β / 2) * h x * isingSpin (η x)) *
        Real.cosh ((β / 2) * (cavityField J h η x + q x * isingSpin (η x))) =
      Real.exp ((β / 2) * h x * isingSpin (η x)) *
        (2 * Real.cosh ((β / 2) * (cavityField J h η x + q x * isingSpin (η x)))) by ring,
      hcosh, show -2 * z = -β * (q x + cavityField J h η x * isingSpin (η x)) by dsimp [z]; ring,
      ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hsite_le (x : V) :
      siteW σ x ≤ siteW τ x *
        Real.exp ((β / 2) *
          ((h x * isingSpin (σ x) + cavityField J h σ x * isingSpin (σ x)) -
            (h x * isingSpin (τ x) + cavityField J h τ x * isingSpin (τ x))) +
          β * ε * hamiltonianRange J h / (Fintype.card V : ℝ)) := by
    rw [hsite_fac σ x, hsite_fac τ x]
    let c := |h x| + ∑ y : V, |J x y|
    let y₁ := cavityField J h σ x * isingSpin (σ x)
    let y₂ := cavityField J h τ x * isingSpin (τ x)
    have hy₁_bd : -c ≤ y₁ ∧ y₁ ≤ c := abs_le.mp <| by
      dsimp [y₁, c]; rw [abs_mul, abs_isingSpin, mul_one]; exact abs_cavityField_le J h σ x
    have hy₂_bd : -c ≤ y₂ ∧ y₂ ≤ c := abs_le.mp <| by
      dsimp [y₂, c]; rw [abs_mul, abs_isingSpin, mul_one]; exact abs_cavityField_le J h τ x
    have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hratio : 1 + Real.exp (-β * (q x + y₁)) ≤
        (1 + Real.exp (-β * (q x + y₂))) *
          Real.exp (β * ε * hamiltonianRange J h / (Fintype.card V : ℝ)) := by
      rcases eq_or_lt_of_le hc_nonneg with hc0 | hcpos
      · rw [show y₁ = y₂ by linarith]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
      · by_cases hy12 : y₂ ≤ y₁
        · have hexp12 : Real.exp (-β * (q x + y₁)) ≤ Real.exp (-β * (q x + y₂)) :=
            Real.exp_le_exp.mpr (by nlinarith [hβ.le])
          have hle1 : 1 + Real.exp (-β * (q x + y₁)) ≤ 1 + Real.exp (-β * (q x + y₂)) := by
            linarith
          exact hle1.trans
            (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
        · push Not at hy12
          let a := Real.exp (-β * (q x + y₁))
          let t := β * (y₂ - y₁)
          have ha_pos : 0 < a := Real.exp_pos _
          have ht_pos : 0 < t := mul_pos hβ (sub_pos.mpr hy12)
          have hdiff : (1 / β) * Real.log (2 * (Fintype.card V : ℝ) * c /
              (ε * hamiltonianRange J h)) ≤ q x - c := by dsimp [c]; linarith [hq x]
          have hmul := mul_le_mul_of_nonneg_left hdiff hβ.le
          rw [show β * ((1 / β) *
              Real.log (2 * (Fintype.card V : ℝ) * c / (ε * hamiltonianRange J h))) =
              Real.log (2 * (Fintype.card V : ℝ) * c / (ε * hamiltonianRange J h)) by
            field_simp [hβ.ne']] at hmul
          have ha_le : a ≤ ε * hamiltonianRange J h / (2 * (Fintype.card V : ℝ) * c) := by
            calc a ≤ Real.exp (-Real.log (2 * (Fintype.card V : ℝ) * c /
                  (ε * hamiltonianRange J h))) := Real.exp_le_exp.mpr (by nlinarith)
              _ = ε * hamiltonianRange J h / (2 * (Fintype.card V : ℝ) * c) := by
                  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          have hat_le : a * t ≤ β * ε * hamiltonianRange J h / (Fintype.card V : ℝ) := by
            calc a * t ≤ (ε * hamiltonianRange J h / (2 * (Fintype.card V : ℝ) * c)) *
                  (β * (2 * c)) :=
                mul_le_mul ha_le (by dsimp [t]; nlinarith) ht_pos.le (by positivity)
              _ = β * ε * hamiltonianRange J h / (Fintype.card V : ℝ) := by
                  field_simp [hcard_pos.ne', hcpos.ne']
          have hgm := Real.geom_mean_le_arith_mean2_weighted
            (w₁ := 1 / (1 + a)) (w₂ := a / (1 + a)) (p₁ := 1) (p₂ := Real.exp (-t))
            (by positivity) (by positivity) zero_le_one (Real.exp_pos _).le
            (by field_simp [show 1 + a ≠ 0 by positivity])
          simp only [Real.one_rpow, one_mul, mul_one, Real.rpow_def_of_pos (Real.exp_pos _),
            Real.log_exp] at hgm
          have hgm' : Real.exp (-a * t) ≤ (1 + a * Real.exp (-t)) / (1 + a) := by
            have hexp_le : Real.exp (-a * t) ≤ Real.exp (-t * (a / (1 + a))) := by
              refine Real.exp_le_exp.mpr ?_
              have hdiv_le : a / (1 + a) ≤ a := div_le_self ha_pos.le (by linarith)
              nlinarith
            calc Real.exp (-a * t) ≤ 1 / (1 + a) + a / (1 + a) * Real.exp (-t) :=
                  hexp_le.trans hgm
              _ = (1 + a * Real.exp (-t)) / (1 + a) := by ring
          have h1a_pos : (0 : ℝ) < 1 + a := by positivity
          have hmul1 : Real.exp (-a * t) * (1 + a) ≤ 1 + a * Real.exp (-t) := by
            rwa [le_div_iff₀ h1a_pos] at hgm'
          rw [show Real.exp (-β * (q x + y₂)) = a * Real.exp (-t) by
            dsimp [a, t]; rw [← Real.exp_add]; congr 1; ring]
          calc 1 + a = (Real.exp (-a * t) * (1 + a)) * Real.exp (a * t) := by
                rw [mul_right_comm, ← Real.exp_add, show -a * t + a * t = 0 by ring,
                  Real.exp_zero, one_mul]
            _ ≤ (1 + a * Real.exp (-t)) * Real.exp (a * t) :=
                mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos _).le
            _ ≤ (1 + a * Real.exp (-t)) *
                  Real.exp (β * ε * hamiltonianRange J h / (Fintype.card V : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hat_le) (by positivity)
    calc Real.exp ((β / 2) * (h x * isingSpin (σ x) + y₁ + q x)) * (1 + Real.exp (-β * (q x + y₁)))
        ≤ Real.exp ((β / 2) * (h x * isingSpin (σ x) + y₁ + q x)) *
            ((1 + Real.exp (-β * (q x + y₂))) *
              Real.exp (β * ε * hamiltonianRange J h / (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
      _ = (Real.exp ((β / 2) * (h x * isingSpin (σ x) + y₁ + q x)) *
            Real.exp (β * ε * hamiltonianRange J h / (Fintype.card V : ℝ))) *
            (1 + Real.exp (-β * (q x + y₂))) := by ring
      _ = Real.exp ((β / 2) * (h x * isingSpin (σ x) + y₁ + q x) +
            β * ε * hamiltonianRange J h / (Fintype.card V : ℝ)) *
            (1 + Real.exp (-β * (q x + y₂))) := by rw [← Real.exp_add]
      _ = (Real.exp ((β / 2) * (h x * isingSpin (τ x) + y₂ + q x)) *
            Real.exp ((β / 2) * ((h x * isingSpin (σ x) + y₁) - (h x * isingSpin (τ x) + y₂)) +
              β * ε * hamiltonianRange J h / (Fintype.card V : ℝ))) *
            (1 + Real.exp (-β * (q x + y₂))) := by
          congr 1; rw [← Real.exp_add]; congr 1; ring
      _ = (Real.exp ((β / 2) * (h x * isingSpin (τ x) + y₂ + q x)) *
            (1 + Real.exp (-β * (q x + y₂)))) *
            Real.exp ((β / 2) * ((h x * isingSpin (σ x) + y₁) - (h x * isingSpin (τ x) + y₂)) +
              β * ε * hamiltonianRange J h / (Fintype.card V : ℝ)) := by ring
  have hsum_H (η : V → Bool) :
      (β / 2) * ∑ x : V, (h x * isingSpin (η x) + cavityField J h η x * isingSpin (η x)) =
        -β * isingHamiltonian J h η := by
    simp only [cavityField_apply, isingHamiltonian_def, add_mul, sum_add_distrib, sum_mul]
    have hswap : ∑ x : V, ∑ y : V, J x y * isingSpin (η y) * isingSpin (η x) =
        ∑ x : V, ∑ y : V, J x y * isingSpin (η x) * isingSpin (η y) := by
      rw [sum_comm]; refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      have hsym : J y x = J x y := congrFun (congrFun hJ x) y
      rw [hsym]
    rw [hswap]; ring
  have hprod : scaWeight β J h q σ ≤
      scaWeight β J h q τ *
        Real.exp (-β * isingHamiltonian J h σ + β * isingHamiltonian J h τ +
          β * ε * hamiltonianRange J h) := by
    have hW_eq (η : V → Bool) : scaWeight β J h q η = ∏ x : V, siteW η x :=
      scaWeight_eq_prod hJ β h q η
    rw [hW_eq σ, hW_eq τ]
    have hprod_le : (∏ x : V, siteW σ x) ≤
        ∏ x : V, (siteW τ x *
          Real.exp ((β / 2) *
            ((h x * isingSpin (σ x) + cavityField J h σ x * isingSpin (σ x)) -
              (h x * isingSpin (τ x) + cavityField J h τ x * isingSpin (τ x))) +
            β * ε * hamiltonianRange J h / (Fintype.card V : ℝ))) :=
      prod_le_prod' univ (fun x _ ↦ by dsimp [siteW]; positivity) fun x _ ↦ hsite_le x
    rw [prod_mul_distrib (f := fun x ↦ siteW τ x), ← Real.exp_sum] at hprod_le
    refine hprod_le.trans_eq ?_
    congr 2
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_sub_distrib,
      mul_sub, hsum_H σ, hsum_H τ]
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    field_simp [hcard_ne]; ring
  have hexp_ge : 1 ≤ Real.exp (-β * isingHamiltonian J h σ + β * isingHamiltonian J h τ +
      β * ε * hamiltonianRange J h) :=
    le_of_mul_le_mul_left (by rw [mul_one]; exact hw_le.trans hprod) (scaWeight_pos β J h q τ)
  have harg_nonneg := Real.one_le_exp_iff.mp hexp_ge
  nlinarith

/-- Sign-negativity witness for the literal pinning formula: for $V = \mathrm{Fin}\,2$, $J = 0$,
$h = (1, 10)$, $\varepsilon = 9/10$, and $\beta = 1/100$, the literal lower bound at site $0$ is
strictly negative. -/
theorem literal_lowerbd_neg_at_zero :
    let J : Matrix (Fin 2) (Fin 2) ℝ := 0
    let h : Fin 2 → ℝ := ![1, 10]
    let ε : ℝ := 9 / 10
    let β : ℝ := 1 / 100
    let q : Fin 2 → ℝ := fun x ↦
      |h x| + ∑ y : Fin 2, |J x y| +
        (1 / β) * Real.log (2 * (Fintype.card (Fin 2) : ℝ) * (|h x| + ∑ y : Fin 2, |J x y|) /
          (ε * hamiltonianRange J h))
    q 0 < 0 := by
  intro J h ε β q
  have hH_tt : isingHamiltonian J h ![true, true] = -11 := by
    simp [isingHamiltonian_def, J, h, Fin.sum_univ_two]; norm_num
  have hH_ff : isingHamiltonian J h ![false, false] = 11 := by
    simp [isingHamiltonian_def, J, h, Fin.sum_univ_two]; norm_num
  have hR_ge : 22 ≤ hamiltonianRange J h := by
    have h1 := abs_isingHamiltonian_sub_le_hamiltonianRange J h ![false, false] ![true, true]
    rw [hH_ff, hH_tt] at h1; norm_num at h1; exact h1
  have hR_le : hamiltonianRange J h ≤ 22 := by
    classical
    rw [hamiltonianRange_def]
    refine sup'_le _ _ fun p _ ↦ ?_
    have hp (η : Fin 2 → Bool) :
        isingHamiltonian J h η = -(isingSpin (η 0) + 10 * isingSpin (η 1)) := by
      simp [isingHamiltonian_def, J, h, Fin.sum_univ_two]
    rw [hp p.1, hp p.2]
    rcases Bool.eq_false_or_eq_true (p.1 0) with h10 | h10 <;>
      rcases Bool.eq_false_or_eq_true (p.1 1) with h11 | h11 <;>
      rcases Bool.eq_false_or_eq_true (p.2 0) with h20 | h20 <;>
      rcases Bool.eq_false_or_eq_true (p.2 1) with h21 | h21 <;>
      simp [h10, h11, h20, h21] <;> norm_num
  have hlog : Real.log (20 / 99) < -1 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num), Real.exp_neg]
    have hexp1 : Real.exp 1 < 99 / 20 := by linarith [Real.exp_one_lt_d9]
    have hinv : (99 / 20 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
      inv_strictAnti₀ (Real.exp_pos 1) hexp1
    linarith [show (99 / 20 : ℝ)⁻¹ = 20 / 99 by norm_num]
  have hq0 : q 0 = 1 + 100 * Real.log (20 / 99) := by
    dsimp [q, J, h, ε, β]
    rw [le_antisymm hR_le hR_ge]
    simp; norm_num
  linarith

end OrderPreservingCloseness

end Papers.arxiv_2007_11287
