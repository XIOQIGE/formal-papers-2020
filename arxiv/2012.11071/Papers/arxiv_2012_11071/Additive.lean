module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Josef Diblík, Alexandra
   Rodkina, Zdeněk Šmarda, "Stabilization of cycles for difference equations with a noisy PF
   control", arXiv:2012.11071, https://arxiv.org/abs/2012.11071, DOI:
   https://doi.org/10.1016/j.automatica.2020.108862. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11071.Preliminaries
public import Papers.arxiv_2012_11071.Noise

/-!
# Proportional Feedback Impulse Cycle Stabilization: Additive Skeleton & Bounds

This module formalizes the dynamical setup, admissible noise bounds, and skeleton stabilization
lemma (`\label{lemma:additive}`, `[DCDSB2017, Theorem 4.5]`) of Section 4 and
Equation `\label{4}` of E. Braverman, J. Diblík, A. Rodkina, and Z. Šmarda, *Stabilization of
cycles for difference equations with a noisy PF control* (`arXiv:2012.11071v1`), analyzing
proportional feedback control applied at every $k$-th step in the presence of bounded additive
stochastic perturbations:
$$
  x_{n+1} =
  \begin{cases}
    \max\{f(\nu x_n) + \ell \chi_{n+1}, 0\}, & k \mid n, \\
    f(x_n), & k \nmid n.
  \end{cases}
$$

Small-noise skeleton stabilization, full-cycle stabilization theorems
(`\label{th:additive}` and `\label{theorem:l0add}`), the counterexample to the unshifted lower
phase bound, and the joint non-vacuity witness are formalized in
`Papers.arxiv_2012_11071.AdditiveStabilization`.

## Source correspondence

Corresponds to `PF_impulse_cycle_AUT_for_arxiv.tex`
(`arXiv:2012.11071v1`, lines 220–225 and 821–945):

- Equation `\label{4}` and `\label{4modified_1}`: `addPFOrbit`, `addPFSkeleton`,
  `addPFOrbit_mul_add`, `addPFOrbit_mul_succ`, `addPFOrbit_mul_eq_addPFSkeleton`.
- Equations `\label{add1}`, `\label{add4}`: `addMaxExcess`, `IsAddNoiseBound`,
  `addLowerSkeleton`, `addUpperSkeleton`, `addLowerBound`, `addUpperBound`,
  `addEscapeThreshold`.
- Lemma `\label{lemma:additive}` (`[DCDSB2017, Theorem 4.5]`):
  `ae_exists_addPFSkeleton_mem_Icc`, `exists_prob_gt_addPFSkeleton_mem_Icc`,
  `ae_liminf_limsup_addPFSkeleton_mem_Icc`, and their `IsPFDensityNoise` / `IsPFUpperChargedNoise`
  specializations.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2012_11071

section OrbitAndSkeleton

variable {f : ℝ → ℝ} {b : ℝ} {k : ℕ}

/-- Trajectory of the proportional feedback difference equation with additive stochastic
perturbations applied at every step $n$ divisible by $k$:
$x_0$ at $n = 0$, $x_{n+1} = \max(f(\nu x_n) + \ell \chi_{n+1}(\omega), 0)$ when $k \mid n$, and
$x_{n+1} = f(x_n)$ otherwise. -/
noncomputable def addPFOrbit {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    if k ∣ n then max (f (ν * addPFOrbit f k ν ℓ χ x₀ ω n) + ℓ * χ (n + 1) ω) 0
    else f (addPFOrbit f k ν ℓ χ x₀ ω n)

@[simp, grind =]
theorem addPFOrbit_zero {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) :
    addPFOrbit f k ν ℓ χ x₀ ω 0 = x₀ := rfl

/-- One-step unfolding of `addPFOrbit`. -/
theorem addPFOrbit_succ {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) (n : ℕ) :
    addPFOrbit f k ν ℓ χ x₀ ω (n + 1) =
      if k ∣ n then max (f (ν * addPFOrbit f k ν ℓ χ x₀ ω n) + ℓ * χ (n + 1) ω) 0
      else f (addPFOrbit f k ν ℓ χ x₀ ω n) := rfl

@[simp]
theorem addPFOrbit_succ_of_dvd {Ω : Type*} (f : ℝ → ℝ) {k : ℕ} (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) {n : ℕ} (h : k ∣ n) :
    addPFOrbit f k ν ℓ χ x₀ ω (n + 1) =
      max (f (ν * addPFOrbit f k ν ℓ χ x₀ ω n) + ℓ * χ (n + 1) ω) 0 := by
  simp [addPFOrbit_succ, h]

@[simp]
theorem addPFOrbit_succ_of_not_dvd {Ω : Type*} (f : ℝ → ℝ) {k : ℕ} (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) {n : ℕ} (h : ¬ k ∣ n) :
    addPFOrbit f k ν ℓ χ x₀ ω (n + 1) = f (addPFOrbit f k ν ℓ χ x₀ ω n) := by
  simp [addPFOrbit_succ, h]

/-- Nonnegativity preservation along `addPFOrbit` when $f$ maps $[0, \infty)$ to $[0, \infty)$ and
$0 \le x_0$. -/
theorem IsPFSlopeMap.addPFOrbit_nonneg {Ω : Type*} {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (k : ℕ) (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (ω : Ω) (n : ℕ) :
    0 ≤ addPFOrbit f k ν ℓ χ x₀ ω n := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [addPFOrbit_succ]
    split_ifs
    · exact le_max_right _ _
    · exact hf.nonneg ih

/-- At zero noise amplitude $\ell = 0$, `addPFOrbit` reduces to `detPFOrbit` whenever $f$ satisfies
`IsPFSlopeMap f b`, $0 \le \nu$, and $0 \le x_0$. -/
theorem addPFOrbit_eq_detPFOrbit_of_zero {Ω : Type*} {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (k : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (χ : ℕ → Ω → ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (ω : Ω) :
    addPFOrbit f k ν 0 χ x₀ ω = detPFOrbit f k ν x₀ := by
  funext n
  induction n with
  | zero => simp
  | succ n ih =>
    have hnonneg : 0 ≤ addPFOrbit f k ν 0 χ x₀ ω n := hf.addPFOrbit_nonneg k ν 0 χ hx₀ ω n
    rw [addPFOrbit_succ, detPFOrbit_succ, ih]
    split_ifs
    · simp only [zero_mul, add_zero]
      exact max_eq_left (hf.nonneg (mul_nonneg hν (ih ▸ hnonneg)))
    · rfl

/-- $k$-step additive skeleton trajectory $z_0$ at $m = 0$ and
$z_{m+1} = \max(f^k(\nu z_m) + \ell \chi_m, 0)$. -/
noncomputable def addPFSkeleton (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χSeq : ℕ → ℝ) (z₀ : ℝ) : ℕ → ℝ
  | 0 => z₀
  | m + 1 => max ((f^[k]) (ν * addPFSkeleton f k ν ℓ χSeq z₀ m) + ℓ * χSeq m) 0

@[simp, grind =]
theorem addPFSkeleton_zero (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χSeq : ℕ → ℝ) (z₀ : ℝ) :
    addPFSkeleton f k ν ℓ χSeq z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem addPFSkeleton_succ (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χSeq : ℕ → ℝ) (z₀ : ℝ) (m : ℕ) :
    addPFSkeleton f k ν ℓ χSeq z₀ (m + 1) =
      max ((f^[k]) (ν * addPFSkeleton f k ν ℓ χSeq z₀ m) + ℓ * χSeq m) 0 := rfl

/-- Nonnegativity preservation along `addPFSkeleton` for $0 \le z_0$. -/
theorem addPFSkeleton_nonneg (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χSeq : ℕ → ℝ)
    {z₀ : ℝ} (hz₀ : 0 ≤ z₀) (m : ℕ) :
    0 ≤ addPFSkeleton f k ν ℓ χSeq z₀ m := by
  cases m with
  | zero => exact hz₀
  | succ m => exact le_max_right _ _

/-- Exact cycle-phase evaluation of `addPFOrbit`: for $1 \le j \le k$, the $(m k + j)$-th state
equals $f^{j-1}(\max(f(\nu x_{m k}(\omega)) + \ell \chi_{m k + 1}(\omega), 0))$. -/
theorem addPFOrbit_mul_add {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} {ν ℓ : ℝ} {χ : ℕ → Ω → ℝ}
    {x₀ : ℝ} {ω : Ω} {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) (m : ℕ) :
    addPFOrbit f k ν ℓ χ x₀ ω (m * k + j) =
      (f^[j - 1])
        (max (f (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) + ℓ * χ (m * k + 1) ω) 0) := by
  induction j with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · have hnot_dvd : ¬ k ∣ (m * k + i) := by
        intro hdvd
        have hdvd_i : k ∣ i := (Nat.dvd_add_right (dvd_mul_left k m)).mp hdvd
        exact absurd (Nat.le_of_dvd hi_pos hdvd_i) (by omega)
      have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [← Nat.add_assoc, addPFOrbit_succ_of_not_dvd f ν ℓ χ x₀ ω hnot_dvd,
        ih (by omega) (by omega), hsub, Function.iterate_succ_apply']

/-- Exact $k$-step jump recurrence along multiples of $k$ for `addPFOrbit` when $1 \le k$:
$x_{(m + 1) k}(\omega) = f^{k-1}(\max(f(\nu x_{m k}(\omega)) + \ell \chi_{m k + 1}(\omega), 0))$. -/
theorem addPFOrbit_mul_succ {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {ν ℓ : ℝ}
    {χ : ℕ → Ω → ℝ} {x₀ : ℝ} {ω : Ω} (m : ℕ) :
    addPFOrbit f k ν ℓ χ x₀ ω ((m + 1) * k) =
      (f^[k - 1])
        (max (f (ν * addPFOrbit f k ν ℓ χ x₀ ω (m * k)) + ℓ * χ (m * k + 1) ω) 0) := by
  rw [Nat.succ_mul]
  exact addPFOrbit_mul_add hk le_rfl m

/-- For period $k = 1$, sampled states $x_{m \cdot 1}(\omega)$ of `addPFOrbit` coincide exactly
with `addPFSkeleton` driven by $m \mapsto \chi_{m \cdot 1 + 1}(\omega)$. -/
theorem addPFOrbit_mul_eq_addPFSkeleton {Ω : Type*} (f : ℝ → ℝ) (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) (m : ℕ) :
    addPFOrbit f 1 ν ℓ χ x₀ ω (m * 1) =
      addPFSkeleton f 1 ν ℓ (fun m ↦ χ (m * 1 + 1) ω) x₀ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [addPFOrbit_mul_succ le_rfl m, ih]
    simp

end OrbitAndSkeleton

/-! ### Admissible Noise Bound and Skeleton / Cycle Endpoints -/

section AddBoundsAPI

variable {f : ℝ → ℝ} {b : ℝ} {k : ℕ}

private lemma strictMonoOn_iterate_Icc_add (hf : IsPFSlopeMap f b) {j : ℕ} (hj : j ≤ k) :
    StrictMonoOn (f^[j]) (Set.Icc 0 (pfThreshold f b k)) := by
  induction j with
  | zero => exact strictMonoOn_id
  | succ i ih =>
    have hi_le : i ≤ k := Nat.le_of_succ_le hj
    have ih' := ih hi_le
    have hmaps : Set.MapsTo (f^[i]) (Set.Icc 0 (pfThreshold f b k)) (Set.Icc 0 b) := by
      intro u hu
      have h0 : (f^[i]) 0 = 0 := by
        clear * - hf
        induction i with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, hf.map_zero]
      have htop : (f^[i]) (pfThreshold f b k) ≤ b := by
        rw [show k = i + (k - i) from (Nat.add_sub_of_le hi_le).symm,
          hf.iterate_pfThreshold_add i (k - i)]
        exact hf.pfThreshold_le_self (by omega)
      exact ⟨by simpa [h0] using ih'.monotoneOn ⟨le_rfl, (hf.pfThreshold_pos k).le⟩ hu hu.1,
        (ih'.monotoneOn hu ⟨(hf.pfThreshold_pos k).le, le_rfl⟩ hu.2).trans htop⟩
    rw [Function.iterate_succ']
    exact hf.strictMonoOn_Icc.comp ih' hmaps

/-- Continuity of the $j$-th iterate $f^j$ on $[0, \infty)$. -/
theorem continuousOn_iterate_nonneg_add (hf : IsPFSlopeMap f b) (j : ℕ) :
    ContinuousOn (f^[j]) (Set.Ici 0) := by
  induction j with
  | zero => exact continuousOn_id
  | succ i ih =>
    have hmaps : Set.MapsTo (f^[i]) (Set.Ici 0) (Set.Ici 0) := by
      clear * - hf
      induction i with
      | zero => exact fun _ hx ↦ hx
      | succ m ihm => rw [Function.iterate_succ']; exact hf.mapsTo_nonneg.comp ihm
    rw [Function.iterate_succ']
    exact hf.continuousOn_nonneg.comp ih hmaps

private lemma iterate_zero_eq_zero (hf : IsPFSlopeMap f b) (j : ℕ) : (f^[j]) 0 = 0 := by
  induction j with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, hf.map_zero]

/-- Positivity of $\nu(x^*)$ for $x^* \in (0, f(b))$ and $k \ge 1$. -/
theorem pfControlParam_pos_of_mem_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) : 0 < pfControlParam f b k xStar :=
  (pfControlParam_mem_Ioo_zero_one hf hk hxStar).1

/-- Strict upper bound $x^* < b_k / \nu(x^*)$ for $x^* \in (0, f(b))$ and $k \ge 1$. -/
theorem xStar_lt_pfThreshold_div_controlParam (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    xStar < pfThreshold f b k / pfControlParam f b k xStar := by
  have hν_pos := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  rw [lt_div_iff₀' hν_pos, pfControlParam_mul_self hf hxStar]
  exact (pfIterInv_mem_Ioo hf k hxStar).2

/-- Positivity of $b_k / \nu(x^*) - f^k(b_k)$ for $x^* \in (0, f(b))$ and $k \ge 1$. -/
theorem pfThreshold_div_controlParam_sub_pos (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    0 < pfThreshold f b k / pfControlParam f b k xStar - (f^[k]) (pfThreshold f b k) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  have hfk := hf.iterate hk
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hB_pos : 0 < B := hf.pfThreshold_pos k
  have hx_lt : xStar < B / ν := xStar_lt_pfThreshold_div_controlParam hf hk hxStar
  have hanti : (f^[k]) B / B < (f^[k]) (ν * xStar) / (ν * xStar) :=
    hfk.strictAntiOn_div_Ioc ⟨mul_pos hν_pos hxStar.1, ((lt_div_iff₀' hν_pos).mp hx_lt).le⟩
      ⟨hB_pos, le_rfl⟩ ((lt_div_iff₀' hν_pos).mp hx_lt)
  have hfix : (f^[k]) (ν * xStar) = xStar := iterate_pfControlParam_mul_self hf hxStar
  rw [hfix, div_mul_cancel_right₀ hxStar.1.ne', lt_inv_comm₀ (div_pos (hfk.pos_of_mem_Ioc
    ⟨hB_pos, le_rfl⟩) hB_pos) hν_pos, inv_div] at hanti
  exact sub_pos.mpr ((lt_div_comm₀ hν_pos (hfk.pos_of_mem_Ioc ⟨hB_pos, le_rfl⟩)).mp hanti)

/-- Maximum excess $\max_{x \in [0, x^*]} (f^k(\nu x) - x)$ on $[0, x^*]$. -/
noncomputable def addMaxExcess (f : ℝ → ℝ) (k : ℕ) (ν xStar : ℝ) : ℝ :=
  sSup ((fun x ↦ (f^[k]) (ν * x) - x) '' Set.Icc 0 xStar)

/-- Definitional unfolding of `addMaxExcess`. -/
theorem addMaxExcess_def (f : ℝ → ℝ) (k : ℕ) (ν xStar : ℝ) :
    addMaxExcess f k ν xStar = sSup ((fun x ↦ (f^[k]) (ν * x) - x) '' Set.Icc 0 xStar) := rfl

private lemma continuousOn_g_sub_id (hf : IsPFSlopeMap f b) {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    ContinuousOn (fun x ↦ (f^[k]) (ν * x) - x) (Set.Ici 0) := by
  have hmaps : Set.MapsTo (fun x : ℝ ↦ ν * x) (Set.Ici 0) (Set.Ici 0) :=
    fun _ hx ↦ mul_nonneg hν hx
  exact ((continuousOn_iterate_nonneg_add hf k).comp
    (continuous_const.mul continuous_id).continuousOn hmaps).sub continuousOn_id

/-- Strict positivity of `addMaxExcess` at $\nu = \nu(x^*)$ for $x^* \in (0, f(b))$ and
$k \ge 1$. -/
theorem addMaxExcess_pos (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    0 < addMaxExcess f k (pfControlParam f b k xStar) xStar := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  have hfk := hf.iterate hk
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hx_lt : xStar < B / ν := xStar_lt_pfThreshold_div_controlParam hf hk hxStar
  let xm : ℝ := xStar / 2
  have hxm_pos : 0 < xm := half_pos hxStar.1
  have hxm_lt : xm < xStar := half_lt_self hxStar.1
  have hxm_mem : xm ∈ Set.Icc 0 xStar := ⟨hxm_pos.le, hxm_lt.le⟩
  have hanti : (f^[k]) (ν * xStar) / (ν * xStar) < (f^[k]) (ν * xm) / (ν * xm) :=
    hfk.strictAntiOn_div_Ioc ⟨mul_pos hν_pos hxm_pos,
      (le_div_iff₀' hν_pos).mp (hxm_lt.le.trans hx_lt.le)⟩
      ⟨mul_pos hν_pos hxStar.1, ((lt_div_iff₀' hν_pos).mp hx_lt).le⟩
      (mul_lt_mul_of_pos_left hxm_lt hν_pos)
  have hfix : (f^[k]) (ν * xStar) = xStar := iterate_pfControlParam_mul_self hf hxStar
  have hone_lt : 1 < (f^[k]) (ν * xm) / xm := by
    rw [hfix, div_mul_cancel_right₀ hxStar.1.ne', div_mul_eq_div_div_swap,
      lt_div_iff₀ hν_pos, inv_mul_cancel₀ hν_pos.ne'] at hanti
    exact hanti
  have hex_pos : 0 < (f^[k]) (ν * xm) - xm := sub_pos.mpr ((one_lt_div hxm_pos).mp hone_lt)
  have hbdd : BddAbove ((fun x ↦ (f^[k]) (ν * x) - x) '' Set.Icc 0 xStar) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_g_sub_id hf hν_pos.le k).mono Set.Icc_subset_Ici_self)).bddAbove
  exact hex_pos.trans_le (le_csSup hbdd (Set.mem_image_of_mem _ hxm_mem))

/-- Admissible additive noise bound $0 < \delta_0 < \min(b_k / \nu - g(b_k / \nu),
\max_{x \in [0, x^*]} (g(x) - x))$. -/
def IsAddNoiseBound (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) : Prop :=
  0 < δ₀ ∧
  δ₀ < min (pfThreshold f b k / pfControlParam f b k xStar - (f^[k]) (pfThreshold f b k))
    (addMaxExcess f k (pfControlParam f b k xStar) xStar)

/-- Definitional unfolding of `IsAddNoiseBound`. -/
theorem isAddNoiseBound_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) :
    IsAddNoiseBound f b k xStar δ₀ =
      (0 < δ₀ ∧
        δ₀ < min (pfThreshold f b k / pfControlParam f b k xStar - (f^[k]) (pfThreshold f b k))
          (addMaxExcess f k (pfControlParam f b k xStar) xStar)) := rfl

@[simp, grind =]
theorem isAddNoiseBound_iff {f : ℝ → ℝ} {b : ℝ} {k : ℕ} {xStar δ₀ : ℝ} :
    IsAddNoiseBound f b k xStar δ₀ ↔
      0 < δ₀ ∧
      δ₀ < min (pfThreshold f b k / pfControlParam f b k xStar - (f^[k]) (pfThreshold f b k))
        (addMaxExcess f k (pfControlParam f b k xStar) xStar) := Iff.rfl

/-- Strict positivity $0 < \delta_0$ from `IsAddNoiseBound`. -/
theorem IsAddNoiseBound.pos {f : ℝ → ℝ} {b : ℝ} {k : ℕ} {xStar δ₀ : ℝ}
    (h : IsAddNoiseBound f b k xStar δ₀) : 0 < δ₀ := h.1

/-- Upper bound $\delta_0 < b_k / \nu(x^*) - f^k(b_k)$ from `IsAddNoiseBound`. -/
theorem IsAddNoiseBound.lt_threshold_sub {f : ℝ → ℝ} {b : ℝ} {k : ℕ} {xStar δ₀ : ℝ}
    (h : IsAddNoiseBound f b k xStar δ₀) :
    δ₀ < pfThreshold f b k / pfControlParam f b k xStar - (f^[k]) (pfThreshold f b k) :=
  (lt_min_iff.mp h.2).1

/-- Upper bound $\delta_0 < \mathrm{addMaxExcess}$ from `IsAddNoiseBound`. -/
theorem IsAddNoiseBound.lt_maxExcess {f : ℝ → ℝ} {b : ℝ} {k : ℕ} {xStar δ₀ : ℝ}
    (h : IsAddNoiseBound f b k xStar δ₀) :
    δ₀ < addMaxExcess f k (pfControlParam f b k xStar) xStar :=
  (lt_min_iff.mp h.2).2

/-- Existence of an admissible noise bound $\delta_0 > 0$ for every $x^* \in (0, f(b))$ and
$k \ge 1$. -/
theorem exists_isAddNoiseBound (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    ∃ δ₀ : ℝ, IsAddNoiseBound f b k xStar δ₀ := by
  let M := min (pfThreshold f b k / pfControlParam f b k xStar - (f^[k]) (pfThreshold f b k))
    (addMaxExcess f k (pfControlParam f b k xStar) xStar)
  have hM : 0 < M := lt_min (pfThreshold_div_controlParam_sub_pos hf hk hxStar)
    (addMaxExcess_pos hf hk hxStar)
  exact ⟨M / 2, half_pos hM, half_lt_self hM⟩

/-- Lower skeleton boundary $y_1 = \sup \{ x \in [0, x^*] \mid f^k(\nu x) - x \ge \delta_0 \}$. -/
noncomputable def addLowerSkeleton (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) : ℝ :=
  sSup {x ∈ Set.Icc 0 xStar | δ₀ ≤ (f^[k]) (pfControlParam f b k xStar * x) - x}

/-- Definitional unfolding of `addLowerSkeleton`. -/
theorem addLowerSkeleton_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) :
    addLowerSkeleton f b k xStar δ₀ =
      sSup {x ∈ Set.Icc 0 xStar | δ₀ ≤ (f^[k]) (pfControlParam f b k xStar * x) - x} := rfl

/-- Upper skeleton boundary
$y_2 = \inf \{ x \in [x^*, b_k / \nu] \mid f^k(\nu x) - x \le -\delta_0 \}$. -/
noncomputable def addUpperSkeleton (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) : ℝ :=
  sInf {x ∈ Set.Icc xStar (pfThreshold f b k / pfControlParam f b k xStar) |
    (f^[k]) (pfControlParam f b k xStar * x) - x ≤ -δ₀}

/-- Definitional unfolding of `addUpperSkeleton`. -/
theorem addUpperSkeleton_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) :
    addUpperSkeleton f b k xStar δ₀ =
      sInf {x ∈ Set.Icc xStar (pfThreshold f b k / pfControlParam f b k xStar) |
        (f^[k]) (pfControlParam f b k xStar * x) - x ≤ -δ₀} := rfl

/-- Lower cycle preimage $\hat{x}_1 = \nu(x^*) y_1$. -/
noncomputable def addLowerBound (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) : ℝ :=
  pfControlParam f b k xStar * addLowerSkeleton f b k xStar δ₀

/-- Definitional unfolding of `addLowerBound`. -/
theorem addLowerBound_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) :
    addLowerBound f b k xStar δ₀ =
      pfControlParam f b k xStar * addLowerSkeleton f b k xStar δ₀ := rfl

/-- Upper cycle preimage $\hat{x}_2 = \nu(x^*) y_2$. -/
noncomputable def addUpperBound (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) : ℝ :=
  pfControlParam f b k xStar * addUpperSkeleton f b k xStar δ₀

/-- Definitional unfolding of `addUpperBound`. -/
theorem addUpperBound_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) :
    addUpperBound f b k xStar δ₀ =
      pfControlParam f b k xStar * addUpperSkeleton f b k xStar δ₀ := rfl

/-- Escape threshold $y_3 = \inf \{ x \in [x^*, \infty) \mid f^k(\nu x) - \delta_0 \le y_1 \}$
in `WithTop ℝ` (taking the value `⊤` when the set is empty). -/
noncomputable def addEscapeThreshold (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) : WithTop ℝ :=
  sInf (WithTop.some '' {x ∈ Set.Ici xStar |
    (f^[k]) (pfControlParam f b k xStar * x) - δ₀ ≤ addLowerSkeleton f b k xStar δ₀})

/-- Definitional unfolding of `addEscapeThreshold`. -/
theorem addEscapeThreshold_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (xStar δ₀ : ℝ) :
    addEscapeThreshold f b k xStar δ₀ =
      sInf (WithTop.some '' {x ∈ Set.Ici xStar |
        (f^[k]) (pfControlParam f b k xStar * x) - δ₀ ≤ addLowerSkeleton f b k xStar δ₀}) := rfl

private lemma addLowerSkeleton_mem_and_eq (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    addLowerSkeleton f b k xStar δ₀ ∈ Set.Ioo 0 xStar ∧
      (f^[k]) (pfControlParam f b k xStar * addLowerSkeleton f b k xStar δ₀) -
        addLowerSkeleton f b k xStar δ₀ = δ₀ := by
  set ν := pfControlParam f b k xStar
  set ϕ : ℝ → ℝ := fun x ↦ (f^[k]) (ν * x) - x
  set S₁ : Set ℝ := {x ∈ Set.Icc 0 xStar | δ₀ ≤ ϕ x}
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hcont : ContinuousOn ϕ (Set.Ici 0) := continuousOn_g_sub_id hf hν_pos.le k
  have himg_ne : (ϕ '' Set.Icc 0 xStar).Nonempty :=
    (Set.nonempty_Icc.mpr hxStar.1.le).image ϕ
  obtain ⟨_, ⟨xa, hxa_mem, rfl⟩, hxa_gt⟩ := exists_lt_of_lt_csSup himg_ne hδ₀.lt_maxExcess
  have hS₁_ne : S₁.Nonempty := ⟨xa, hxa_mem, hxa_gt.le⟩
  have hS₁_bdd : BddAbove S₁ := ⟨xStar, fun _ hx ↦ hx.1.2⟩
  have hS₁_eq : S₁ = Set.Icc 0 xStar ∩ (Set.Ici 0 ∩ ϕ ⁻¹' Set.Ici δ₀) := by
    ext x
    simp only [S₁, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, Set.mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hS₁_closed : IsClosed S₁ := by
    rw [hS₁_eq]
    exact isClosed_Icc.inter (hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
  have hy₁_mem : addLowerSkeleton f b k xStar δ₀ ∈ S₁ :=
    hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have hϕ0 : ϕ 0 = 0 := by
    change (f^[k]) (ν * 0) - 0 = 0
    rw [mul_zero, iterate_zero_eq_zero hf k, sub_zero]
  have hϕxStar : ϕ xStar = 0 := by
    change (f^[k]) (ν * xStar) - xStar = 0
    rw [iterate_pfControlParam_mul_self hf hxStar, sub_self]
  have hy₁_ne0 : addLowerSkeleton f b k xStar δ₀ ≠ 0 := fun h ↦ by
    have hle := hy₁_mem.2; rw [h, hϕ0] at hle; linarith [hδ₀.pos]
  have hy₁_nexStar : addLowerSkeleton f b k xStar δ₀ ≠ xStar := fun h ↦ by
    have hle := hy₁_mem.2; rw [h, hϕxStar] at hle; linarith [hδ₀.pos]
  have hy₁_Ioo : addLowerSkeleton f b k xStar δ₀ ∈ Set.Ioo 0 xStar :=
    ⟨lt_of_le_of_ne hy₁_mem.1.1 hy₁_ne0.symm, lt_of_le_of_ne hy₁_mem.1.2 hy₁_nexStar⟩
  refine ⟨hy₁_Ioo, le_antisymm ?_ hy₁_mem.2⟩
  by_contra hgt
  push Not at hgt
  have hcont_at : ContinuousAt ϕ (addLowerSkeleton f b k xStar δ₀) :=
    hcont.continuousAt (Ici_mem_nhds hy₁_Ioo.1)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (hcont_at.preimage_mem_nhds (Ioi_mem_nhds hgt))
  let x' := min xStar (addLowerSkeleton f b k xStar δ₀ + r / 2)
  have hy₁_lt_x' : addLowerSkeleton f b k xStar δ₀ < x' :=
    lt_min hy₁_Ioo.2 (by linarith)
  have hx'_ball : x' ∈ Metric.ball (addLowerSkeleton f b k xStar δ₀) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy₁_lt_x')]
    linarith [min_le_right xStar (addLowerSkeleton f b k xStar δ₀ + r / 2)]
  have hx'_mem : x' ∈ S₁ :=
    ⟨⟨hy₁_Ioo.1.le.trans hy₁_lt_x'.le, min_le_left _ _⟩, (hr hx'_ball).le⟩
  exact not_lt_of_ge (le_csSup hS₁_bdd hx'_mem) hy₁_lt_x'

private lemma addUpperSkeleton_mem_and_eq (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    addUpperSkeleton f b k xStar δ₀ ∈
      Set.Ioo xStar (pfThreshold f b k / pfControlParam f b k xStar) ∧
      (f^[k]) (pfControlParam f b k xStar * addUpperSkeleton f b k xStar δ₀) -
        addUpperSkeleton f b k xStar δ₀ = -δ₀ := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set ϕ : ℝ → ℝ := fun x ↦ (f^[k]) (ν * x) - x
  set S₂ : Set ℝ := {x ∈ Set.Icc xStar (B / ν) | ϕ x ≤ -δ₀}
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hx_lt : xStar < B / ν := xStar_lt_pfThreshold_div_controlParam hf hk hxStar
  have hcont : ContinuousOn ϕ (Set.Ici 0) := continuousOn_g_sub_id hf hν_pos.le k
  have hϕ_top : ϕ (B / ν) ≤ -δ₀ := by
    have hmul : ν * (B / ν) = B := mul_div_cancel₀ B hν_pos.ne'
    have hlt : δ₀ < B / ν - (f^[k]) B := hδ₀.lt_threshold_sub
    dsimp only [ϕ]
    rw [hmul]
    linarith
  have hS₂_ne : S₂.Nonempty := ⟨B / ν, ⟨hx_lt.le, le_rfl⟩, hϕ_top⟩
  have hS₂_bdd : BddBelow S₂ := ⟨xStar, fun _ hx ↦ hx.1.1⟩
  have hS₂_eq : S₂ = Set.Icc xStar (B / ν) ∩ (Set.Ici 0 ∩ ϕ ⁻¹' Set.Iic (-δ₀)) := by
    ext x
    simp only [S₂, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, Set.mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hxStar.1.le.trans h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hS₂_closed : IsClosed S₂ := by
    rw [hS₂_eq]
    exact isClosed_Icc.inter (hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
  have hy₂_mem : addUpperSkeleton f b k xStar δ₀ ∈ S₂ :=
    hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have hϕxStar : ϕ xStar = 0 := by
    change (f^[k]) (ν * xStar) - xStar = 0
    rw [iterate_pfControlParam_mul_self hf hxStar, sub_self]
  have hy₂_nexStar : addUpperSkeleton f b k xStar δ₀ ≠ xStar := fun h ↦ by
    have hle := hy₂_mem.2; rw [h, hϕxStar] at hle; linarith [hδ₀.pos]
  have hy₂_gt_xStar : xStar < addUpperSkeleton f b k xStar δ₀ :=
    lt_of_le_of_ne hy₂_mem.1.1 hy₂_nexStar.symm
  have hy₂_eq : (f^[k]) (ν * addUpperSkeleton f b k xStar δ₀) -
      addUpperSkeleton f b k xStar δ₀ = -δ₀ := by
    refine le_antisymm hy₂_mem.2 ?_
    by_contra hlt
    push Not at hlt
    have hcont_at : ContinuousAt ϕ (addUpperSkeleton f b k xStar δ₀) :=
      hcont.continuousAt (Ici_mem_nhds (hxStar.1.trans hy₂_gt_xStar))
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (hcont_at.preimage_mem_nhds (Iio_mem_nhds hlt))
    let x' := max xStar (addUpperSkeleton f b k xStar δ₀ - r / 2)
    have hx'_lt_y₂ : x' < addUpperSkeleton f b k xStar δ₀ :=
      max_lt hy₂_gt_xStar (by linarith)
    have hx'_ball : x' ∈ Metric.ball (addUpperSkeleton f b k xStar δ₀) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx'_lt_y₂), neg_sub]
      linarith [le_max_right xStar (addUpperSkeleton f b k xStar δ₀ - r / 2)]
    have hx'_mem : x' ∈ S₂ :=
      ⟨⟨le_max_left _ _, hx'_lt_y₂.le.trans hy₂_mem.1.2⟩, (hr hx'_ball).le⟩
    exact not_lt_of_ge (csInf_le hS₂_bdd hx'_mem) hx'_lt_y₂
  have hy₂_neTop : addUpperSkeleton f b k xStar δ₀ ≠ B / ν := fun h ↦ by
    have hmul : ν * (B / ν) = B := mul_div_cancel₀ B hν_pos.ne'
    have hlt : δ₀ < B / ν - (f^[k]) B := hδ₀.lt_threshold_sub
    have heq := hy₂_eq
    rw [h, hmul] at heq
    have hsum : B / ν - (f^[k]) B = δ₀ := by
      calc
        B / ν - (f^[k]) B = -((f^[k]) B - B / ν) := (neg_sub _ _).symm
        _ = -(-δ₀) := congrArg Neg.neg heq
        _ = δ₀ := neg_neg δ₀
    exact hlt.ne' hsum
  exact ⟨⟨hy₂_gt_xStar, lt_of_le_of_ne hy₂_mem.1.2 hy₂_neTop⟩, hy₂_eq⟩

/-- Strict positivity $0 < y_1$ of `addLowerSkeleton`. -/
theorem addLowerSkeleton_pos (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    0 < addLowerSkeleton f b k xStar δ₀ :=
  (addLowerSkeleton_mem_and_eq hf hk hxStar hδ₀).1.1

/-- Strict upper bound $y_1 < x^*$ on `addLowerSkeleton`. -/
theorem addLowerSkeleton_lt_self (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    addLowerSkeleton f b k xStar δ₀ < xStar :=
  (addLowerSkeleton_mem_and_eq hf hk hxStar hδ₀).1.2

/-- Strict lower bound $x^* < y_2$ on `addUpperSkeleton`. -/
theorem self_lt_addUpperSkeleton (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    xStar < addUpperSkeleton f b k xStar δ₀ :=
  (addUpperSkeleton_mem_and_eq hf hk hxStar hδ₀).1.1

/-- Strict ordering $y_1 < y_2$ between `addLowerSkeleton` and `addUpperSkeleton`. -/
theorem addLowerSkeleton_lt_addUpperSkeleton (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    addLowerSkeleton f b k xStar δ₀ < addUpperSkeleton f b k xStar δ₀ :=
  (addLowerSkeleton_lt_self hf hk hxStar hδ₀).trans (self_lt_addUpperSkeleton hf hk hxStar hδ₀)

/-- Strict upper bound $y_2 < b_k / \nu(x^*)$ on `addUpperSkeleton`. -/
theorem addUpperSkeleton_lt_div (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    addUpperSkeleton f b k xStar δ₀ < pfThreshold f b k / pfControlParam f b k xStar :=
  (addUpperSkeleton_mem_and_eq hf hk hxStar hδ₀).1.2

/-- Fixed-point excess identity $f^k(\nu(x^*) y_1) - y_1 = \delta_0$. -/
theorem iterate_controlParam_mul_addLowerSkeleton_sub (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    (f^[k]) (pfControlParam f b k xStar * addLowerSkeleton f b k xStar δ₀) -
      addLowerSkeleton f b k xStar δ₀ = δ₀ :=
  (addLowerSkeleton_mem_and_eq hf hk hxStar hδ₀).2

/-- Fixed-point excess identity $f^k(\nu(x^*) y_2) - y_2 = -\delta_0$. -/
theorem iterate_controlParam_mul_addUpperSkeleton_sub (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    (f^[k]) (pfControlParam f b k xStar * addUpperSkeleton f b k xStar δ₀) -
      addUpperSkeleton f b k xStar δ₀ = -δ₀ :=
  (addUpperSkeleton_mem_and_eq hf hk hxStar hδ₀).2

/-- Strict positivity $0 < \hat{x}_1$ of `addLowerBound`. -/
theorem addLowerBound_pos (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    0 < addLowerBound f b k xStar δ₀ :=
  mul_pos (pfControlParam_pos_of_mem_Ioo hf hk hxStar) (addLowerSkeleton_pos hf hk hxStar hδ₀)

/-- Strict inequality $\hat{x}_1 < \nu(x^*) x^* = \hat{x}$. -/
theorem addLowerBound_lt_controlParam_mul (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    addLowerBound f b k xStar δ₀ < pfControlParam f b k xStar * xStar :=
  mul_lt_mul_of_pos_left (addLowerSkeleton_lt_self hf hk hxStar hδ₀)
    (pfControlParam_pos_of_mem_Ioo hf hk hxStar)

/-- Strict inequality $\hat{x} = \nu(x^*) x^* < \hat{x}_2$. -/
theorem controlParam_mul_lt_addUpperBound (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    pfControlParam f b k xStar * xStar < addUpperBound f b k xStar δ₀ :=
  mul_lt_mul_of_pos_left (self_lt_addUpperSkeleton hf hk hxStar hδ₀)
    (pfControlParam_pos_of_mem_Ioo hf hk hxStar)

/-- Strict upper bound $\hat{x}_2 < b_k$ on `addUpperBound`. -/
theorem addUpperBound_lt_pfThreshold (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀) :
    addUpperBound f b k xStar δ₀ < pfThreshold f b k := by
  have hν_pos := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  calc
    addUpperBound f b k xStar δ₀ =
        pfControlParam f b k xStar * addUpperSkeleton f b k xStar δ₀ := rfl
    _ < pfControlParam f b k xStar * (pfThreshold f b k / pfControlParam f b k xStar) :=
      mul_lt_mul_of_pos_left (addUpperSkeleton_lt_div hf hk hxStar hδ₀) hν_pos
    _ = pfThreshold f b k := mul_div_cancel₀ _ hν_pos.ne'

/-- Small-noise convergence $y_1(\delta_0) \to x^*$ and $y_2(\delta_0) \to x^*$ as
$\delta_0 \to 0^+$: for every $\eta > 0$ there exists $\delta_{\max} > 0$ such that for all
$\delta_0 \in (0, \delta_{\max})$ satisfying `IsAddNoiseBound f b k xStar δ₀`, both
$y_1(\delta_0)$ and $y_2(\delta_0)$ lie in $(x^* - \eta, x^* + \eta)$. -/
theorem exists_isAddNoiseBound_addSkeleton_mem_Ioo (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b)) {η : ℝ} (hη : 0 < η) :
    ∃ δMax > 0, ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < δMax → IsAddNoiseBound f b k xStar δ₀ →
      addLowerSkeleton f b k xStar δ₀ ∈ Set.Ioo (xStar - η) (xStar + η) ∧
      addUpperSkeleton f b k xStar δ₀ ∈ Set.Ioo (xStar - η) (xStar + η) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  have hfk := hf.iterate hk
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hx_lt : xStar < B / ν := xStar_lt_pfThreshold_div_controlParam hf hk hxStar
  let η' := min (η / 2) (min (xStar / 2) ((B / ν - xStar) / 2))
  have hη'_pos : 0 < η' :=
    lt_min (half_pos hη) (lt_min (half_pos hxStar.1) (half_pos (sub_pos.mpr hx_lt)))
  let xL := xStar - η'
  let xR := xStar + η'
  have hxL_pos : 0 < xL := by
    have : η' ≤ xStar / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hxStar.1]
  have hxL_lt : xL < xStar := sub_lt_self xStar hη'_pos
  have hxR_gt : xStar < xR := lt_add_of_pos_right xStar hη'_pos
  have hxR_pos : 0 < xR := hxStar.1.trans hxR_gt
  have hxR_lt : xR < B / ν := by
    have : η' ≤ (B / ν - xStar) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hfix : (f^[k]) (ν * xStar) = xStar := iterate_pfControlParam_mul_self hf hxStar
  have hantiL : (f^[k]) (ν * xStar) / (ν * xStar) < (f^[k]) (ν * xL) / (ν * xL) :=
    hfk.strictAntiOn_div_Ioc
      ⟨mul_pos hν_pos hxL_pos, (le_div_iff₀' hν_pos).mp (hxL_lt.le.trans hx_lt.le)⟩
      ⟨mul_pos hν_pos hxStar.1, (le_div_iff₀' hν_pos).mp hx_lt.le⟩
      (mul_lt_mul_of_pos_left hxL_lt hν_pos)
  have hδL_pos : 0 < (f^[k]) (ν * xL) - xL := by
    rw [hfix, div_mul_cancel_right₀ hxStar.1.ne', div_mul_eq_div_div_swap,
      lt_div_iff₀ hν_pos, inv_mul_cancel₀ hν_pos.ne'] at hantiL
    exact sub_pos.mpr ((one_lt_div hxL_pos).mp hantiL)
  have hantiR : (f^[k]) (ν * xR) / (ν * xR) < (f^[k]) (ν * xStar) / (ν * xStar) :=
    hfk.strictAntiOn_div_Ioc ⟨mul_pos hν_pos hxStar.1, (le_div_iff₀' hν_pos).mp hx_lt.le⟩
      ⟨mul_pos hν_pos hxR_pos, (le_div_iff₀' hν_pos).mp hxR_lt.le⟩
      (mul_lt_mul_of_pos_left hxR_gt hν_pos)
  have hδR_pos : 0 < xR - (f^[k]) (ν * xR) := by
    rw [hfix, div_mul_cancel_right₀ hxStar.1.ne', div_mul_eq_div_div_swap,
      div_lt_iff₀ hν_pos, inv_mul_cancel₀ hν_pos.ne'] at hantiR
    exact sub_pos.mpr ((div_lt_one hxR_pos).mp hantiR)
  refine ⟨min ((f^[k]) (ν * xL) - xL) (xR - (f^[k]) (ν * xR)), lt_min hδL_pos hδR_pos, ?_⟩
  intro δ₀ _ hδ₀_lt hδ₀
  obtain ⟨hδ₀_L, hδ₀_R⟩ := lt_min_iff.mp hδ₀_lt
  have hy₁_lt : addLowerSkeleton f b k xStar δ₀ < xStar :=
    addLowerSkeleton_lt_self hf hk hxStar hδ₀
  have hy₂_gt : xStar < addUpperSkeleton f b k xStar δ₀ :=
    self_lt_addUpperSkeleton hf hk hxStar hδ₀
  have hbdd₁ : BddAbove {x ∈ Set.Icc 0 xStar | δ₀ ≤ (f^[k]) (ν * x) - x} :=
    ⟨xStar, fun _ hx ↦ hx.1.2⟩
  have hxL_le_y₁ : xL ≤ addLowerSkeleton f b k xStar δ₀ :=
    le_csSup hbdd₁ ⟨⟨hxL_pos.le, hxL_lt.le⟩, hδ₀_L.le⟩
  have hbdd₂ : BddBelow {x ∈ Set.Icc xStar (B / ν) | (f^[k]) (ν * x) - x ≤ -δ₀} :=
    ⟨xStar, fun _ hx ↦ hx.1.1⟩
  have hy₂_le_xR : addUpperSkeleton f b k xStar δ₀ ≤ xR :=
    csInf_le hbdd₂ ⟨⟨hxR_gt.le, hxR_lt.le⟩, by linarith⟩
  have hη'_le : η' ≤ η / 2 := min_le_left _ _
  exact ⟨⟨by linarith [hxL_le_y₁], hy₁_lt.trans (by linarith)⟩,
    ⟨(by linarith : xStar - η < xStar).trans hy₂_gt, hy₂_le_xR.trans_lt (by linarith)⟩⟩

end AddBoundsAPI

/-! ### Deterministic and Stochastic Skeleton Stabilization -/

section SkeletonStabilization

variable {f : ℝ → ℝ} {b : ℝ} {k : ℕ}

/-- Positivity of $b_k / \nu(x^*)$ for $x^* \in (0, f(b))$ and $k \ge 1$. -/
theorem pfThreshold_div_controlParam_pos (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    0 < pfThreshold f b k / pfControlParam f b k xStar :=
  div_pos (hf.pfThreshold_pos k) (pfControlParam_pos_of_mem_Ioo hf hk hxStar)

/-- Positivity of $f^j(x)$ for $x > 0$ when $f$ maps $(0, \infty)$ into $(0, \infty)$. -/
theorem iterate_pos_of_pos_add (hf_pos : ∀ x > 0, 0 < f x) (j : ℕ) :
    ∀ x > 0, 0 < (f^[j]) x := by
  induction j with
  | zero => intro x hx; exact hx
  | succ i ih => intro x hx; rw [Function.iterate_succ_apply']; exact hf_pos _ (ih x hx)

/-- Monotonicity of $x \mapsto f^k(\nu(x^*) x)$ on $[0, b_k / \nu(x^*)]$. -/
theorem g_monotoneOn_Icc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    MonotoneOn (fun x ↦ (f^[k]) (pfControlParam f b k xStar * x))
      (Set.Icc 0 (pfThreshold f b k / pfControlParam f b k xStar)) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hmono_iter : MonotoneOn (f^[k]) (Set.Icc 0 B) :=
    (strictMonoOn_iterate_Icc_add hf le_rfl).monotoneOn
  intro x₁ hx₁ x₂ hx₂ hle
  exact hmono_iter ⟨mul_nonneg hν_pos.le hx₁.1, (le_div_iff₀' hν_pos).mp hx₁.2⟩
    ⟨mul_nonneg hν_pos.le hx₂.1, (le_div_iff₀' hν_pos).mp hx₂.2⟩
    (mul_le_mul_of_nonneg_left hle hν_pos.le)

private lemma g_gt_self_on_Ioo_zero_y₁ (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ x : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀)
    (hx : x ∈ Set.Ioo 0 (addLowerSkeleton f b k xStar δ₀)) :
    x < (f^[k]) (pfControlParam f b k xStar * x) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₁ := addLowerSkeleton f b k xStar δ₀
  have hfk := hf.iterate hk
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hy₁_lt : y₁ < B / ν :=
    (addLowerSkeleton_lt_self hf hk hxStar hδ₀).trans
      (xStar_lt_pfThreshold_div_controlParam hf hk hxStar)
  have hanti : (f^[k]) (ν * y₁) / (ν * y₁) < (f^[k]) (ν * x) / (ν * x) :=
    hfk.strictAntiOn_div_Ioc
      ⟨mul_pos hν_pos hx.1, (le_div_iff₀' hν_pos).mp (hx.2.le.trans hy₁_lt.le)⟩
      ⟨mul_pos hν_pos (addLowerSkeleton_pos hf hk hxStar hδ₀), (le_div_iff₀' hν_pos).mp hy₁_lt.le⟩
      (mul_lt_mul_of_pos_left hx.2 hν_pos)
  have heq_y₁ : (f^[k]) (ν * y₁) = y₁ + δ₀ :=
    sub_eq_iff_eq_add'.mp (iterate_controlParam_mul_addLowerSkeleton_sub hf hk hxStar hδ₀)
  have hone_lt_y₁ : 1 / ν < (f^[k]) (ν * y₁) / (ν * y₁) := by
    rw [heq_y₁, div_lt_div_iff₀ hν_pos (mul_pos hν_pos (addLowerSkeleton_pos hf hk hxStar hδ₀))]
    nlinarith [hδ₀.pos, hν_pos]
  have hlt : 1 / ν < (f^[k]) (ν * x) / (ν * x) := hone_lt_y₁.trans hanti
  rw [div_lt_div_iff₀ hν_pos (mul_pos hν_pos hx.1)] at hlt
  exact lt_of_mul_lt_mul_left (by linarith) hν_pos.le

/-- Quantitative contraction $f^k(\nu x) + \delta_0 < x - \delta_0(x / y_2 - 1)$ on
$(y_2, b_k / \nu]$. -/
theorem g_add_delta0_lt_sub_on_Ioc_y₂ (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ x : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀)
    (hx : x ∈ Set.Ioc (addUpperSkeleton f b k xStar δ₀)
      (pfThreshold f b k / pfControlParam f b k xStar)) :
    (f^[k]) (pfControlParam f b k xStar * x) + δ₀ <
      x - δ₀ * (x / addUpperSkeleton f b k xStar δ₀ - 1) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₂ := addUpperSkeleton f b k xStar δ₀
  have hfk := hf.iterate hk
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hy₂_pos : 0 < y₂ := hxStar.1.trans (self_lt_addUpperSkeleton hf hk hxStar hδ₀)
  have hy₂_lt : y₂ < B / ν := addUpperSkeleton_lt_div hf hk hxStar hδ₀
  have hanti : (f^[k]) (ν * x) / (ν * x) < (f^[k]) (ν * y₂) / (ν * y₂) :=
    hfk.strictAntiOn_div_Ioc ⟨mul_pos hν_pos hy₂_pos, (le_div_iff₀' hν_pos).mp hy₂_lt.le⟩
      ⟨mul_pos hν_pos (hy₂_pos.trans hx.1), (le_div_iff₀' hν_pos).mp hx.2⟩
      (mul_lt_mul_of_pos_left hx.1 hν_pos)
  have heq_y₂ : (f^[k]) (ν * y₂) = y₂ - δ₀ :=
    sub_eq_iff_eq_add'.mp (iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₀)
  rw [heq_y₂, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap,
    div_lt_div_iff₀ hν_pos hν_pos] at hanti
  have hdiv_lt : (f^[k]) (ν * x) / x < (y₂ - δ₀) / y₂ :=
    lt_of_mul_lt_mul_right hanti hν_pos.le
  rw [div_lt_iff₀ (hy₂_pos.trans hx.1)] at hdiv_lt
  have hprod : ((y₂ - δ₀) / y₂) * x = x - δ₀ * (x / y₂) := by
    field_simp [hy₂_pos.ne']
  linarith

/-- One-step forward invariance of $[y_1, y_2 + \varepsilon_1]$ under perturbations
$c \in [-1, 1]$ and $0 \le \ell \le \delta_0$. -/
theorem step_addPFSkeleton_mem_Icc_of_mem_Icc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ ε₁ c z : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_nonneg : 0 ≤ ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hε₁_pos : 0 < ε₁)
    (hε₁_le : ε₁ ≤ pfThreshold f b k / pfControlParam f b k xStar -
      addUpperSkeleton f b k xStar δ₀)
    (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (hz : z ∈ Set.Icc (addLowerSkeleton f b k xStar δ₀)
      (addUpperSkeleton f b k xStar δ₀ + ε₁)) :
    max ((f^[k]) (pfControlParam f b k xStar * z) + ℓ * c) 0 ∈
      Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₁ := addLowerSkeleton f b k xStar δ₀
  set y₂ := addUpperSkeleton f b k xStar δ₀
  have hy₁_pos : 0 < y₁ := addLowerSkeleton_pos hf hk hxStar hδ₀
  have hy₂_pos : 0 < y₂ := hxStar.1.trans (self_lt_addUpperSkeleton hf hk hxStar hδ₀)
  have hz_le_top : z ≤ B / ν := hz.2.trans (by linarith)
  have hmono := g_monotoneOn_Icc hf hk hxStar
  refine ⟨?_, ?_⟩
  · have hg_ge : (f^[k]) (ν * y₁) ≤ (f^[k]) (ν * z) :=
      hmono ⟨hy₁_pos.le, (addLowerSkeleton_lt_addUpperSkeleton hf hk hxStar hδ₀).le.trans
        (addUpperSkeleton_lt_div hf hk hxStar hδ₀).le⟩ ⟨hy₁_pos.le.trans hz.1, hz_le_top⟩ hz.1
    have heq_y₁ : (f^[k]) (ν * y₁) = y₁ + δ₀ :=
      sub_eq_iff_eq_add'.mp (iterate_controlParam_mul_addLowerSkeleton_sub hf hk hxStar hδ₀)
    have hlc_ge : -δ₀ ≤ ℓ * c := by nlinarith [hc.1]
    exact le_max_of_le_left (by linarith)
  · have hlc_le : ℓ * c ≤ δ₀ := by nlinarith [hc.2]
    refine max_le ?_ (by linarith)
    rcases le_or_gt z y₂ with hzy₂ | hy₂z
    · have hg_le : (f^[k]) (ν * z) ≤ (f^[k]) (ν * y₂) :=
        hmono ⟨hy₁_pos.le.trans hz.1, hz_le_top⟩
          ⟨hy₂_pos.le, (addUpperSkeleton_lt_div hf hk hxStar hδ₀).le⟩ hzy₂
      have heq_y₂ : (f^[k]) (ν * y₂) = y₂ - δ₀ :=
        sub_eq_iff_eq_add'.mp (iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₀)
      linarith
    · have hgt := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₀ ⟨hy₂z, hz_le_top⟩
      have hratio : 0 < δ₀ * (z / y₂ - 1) :=
        mul_pos hδ₀.pos (sub_pos.mpr ((one_lt_div hy₂_pos).mpr hy₂z))
      linarith [hz.2]

private lemma step_addPFSkeleton_mem_Icc_zero_div (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ c z : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_nonneg : 0 ≤ ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (hz : z ∈ Set.Icc 0 (pfThreshold f b k / pfControlParam f b k xStar)) :
    max ((f^[k]) (pfControlParam f b k xStar * z) + ℓ * c) 0 ∈
      Set.Icc 0 (pfThreshold f b k / pfControlParam f b k xStar) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₂ := addUpperSkeleton f b k xStar δ₀
  have hy₂_pos : 0 < y₂ := hxStar.1.trans (self_lt_addUpperSkeleton hf hk hxStar hδ₀)
  have hy₂_lt : y₂ < B / ν := addUpperSkeleton_lt_div hf hk hxStar hδ₀
  have hlc_le : ℓ * c ≤ δ₀ := by nlinarith [hc.2]
  refine ⟨le_max_right _ _, max_le ?_ (pfThreshold_div_controlParam_pos hf hk hxStar).le⟩
  rcases le_or_gt z y₂ with hzy₂ | hy₂z
  · have hg_le : (f^[k]) (ν * z) ≤ (f^[k]) (ν * y₂) :=
      g_monotoneOn_Icc hf hk hxStar hz ⟨hy₂_pos.le, hy₂_lt.le⟩ hzy₂
    have heq_y₂ : (f^[k]) (ν * y₂) = y₂ - δ₀ :=
      sub_eq_iff_eq_add'.mp (iterate_controlParam_mul_addUpperSkeleton_sub hf hk hxStar hδ₀)
    linarith
  · have hgt := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₀ ⟨hy₂z, hz.2⟩
    have hratio : 0 < δ₀ * (z / y₂ - 1) :=
      mul_pos hδ₀.pos (sub_pos.mpr ((one_lt_div hy₂_pos).mpr hy₂z))
    linarith [hz.2]

/-- Forward invariance of $[y_1, y_2 + \varepsilon_1]$ along `addPFSkeleton` whenever
$0 < \varepsilon_1 \le b_k / \nu(x^*) - y_2$, $0 \le \ell \le \delta_0$, and
$\chi_m \in [-1, 1]$ for all $m \in \mathbb{N}$. -/
theorem addPFSkeleton_mem_Icc_of_mem_Icc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar δ₀ ℓ ε₁ : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) (hδ₀ : IsAddNoiseBound f b k xStar δ₀)
    (hℓ_nonneg : 0 ≤ ℓ) (hℓ_le : ℓ ≤ δ₀) (hε₁_pos : 0 < ε₁)
    (hε₁_le : ε₁ ≤ pfThreshold f b k / pfControlParam f b k xStar -
      addUpperSkeleton f b k xStar δ₀)
    {χSeq : ℕ → ℝ} (hχ : ∀ m, χSeq m ∈ Set.Icc (-1 : ℝ) 1) {z₀ : ℝ} {m₀ : ℕ}
    (hm₀ : addPFSkeleton f k (pfControlParam f b k xStar) ℓ χSeq z₀ m₀ ∈
      Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁))
    (d : ℕ) :
    addPFSkeleton f k (pfControlParam f b k xStar) ℓ χSeq z₀ (m₀ + d) ∈
      Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
  induction d with
  | zero => simpa using hm₀
  | succ d ih =>
    rw [← Nat.add_assoc, addPFSkeleton_succ]
    exact step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hℓ_nonneg hℓ_le hε₁_pos hε₁_le
      (hχ (m₀ + d)) ih

/-- Uniform finite-time absorption of `addPFSkeleton` into $[0, b_k / \nu(x^*)]$ for any
perturbation sequence bounded in $[-1, 1]$. -/
theorem exists_addPFSkeleton_mem_Icc_zero_div (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_nonneg : 0 ≤ ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hz₀ : 0 ≤ z₀) :
    ∃ N₀ : ℕ, ∀ (χSeq : ℕ → ℝ), (∀ m, χSeq m ∈ Set.Icc (-1 : ℝ) 1) → ∀ m ≥ N₀,
      addPFSkeleton f k (pfControlParam f b k xStar) ℓ χSeq z₀ m ∈
        Set.Icc 0 (pfThreshold f b k / pfControlParam f b k xStar) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  have hfk := hf.iterate hk
  have hν_pos : 0 < ν := pfControlParam_pos_of_mem_Ioo hf hk hxStar
  have hB_pos : 0 < B := hf.pfThreshold_pos k
  have hTop_pos : 0 < B / ν := pfThreshold_div_controlParam_pos hf hk hxStar
  let q : ℝ := (f^[k]) B / (B / ν)
  have hq_pos : 0 < q := div_pos (hfk.pos_of_mem_Ioc ⟨hB_pos, le_rfl⟩) hTop_pos
  have hq_lt_one : q < 1 :=
    (div_lt_one hTop_pos).mpr (sub_pos.mp (pfThreshold_div_controlParam_sub_pos hf hk hxStar))
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  let zFix : ℝ := δ₀ / (1 - q)
  have hzFix_lt : zFix < B / ν := by
    rw [div_lt_iff₀ h1mq_pos]
    have hq_mul : (1 - q) * (B / ν) = B / ν - (f^[k]) B := by
      dsimp only [q]
      field_simp [hTop_pos.ne']
    linarith [hδ₀.lt_threshold_sub]
  have hstep_gt : ∀ {z c : ℝ}, B / ν < z → c ∈ Set.Icc (-1 : ℝ) 1 →
      max ((f^[k]) (ν * z) + ℓ * c) 0 ≤ zFix + q * (z - zFix) := by
    intro z c hz hc
    have hz_pos : 0 < z := hTop_pos.trans hz
    have hgt_B : B < ν * z := (div_lt_iff₀' hν_pos).mp hz
    have hdiv_lt := hfk.div_lt_div_of_gt hgt_B
    have hg_lt : (f^[k]) (ν * z) < q * z := by
      rw [div_lt_iff₀ (mul_pos hν_pos hz_pos)] at hdiv_lt
      have hq_eq : (f^[k]) B / B * (ν * z) = q * z := by
        dsimp only [q]
        field_simp [hB_pos.ne', hν_pos.ne']
      linarith
    have hlc_le : ℓ * c ≤ δ₀ := by nlinarith [hc.2]
    have hfix_id : zFix + q * (z - zFix) = q * z + δ₀ := by
      dsimp only [zFix]
      field_simp [h1mq_pos.ne']
      ring
    refine max_le (by linarith) ?_
    have hzFix_pos : 0 < zFix := div_pos hδ₀.pos h1mq_pos
    nlinarith
  have hdisj : ∀ (m : ℕ) (χSeq : ℕ → ℝ), (∀ n, χSeq n ∈ Set.Icc (-1 : ℝ) 1) →
      addPFSkeleton f k ν ℓ χSeq z₀ m ∈ Set.Icc 0 (B / ν) ∨
        addPFSkeleton f k ν ℓ χSeq z₀ m ≤ zFix + q ^ m * (z₀ - zFix) := by
    intro m
    induction m with
    | zero =>
      intro _ _
      right
      simp
    | succ m ih =>
      intro χSeq hχ
      rw [addPFSkeleton_succ]
      rcases ih χSeq hχ with hin | hle
      · exact Or.inl (step_addPFSkeleton_mem_Icc_zero_div hf hk hxStar hδ₀ hℓ_nonneg hℓ_le
          (hχ m) hin)
      · rcases le_or_gt (addPFSkeleton f k ν ℓ χSeq z₀ m) (B / ν) with hle_top | hgt_top
        · exact Or.inl (step_addPFSkeleton_mem_Icc_zero_div hf hk hxStar hδ₀ hℓ_nonneg hℓ_le
            (hχ m) ⟨addPFSkeleton_nonneg f k ν ℓ χSeq hz₀ m, hle_top⟩)
        · right
          calc
            max ((f^[k]) (ν * addPFSkeleton f k ν ℓ χSeq z₀ m) + ℓ * χSeq m) 0
              ≤ zFix + q * (addPFSkeleton f k ν ℓ χSeq z₀ m - zFix) := hstep_gt hgt_top (hχ m)
            _ ≤ zFix + q * (zFix + q ^ m * (z₀ - zFix) - zFix) := by
              nlinarith [hq_pos]
            _ = zFix + q ^ (m + 1) * (z₀ - zFix) := by ring
  have htend : Tendsto (fun m : ℕ ↦ zFix + q ^ m * (z₀ - zFix)) atTop (𝓝 zFix) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one).mul_const (z₀ - zFix))
  obtain ⟨N₀, hN₀⟩ := (htend.eventually (gt_mem_nhds hzFix_lt)).exists
  refine ⟨N₀, fun χSeq hχ m hm ↦ ?_⟩
  have hN₀_mem : addPFSkeleton f k ν ℓ χSeq z₀ N₀ ∈ Set.Icc 0 (B / ν) :=
    (hdisj N₀ χSeq hχ).elim id fun hle ↦
      ⟨addPFSkeleton_nonneg f k ν ℓ χSeq hz₀ N₀, hle.trans hN₀.le⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => simpa using hN₀_mem
  | succ d ihd =>
    rw [← Nat.add_assoc, addPFSkeleton_succ]
    exact step_addPFSkeleton_mem_Icc_zero_div hf hk hxStar hδ₀ hℓ_nonneg hℓ_le
      (hχ (N₀ + d)) ihd

/-- Uniform finite-time descent of `addPFSkeleton` from $[y_1, b_k / \nu(x^*)]$ into
$[y_1, y_2 + \varepsilon_1]$. -/
theorem high_to_low_addPFSkeleton (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ ε₁ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_nonneg : 0 ≤ ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hε₁_pos : 0 < ε₁)
    (hε₁_le : ε₁ ≤ pfThreshold f b k / pfControlParam f b k xStar -
      addUpperSkeleton f b k xStar δ₀) :
    ∃ R₂ : ℕ, ∀ (χSeq : ℕ → ℝ), (∀ n, χSeq n ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ {z₀ : ℝ} {m₁ : ℕ},
        addPFSkeleton f k (pfControlParam f b k xStar) ℓ χSeq z₀ m₁ ∈
          Set.Icc (addLowerSkeleton f b k xStar δ₀)
            (pfThreshold f b k / pfControlParam f b k xStar) →
        ∀ d ≥ R₂,
          addPFSkeleton f k (pfControlParam f b k xStar) ℓ χSeq z₀ (m₁ + d) ∈
            Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₁ := addLowerSkeleton f b k xStar δ₀
  set y₂ := addUpperSkeleton f b k xStar δ₀
  have hy₁_pos : 0 < y₁ := addLowerSkeleton_pos hf hk hxStar hδ₀
  have hy₂_pos : 0 < y₂ := hxStar.1.trans (self_lt_addUpperSkeleton hf hk hxStar hδ₀)
  let Δ : ℝ := δ₀ * ε₁ / y₂
  have hΔ_pos : 0 < Δ := div_pos (mul_pos hδ₀.pos hε₁_pos) hy₂_pos
  let R₂ : ℕ := Nat.floor ((B / ν) / Δ) + 1
  refine ⟨R₂, fun χSeq hχ z₀ m₁ hm₁ ↦ ?_⟩
  have hhigh_disj : ∀ d ≤ R₂,
      addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) ∈ Set.Icc y₁ (y₂ + ε₁) ∨
        (addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) ∈ Set.Icc y₁ (B / ν) ∧
          addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) + Δ * (d : ℝ) ≤ B / ν) := by
    intro d hd
    induction d with
    | zero =>
      by_cases hle_hi : addPFSkeleton f k ν ℓ χSeq z₀ m₁ ≤ y₂ + ε₁
      · left; simpa using ⟨hm₁.1, hle_hi⟩
      · right; simpa using ⟨hm₁.1, hm₁.2⟩
    | succ d ihd =>
      have hd_lt : d < R₂ := Nat.lt_of_succ_le hd
      have hidx : m₁ + (d + 1) = (m₁ + d) + 1 := (Nat.add_assoc m₁ d 1).symm
      rcases ihd hd_lt.le with hin | ⟨hin_top, hprog⟩
      · left
        rw [hidx, addPFSkeleton_succ]
        exact step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hℓ_nonneg hℓ_le
          hε₁_pos hε₁_le (hχ (m₁ + d)) hin
      · by_cases hle_hi : addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) ≤ y₂ + ε₁
        · left
          rw [hidx, addPFSkeleton_succ]
          exact step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hℓ_nonneg hℓ_le
            hε₁_pos hε₁_le (hχ (m₁ + d)) ⟨hin_top.1, hle_hi⟩
        · right
          push Not at hle_hi
          have hgt_y₂ : y₂ < addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) :=
            (lt_add_of_pos_right y₂ hε₁_pos).trans hle_hi
          have hstep_stay := step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hℓ_nonneg hℓ_le
            (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀)) le_rfl (hχ (m₁ + d))
            ⟨hin_top.1, by linarith [hin_top.2]⟩
          rw [add_sub_cancel] at hstep_stay
          rw [hidx, addPFSkeleton_succ]
          refine ⟨hstep_stay, ?_⟩
          have hgt := g_add_delta0_lt_sub_on_Ioc_y₂ hf hk hxStar hδ₀ ⟨hgt_y₂, hin_top.2⟩
          have hratio_ge : Δ ≤ δ₀ * (addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) / y₂ - 1) := by
            dsimp only [Δ]
            rw [div_le_iff₀ hy₂_pos]
            have hdiff_gt : ε₁ ≤ addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) - y₂ := by linarith
            have hmul_div : (addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) / y₂ - 1) * y₂ =
                addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) - y₂ := by
              rw [sub_mul, div_mul_cancel₀ _ hy₂_pos.ne', one_mul]
            nlinarith [hδ₀.pos]
          have hlc_le : ℓ * χSeq (m₁ + d) ≤ δ₀ := by nlinarith [(hχ (m₁ + d)).2]
          have hfk_nn : 0 ≤ (f^[k]) (ν * addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d)) :=
            (hf.iterate hk).nonneg
              (mul_nonneg (pfControlParam_mem_Ioo_zero_one hf hk hxStar).1.le
                (hy₁_pos.le.trans hin_top.1))
          have hmax_le : max ((f^[k]) (ν * addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d)) +
              ℓ * χSeq (m₁ + d)) 0 ≤
              addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + d) - Δ :=
            max_le (by linarith) (by linarith [hfk_nn])
          rw [Nat.cast_add, Nat.cast_one]
          linarith
  have hm_R₂ : addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + R₂) ∈ Set.Icc y₁ (y₂ + ε₁) := by
    refine (hhigh_disj R₂ le_rfl).elim id fun ⟨hin_top, hcontra⟩ ↦ False.elim ?_
    have hR₂_gt : (B / ν) / Δ < (R₂ : ℝ) :=
      (Nat.lt_floor_add_one ((B / ν) / Δ)).trans_eq
        (by dsimp only [R₂]; rw [Nat.cast_add, Nat.cast_one])
    rw [div_lt_iff₀ hΔ_pos] at hR₂_gt
    have hnonneg : 0 ≤ addPFSkeleton f k ν ℓ χSeq z₀ (m₁ + R₂) := hy₁_pos.le.trans hin_top.1
    linarith
  intro d hd
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [← Nat.add_assoc]
  exact addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hℓ_nonneg hℓ_le hε₁_pos hε₁_le
    hχ hm_R₂ r

private lemma block_entry_addPFSkeleton_of_mem_Icc (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ ε₁ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hε₁_pos : 0 < ε₁)
    (hε₁_le : ε₁ ≤ pfThreshold f b k / pfControlParam f b k xStar -
      addUpperSkeleton f b k xStar δ₀) :
    ∃ R : ℕ, ∀ (χSeq : ℕ → ℝ), (∀ n, χSeq n ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ {z₀ : ℝ} {m : ℕ},
        addPFSkeleton f k (pfControlParam f b k xStar) ℓ χSeq z₀ m ∈
          Set.Icc 0 (pfThreshold f b k / pfControlParam f b k xStar) →
        (∀ i : Fin R, χSeq (m + i.1) ∈ Set.Icc (1 / 2 : ℝ) 1) →
        addPFSkeleton f k (pfControlParam f b k xStar) ℓ χSeq z₀ (m + R) ∈
          Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₁ := addLowerSkeleton f b k xStar δ₀
  let R₁ : ℕ := Nat.floor (2 * y₁ / ℓ) + 1
  obtain ⟨R₂, hR₂⟩ := high_to_low_addPFSkeleton hf hk hxStar hδ₀ hℓ_pos.le hℓ_le hε₁_pos hε₁_le
  refine ⟨R₁ + R₂, fun χSeq hχ z₀ m hm hblock ↦ ?_⟩
  have hIcc_stay : ∀ d : ℕ, addPFSkeleton f k ν ℓ χSeq z₀ (m + d) ∈ Set.Icc 0 (B / ν) := by
    intro d
    induction d with
    | zero => simpa using hm
    | succ d ihd =>
      rw [← Nat.add_assoc, addPFSkeleton_succ]
      exact step_addPFSkeleton_mem_Icc_zero_div hf hk hxStar hδ₀ hℓ_pos.le hℓ_le
        (hχ (m + d)) ihd
  have hlow_step : ∀ {z c : ℝ}, z ∈ Set.Ico 0 y₁ → c ∈ Set.Icc (1 / 2 : ℝ) 1 →
      z + ℓ / 2 ≤ max ((f^[k]) (ν * z) + ℓ * c) 0 := by
    intro z c hz hc
    have hg_ge : z ≤ (f^[k]) (ν * z) := by
      rcases hz.1.eq_or_lt with rfl | hz_pos
      · simp [iterate_zero_eq_zero hf k]
      · exact (g_gt_self_on_Ioo_zero_y₁ hf hk hxStar hδ₀ ⟨hz_pos, hz.2⟩).le
    have hlc_ge : ℓ / 2 ≤ ℓ * c := by nlinarith [hc.1]
    exact le_max_of_le_left (by linarith)
  have hlow_disj : ∀ d ≤ R₁,
      addPFSkeleton f k ν ℓ χSeq z₀ (m + d) ∈ Set.Icc y₁ (B / ν) ∨
        (d : ℝ) * (ℓ / 2) ≤ addPFSkeleton f k ν ℓ χSeq z₀ (m + d) := by
    intro d hd
    induction d with
    | zero =>
      right
      simp only [Nat.add_zero, Nat.cast_zero, zero_mul]
      exact (hIcc_stay 0).1
    | succ d ihd =>
      have hd_lt : d < R₁ := Nat.lt_of_succ_le hd
      have hidx : m + (d + 1) = (m + d) + 1 := (Nat.add_assoc m d 1).symm
      rcases ihd hd_lt.le with hin | hprog
      · left
        rw [hidx, addPFSkeleton_succ]
        have htop_step := step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hℓ_pos.le hℓ_le
          (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀)) le_rfl (hχ (m + d))
          ⟨hin.1, by linarith [hin.2]⟩
        rwa [add_sub_cancel] at htop_step
      · by_cases hy₁_le : y₁ ≤ addPFSkeleton f k ν ℓ χSeq z₀ (m + d)
        · left
          rw [hidx, addPFSkeleton_succ]
          have htop_step := step_addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hℓ_pos.le hℓ_le
            (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀)) le_rfl (hχ (m + d))
            ⟨hy₁_le, by linarith [(hIcc_stay d).2]⟩
          rwa [add_sub_cancel] at htop_step
        · push Not at hy₁_le
          have hchi_d : χSeq (m + d) ∈ Set.Icc (1 / 2 : ℝ) 1 :=
            hblock ⟨d, Nat.lt_add_right R₂ hd_lt⟩
          have hstep := hlow_step ⟨(hIcc_stay d).1, hy₁_le⟩ hchi_d
          rw [hidx, addPFSkeleton_succ]
          by_cases hy₁_next : y₁ ≤ max ((f^[k]) (ν * addPFSkeleton f k ν ℓ χSeq z₀ (m + d)) +
              ℓ * χSeq (m + d)) 0
          · left
            refine ⟨hy₁_next, ?_⟩
            have hstay := hIcc_stay (d + 1)
            rw [hidx, addPFSkeleton_succ] at hstay
            exact hstay.2
          · right
            rw [Nat.cast_add, Nat.cast_one]
            linarith
  have hm_R₁ : addPFSkeleton f k ν ℓ χSeq z₀ (m + R₁) ∈ Set.Icc y₁ (B / ν) := by
    refine (hlow_disj R₁ le_rfl).elim id fun hcontra ↦ ?_
    have hR₁_gt : 2 * y₁ / ℓ < (R₁ : ℝ) :=
      (Nat.lt_floor_add_one (2 * y₁ / ℓ)).trans_eq
        (by dsimp only [R₁]; rw [Nat.cast_add, Nat.cast_one])
    have hmul_gt : y₁ < (R₁ : ℝ) * (ℓ / 2) := by
      rw [div_lt_iff₀ hℓ_pos] at hR₁_gt
      linarith
    exact ⟨hmul_gt.le.trans hcontra, (hIcc_stay R₁).2⟩
  rw [← Nat.add_assoc]
  exact hR₂ χSeq hχ hm_R₁ R₂ le_rfl

private lemma pathwise_entry_addPFSkeleton (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ ε₁ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hz₀ : 0 < z₀) (hε₁_pos : 0 < ε₁) :
    ∃ N₀ R : ℕ, ∀ {χSeq : ℕ → ℝ}, (∀ n, χSeq n ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ {q : ℕ}, (∀ i : Fin R, χSeq (N₀ + q * R + i.1) ∈ Set.Icc (1 / 2 : ℝ) 1) →
      ∀ m ≥ N₀ + q * R + R,
        addPFSkeleton f k (pfControlParam f b k xStar) ℓ χSeq z₀ m ∈
          Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
  set ν := pfControlParam f b k xStar
  set B := pfThreshold f b k
  set y₂ := addUpperSkeleton f b k xStar δ₀
  let ε₁' := min ε₁ (B / ν - y₂)
  have hε₁'_pos : 0 < ε₁' := lt_min hε₁_pos (sub_pos.mpr (addUpperSkeleton_lt_div hf hk hxStar hδ₀))
  have hε₁'_le : ε₁' ≤ B / ν - y₂ := min_le_right _ _
  obtain ⟨N₀, hN₀⟩ :=
    exists_addPFSkeleton_mem_Icc_zero_div hf hk hxStar hδ₀ hℓ_pos.le hℓ_le hz₀.le
  obtain ⟨R, hR⟩ :=
    block_entry_addPFSkeleton_of_mem_Icc hf hk hxStar hδ₀ hℓ_pos hℓ_le hε₁'_pos hε₁'_le
  refine ⟨N₀, R, fun {χSeq} hχ {q} hblock m hm ↦ ?_⟩
  have hmN₀ := hN₀ χSeq hχ (N₀ + q * R) (Nat.le_add_right N₀ _)
  have hentry := hR χSeq hχ hmN₀ hblock
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hstay := addPFSkeleton_mem_Icc_of_mem_Icc hf hk hxStar hδ₀ hℓ_pos.le hℓ_le hε₁'_pos hε₁'_le
    hχ hentry d
  exact ⟨hstay.1, hstay.2.trans (add_le_add_right (min_le_left _ _) y₂)⟩

/-- High-probability nonrandom finite-time entry into $[y_1, y_2 + \varepsilon_1]$ for
`addPFSkeleton` driven by $m \mapsto \chi_{m + 1}(\omega)$ (`\label{lemma:additive}`(ii)). -/
theorem exists_prob_gt_addPFSkeleton_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ ε₁ γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hz₀ : 0 < z₀) (hε₁_pos : 0 < ε₁) (hγ : γ < 1)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
    ∃ M : ℕ,
      ENNReal.ofReal γ < P {ω | ∀ m ≥ M,
        addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
          Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁)} := by
  obtain ⟨N₀, R, hpath⟩ :=
    pathwise_entry_addPFSkeleton hf hk hxStar hδ₀ hℓ_pos hℓ_le hz₀ hε₁_pos
  obtain ⟨Q, hQ, _⟩ :=
    exists_prob_gt_shiftBlock_mem h_indep h_meas h_id N₀ R measurableSet_Icc h_tail hγ
  refine ⟨N₀ + Q * R, hQ.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [h_bdd] with ω hω ⟨q, hq, hblock⟩ m hm
  have hle_m : N₀ + q * R + R ≤ m := by
    have hq1 : (q + 1) * R ≤ Q * R := Nat.mul_le_mul_right R hq
    calc
      N₀ + q * R + R = N₀ + (q + 1) * R := by ring
      _ ≤ N₀ + Q * R := Nat.add_le_add_left hq1 N₀
      _ ≤ m := hm
  exact hpath (fun n ↦ hω (n + 1)) (fun i ↦ by simpa [Nat.add_assoc] using hblock i) m hle_m

/-- Almost-sure existence of a random horizon $\mathcal{M}(\omega)$ after which `addPFSkeleton`
remains in $[y_1, y_2 + \varepsilon_1]$ (`\label{lemma:additive}`(i)). -/
theorem ae_exists_addPFSkeleton_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ ε₁ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hz₀ : 0 < z₀) (hε₁_pos : 0 < ε₁)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m ≥ M,
      addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
        Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) := by
  obtain ⟨N₀, R, hpath⟩ :=
    pathwise_entry_addPFSkeleton hf hk hxStar hδ₀ hℓ_pos hℓ_le hz₀ hε₁_pos
  filter_upwards [h_bdd,
    ae_forall_exists_ge_shiftBlock_mem h_indep h_meas h_id N₀ R measurableSet_Icc h_tail]
    with ω hω hinf
  obtain ⟨q, _, hblock⟩ := hinf 0
  exact ⟨N₀ + q * R + R,
    hpath (fun n ↦ hω (n + 1)) (fun i ↦ by simpa [Nat.add_assoc] using hblock i)⟩

/-- Almost-sure eventual boundedness and `liminf`/`limsup` bounds
$y_1 \le \liminf_{m \to \infty} z_m$ and $\limsup_{m \to \infty} z_m \le y_2$ for `addPFSkeleton`
(`\label{lemma:additive}`(iii)). -/
theorem ae_liminf_limsup_addPFSkeleton_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀) (hz₀ : 0 < z₀)
    {χ : ℕ → Ω → ℝ} (h_indep : iIndepFun χ P) (h_meas : ∀ m, Measurable (χ m))
    (h_id : ∀ m n, IdentDistrib (χ m) (χ n) P P)
    (h_bdd : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    (h_tail : 0 < P {ω | χ 0 ω ∈ Set.Icc (1 / 2 : ℝ) 1}) :
    ∀ᵐ ω ∂P,
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀) ∧
      addLowerSkeleton f b k xStar δ₀ ≤
        Filter.liminf
          (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀)
          Filter.atTop ∧
      Filter.limsup
          (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀)
          Filter.atTop ≤
        addUpperSkeleton f b k xStar δ₀ := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
        Set.Icc (addLowerSkeleton f b k xStar δ₀)
          (addUpperSkeleton f b k xStar δ₀ + 1 / ((n : ℝ) + 1)) :=
    ae_all_iff.mpr fun n ↦ ae_exists_addPFSkeleton_mem_Icc hf hk hxStar hδ₀ hℓ_pos hℓ_le hz₀
      (by positivity) h_indep h_meas h_id h_bdd h_tail
  filter_upwards [hall] with ω hω
  obtain ⟨M₀, hM₀⟩ := hω 0
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop
      (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀) :=
    isBoundedUnder_of_eventually_ge (eventually_atTop.mpr ⟨M₀, fun m hm ↦ (hM₀ m hm).1⟩)
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop
      (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀) :=
    isBoundedUnder_of_eventually_le (eventually_atTop.mpr ⟨M₀, fun m hm ↦ (hM₀ m hm).2⟩)
  refine ⟨hbdd_ge, hbdd_le, ?_, ?_⟩
  · exact le_liminf_of_le hbdd_le.isCobounded_ge
      (eventually_atTop.mpr ⟨M₀, fun m hm ↦ (hM₀ m hm).1⟩)
  · by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    obtain ⟨Mn, hMn⟩ := hω n
    have hle := limsup_le_of_le hbdd_ge.isCobounded_le
      (eventually_atTop.mpr ⟨Mn, fun m hm ↦ (hMn m hm).2⟩)
    linarith

/-! ### `IsPFUpperChargedNoise` and `IsPFDensityNoise` Specializations for `addPFSkeleton` -/

/-- Almost-sure eventual entry of `addPFSkeleton` into $[y_1, y_2 + \varepsilon_1]$ under
`IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.ae_exists_addPFSkeleton_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ}
    (hχ : IsPFUpperChargedNoise P χ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ ε₁ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hz₀ : 0 < z₀) (hε₁_pos : 0 < ε₁) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m ≥ M,
      addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
        Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) :=
  Papers.arxiv_2012_11071.ae_exists_addPFSkeleton_mem_Icc hf hk hxStar hδ₀ hℓ_pos hℓ_le hz₀
    hε₁_pos hχ.iIndepFun hχ.measurable hχ.identDistrib hχ.ae_forall_mem_Icc
    (by convert hχ.measure_Icc_one_sub_zero_pos (by norm_num : (0 : ℝ) < 1 / 2) using 2; norm_num)

/-- High-probability nonrandom finite-time entry of `addPFSkeleton` into
$[y_1, y_2 + \varepsilon_1]$ under `IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.exists_prob_gt_addPFSkeleton_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ}
    (hχ : IsPFUpperChargedNoise P χ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ ε₁ γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hz₀ : 0 < z₀) (hε₁_pos : 0 < ε₁) (hγ : γ < 1) :
    ∃ M : ℕ,
      ENNReal.ofReal γ < P {ω | ∀ m ≥ M,
        addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
          Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁)} :=
  Papers.arxiv_2012_11071.exists_prob_gt_addPFSkeleton_mem_Icc hf hk hxStar hδ₀ hℓ_pos hℓ_le hz₀
    hε₁_pos hγ hχ.iIndepFun hχ.measurable hχ.identDistrib hχ.ae_forall_mem_Icc
    (by convert hχ.measure_Icc_one_sub_zero_pos (by norm_num : (0 : ℝ) < 1 / 2) using 2; norm_num)

/-- Almost-sure `liminf`/`limsup` bounds $y_1 \le \liminf z_m$ and $\limsup z_m \le y_2$ for
`addPFSkeleton` under `IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.ae_liminf_limsup_addPFSkeleton_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ}
    (hχ : IsPFUpperChargedNoise P χ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀) (hz₀ : 0 < z₀) :
    ∀ᵐ ω ∂P,
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀) ∧
      addLowerSkeleton f b k xStar δ₀ ≤
        Filter.liminf
          (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀)
          Filter.atTop ∧
      Filter.limsup
          (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀)
          Filter.atTop ≤
        addUpperSkeleton f b k xStar δ₀ :=
  Papers.arxiv_2012_11071.ae_liminf_limsup_addPFSkeleton_mem_Icc hf hk hxStar hδ₀ hℓ_pos hℓ_le hz₀
    hχ.iIndepFun hχ.measurable hχ.identDistrib hχ.ae_forall_mem_Icc
    (by convert hχ.measure_Icc_one_sub_zero_pos (by norm_num : (0 : ℝ) < 1 / 2) using 2; norm_num)

/-- Almost-sure eventual entry of `addPFSkeleton` into $[y_1, y_2 + \varepsilon_1]$ under
`IsPFDensityNoise`. -/
theorem IsPFDensityNoise.ae_exists_addPFSkeleton_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ}
    (hχ : IsPFDensityNoise P χ ϕ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ ε₁ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hz₀ : 0 < z₀) (hε₁_pos : 0 < ε₁) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m ≥ M,
      addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
        Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁) :=
  hχ.isPFUpperChargedNoise.ae_exists_addPFSkeleton_mem_Icc hf hk hxStar hδ₀ hℓ_pos hℓ_le hz₀ hε₁_pos

/-- High-probability nonrandom finite-time entry of `addPFSkeleton` into
$[y_1, y_2 + \varepsilon_1]$ under `IsPFDensityNoise`. -/
theorem IsPFDensityNoise.exists_prob_gt_addPFSkeleton_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ}
    (hχ : IsPFDensityNoise P χ ϕ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ ε₁ γ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀)
    (hz₀ : 0 < z₀) (hε₁_pos : 0 < ε₁) (hγ : γ < 1) :
    ∃ M : ℕ,
      ENNReal.ofReal γ < P {ω | ∀ m ≥ M,
        addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀ m ∈
          Set.Icc (addLowerSkeleton f b k xStar δ₀) (addUpperSkeleton f b k xStar δ₀ + ε₁)} :=
  hχ.isPFUpperChargedNoise.exists_prob_gt_addPFSkeleton_mem_Icc hf hk hxStar hδ₀ hℓ_pos hℓ_le hz₀
    hε₁_pos hγ

/-- Almost-sure `liminf`/`limsup` bounds $y_1 \le \liminf z_m$ and $\limsup z_m \le y_2$ for
`addPFSkeleton` under `IsPFDensityNoise`. -/
theorem IsPFDensityNoise.ae_liminf_limsup_addPFSkeleton_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ}
    (hχ : IsPFDensityNoise P χ ϕ) (hf : IsPFSlopeMap f b) (hk : 1 ≤ k)
    {xStar δ₀ ℓ z₀ : ℝ} (hxStar : xStar ∈ Set.Ioo 0 (f b))
    (hδ₀ : IsAddNoiseBound f b k xStar δ₀) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ δ₀) (hz₀ : 0 < z₀) :
    ∀ᵐ ω ∂P,
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀) ∧
      addLowerSkeleton f b k xStar δ₀ ≤
        Filter.liminf
          (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀)
          Filter.atTop ∧
      Filter.limsup
          (addPFSkeleton f k (pfControlParam f b k xStar) ℓ (fun m ↦ χ (m + 1) ω) z₀)
          Filter.atTop ≤
        addUpperSkeleton f b k xStar δ₀ :=
  hχ.isPFUpperChargedNoise.ae_liminf_limsup_addPFSkeleton_mem_Icc hf hk hxStar hδ₀ hℓ_pos hℓ_le hz₀

end SkeletonStabilization


end Papers.arxiv_2012_11071
