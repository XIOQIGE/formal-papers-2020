/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09250.CollisionGluing
public import Papers.arxiv_2003_09250.CollisionTime
public import Papers.arxiv_2003_09250.SpaceTimeReflect

/-!
# Non-Uniqueness of Periodic `ab`-Family Cauchy Solutions in `H^s(𝕋)` for `s < 3 / 2`

Establishes Theorem 1.1 (`periodic_case.tex`) for Rajan Puri,
*Non-uniqueness for the ab-family of equations in Periodic case* (`arXiv:2003.09250v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For every `a ≠ 0`, `b : ℝ`,
and `s < 3 / 2`, finite-time two-peakon collision (`exists_finite_time_twoPeakon_collision`) yields
nonzero initial data `u₀ ∈ TauCeti.CircleSobolev s ℂ` admitting two distinct Cauchy solutions on
`[0, 2 * T_c]`: a space-time reflected two-peakon branch (`SpaceTimeReflect`) and a post-collision
single-peakon branch (`travelingPeakon`, or zero when `p₁_star + p₂_star = 0`), glued across the
collision time `T_c` via `isABCauchySolution_of_glue_Ioo`.

## Main declarations

* `Papers.arxiv_2003_09250.exists_distinct_abCauchySolutions`: constructs `u₀ ≠ 0`, `T > 0`, and
  two `IsABCauchySolution a b s u₀ T` trajectories differing inside `[0, T]` for all `a ≠ 0`,
  `b : ℝ`, and `s < 3 / 2`.
* `Papers.arxiv_2003_09250.not_unique_abCauchySolution`: Theorem 1.1,
  non-uniqueness in `TauCeti.CircleSobolev s ℂ` for `s < 3 / 2` and all `a ≠ 0, b ∈ ℝ`.
* `Papers.arxiv_2003_09250.exists_distinct_forqCauchySolutions`: specialization to the periodic
  Fokas–Olver–Rosenau–Qiao (FORQ) equation (`a = 1 / 3, b = 2`).
* `Papers.arxiv_2003_09250.exists_distinct_overtaking_abCauchySolutions`: overtaking-soliton
  non-uniqueness specialization for `a > 0, b < 2` (`0 < p₂₀ < p₁₀`, `q₁₀ < q₂₀`).

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Section 1 FORQ specialization and overtaking-soliton phenomenon (lines 137–138):
    `exists_distinct_forqCauchySolutions`, `exists_distinct_overtaking_abCauchySolutions`.
  * Section 1 Theorem 1.1 (lines 139–144) and Section 2.1 reflection/gluing
    argument (lines 427–453): `exists_distinct_abCauchySolutions`, `not_unique_abCauchySolution`.

## Formalization notes

* Line 114 writes $u_0 \in H^s(\mathbb{R})$ instead of $H^s(\mathbb{T})$, and Eq. (17)
  (line 430) omits $x - $ inside the collision profile argument; `NonUniqueness` states Theorem 1.1
  on `TauCeti.CircleSobolev s ℂ` using the intended single-peakon collision profile
  `circlePeakonSobolev s hs p_star q_star`. See `## Formalization Notes` in `README.md`.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real Topology

local instance instFactTwoPiPosNonUniq : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

private lemma isABWeakSolution_congr_set {a b : ℝ} {I : Set ℝ}
    {u₁ u₂ : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hu : IsABWeakSolution a b I u₁) (heq : ∀ t ∈ I, u₁ t = u₂ t) :
    IsABWeakSolution a b I u₂ := by
  classical
  rw [isABWeakSolution_iff] at hu ⊢
  obtain ⟨ux, hw, hu1, hux1, hpair⟩ := hu
  let hu2 : ∀ t ∈ I, MemLp (u₂ t) 3 AddCircle.haarAddCircle := fun t ht ↦ heq t ht ▸ hu1 t ht
  refine ⟨ux, fun t ht ↦ heq t ht ▸ hw t ht, hu2, hux1, fun φ η hηs hηc hηI ↦ ?_⟩
  obtain ⟨hi1, hi2, hint⟩ := hpair φ η hηs hηc hηI
  have hL1 : ∀ t : ℝ, -(@dite ℂ (t ∈ I) (Classical.propDecidable _)
      (fun ht ↦ circlePairing (circleL1ToSobolev ((hu2 t ht).integrable (by norm_num))) φ)
      (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ) =
      -(@dite ℂ (t ∈ I) (Classical.propDecidable _)
        (fun ht ↦ circlePairing (circleL1ToSobolev ((hu1 t ht).integrable (by norm_num))) φ)
        (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ) := fun t ↦ by
    by_cases ht : t ∈ I
    · simp only [ht, ↓reduceDIte]
      rw [circleL1ToSobolev_congr_ae ((hu2 t ht).integrable (by norm_num))
        ((hu1 t ht).integrable (by norm_num)) (.of_forall fun x ↦ by rw [heq t ht])]
    · simp only [ht, ↓reduceDIte]
  have hOp : ∀ t : ℝ, (@dite ℂ (t ∈ I) (Classical.propDecidable _)
      (fun ht ↦ circlePairing (abSpatialOp a b (hu2 t ht) (hux1 t ht)) φ) (fun _ ↦ 0)) *
        (η t : ℂ) =
      (@dite ℂ (t ∈ I) (Classical.propDecidable _)
        (fun ht ↦ circlePairing (abSpatialOp a b (hu1 t ht) (hux1 t ht)) φ) (fun _ ↦ 0)) *
          (η t : ℂ) := fun t ↦ by
    by_cases ht : t ∈ I
    · simp only [ht, ↓reduceDIte]
      rw [abSpatialOp_congr_ae a b (hu2 t ht) (hu1 t ht) (hux1 t ht) (hux1 t ht)
        (.of_forall fun x ↦ by rw [heq t ht]) .rfl]
    · simp only [ht, ↓reduceDIte]
  exact ⟨hi1.congr (.of_forall fun t ↦ (hL1 t).symm),
    hi2.congr (.of_forall fun t ↦ (hOp t).symm),
    (MeasureTheory.integral_congr_ae (.of_forall fun t ↦
      congrArg₂ (· + ·) (hL1 t) (hOp t))).trans hint⟩

private lemma exists_abs_bound_on_Ico_of_tendsto_nhdsLT {f : ℝ → ℝ} {T c : ℝ} (hT : 0 < T)
    (hc : ContinuousOn f (Set.Ico 0 T)) (hlim : Tendsto f (𝓝[<] T) (𝓝 c)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Ico 0 T, |f t| ≤ M := by
  have hev := Metric.tendsto_nhds.mp hlim 1 one_pos
  rw [Filter.Eventually, mem_nhdsWithin] at hev
  obtain ⟨U, hUo, hTU, hUsub⟩ := hev
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo T hTU
  let a : ℝ := max 0 (T - r / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have haT : a < T := max_lt hT (by linarith)
  have hIcc_sub : Set.Icc 0 a ⊆ Set.Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt haT⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha0)
    (hc.abs.mono hIcc_sub)
  refine ⟨max (max |f t₀| (|c| + 1)) 0, le_max_right _ _, fun t ht ↦ ?_⟩
  rcases le_or_gt t a with hle | hgt
  · exact (ht₀ ⟨ht.1, hle⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have ha_ge : T - r / 2 ≤ a := le_max_right _ _
    have hdist : dist t T < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [ht.2]⟩
    have hf_dist : dist (f t) c < 1 := hUsub ⟨hball hdist, ht.2⟩
    rw [Real.dist_eq] at hf_dist
    have hbd : |f t| ≤ |c| + 1 := by
      have h1 : |f t| - |c| ≤ |f t - c| := abs_sub_abs_le_abs_sub _ _
      linarith
    exact hbd.trans ((le_max_right _ _).trans (le_max_left _ _))

private lemma continuousAt_of_tendsto_nhdsLT_nhdsGT {X : Type*} [TopologicalSpace X]
    {U : ℝ → X} {T : ℝ} (hlt : Tendsto U (𝓝[<] T) (𝓝 (U T)))
    (hgt : Tendsto U (𝓝[>] T) (𝓝 (U T))) :
    ContinuousAt U T := by
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  have h1 := Filter.tendsto_iff_forall_eventually_mem.mp hlt s hs
  have h2 := Filter.tendsto_iff_forall_eventually_mem.mp hgt s hs
  rw [Filter.Eventually, mem_nhdsWithin] at h1 h2
  obtain ⟨V₁, hV₁o, hTV₁, hV₁⟩ := h1
  obtain ⟨V₂, hV₂o, hTV₂, hV₂⟩ := h2
  refine Filter.mem_of_superset ((hV₁o.inter hV₂o).mem_nhds ⟨hTV₁, hTV₂⟩) fun t ⟨ht₁, ht₂⟩ ↦ ?_
  rcases lt_trichotomy t T with hlt' | ht_eq | hgt'
  · exact hV₁ ⟨ht₁, hlt'⟩
  · subst t; exact (mem_of_mem_nhds hs : U T ∈ s)
  · exact hV₂ ⟨ht₂, hgt'⟩

private lemma eLpNorm_three_le_of_bound {v : AddCircle (2 * Real.pi) → ℝ} {B : ℝ}
    (hv : MemLp v 3 AddCircle.haarAddCircle) (hle : ∀ x, |v x| ≤ B) :
    eLpNorm v 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B := by
  have hb := MeasureTheory.eLpNorm_le_of_ae_bound (μ := AddCircle.haarAddCircle) (p := 3)
    hv.aestronglyMeasurable (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hle x)
  simpa using hb

private lemma fourierCoeff_circleTwoPeakonProfile (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦
      (circleTwoPeakonProfile q₁ q₂ p₁ p₂ t x : ℂ)) n =
      peakonFourierCoeff (p₁ t) (q₁ t) n + peakonFourierCoeff (p₂ t) (q₂ t) n := by
  have hi1 := (memLp_three_circlePeakonProfile (p₁ t) (q₁ t)).integrable (by norm_num)
  have hi2 := (memLp_three_circlePeakonProfile (p₂ t) (q₂ t)).integrable (by norm_num)
  have hrew : (fun x : AddCircle (2 * Real.pi) ↦ (circleTwoPeakonProfile q₁ q₂ p₁ p₂ t x : ℂ)) =
      (fun x ↦ (circlePeakonProfile (p₁ t) (q₁ t) x : ℂ)) +
        fun x ↦ (circlePeakonProfile (p₂ t) (q₂ t) x : ℂ) := by
    ext x
    rw [Pi.add_apply, circleTwoPeakonProfile_def, Complex.ofReal_add]
  rw [hrew, congrFun (fourierCoeff.add hi1.ofReal hi2.ofReal) n, Pi.add_apply,
    fourierCoeff_circlePeakonProfile, fourierCoeff_circlePeakonProfile, peakonFourierCoeff_def,
    peakonFourierCoeff_def]

private lemma ne_two_pi_mul_int_of_mem_Ioo_pi {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    ∀ k : ℤ, x ≠ 2 * Real.pi * k := by
  intro k hk
  rcases le_or_gt k 0 with hk0 | hk0
  · have hkr : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    nlinarith [hx.1, Real.pi_pos]
  · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hk0 : 1 ≤ k)
    nlinarith [hx.2, Real.pi_pos]

private lemma abs_circlePeakonProfile_le (c q : ℝ) (x : AddCircle (2 * Real.pi)) :
    |circlePeakonProfile c q x| ≤ |c| * Real.cosh Real.pi := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circlePeakonProfile_coe, abs_mul, abs_of_pos (peakonKernel_pos (y - q))]
  exact mul_le_mul_of_nonneg_left (peakonKernel_le_cosh_pi (y - q)) (abs_nonneg c)

private lemma abs_circlePeakonProfileDeriv_le (c q : ℝ) (x : AddCircle (2 * Real.pi)) :
    |circlePeakonProfileDeriv c q x| ≤ |c| * Real.cosh Real.pi := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circlePeakonProfileDeriv_coe, abs_mul]
  have hsh : Real.sinh Real.pi ≤ Real.cosh Real.pi := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-Real.pi)]
  exact mul_le_mul_of_nonneg_left ((abs_peakonDerivKernel_le_sinh_pi (y - q)).trans hsh)
    (abs_nonneg c)

private lemma nonUniqueness_of_twoPeakon_collision {a b s T q_star p₁_star p₂_star : ℝ}
    (hs : s < 3 / 2) (hT : 0 < T) {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hode : IsTwoPeakonODESol a b (Set.Ico 0 T) q₁ q₂ p₁ p₂)
    (hp₁₀ : p₁ 0 ≠ 0) (hp₂₀ : p₂ 0 ≠ 0)
    (hq_mem : ∀ t ∈ Set.Ico 0 T, q₂ t - q₁ t ∈ Set.Ioo 0 Real.pi)
    (hq₁_lim : Tendsto q₁ (𝓝[<] T) (𝓝 q_star))
    (hq₂_lim : Tendsto q₂ (𝓝[<] T) (𝓝 q_star))
    (hp₁_lim : Tendsto p₁ (𝓝[<] T) (𝓝 p₁_star))
    (hp₂_lim : Tendsto p₂ (𝓝[<] T) (𝓝 p₂_star)) :
    let u₀ := circlePeakonSobolev s hs (p₁ 0) (q₁ 0) + circlePeakonSobolev s hs (p₂ 0) (q₂ 0)
    ∃ U₁ U₂ : ℝ → TauCeti.CircleSobolev s ℂ,
      u₀ ≠ 0 ∧
      IsABCauchySolution a b s u₀ (2 * T) U₁ ∧
      IsABCauchySolution a b s u₀ (2 * T) U₂ ∧
      U₁ (2 * T) ≠ U₂ (2 * T) ∧
      U₁ ≠ U₂ := by
  intro u₀
  have hne_coll : ∀ t ∈ Set.Ico 0 T, ∀ k : ℤ, q₂ t - q₁ t ≠ 2 * Real.pi * k :=
    fun t ht ↦ ne_two_pi_mul_int_of_mem_Ioo_pi (hq_mem t ht)
  have hu₀_ne : u₀ ≠ 0 :=
    twoPeakonSobolev_ne_zero hs hp₁₀ hp₂₀ (hne_coll 0 ⟨le_rfl, hT⟩)
  let p_star : ℝ := p₁_star + p₂_star
  let c₀ : AddCircle (2 * Real.pi) := ((2 * q_star : ℝ) : AddCircle (2 * Real.pi))
  let u_coll : ℝ → AddCircle (2 * Real.pi) → ℝ := circleTwoPeakonProfile q₁ q₂ p₁ p₂
  let ux_coll : ℝ → AddCircle (2 * Real.pi) → ℝ := circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂
  let U_coll : ℝ → TauCeti.CircleSobolev s ℂ := fun t ↦
    circlePeakonSobolev s hs (p₁ t) (q₁ t) + circlePeakonSobolev s hs (p₂ t) (q₂ t)
  let C : TauCeti.CircleSobolev s ℂ := circlePeakonSobolev s hs p_star q_star
  let q_trav : ℝ → ℝ := fun t ↦
    q_star + p_star ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) * (t - T)
  let U₁ : ℝ → TauCeti.CircleSobolev s ℂ := fun t ↦
    if t < T then U_coll t else if t = T then C else circleReflectAt s c₀ (U_coll (2 * T - t))
  let u₁ : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    if t < T then u_coll t x
    else if t = T then circlePeakonProfile p_star q_star x
    else u_coll (2 * T - t) (c₀ - x)
  let ux₁ : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    if t < T then ux_coll t x
    else if t = T then circlePeakonProfileDeriv p_star q_star x
    else -ux_coll (2 * T - t) (c₀ - x)
  let U₂ : ℝ → TauCeti.CircleSobolev s ℂ := fun t ↦
    if t < T then U_coll t else circlePeakonSobolev s hs p_star (q_trav t)
  let u₂ : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    if t < T then u_coll t x else travelingPeakon a p_star q_star (t - T) x
  let ux₂ : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    if t < T then ux_coll t x else circlePeakonProfileDeriv p_star (q_trav t) x
  have hq₁_cont : ContinuousOn q₁ (Set.Ico 0 T) :=
    fun t ht ↦ ((isTwoPeakonODESol_iff.mp hode t ht).1).continuousAt.continuousWithinAt
  have hq₂_cont : ContinuousOn q₂ (Set.Ico 0 T) :=
    fun t ht ↦ ((isTwoPeakonODESol_iff.mp hode t ht).2.1).continuousAt.continuousWithinAt
  have hp₁_cont : ContinuousOn p₁ (Set.Ico 0 T) :=
    fun t ht ↦ ((isTwoPeakonODESol_iff.mp hode t ht).2.2.1).continuousAt.continuousWithinAt
  have hp₂_cont : ContinuousOn p₂ (Set.Ico 0 T) :=
    fun t ht ↦ ((isTwoPeakonODESol_iff.mp hode t ht).2.2.2).continuousAt.continuousWithinAt
  have hU_coll_cont : ContinuousOn U_coll (Set.Ico 0 T) :=
    (continuousOn_circlePeakonSobolev hs hp₁_cont hq₁_cont).add
      (continuousOn_circlePeakonSobolev hs hp₂_cont hq₂_cont)
  have hU_coll_lim : Tendsto U_coll (𝓝[<] T) (𝓝 C) :=
    tendsto_twoPeakonSobolev_collision hs hp₁_lim hp₂_lim hq₁_lim hq₂_lim (Or.inl ⟨rfl, rfl, rfl⟩)
  have hC_refl : circleReflectAt s c₀ C = C := by
    dsimp only [C, c₀]
    rw [circleReflectAt_circlePeakonSobolev]
    exact congrArg (circlePeakonSobolev s hs p_star) (by ring)
  have hsub_lim : Tendsto (fun t : ℝ ↦ 2 * T - t) (𝓝[>] T) (𝓝[<] T) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
          (congrArg 𝓝 (show 2 * T - T = T by ring)),
        Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : T < t) ↦ by
          change 2 * T - t < T; linarith⟩
  have hU₁_T : U₁ T = C := by simp [U₁]
  have hU₂_T : U₂ T = C := by simp [U₂, q_trav, C]
  have hU₁_cont : ContinuousOn U₁ (Set.Icc 0 (2 * T)) := fun t ht ↦ by
    rcases lt_trichotomy t T with ht_lt | ht_eq | ht_gt
    · have hmem_Ico : Set.Ico 0 T ∈ 𝓝[Set.Icc 0 (2 * T)] t :=
        Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_lt)))
          fun _ ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩
      have hev : U₁ =ᶠ[𝓝[Set.Icc 0 (2 * T)] t] U_coll :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_lt)) fun r hr ↦ by
          dsimp only [U₁]; exact ite_eq_left hr
      exact ((hU_coll_cont t ⟨ht.1, ht_lt⟩).mono_of_mem_nhdsWithin hmem_Ico).congr_of_eventuallyEq
        hev (by dsimp only [U₁]; exact ite_eq_left ht_lt)
    · subst t
      have hlt : Tendsto U₁ (𝓝[<] T) (𝓝 (U₁ T)) := by
        rw [hU₁_T]
        exact hU_coll_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : r < T) ↦
          (ite_eq_left hr).symm)
      have hgt : Tendsto U₁ (𝓝[>] T) (𝓝 (U₁ T)) := by
        rw [hU₁_T, ← hC_refl]
        have hc_r := ((circleReflectAt s c₀).continuous.continuousAt.tendsto.comp
          (hU_coll_lim.comp hsub_lim))
        exact hc_r.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : T < r) ↦ by
          dsimp only [U₁, Function.comp_def]
          rw [ite_eq_right (not_lt.mpr hr.le), ite_eq_right hr.ne'])
      exact (continuousAt_of_tendsto_nhdsLT_nhdsGT hlt hgt).continuousWithinAt
    · let g₁ : ℝ → TauCeti.CircleSobolev s ℂ := fun r ↦ circleReflectAt s c₀ (U_coll (2 * T - r))
      have hmem_Ioc : Set.Ioc T (2 * T) ∈ 𝓝[Set.Icc 0 (2 * T)] t :=
        Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_gt)))
          fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩
      have hg₁_c : ContinuousWithinAt g₁ (Set.Ioc T (2 * T)) t :=
        (circleReflectAt s c₀).continuous.continuousAt.comp_continuousWithinAt
          ((hU_coll_cont (2 * T - t) ⟨by linarith [ht.2], by linarith⟩).comp
            (continuous_const.sub continuous_id).continuousWithinAt
            fun _ hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      have hev : U₁ =ᶠ[𝓝[Set.Icc 0 (2 * T)] t] g₁ :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_gt)) fun r hr ↦ by
          dsimp only [U₁, g₁]
          rw [ite_eq_right (not_lt.mpr (le_of_lt hr)), ite_eq_right (ne_of_gt hr)]
      exact (hg₁_c.mono_of_mem_nhdsWithin hmem_Ioc).congr_of_eventuallyEq hev (by
        dsimp only [U₁, g₁]; rw [ite_eq_right (not_lt.mpr ht_gt.le), ite_eq_right ht_gt.ne'])
  have hU₂_cont : ContinuousOn U₂ (Set.Icc 0 (2 * T)) := fun t ht ↦ by
    let g₂ : ℝ → TauCeti.CircleSobolev s ℂ := fun r ↦ circlePeakonSobolev s hs p_star (q_trav r)
    have hq_trav_cont : Continuous q_trav := by dsimp only [q_trav]; fun_prop
    have hg₂_cont : Continuous g₂ :=
      (continuous_circlePeakonSobolev hs).comp (continuous_const.prodMk hq_trav_cont)
    rcases lt_trichotomy t T with ht_lt | ht_eq | ht_gt
    · have hmem_Ico : Set.Ico 0 T ∈ 𝓝[Set.Icc 0 (2 * T)] t :=
        Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_lt)))
          fun _ ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩
      have hev : U₂ =ᶠ[𝓝[Set.Icc 0 (2 * T)] t] U_coll :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_lt)) fun r hr ↦ by
          dsimp only [U₂]; exact ite_eq_left hr
      exact ((hU_coll_cont t ⟨ht.1, ht_lt⟩).mono_of_mem_nhdsWithin hmem_Ico).congr_of_eventuallyEq
        hev (by dsimp only [U₂]; exact ite_eq_left ht_lt)
    · subst t
      have hlt : Tendsto U₂ (𝓝[<] T) (𝓝 (U₂ T)) := by
        rw [hU₂_T]
        exact hU_coll_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : r < T) ↦
          (ite_eq_left hr).symm)
      have hgt : Tendsto U₂ (𝓝[>] T) (𝓝 (U₂ T)) := by
        have hlim_g₂ : Tendsto g₂ (𝓝[>] T) (𝓝 (U₂ T)) := by
          have hg₂T : g₂ T = U₂ T := hU₂_T ▸ by dsimp only [g₂, C, q_trav]; simp
          rw [← hg₂T]
          exact hg₂_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact hlim_g₂.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : T < r) ↦ by
          dsimp only [U₂, g₂]; exact (ite_eq_right (not_lt.mpr hr.le)).symm)
      exact (continuousAt_of_tendsto_nhdsLT_nhdsGT hlt hgt).continuousWithinAt
    · have hev : U₂ =ᶠ[𝓝[Set.Icc 0 (2 * T)] t] g₂ :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_gt)) fun r hr ↦ by
          dsimp only [U₂, g₂]; exact ite_eq_right (not_lt.mpr (le_of_lt hr))
      exact hg₂_cont.continuousWithinAt.congr_of_eventuallyEq hev (by
        dsimp only [U₂, g₂]; exact ite_eq_right (not_lt.mpr ht_gt.le))
  obtain ⟨M₁, _, hM₁⟩ := exists_abs_bound_on_Ico_of_tendsto_nhdsLT hT hp₁_cont hp₁_lim
  obtain ⟨M₂, _, hM₂⟩ := exists_abs_bound_on_Ico_of_tendsto_nhdsLT hT hp₂_cont hp₂_lim
  let M : ℝ := max (max M₁ M₂) |p_star|
  let B : ℝ := 2 * M * Real.cosh Real.pi
  have hu_coll_bd : ∀ t ∈ Set.Ico 0 T, ∀ x, |u_coll t x| ≤ B := fun t ht x ↦ by
    dsimp only [u_coll]
    rw [circleTwoPeakonProfile_def]
    have h1 := abs_circlePeakonProfile_le (p₁ t) (q₁ t) x
    have h2 := abs_circlePeakonProfile_le (p₂ t) (q₂ t) x
    have hm1 : |p₁ t| ≤ M := (hM₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hm2 : |p₂ t| ≤ M := (hM₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hc0 : 0 ≤ Real.cosh Real.pi := (Real.cosh_pos Real.pi).le
    calc |circlePeakonProfile (p₁ t) (q₁ t) x + circlePeakonProfile (p₂ t) (q₂ t) x|
        ≤ |circlePeakonProfile (p₁ t) (q₁ t) x| + |circlePeakonProfile (p₂ t) (q₂ t) x| :=
          abs_add_le _ _
      _ ≤ |p₁ t| * Real.cosh Real.pi + |p₂ t| * Real.cosh Real.pi := add_le_add h1 h2
      _ ≤ M * Real.cosh Real.pi + M * Real.cosh Real.pi := by gcongr
      _ = B := by dsimp [B]; ring
  have hux_coll_bd : ∀ t ∈ Set.Ico 0 T, ∀ x, |ux_coll t x| ≤ B := fun t ht x ↦ by
    dsimp only [ux_coll]
    rw [circleTwoPeakonProfileDeriv_def]
    have h1 := abs_circlePeakonProfileDeriv_le (p₁ t) (q₁ t) x
    have h2 := abs_circlePeakonProfileDeriv_le (p₂ t) (q₂ t) x
    have hm1 : |p₁ t| ≤ M := (hM₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hm2 : |p₂ t| ≤ M := (hM₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hc0 : 0 ≤ Real.cosh Real.pi := (Real.cosh_pos Real.pi).le
    calc |circlePeakonProfileDeriv (p₁ t) (q₁ t) x + circlePeakonProfileDeriv (p₂ t) (q₂ t) x|
        ≤ |circlePeakonProfileDeriv (p₁ t) (q₁ t) x| +
            |circlePeakonProfileDeriv (p₂ t) (q₂ t) x| := abs_add_le _ _
      _ ≤ |p₁ t| * Real.cosh Real.pi + |p₂ t| * Real.cosh Real.pi := add_le_add h1 h2
      _ ≤ M * Real.cosh Real.pi + M * Real.cosh Real.pi := by gcongr
      _ = B := by dsimp [B]; ring
  have hm_star : |p_star| ≤ M := le_max_right _ _
  have hm_nonneg : 0 ≤ M := (abs_nonneg p_star).trans hm_star
  have hu_star_bd : ∀ q x, |circlePeakonProfile p_star q x| ≤ B := fun q x ↦
    (abs_circlePeakonProfile_le p_star q x).trans (by
      have hc0 : 0 ≤ Real.cosh Real.pi := (Real.cosh_pos Real.pi).le
      dsimp [B]; nlinarith)
  have hux_star_bd : ∀ q x, |circlePeakonProfileDeriv p_star q x| ≤ B := fun q x ↦
    (abs_circlePeakonProfileDeriv_le p_star q x).trans (by
      have hc0 : 0 ≤ Real.cosh Real.pi := (Real.cosh_pos Real.pi).le
      dsimp [B]; nlinarith)
  have hu_coll_weak : IsABWeakSolution a b (Set.Ioo 0 T) u_coll :=
    twoPeakon_isABWeakSolution_of_ode isOpen_Ioo (hode.mono Set.Ioo_subset_Ico_self)
      fun t ht ↦ hne_coll t (Set.Ioo_subset_Ico_self ht)
  have hu₁_L : IsABWeakSolution a b (Set.Ioo 0 T) u₁ :=
    isABWeakSolution_congr_set hu_coll_weak fun t ht ↦ by
      ext x; dsimp only [u₁]; rw [ite_eq_left ht.2]
  have hu₁_R : IsABWeakSolution a b (Set.Ioo T (2 * T)) u₁ :=
    isABWeakSolution_congr_set (isABWeakSolution_reflect (q_star := q_star) hu_coll_weak)
      fun t ht ↦ by
        ext x; dsimp only [u₁]
        rw [ite_eq_right (not_lt.mpr ht.1.le), ite_eq_right ht.1.ne']
  have hu₂_L : IsABWeakSolution a b (Set.Ioo 0 T) u₂ :=
    isABWeakSolution_congr_set hu_coll_weak fun t ht ↦ by
      ext x; dsimp only [u₂]; rw [ite_eq_left ht.2]
  have hu₂_R : IsABWeakSolution a b (Set.Ioo T (2 * T)) u₂ :=
    isABWeakSolution_congr_set
      ((isABWeakSolution_time_shift T (travelingPeakon_isABWeakSolution a b p_star q_star)).mono
        (Set.subset_univ _ : Set.Ioo T (2 * T) ⊆ {t : ℝ | t - T ∈ Set.univ}))
      fun t ht ↦ by
        ext x; dsimp only [u₂]; rw [ite_eq_right (not_lt.mpr ht.1.le)]
  have hw₁ : ∀ t ∈ Set.Ioo 0 (2 * T), HasPeriodicWeakDeriv (u₁ t) (ux₁ t) := fun t _ ↦ by
    rcases lt_trichotomy t T with ht_lt | ht_eq | ht_gt
    · have heq1 : u₁ t = u_coll t := funext fun x ↦ ite_eq_left ht_lt
      have heq2 : ux₁ t = ux_coll t := funext fun x ↦ ite_eq_left ht_lt
      rw [heq1, heq2]
      exact hasPeriodicWeakDeriv_circleTwoPeakonProfile q₁ q₂ p₁ p₂ t
    · subst t
      have heq1 : u₁ T = circlePeakonProfile p_star q_star := funext fun x ↦ by simp [u₁]
      have heq2 : ux₁ T = circlePeakonProfileDeriv p_star q_star := funext fun x ↦ by simp [ux₁]
      rw [heq1, heq2]
      exact hasPeriodicWeakDeriv_circlePeakonProfile p_star q_star
    · have heq1 : u₁ t = fun x ↦ u_coll (2 * T - t) (c₀ - x) := funext fun x ↦ by
        dsimp only [u₁]; rw [ite_eq_right (not_lt.mpr ht_gt.le), ite_eq_right ht_gt.ne']
      have heq2 : ux₁ t = fun x ↦ -ux_coll (2 * T - t) (c₀ - x) := funext fun x ↦ by
        dsimp only [ux₁]; rw [ite_eq_right (not_lt.mpr ht_gt.le), ite_eq_right ht_gt.ne']
      rw [heq1, heq2]
      exact hasPeriodicWeakDeriv_reflect c₀
        (hasPeriodicWeakDeriv_circleTwoPeakonProfile q₁ q₂ p₁ p₂ (2 * T - t))
  have hw₂ : ∀ t ∈ Set.Ioo 0 (2 * T), HasPeriodicWeakDeriv (u₂ t) (ux₂ t) := fun t _ ↦ by
    rcases lt_or_ge t T with ht_lt | ht_ge
    · have heq1 : u₂ t = u_coll t := funext fun x ↦ ite_eq_left ht_lt
      have heq2 : ux₂ t = ux_coll t := funext fun x ↦ ite_eq_left ht_lt
      rw [heq1, heq2]
      exact hasPeriodicWeakDeriv_circleTwoPeakonProfile q₁ q₂ p₁ p₂ t
    · have heq1 : u₂ t = circlePeakonProfile p_star (q_trav t) := funext fun x ↦ by
        dsimp only [u₂, q_trav]; rw [ite_eq_right (not_lt.mpr ht_ge), travelingPeakon_def]
      have heq2 : ux₂ t = circlePeakonProfileDeriv p_star (q_trav t) := funext fun x ↦ by
        dsimp only [ux₂]; rw [ite_eq_right (not_lt.mpr ht_ge)]
      rw [heq1, heq2]
      exact hasPeriodicWeakDeriv_circlePeakonProfile p_star (q_trav t)
  have hu₁_L3 : ∀ t ∈ Set.Icc 0 (2 * T), MemLp (u₁ t) 3 AddCircle.haarAddCircle := fun t _ ↦ by
    rcases lt_trichotomy t T with ht_lt | ht_eq | ht_gt
    · have heq1 : u₁ t = u_coll t := funext fun x ↦ ite_eq_left ht_lt
      rw [heq1]; exact memLp_three_circleTwoPeakonProfile q₁ q₂ p₁ p₂ t
    · subst t
      have heq1 : u₁ T = circlePeakonProfile p_star q_star := funext fun x ↦ by simp [u₁]
      rw [heq1]; exact memLp_three_circlePeakonProfile p_star q_star
    · have heq1 : u₁ t = fun x ↦ u_coll (2 * T - t) (c₀ - x) := funext fun x ↦ by
        dsimp only [u₁]; rw [ite_eq_right (not_lt.mpr ht_gt.le), ite_eq_right ht_gt.ne']
      rw [heq1]; exact memLp_comp_sub_left c₀ (memLp_three_circleTwoPeakonProfile q₁ q₂ p₁ p₂ _)
  have hux₁_L3 : ∀ t ∈ Set.Ioo 0 (2 * T), MemLp (ux₁ t) 3 AddCircle.haarAddCircle := fun t _ ↦ by
    rcases lt_trichotomy t T with ht_lt | ht_eq | ht_gt
    · have heq2 : ux₁ t = ux_coll t := funext fun x ↦ ite_eq_left ht_lt
      rw [heq2]; exact memLp_three_circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t
    · subst t
      have heq2 : ux₁ T = circlePeakonProfileDeriv p_star q_star := funext fun x ↦ by simp [ux₁]
      rw [heq2]; exact memLp_three_circlePeakonProfileDeriv p_star q_star
    · have heq2 : ux₁ t = fun x ↦ -ux_coll (2 * T - t) (c₀ - x) := funext fun x ↦ by
        dsimp only [ux₁]; rw [ite_eq_right (not_lt.mpr ht_gt.le), ite_eq_right ht_gt.ne']
      rw [heq2]
      exact (memLp_comp_sub_left c₀ (memLp_three_circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ _)).neg
  have hu₂_L3 : ∀ t ∈ Set.Icc 0 (2 * T), MemLp (u₂ t) 3 AddCircle.haarAddCircle := fun t _ ↦ by
    rcases lt_or_ge t T with ht_lt | ht_ge
    · have heq1 : u₂ t = u_coll t := funext fun x ↦ ite_eq_left ht_lt
      rw [heq1]; exact memLp_three_circleTwoPeakonProfile q₁ q₂ p₁ p₂ t
    · have heq1 : u₂ t = circlePeakonProfile p_star (q_trav t) := funext fun x ↦ by
        dsimp only [u₂, q_trav]; rw [ite_eq_right (not_lt.mpr ht_ge), travelingPeakon_def]
      rw [heq1]; exact memLp_three_circlePeakonProfile p_star (q_trav t)
  have hux₂_L3 : ∀ t ∈ Set.Ioo 0 (2 * T), MemLp (ux₂ t) 3 AddCircle.haarAddCircle := fun t _ ↦ by
    rcases lt_or_ge t T with ht_lt | ht_ge
    · have heq2 : ux₂ t = ux_coll t := funext fun x ↦ ite_eq_left ht_lt
      rw [heq2]; exact memLp_three_circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t
    · have heq2 : ux₂ t = circlePeakonProfileDeriv p_star (q_trav t) := funext fun x ↦ by
        dsimp only [ux₂]; rw [ite_eq_right (not_lt.mpr ht_ge)]
      rw [heq2]; exact memLp_three_circlePeakonProfileDeriv p_star (q_trav t)
  have hB₁ : ∃ B₀ : ℝ, ∀ t ∈ Set.Ioo 0 (2 * T),
      eLpNorm (u₁ t) 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B₀ ∧
        eLpNorm (ux₁ t) 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B₀ := by
    refine ⟨B, fun t ht ↦ ?_⟩
    refine ⟨eLpNorm_three_le_of_bound (hu₁_L3 t (Set.Ioo_subset_Icc_self ht)) fun x ↦ ?_,
      eLpNorm_three_le_of_bound (hux₁_L3 t ht) fun x ↦ ?_⟩
    · rcases lt_trichotomy t T with ht_lt | ht_eq | ht_gt
      · dsimp only [u₁]; rw [ite_eq_left ht_lt]; exact hu_coll_bd t ⟨ht.1.le, ht_lt⟩ x
      · subst t; simp only [u₁, lt_irrefl, ↓reduceIte]; exact hu_star_bd q_star x
      · dsimp only [u₁]; rw [ite_eq_right (not_lt.mpr ht_gt.le), ite_eq_right ht_gt.ne']
        exact hu_coll_bd (2 * T - t) ⟨by linarith [ht.2], by linarith⟩ (c₀ - x)
    · rcases lt_trichotomy t T with ht_lt | ht_eq | ht_gt
      · dsimp only [ux₁]; rw [ite_eq_left ht_lt]; exact hux_coll_bd t ⟨ht.1.le, ht_lt⟩ x
      · subst t; simp only [ux₁, lt_irrefl, ↓reduceIte]; exact hux_star_bd q_star x
      · dsimp only [ux₁]
        rw [ite_eq_right (not_lt.mpr ht_gt.le), ite_eq_right ht_gt.ne', abs_neg]
        exact hux_coll_bd (2 * T - t) ⟨by linarith [ht.2], by linarith⟩ (c₀ - x)
  have hB₂ : ∃ B₀ : ℝ, ∀ t ∈ Set.Ioo 0 (2 * T),
      eLpNorm (u₂ t) 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B₀ ∧
        eLpNorm (ux₂ t) 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B₀ := by
    refine ⟨B, fun t ht ↦ ?_⟩
    refine ⟨eLpNorm_three_le_of_bound (hu₂_L3 t (Set.Ioo_subset_Icc_self ht)) fun x ↦ ?_,
      eLpNorm_three_le_of_bound (hux₂_L3 t ht) fun x ↦ ?_⟩
    · rcases lt_or_ge t T with ht_lt | ht_ge
      · dsimp only [u₂]; rw [ite_eq_left ht_lt]; exact hu_coll_bd t ⟨ht.1.le, ht_lt⟩ x
      · dsimp only [u₂, q_trav]; rw [ite_eq_right (not_lt.mpr ht_ge), travelingPeakon_def]
        exact hu_star_bd _ x
    · rcases lt_or_ge t T with ht_lt | ht_ge
      · dsimp only [ux₂]; rw [ite_eq_left ht_lt]; exact hux_coll_bd t ⟨ht.1.le, ht_lt⟩ x
      · dsimp only [ux₂]; rw [ite_eq_right (not_lt.mpr ht_ge)]; exact hux_star_bd _ x
  have hU_coll_coeff : ∀ t (n : ℤ),
      (U_coll t).coeff n = fourierCoeff (fun x ↦ (u_coll t x : ℂ)) n := fun t n ↦ by
    dsimp only [U_coll, u_coll]
    rw [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, coeff_circlePeakonSobolev,
      coeff_circlePeakonSobolev, fourierCoeff_circleTwoPeakonProfile]
  have hU₁_coeff : ∀ t ∈ Set.Icc 0 (2 * T), ∀ n : ℤ,
      (U₁ t).coeff n = fourierCoeff (fun x ↦ (u₁ t x : ℂ)) n := fun t _ n ↦ by
    rcases lt_trichotomy t T with ht_lt | ht_eq | ht_gt
    · have heq : u₁ t = u_coll t := funext fun x ↦ ite_eq_left ht_lt
      dsimp only [U₁]; rw [ite_eq_left ht_lt, heq]; exact hU_coll_coeff t n
    · subst t
      have heq : u₁ T = circlePeakonProfile p_star q_star := funext fun x ↦ by simp [u₁]
      rw [hU₁_T, heq]; dsimp only [C]
      rw [coeff_circlePeakonSobolev, peakonFourierCoeff_def, fourierCoeff_circlePeakonProfile]
    · have heq : u₁ t = fun x ↦ u_coll (2 * T - t) (c₀ - x) := funext fun x ↦ by
        dsimp only [u₁]; rw [ite_eq_right (not_lt.mpr ht_gt.le), ite_eq_right ht_gt.ne']
      dsimp only [U₁]
      rw [ite_eq_right (not_lt.mpr ht_gt.le), ite_eq_right ht_gt.ne', heq,
        coeff_circleReflectAt, hU_coll_coeff (2 * T - t) (-n), fourierCoeff_comp_sub_left]
  have hU₂_coeff : ∀ t ∈ Set.Icc 0 (2 * T), ∀ n : ℤ,
      (U₂ t).coeff n = fourierCoeff (fun x ↦ (u₂ t x : ℂ)) n := fun t _ n ↦ by
    rcases lt_or_ge t T with ht_lt | ht_ge
    · have heq : u₂ t = u_coll t := funext fun x ↦ ite_eq_left ht_lt
      dsimp only [U₂]; rw [ite_eq_left ht_lt, heq]; exact hU_coll_coeff t n
    · have heq : u₂ t = circlePeakonProfile p_star (q_trav t) := funext fun x ↦ by
        dsimp only [u₂, q_trav]; rw [ite_eq_right (not_lt.mpr ht_ge), travelingPeakon_def]
      dsimp only [U₂]
      rw [ite_eq_right (not_lt.mpr ht_ge), heq, coeff_circlePeakonSobolev, peakonFourierCoeff_def,
        fourierCoeff_circlePeakonProfile]
  have hU₁_0 : U₁ 0 = u₀ := by dsimp only [U₁]; exact ite_eq_left hT
  have hU₂_0 : U₂ 0 = u₀ := by dsimp only [U₂]; exact ite_eq_left hT
  have hsol₁ : IsABCauchySolution a b s u₀ (2 * T) U₁ :=
    hU₁_0 ▸ isABCauchySolution_of_glue_Ioo hT hU₁_cont hu₁_L hu₁_R hw₁ hu₁_L3 hux₁_L3 hB₁
      hU₁_coeff
  have hsol₂ : IsABCauchySolution a b s u₀ (2 * T) U₂ :=
    hU₂_0 ▸ isABCauchySolution_of_glue_Ioo hT hU₂_cont hu₂_L hu₂_R hw₂ hu₂_L3 hux₂_L3 hB₂
      hU₂_coeff
  have hne_refl0 : ∀ k : ℤ, (2 * q_star - q₂ 0) - (2 * q_star - q₁ 0) ≠ 2 * Real.pi * k :=
    fun k hk ↦ hne_coll 0 ⟨le_rfl, hT⟩ (-k) (by push_cast; linarith)
  have hdistinct : U₁ (2 * T) ≠ U₂ (2 * T) := by
    have h1 : U₁ (2 * T) = circlePeakonSobolev s hs (p₁ 0) (2 * q_star - q₁ 0) +
        circlePeakonSobolev s hs (p₂ 0) (2 * q_star - q₂ 0) := by
      dsimp only [U₁, U_coll, c₀]
      rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (by linarith),
        show 2 * T - 2 * T = 0 by ring, map_add,
        circleReflectAt_circlePeakonSobolev, circleReflectAt_circlePeakonSobolev]
    have h2 : U₂ (2 * T) = circlePeakonSobolev s hs p_star (q_trav (2 * T)) := by
      dsimp only [U₂]; rw [ite_eq_right (not_lt.mpr (by linarith))]
    rw [h1, h2]
    exact twoPeakonSobolev_ne_onePeakonSobolev hs hp₁₀ hp₂₀ hne_refl0
  exact ⟨U₁, U₂, hu₀_ne, hsol₁, hsol₂, hdistinct, fun h ↦ hdistinct (congrFun h (2 * T))⟩

/-- Existence of non-unique `H^s(𝕋)` Cauchy solutions (`s < 3 / 2`) for every `a ≠ 0` and
`b ∈ ℝ`: produces nonzero periodic two-peakon initial data `u₀` and two continuous `H^s(𝕋)`
weak-solution trajectories `U₁, U₂` on `[0, T]` (`T > 0`) sharing the same initial datum `u₀`
while differing at `t = T` (built by gluing the colliding two-peakon to its space-time reflection
versus the post-collision single-peakon / zero branch). -/
theorem exists_distinct_abCauchySolutions {a : ℝ} (ha : a ≠ 0) (b : ℝ) {s : ℝ} (hs : s < 3 / 2) :
    ∃ (u₀ : TauCeti.CircleSobolev s ℂ) (T : ℝ) (U₁ U₂ : ℝ → TauCeti.CircleSobolev s ℂ),
      0 < T ∧ u₀ ≠ 0 ∧
      IsABCauchySolution a b s u₀ T U₁ ∧
      IsABCauchySolution a b s u₀ T U₂ ∧
      U₁ T ≠ U₂ T ∧ U₁ ≠ U₂ := by
  obtain ⟨_, _, _, _, T_c, _, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hTc_pos, _, _, hq₁0, hq₂0, hp₁0, hp₂0, hp₁₀, hp₂₀, _, hode, htraj,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ := exists_finite_time_twoPeakon_collision ha b
  obtain ⟨U₁, U₂, hu₀_ne, hsol₁, hsol₂, hne_end, hne_fun⟩ :=
    nonUniqueness_of_twoPeakon_collision hs hTc_pos hode
      (hp₁0 ▸ hp₁₀) (hp₂0 ▸ hp₂₀) (fun t ht ↦ (htraj t ht).1)
      hq₁_lim hq₂_lim hp₁_lim hp₂_lim
  exact ⟨_, 2 * T_c, U₁, U₂, by linarith, hu₀_ne, hsol₁, hsol₂, hne_end, hne_fun⟩

/-- Theorem 1.1 (`periodic_case.tex`, lines 139–140): for all `b ∈ ℝ` and
`a ≠ 0`, solutions to the Cauchy problem for the periodic `ab`-family of equations are not unique
in `TauCeti.CircleSobolev s ℂ` whenever `s < 3 / 2`. -/
theorem not_unique_abCauchySolution {a : ℝ} (ha : a ≠ 0) (b : ℝ) {s : ℝ} (hs : s < 3 / 2) :
    ∃ (u₀ : TauCeti.CircleSobolev s ℂ) (T : ℝ), 0 < T ∧ u₀ ≠ 0 ∧
      ∃ U₁ U₂ : ℝ → TauCeti.CircleSobolev s ℂ,
        IsABCauchySolution a b s u₀ T U₁ ∧
        IsABCauchySolution a b s u₀ T U₂ ∧
        ¬ Set.EqOn U₁ U₂ (Set.Icc 0 T) := by
  obtain ⟨u₀, T, U₁, U₂, hT, hu₀_ne, hsol₁, hsol₂, hne_end, _⟩ :=
    exists_distinct_abCauchySolutions ha b hs
  refine ⟨u₀, T, hT, hu₀_ne, U₁, U₂, hsol₁, hsol₂, fun hEq ↦ ?_⟩
  exact hne_end (hEq ⟨hT.le, le_rfl⟩)

/-- Specialization of Theorem 1.1 to the periodic Fokas–Olver–Rosenau–Qiao (FORQ) equation
(`a = 1 / 3`, `b = 2`): for every `s < 3 / 2`, the FORQ Cauchy problem admits distinct solutions
in `TauCeti.CircleSobolev s ℂ` from the same nonzero initial datum. -/
theorem exists_distinct_forqCauchySolutions {s : ℝ} (hs : s < 3 / 2) :
    ∃ (u₀ : TauCeti.CircleSobolev s ℂ) (T : ℝ) (U₁ U₂ : ℝ → TauCeti.CircleSobolev s ℂ),
      0 < T ∧ u₀ ≠ 0 ∧
      IsABCauchySolution (1 / 3) 2 s u₀ T U₁ ∧
      IsABCauchySolution (1 / 3) 2 s u₀ T U₂ ∧
      U₁ T ≠ U₂ T ∧ U₁ ≠ U₂ :=
  exists_distinct_abCauchySolutions (by norm_num : (1 / 3 : ℝ) ≠ 0) 2 hs

/-- Overtaking-soliton non-uniqueness (`periodic_case.tex`, line 138): for `a > 0`, `b < 2`, and
`s < 3 / 2`, there exist nonzero positive two-peakon initial data with a taller peakon initially
behind a shorter positive peakon (`0 < p₂₀ < p₁₀`, `q₁₀ < q₂₀`, `q₂₀ - q₁₀ ∈ (0, π)`) admitting
two distinct Cauchy solutions in `TauCeti.CircleSobolev s ℂ` on `[0, T]`. -/
theorem exists_distinct_overtaking_abCauchySolutions {a b : ℝ} (ha : 0 < a) (hb : b < 2)
    {s : ℝ} (hs : s < 3 / 2) :
    ∃ (q₁₀ q₂₀ p₁₀ p₂₀ T : ℝ) (U₁ U₂ : ℝ → TauCeti.CircleSobolev s ℂ),
      0 < p₂₀ ∧ p₂₀ < p₁₀ ∧ q₁₀ < q₂₀ ∧ q₂₀ - q₁₀ ∈ Set.Ioo 0 Real.pi ∧ 0 < T ∧
      let u₀ := circlePeakonSobolev s hs p₁₀ q₁₀ + circlePeakonSobolev s hs p₂₀ q₂₀
      IsABCauchySolution a b s u₀ T U₁ ∧
      IsABCauchySolution a b s u₀ T U₂ ∧
      U₁ T ≠ U₂ T ∧ U₁ ≠ U₂ := by
  obtain ⟨q₁₀, q₂₀, p₁₀, p₂₀, T_c, _, q_star, p₁_star, p₂_star, q₁, q₂, p₁, p₂,
    hp₂₀_pos, hp_lt, hq_lt, hTc_pos, _, _, hq₁0, hq₂0, hp₁0, hp₂0, hq_diff0, hode, htraj,
    hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim⟩ := exists_overtaking_twoPeakon_collision ha hb
  obtain ⟨U₁, U₂, _, hsol₁, hsol₂, hne_end, hne_fun⟩ :=
    nonUniqueness_of_twoPeakon_collision hs hTc_pos hode
      (hp₁0 ▸ (hp₂₀_pos.trans hp_lt).ne') (hp₂0 ▸ hp₂₀_pos.ne')
      (fun t ht ↦ (htraj t ht).1) hq₁_lim hq₂_lim hp₁_lim hp₂_lim
  refine ⟨q₁₀, q₂₀, p₁₀, p₂₀, 2 * T_c, U₁, U₂, hp₂₀_pos, hp_lt, hq_lt, hq_diff0,
    by linarith, ?_, ?_, hne_end, hne_fun⟩
  · simpa [hq₁0, hq₂0, hp₁0, hp₂0] using hsol₁
  · simpa [hq₁0, hq₂0, hp₁0, hp₂0] using hsol₂

end Papers.arxiv_2003_09250

end
