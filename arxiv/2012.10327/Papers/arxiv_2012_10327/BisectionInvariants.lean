module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia,
   "Solving a new type of quadratic optimization problem having a joint numerical range
   constraint", arXiv:2012.10327, https://arxiv.org/abs/2012.10327. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10327.BisectionDefs

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination

/-!
# Section 3.2 Algorithm 2 Loop Invariants

This module proves the loop invariants for Algorithm 2 of Huu-Quang Nguyen,
Ruey-Lin Sheu, and Yong Xia, *Solving a new type of quadratic optimization problem having a joint
numerical range constraint* (`arXiv:2012.10327`), under standard Lean axioms:

1. **Nearest-point existence**: `exists_normSq_minimizer_of_isClosed` showing every closed
   nonempty subset of `ℝ × ℝ` admits a point nearest to any target point `p : ℝ × ℝ`.
2. **Polar sector bisection and triangle containment**: `runBisection_invariant` establishing at
   every iteration `k ≥ 1` that `st.domain` is closed, convex, contained in `Ω₀`, has angular
   width `2π / 2^k` in `[0, 2π]`, contains a global minimizer `z_k` of `z₁² + z₂²` over `Ω₀`, and
   for `k ≥ 3` satisfies `z_k ∈ convexHull ℝ {0, checkZ vbar st.upper, hatZ vbar k st.lower}`.

## Source correspondence

- Section 3.2, Algorithm 2 (`\label{algo2}`, Step 2.1–2.4):
  `exists_normSq_minimizer_of_isClosed`, `runBisection_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

section BisectionInvariants

/-- Every closed nonempty subset of `ℝ × ℝ` admits a point nearest to any target `p : ℝ × ℝ`. -/
theorem exists_normSq_minimizer_of_isClosed {S : Set (ℝ × ℝ)}
    (hClosed : IsClosed S) (hNonempty : S.Nonempty) (p : ℝ × ℝ) :
    ∃ z₀ ∈ S, ∀ z ∈ S,
      (z₀.1 - p.1) ^ 2 + (z₀.2 - p.2) ^ 2 ≤ (z.1 - p.1) ^ 2 + (z.2 - p.2) ^ 2 := by
  let φ : ℝ × ℝ → ℝ := fun z ↦ (z.1 - p.1) ^ 2 + (z.2 - p.2) ^ 2
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  obtain ⟨y, hy⟩ := hNonempty
  let R : ℝ := Real.sqrt (φ y) + 1
  let K : Set (ℝ × ℝ) := S ∩ Metric.closedBall p R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall p R).of_isClosed_subset (hClosed.inter Metric.isClosed_closedBall)
      inter_subset_right
  have hCoord_le : ∀ z : ℝ × ℝ,
      dist z.1 p.1 ≤ Real.sqrt (φ z) ∧ dist z.2 p.2 ≤ Real.sqrt (φ z) := fun z ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact ⟨Real.sqrt_le_sqrt (by dsimp [φ]; linarith [sq_nonneg (z.2 - p.2)]),
      Real.sqrt_le_sqrt (by dsimp [φ]; linarith [sq_nonneg (z.1 - p.1)])⟩
  have hy_ball : y ∈ Metric.closedBall p R := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨by linarith [(hCoord_le y).1], by linarith [(hCoord_le y).2]⟩
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_compact.exists_isMinOn ⟨y, hy, hy_ball⟩ hφ_cont.continuousOn
  refine ⟨z₀, hz₀K.1, fun z hzS ↦ ?_⟩
  by_cases hzB : z ∈ Metric.closedBall p R
  · exact hz₀_min ⟨hzS, hzB⟩
  · rw [Metric.mem_closedBall, Prod.dist_eq, not_le, lt_max_iff] at hzB
    have hy_le : φ y ≤ Real.sqrt (φ y) ^ 2 := (Real.sq_sqrt (by dsimp [φ]; positivity)).symm.le
    have hR_lt : Real.sqrt (φ y) ^ 2 < R ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (φ y) := Real.sqrt_nonneg _; dsimp [R]; nlinarith
    have hz_gt : R ^ 2 < φ z := by
      rcases hzB with h1 | h2
      · have hsq := pow_lt_pow_left₀ h1 (by dsimp [R]; positivity) (by norm_num : 2 ≠ 0)
        rw [Real.dist_eq, sq_abs] at hsq; dsimp [φ]; linarith [sq_nonneg (z.2 - p.2)]
      · have hsq := pow_lt_pow_left₀ h2 (by dsimp [R]; positivity) (by norm_num : 2 ≠ 0)
        rw [Real.dist_eq, sq_abs] at hsq; dsimp [φ]; linarith [sq_nonneg (z.1 - p.1)]
    exact (hz₀_min ⟨hy, hy_ball⟩).trans (by linarith)

private lemma exists_polar_Icc_zero_two_pi (z : ℝ × ℝ) :
    ∃ r θ : ℝ, 0 ≤ r ∧ θ ∈ Set.Icc 0 (2 * Real.pi) ∧
      z = (r * Real.cos θ, r * Real.sin θ) := by
  by_cases hz : z = 0
  · rw [hz]; exact ⟨0, 0, le_rfl, ⟨le_rfl, by positivity⟩, by ext <;> simp⟩
  · let w : ℂ := ⟨z.1, z.2⟩
    have hcos : ‖w‖ * Real.cos w.arg = z.1 := Complex.norm_mul_cos_arg w
    have hsin : ‖w‖ * Real.sin w.arg = z.2 := Complex.norm_mul_sin_arg w
    have hneg : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
    have hle : w.arg ≤ Real.pi := Complex.arg_le_pi w
    by_cases h0 : 0 ≤ w.arg
    · exact ⟨‖w‖, w.arg, norm_nonneg w, ⟨h0, by linarith [Real.pi_pos]⟩,
        Prod.ext hcos.symm hsin.symm⟩
    · push Not at h0
      refine ⟨‖w‖, w.arg + 2 * Real.pi, norm_nonneg w, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact Prod.ext hcos.symm hsin.symm

private lemma polar_bisect_step {l u r θ : ℝ} (hl0 : 0 ≤ l) (hu2pi : u ≤ 2 * Real.pi)
    (hr : 0 ≤ r) (hθ : θ ∈ Set.Icc l u) :
    (0 ≤ Real.sin ((l + u) / 2) * (r * Real.cos θ) -
        Real.cos ((l + u) / 2) * (r * Real.sin θ) →
      ∃ θ' ∈ Set.Icc l ((l + u) / 2),
        (r * Real.cos θ, r * Real.sin θ) = (r * Real.cos θ', r * Real.sin θ')) ∧
    (Real.sin ((l + u) / 2) * (r * Real.cos θ) -
        Real.cos ((l + u) / 2) * (r * Real.sin θ) ≤ 0 →
      ∃ θ' ∈ Set.Icc ((l + u) / 2) u,
        (r * Real.cos θ, r * Real.sin θ) = (r * Real.cos θ', r * Real.sin θ')) := by
  let φ := (l + u) / 2
  have hphi : φ = (l + u) / 2 := rfl
  have hsin_eq : Real.sin φ * (r * Real.cos θ) - Real.cos φ * (r * Real.sin θ) =
      r * Real.sin (φ - θ) := by rw [Real.sin_sub]; ring
  refine ⟨fun hsign ↦ ?_, fun hsign ↦ ?_⟩
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact ⟨l, ⟨le_rfl, by linarith [hphi, hθ.1, hθ.2]⟩, by simp⟩
    · by_cases hle : θ ≤ φ
      · exact ⟨θ, ⟨hθ.1, hle⟩, rfl⟩
      · push Not at hle
        have hsin_nn : 0 ≤ Real.sin (φ - θ) :=
          nonneg_of_mul_nonneg_right (hsin_eq ▸ hsign) hr_pos
        rcases eq_or_lt_of_le (show -Real.pi ≤ φ - θ by linarith [hphi, hθ.2]) with
            heq | hgt
        · have hl_zero : l = 0 := by linarith [hphi, hl0, hu2pi, hθ.2]
          have hθ_two_pi : θ = 2 * Real.pi := by linarith [hphi, hl0, hu2pi, hθ.2]
          refine ⟨0, ⟨by linarith, by linarith [hphi, Real.pi_pos]⟩, ?_⟩
          rw [hθ_two_pi, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
        · exact absurd (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hgt) hsin_nn.not_gt
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact ⟨φ, ⟨by linarith [hphi, hθ.1, hθ.2],
        by linarith [hphi, hθ.1, hθ.2]⟩, by simp⟩
    · by_cases hge : φ ≤ θ
      · exact ⟨θ, ⟨hge, hθ.2⟩, rfl⟩
      · push Not at hge
        have hsin_np : Real.sin (φ - θ) ≤ 0 := by
          by_contra! hsin_pos
          have hmul : 0 < r * Real.sin (φ - θ) := mul_pos hr_pos hsin_pos
          change Real.sin φ * (r * Real.cos θ) - Real.cos φ * (r * Real.sin θ) ≤ 0 at hsign
          linarith
        rcases eq_or_lt_of_le (show φ - θ ≤ Real.pi by linarith [hphi, hθ.1]) with
            heq | hlt
        · have hu_two_pi : u = 2 * Real.pi := by linarith [hphi, hu2pi, hl0, hθ.1]
          have hθ_zero : θ = 0 := by linarith [hphi, hu2pi, hl0, hθ.1]
          refine ⟨2 * Real.pi, ⟨by linarith [hphi, Real.pi_pos],
            by linarith⟩, ?_⟩
          rw [hθ_zero, Real.cos_zero, Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi]
        · exact absurd (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt) hsin_np.not_gt

private lemma mem_convexHull_sector {k : ℕ} (hk : 3 ≤ k) {vOpt vbar l u r θ : ℝ}
    (hvOpt : 0 ≤ vOpt) (hle : vOpt ≤ vbar) (hdiff : u - l = 2 * Real.pi / 2 ^ k)
    (hr : 0 ≤ r) (hrsq : r ^ 2 = vOpt) (hθ : θ ∈ Set.Icc l u) :
    (r * Real.cos θ, r * Real.sin θ) ∈
      convexHull ℝ {(0 : ℝ × ℝ), checkZ vbar u, hatZ vbar k l} := by
  by_cases hvbar : vbar = 0
  · have hr0 : r = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [hr0, zero_mul, zero_mul]; exact subset_convexHull ℝ _ (by simp)
  · have hvbar_pos : 0 < vbar := lt_of_le_of_ne (hvOpt.trans hle) (Ne.symm hvbar)
    have hsqrt_pos : 0 < Real.sqrt vbar := Real.sqrt_pos.mpr hvbar_pos
    let Δ := 2 * Real.pi / (2 : ℝ) ^ k
    have h2pow_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
      have h1 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      norm_num at h1 ⊢; exact h1
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
    have hΔ_lt_half_pi : Δ < Real.pi / 2 := by
      have h1 : Δ ≤ 2 * Real.pi / 8 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h2pow_ge8
      linarith [Real.pi_pos]
    have hsinΔ_pos : 0 < Real.sin Δ :=
      Real.sin_pos_of_pos_of_lt_pi hΔ_pos (by linarith [Real.pi_pos])
    have hcosΔ_pos : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hΔ_lt_half_pi⟩
    have hsin_ne : Real.sin (2 * Real.pi / 2 ^ k) ≠ 0 := hsinΔ_pos.ne'
    have hcos_ne : Real.cos (2 * Real.pi / 2 ^ k) ≠ 0 := hcosΔ_pos.ne'
    let α := θ - l; let η := u - θ
    have hα_nn : 0 ≤ α := sub_nonneg.mpr hθ.1
    have hη_nn : 0 ≤ η := sub_nonneg.mpr hθ.2
    have hαη : α + η = Δ := by dsimp [α, η, Δ]; linarith
    let t₁ := (r / Real.sqrt vbar) * (Real.sin α / Real.sin Δ)
    let t₂ := (r / Real.sqrt vbar) * (Real.cos Δ * Real.sin η / Real.sin Δ)
    let t₀ := 1 - t₁ - t₂
    have ht₁_nn : 0 ≤ t₁ := mul_nonneg (div_nonneg hr hsqrt_pos.le)
      (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα_nn (by linarith)) hsinΔ_pos.le)
    have ht₂_nn : 0 ≤ t₂ := mul_nonneg (div_nonneg hr hsqrt_pos.le)
      (div_nonneg (mul_nonneg hcosΔ_pos.le
        (Real.sin_nonneg_of_nonneg_of_le_pi hη_nn (by linarith))) hsinΔ_pos.le)
    have htrig_sum : Real.sin α + Real.cos Δ * Real.sin η = Real.sin Δ * Real.cos η := by
      rw [show α = Δ - η by linarith, Real.sin_sub]; ring
    have ht₁₂_le : t₁ + t₂ ≤ 1 := by
      have hsum_eq : t₁ + t₂ = (r / Real.sqrt vbar) * Real.cos η := by
        dsimp [t₁, t₂]
        calc
          _ = (r / Real.sqrt vbar) *
                ((Real.sin α + Real.cos Δ * Real.sin η) / Real.sin Δ) := by ring
          _ = (r / Real.sqrt vbar) * Real.cos η := by rw [htrig_sum]; field_simp [hsinΔ_pos.ne']
      rw [hsum_eq]
      have hratio_le : r / Real.sqrt vbar ≤ 1 :=
        (div_le_one hsqrt_pos).mpr (by rw [← Real.sqrt_sq hr, hrsq]; exact Real.sqrt_le_sqrt hle)
      calc
        (r / Real.sqrt vbar) * Real.cos η ≤ (r / Real.sqrt vbar) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one η) (div_nonneg hr hsqrt_pos.le)
        _ ≤ 1 := by linarith
    have ht₀_nn : 0 ≤ t₀ := by dsimp [t₀]; linarith
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin 3, inferInstance, ![t₀, t₁, t₂],
      ![(0 : ℝ × ℝ), checkZ vbar u, hatZ vbar k l], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · simp [Fin.sum_univ_three, t₀]; ring
    · intro i; fin_cases i <;> simp
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_zero, zero_add]
      have hu_eq : u = θ + η := by dsimp [η]; ring
      have hl_eq : l = θ - α := by dsimp [α]; ring
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [checkZ_def, hatZ_def]
        have hcos_id :
            Real.sin α * Real.cos u + Real.sin η * Real.cos l = Real.cos θ * Real.sin Δ := by
          rw [hu_eq, hl_eq, Real.cos_add θ η, Real.cos_sub θ α]
          calc
            _ = Real.cos θ * (Real.sin α * Real.cos η + Real.cos α * Real.sin η) := by ring
            _ = Real.cos θ * Real.sin Δ := by rw [← Real.sin_add, hαη]
        dsimp [t₁, t₂, Δ] at hcos_id ⊢
        field_simp [hsqrt_pos.ne', hcos_ne, hsin_ne]
        rw [hcos_id]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [checkZ_def, hatZ_def]
        have hsin_id :
            Real.sin α * Real.sin u + Real.sin η * Real.sin l = Real.sin θ * Real.sin Δ := by
          rw [hu_eq, hl_eq, Real.sin_add θ η, Real.sin_sub θ α]
          calc
            _ = Real.sin θ * (Real.sin α * Real.cos η + Real.cos α * Real.sin η) := by ring
            _ = Real.sin θ * Real.sin Δ := by rw [← Real.sin_add, hαη]
        dsimp [t₁, t₂, Δ] at hsin_id ⊢
        field_simp [hsqrt_pos.ne', hcos_ne, hsin_ne]
        rw [hsin_id]; ring

private lemma convex_halfplane_inter {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (α β : ℝ) :
    Convex ℝ (S ∩ {z : ℝ × ℝ | 0 ≤ α * z.1 + β * z.2}) := by
  refine hS.inter fun u hu v hv s t hs ht _ ↦ ?_
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hu hv ⊢
  have hid : α * (s * u.1 + t * v.1) + β * (s * u.2 + t * v.2) =
      s * (α * u.1 + β * u.2) + t * (α * v.1 + β * v.2) := by ring
  rw [hid]; exact add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)

/-- **Algorithm 2 loop invariants**: when `Ω₀ = po4FeasibleSet P p p₀ Q q q₀ a b c` is convex,
closed, and nonempty with optimal value `vOpt`, for every step `k ≥ 1` of `runBisection vOpt Ω₀`:
1. `st.step = k`, `0 ≤ st.lower`, `st.upper ≤ 2π`, and `st.upper - st.lower = 2π / 2^k`;
2. `st.domain` is closed, convex, and `st.domain ⊆ Ω₀`;
3. every `z ∈ st.domain` has polar representation `(r cos θ, r sin θ)` with `0 ≤ r` and
   `θ ∈ [st.lower, st.upper]`;
4. `st.domain` contains a global minimizer `z_k` of `z₁² + z₂²` over `Ω₀`
   (`z_k.1² + z_k.2² = vOpt`), which lies in
   `convexHull ℝ {0, checkZ vbar st.upper, hatZ vbar k st.lower}` whenever `k ≥ 3` and
   `vOpt ≤ vbar`. -/
theorem runBisection_invariant {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    {a b c : Fin m → ℝ} {vOpt vbar : ℝ}
    (hConv : Convex ℝ (po4FeasibleSet P p p₀ Q q q₀ a b c))
    (hClosed : IsClosed (po4FeasibleSet P p p₀ Q q q₀ a b c))
    (hNonempty : (po4FeasibleSet P p p₀ Q q q₀ a b c).Nonempty)
    (hvOpt : po4OptEReal P p p₀ Q q q₀ 1 0 1 0 0 a b c = (vOpt : EReal))
    (hle : vOpt ≤ vbar) :
    let Ω₀ := po4FeasibleSet P p p₀ Q q q₀ a b c
    ∀ k : ℕ, 1 ≤ k →
      let st := runBisection vOpt Ω₀ k
      st.step = k ∧ 0 ≤ st.lower ∧ st.upper ≤ 2 * Real.pi ∧
        st.upper - st.lower = 2 * Real.pi / 2 ^ k ∧
        IsClosed st.domain ∧ Convex ℝ st.domain ∧ st.domain ⊆ Ω₀ ∧
        (∀ z ∈ st.domain, ∃ r θ : ℝ, 0 ≤ r ∧ θ ∈ Set.Icc st.lower st.upper ∧
          z = (r * Real.cos θ, r * Real.sin θ)) ∧
        ∃ z_k ∈ st.domain, z_k.1 ^ 2 + z_k.2 ^ 2 = vOpt ∧
          (3 ≤ k →
            z_k ∈ convexHull ℝ {(0 : ℝ × ℝ), checkZ vbar st.upper, hatZ vbar k st.lower}) := by
  intro Ω₀
  have hvOpt_eq_inf : (⨅ z ∈ Ω₀, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal)) = (vOpt : EReal) := by
    have h := hvOpt
    rw [po4OptEReal_def] at h
    convert h using 4
    simp [bivarQuad_apply]
  have hΩ₀_lb : ∀ z ∈ Ω₀, vOpt ≤ z.1 ^ 2 + z.2 ^ 2 := fun z hz ↦
    EReal.coe_le_coe_iff.mp (hvOpt_eq_inf ▸ iInf₂_le z hz)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := exists_normSq_minimizer_of_isClosed hClosed hNonempty 0
  have hz₀_val : z₀.1 ^ 2 + z₀.2 ^ 2 = vOpt := by
    refine le_antisymm ?_ (hΩ₀_lb z₀ hz₀_mem)
    have h1 : ((z₀.1 ^ 2 + z₀.2 ^ 2 : ℝ) : EReal) ≤
        ⨅ z ∈ Ω₀, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal) :=
      le_iInf fun z ↦ le_iInf fun hz ↦ EReal.coe_le_coe_iff.mpr (by simpa using hz₀_min z hz)
    exact EReal.coe_le_coe_iff.mp (hvOpt_eq_inf ▸ h1)
  have hvOpt_nn : 0 ≤ vOpt := by rw [← hz₀_val]; positivity
  have hBase : ∀ k : ℕ,
      let st := runBisection vOpt Ω₀ k
      st.step = k ∧ 0 ≤ st.lower ∧ st.upper ≤ 2 * Real.pi ∧
        st.upper - st.lower = 2 * Real.pi / 2 ^ k ∧
        IsClosed st.domain ∧ Convex ℝ st.domain ∧ st.domain ⊆ Ω₀ ∧
        (∀ z ∈ st.domain, ∃ r θ : ℝ, 0 ≤ r ∧ θ ∈ Set.Icc st.lower st.upper ∧
          z = (r * Real.cos θ, r * Real.sin θ)) ∧
        ∃ z_k ∈ st.domain, z_k.1 ^ 2 + z_k.2 ^ 2 = vOpt := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, le_rfl, le_rfl, by simp, hClosed, hConv, Subset.rfl,
        fun z _ ↦ exists_polar_Icc_zero_two_pi z, z₀, hz₀_mem, hz₀_val⟩
    | succ k ih =>
      obtain ⟨hstep, hl0, hu2pi, hdiff, hcl, hcv, hsub, hpol, zk, hzk_mem, hzk_val⟩ := ih
      let st := runBisection vOpt Ω₀ k
      let φ := (st.lower + st.upper) / 2
      let Ωplus := st.domain ∩ {z : ℝ × ℝ | 0 ≤ Real.sin φ * z.1 - Real.cos φ * z.2}
      let Ωminus := st.domain ∩ {z : ℝ × ℝ | Real.sin φ * z.1 - Real.cos φ * z.2 ≤ 0}
      have hlu : st.lower ≤ st.upper := sub_nonneg.mp (by rw [hdiff]; positivity)
      have hφ_ge : st.lower ≤ φ := by change st.lower ≤ (st.lower + st.upper) / 2; linarith
      have hφ_le : φ ≤ st.upper := by change (st.lower + st.upper) / 2 ≤ st.upper; linarith
      have hHalf1 : φ - st.lower = 2 * Real.pi / 2 ^ (k + 1) := by
        rw [show φ - st.lower = (st.upper - st.lower) / 2 by dsimp [φ]; ring, hdiff, pow_succ]; ring
      have hHalf2 : st.upper - φ = 2 * Real.pi / 2 ^ (k + 1) := by
        rw [show st.upper - φ = (st.upper - st.lower) / 2 by dsimp [φ]; ring, hdiff, pow_succ]; ring
      have hClosed_plus : IsClosed Ωplus := hcl.inter (isClosed_le continuous_const (by fun_prop))
      have hClosed_minus : IsClosed Ωminus := hcl.inter (isClosed_le (by fun_prop) continuous_const)
      have hConv_plus : Convex ℝ Ωplus := by
        simpa [Ωplus, sub_eq_add_neg, neg_mul] using
          convex_halfplane_inter hcv (Real.sin φ) (-Real.cos φ)
      have hConv_minus : Convex ℝ Ωminus := by
        have hEq :
            Ωminus = st.domain ∩ {z : ℝ × ℝ | 0 ≤ (-Real.sin φ) * z.1 + Real.cos φ * z.2} := by
          ext z; simp only [Ωminus, mem_inter_iff, Set.mem_ofPred_eq]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
        exact hEq ▸ convex_halfplane_inter hcv (-Real.sin φ) (Real.cos φ)
      rw [runBisection_succ, bisectStep_def]; dsimp only
      split_ifs with hTest
      · change (⨅ z ∈ Ωplus, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal)) ≤ (vOpt : EReal) at hTest
        refine ⟨by simp [hstep], hl0, hφ_le.trans hu2pi, hHalf1, hClosed_plus, hConv_plus,
          inter_subset_left.trans hsub, ?_, ?_⟩
        · rintro z ⟨hz_dom, hz_sign⟩
          obtain ⟨r, θ, hr, hθ, rfl⟩ := hpol z hz_dom
          obtain ⟨θ', hθ', heq⟩ := (polar_bisect_step hl0 hu2pi hr hθ).1 hz_sign
          exact ⟨r, θ', hr, hθ', heq⟩
        · have hPlus_ne : Ωplus.Nonempty := by
            by_contra! hEmpty
            rw [hEmpty] at hTest
            simp only [mem_empty_iff_false, iInf_false, iInf_top, top_le_iff] at hTest
            exact EReal.coe_ne_top vOpt hTest
          obtain ⟨z1, hz1_mem, hz1_min⟩ :=
            exists_normSq_minimizer_of_isClosed hClosed_plus hPlus_ne 0
          have hz1_le : z1.1 ^ 2 + z1.2 ^ 2 ≤ vOpt := EReal.coe_le_coe_iff.mp
            ((le_iInf fun z ↦ le_iInf fun hz ↦
              EReal.coe_le_coe_iff.mpr (by simpa using hz1_min z hz)).trans hTest)
          exact ⟨z1, hz1_mem, le_antisymm hz1_le (hΩ₀_lb z1 (hsub hz1_mem.1))⟩
      · change ¬ ((⨅ z ∈ Ωplus, ((z.1 ^ 2 + z.2 ^ 2 : ℝ) : EReal)) ≤ (vOpt : EReal)) at hTest
        refine ⟨by simp [hstep], hl0.trans hφ_ge, hu2pi, hHalf2, hClosed_minus, hConv_minus,
          inter_subset_left.trans hsub, ?_, ?_⟩
        · rintro z ⟨hz_dom, hz_sign⟩
          obtain ⟨r, θ, hr, hθ, rfl⟩ := hpol z hz_dom
          obtain ⟨θ', hθ', heq⟩ := (polar_bisect_step hl0 hu2pi hr hθ).2 hz_sign
          exact ⟨r, θ', hr, hθ', heq⟩
        · have hzk_not_plus : zk ∉ Ωplus := fun hmem ↦
            hTest (hzk_val ▸ iInf₂_le zk hmem)
          exact ⟨zk, ⟨hzk_mem, show Real.sin φ * zk.1 - Real.cos φ * zk.2 ≤ 0 from
            le_of_not_ge fun hge ↦ hzk_not_plus ⟨hzk_mem, hge⟩⟩, hzk_val⟩
  intro k _
  obtain ⟨hstep, hl0, hu2pi, hdiff, hcl, hcv, hsub, hpol, zk, hzk_mem, hzk_val⟩ := hBase k
  refine ⟨hstep, hl0, hu2pi, hdiff, hcl, hcv, hsub, hpol, zk, hzk_mem, hzk_val, fun hk3 ↦ ?_⟩
  obtain ⟨r, θ, hr, hθ, hzk_eq⟩ := hpol zk hzk_mem
  have hrsq : r ^ 2 = vOpt := by
    have h1 : zk.1 ^ 2 + zk.2 ^ 2 = r ^ 2 := by
      rw [hzk_eq]; calc _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    linarith
  exact hzk_eq ▸ mem_convexHull_sector hk3 hvOpt_nn hle hdiff hr hrsq hθ

end BisectionInvariants

end Papers.arxiv_2012_10327
