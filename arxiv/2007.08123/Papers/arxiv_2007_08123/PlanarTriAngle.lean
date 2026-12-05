module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.PointLocationValid
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular Sectors, Interval Partitions & T-Junction Exclusion for `PlanarTri`

Provides complex-argument geometry, angular sector characterizations for strictly CCW triangles,
interval-partition length lemmas (`interval_partition_sum_open`, `open_intervals_sum_le`), and
the T-junction exclusion lemma (`no_t_junction`) used for Euler's triangle count and dual-star
completeness.

## Main definitions
* `toC`, `ccwAngle`, `arg0`, `triIntervals`, `rotAround`: complex-angle and sector helpers.

## Main results
* `ccwAngle_bounds`, `ccwAngle_tri_sum`: angle bounds and triangle angle sum `= π`.
* `interval_partition_sum_open`, `open_intervals_sum_le`: interval-length sum lemmas.
* `no_t_junction`: active vertices never lie on non-incident `ClosedTri`s.
* `sector_trig_strict`: exact angular sector characterization near a triangle vertex.
-/

namespace Papers.arxiv_2007_08123

public section

/-- Embed `Point2D` into `ℂ`. -/
@[expose] def toC (p : Point2D) : ℂ := ⟨p.1, p.2⟩

/-- Counterclockwise interior angle `∠AOB ∈ (0, π)` for `0 < cross2D O A B`. -/
@[expose] noncomputable def ccwAngle (O A B : Point2D) : ℝ :=
  Complex.arg ((toC B - toC O) / (toC A - toC O))

/-- Complex coordinate embedding formula for `toC p`. -/
theorem toC_eq (p : Point2D) : toC p = ⟨p.1, p.2⟩ := rfl

/-- Complex argument formula for `ccwAngle O A B`. -/
theorem ccwAngle_eq (O A B : Point2D) :
    ccwAngle O A B = Complex.arg ((toC B - toC O) / (toC A - toC O)) := rfl

/-- Principal argument shifted into `[0, 2π)`. -/
noncomputable def arg0 (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

/-- Distinct rays of a strictly CCW triple have nonzero complex displacements. -/
theorem toC_sub_ne_zero {O A B : Point2D} (h : 0 < cross2D O A B) :
    toC A - toC O ≠ 0 ∧ toC B - toC O ≠ 0 := by
  constructor
  · intro h0
    have hx : A.1 = O.1 := sub_eq_zero.mp (congrArg Complex.re h0)
    have hy : A.2 = O.2 := sub_eq_zero.mp (congrArg Complex.im h0)
    simp only [cross2D_eq, hx, hy] at h; linarith
  · intro h0
    have hx : B.1 = O.1 := sub_eq_zero.mp (congrArg Complex.re h0)
    have hy : B.2 = O.2 := sub_eq_zero.mp (congrArg Complex.im h0)
    simp only [cross2D_eq, hx, hy] at h; linarith

private theorem div_toC_im {O A B : Point2D} :
    ((toC B - toC O) / (toC A - toC O)).im =
      cross2D O A B / ((A.1 - O.1) ^ 2 + (A.2 - O.2) ^ 2) := by
  rw [Complex.div_im]
  simp only [toC, Complex.sub_re, Complex.sub_im, Complex.normSq_apply, cross2D_eq]
  ring

/-- Strictly CCW triples have interior angle strictly in `(0, π)`. -/
theorem ccwAngle_bounds {O A B : Point2D} (h : 0 < cross2D O A B) :
    0 < ccwAngle O A B ∧ ccwAngle O A B < Real.pi := by
  have hne := toC_sub_ne_zero h
  have hden : 0 < (A.1 - O.1) ^ 2 + (A.2 - O.2) ^ 2 := by
    by_contra hle
    have h1 : A.1 - O.1 = 0 := by nlinarith [sq_nonneg (A.1 - O.1), sq_nonneg (A.2 - O.2)]
    have h2 : A.2 - O.2 = 0 := by nlinarith [sq_nonneg (A.1 - O.1), sq_nonneg (A.2 - O.2)]
    exact hne.1 (Complex.ext h1 h2)
  set z := (toC B - toC O) / (toC A - toC O)
  have him : 0 < z.im := by rw [div_toC_im]; exact div_pos h hden
  have hlt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  have hpos : 0 < z.arg := by
    by_contra hle; push Not at hle
    have hsin_pos : 0 < Real.sin z.arg := by
      rw [Complex.sin_arg]
      have hz0 : z ≠ 0 := fun hz ↦ by rw [hz] at him; simp at him
      exact div_pos him (norm_pos_iff.mpr hz0)
    have hsin_le : Real.sin z.arg ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (le_of_lt (Complex.neg_pi_lt_arg z))
    linarith
  exact ⟨hpos, hlt⟩

/-- The three interior angles of a strictly CCW triangle sum to `π`. -/
theorem ccwAngle_tri_sum {A B C : Point2D} (h : 0 < cross2D A B C) :
    ccwAngle A B C + ccwAngle B C A + ccwAngle C A B = Real.pi := by
  have h2 : 0 < cross2D B C A := by rw [← cross2D_cyc]; exact h
  have h3 : 0 < cross2D C A B := by rw [cross2D_cyc]; exact h
  have b1 := ccwAngle_bounds h
  have b2 := ccwAngle_bounds h2
  have b3 := ccwAngle_bounds h3
  have n1 := toC_sub_ne_zero h
  have n2 := toC_sub_ne_zero h2
  set z₁ := (toC C - toC A) / (toC B - toC A)
  set z₂ := (toC A - toC B) / (toC C - toC B)
  set z₃ := (toC B - toC C) / (toC A - toC C)
  have hprod : z₁ * z₂ * z₃ = -1 := by
    have hAB : toC B - toC A ≠ 0 := n1.1
    have hBC : toC C - toC B ≠ 0 := n2.1
    have hCA : toC A - toC C ≠ 0 := by
      intro hc; exact n1.2 (by linear_combination -hc)
    simp only [z₁, z₂, z₃]
    field_simp [hAB, hBC, hCA]
    ring
  have hnorm : (‖z₁‖ : ℂ) * ‖z₂‖ * ‖z₃‖ = 1 := by
    have hr : ‖z₁‖ * ‖z₂‖ * ‖z₃‖ = 1 := by
      rw [← norm_mul, ← norm_mul, hprod, norm_neg, norm_one]
    exact_mod_cast hr
  have hexp : Complex.exp (((ccwAngle A B C + ccwAngle B C A + ccwAngle C A B : ℝ) : ℂ) *
      Complex.I) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    have e1 := Complex.norm_mul_exp_arg_mul_I z₁
    have e2 := Complex.norm_mul_exp_arg_mul_I z₂
    have e3 := Complex.norm_mul_exp_arg_mul_I z₃
    have hmul : ((‖z₁‖ : ℂ) * ‖z₂‖ * ‖z₃‖) *
        (Complex.exp (z₁.arg * Complex.I) * Complex.exp (z₂.arg * Complex.I) *
          Complex.exp (z₃.arg * Complex.I)) = z₁ * z₂ * z₃ := by
      calc ((‖z₁‖ : ℂ) * ‖z₂‖ * ‖z₃‖) *
            (Complex.exp (z₁.arg * Complex.I) * Complex.exp (z₂.arg * Complex.I) *
              Complex.exp (z₃.arg * Complex.I))
          = (‖z₁‖ * Complex.exp (z₁.arg * Complex.I)) *
            (‖z₂‖ * Complex.exp (z₂.arg * Complex.I)) *
            (‖z₃‖ * Complex.exp (z₃.arg * Complex.I)) := by ring
        _ = z₁ * z₂ * z₃ := by rw [e1, e2, e3]
    rw [hnorm, one_mul, hprod, ← Complex.exp_add, ← Complex.exp_add] at hmul
    convert hmul using 2
    simp only [ccwAngle, z₁, z₂, z₃]; push_cast; ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp [Complex.add_im, Complex.mul_im] at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  subst hk0; simp at him; linarith

/-- `arg0 z` lies in `[0, 2π)`. -/
theorem arg0_bounds (z : ℂ) : 0 ≤ arg0 z ∧ arg0 z < 2 * Real.pi := by
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have hpi := Real.pi_pos
  simp only [arg0]; split_ifs <;> constructor <;> linarith

private theorem exp_arg0_eq (z : ℂ) :
    Complex.exp ((arg0 z : ℂ) * Complex.I) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
  simp only [arg0]; split_ifs
  · rfl
  · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Polar decomposition of `z : ℂ` using `arg0 z`. -/
theorem toC_polar (z : ℂ) :
    z.re = ‖z‖ * Real.cos (arg0 z) ∧ z.im = ‖z‖ * Real.sin (arg0 z) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [← exp_arg0_eq, Complex.exp_mul_I] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero, zero_add] at hr hi
  exact ⟨hr.symm, hi.symm⟩

/-- Polar decomposition of `B - O` rotated from `A - O` by `ccwAngle O A B`. -/
theorem toC_polar_rot {O A B : Point2D} (h : 0 < cross2D O A B) :
    (B.1 - O.1) = ‖toC B - toC O‖ * Real.cos (arg0 (toC A - toC O) + ccwAngle O A B) ∧
    (B.2 - O.2) = ‖toC B - toC O‖ * Real.sin (arg0 (toC A - toC O) + ccwAngle O A B) := by
  set zA := toC A - toC O
  set zB := toC B - toC O
  have hne := toC_sub_ne_zero h
  have hzA : zA ≠ 0 := hne.1
  have hzB : zB ≠ 0 := hne.2
  have h1 := Complex.norm_mul_exp_arg_mul_I zA
  have h2 := Complex.norm_mul_exp_arg_mul_I (zB / zA)
  have heq : zB = (‖zB‖ : ℂ) * Complex.exp (((arg0 zA + ccwAngle O A B : ℝ) : ℂ) * Complex.I) := by
    have hnorm : (‖zB / zA‖ : ℂ) * (‖zA‖ : ℂ) = (‖zB‖ : ℂ) := by
      have hr : ‖zB / zA‖ * ‖zA‖ = ‖zB‖ := by
        rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzA)]
      exact_mod_cast hr
    calc zB = (zB / zA) * zA := (div_mul_cancel₀ zB hzA).symm
      _ = ((‖zB / zA‖ : ℂ) * Complex.exp ((ccwAngle O A B : ℂ) * Complex.I)) *
          ((‖zA‖ : ℂ) * Complex.exp ((arg0 zA : ℂ) * Complex.I)) := by
            rw [exp_arg0_eq, h1]; exact congrArg (· * zA) h2.symm
      _ = ((‖zB / zA‖ : ℂ) * (‖zA‖ : ℂ)) *
          (Complex.exp ((arg0 zA : ℂ) * Complex.I) *
            Complex.exp ((ccwAngle O A B : ℂ) * Complex.I)) := by ring
      _ = (‖zB‖ : ℂ) * Complex.exp (((arg0 zA + ccwAngle O A B : ℝ) : ℂ) * Complex.I) := by
            rw [hnorm, ← Complex.exp_add]; push_cast; ring_nf
  rw [Complex.exp_mul_I] at heq
  have hr := congrArg Complex.re heq
  have hi := congrArg Complex.im heq
  simp only [zB, toC, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, mul_zero, zero_mul, mul_one,
    add_zero, sub_zero, zero_add] at hr hi
  exact ⟨hr, hi⟩

private theorem perm_open_disjoint {L₁ L₂ : List (ℝ × ℝ)} (hp : L₁.Perm L₂)
    (hdisj : ∀ i j (hi : i < L₂.length) (hj : j < L₂.length), i ≠ j →
      ∀ x : ℝ, ¬(L₂[i].1 < x ∧ x < L₂[i].2 ∧ L₂[j].1 < x ∧ x < L₂[j].2)) :
    ∀ i j (hi : i < L₁.length) (hj : j < L₁.length), i ≠ j →
      ∀ x : ℝ, ¬(L₁[i].1 < x ∧ x < L₁[i].2 ∧ L₁[j].1 < x ∧ x < L₁[j].2) := by
  let R : ℝ × ℝ → ℝ × ℝ → Prop :=
    fun a b ↦ ∀ x : ℝ, ¬(a.1 < x ∧ x < a.2 ∧ b.1 < x ∧ x < b.2)
  have hsym : ∀ a b, R a b → R b a := fun _ _ h x hx ↦ h x ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩
  have hpw2 : L₂.Pairwise R := List.pairwise_iff_getElem.mpr fun i j hi hj hlt ↦
    hdisj i j hi hj (Nat.ne_of_lt hlt)
  have hpw1 : L₁.Pairwise R := (hp.pairwise_iff (fun {_ _} h ↦ hsym _ _ h)).mpr hpw2
  intro i j hi hj hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hpw1 i j hi hj hlt
  · exact hsym _ _ (List.pairwise_iff_getElem.mp hpw1 j i hj hi hgt)

/-- Elementary interval-partition length theorem: a finite list of open-disjoint intervals in
`[0, W]` whose closures cover `[0, W]` has lengths summing to `W`. -/
private theorem interval_partition_sum {W : ℝ} (hW : 0 < W) (L : List (ℝ × ℝ))
    (hvalid : ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ W)
    (hdisj : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
      ∀ x : ℝ, ¬(L[i].1 < x ∧ x < L[i].2 ∧ L[j].1 < x ∧ x < L[j].2))
    (hcov : ∀ x : ℝ, 0 ≤ x → x ≤ W → ∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2) :
    (L.map fun p ↦ p.2 - p.1).sum = W := by
  classical
  let le1 : ℝ × ℝ → ℝ × ℝ → Bool := fun p q ↦ decide (p.1 ≤ q.1)
  let S := L.mergeSort le1
  have hperm : S.Perm L := List.mergeSort_perm L le1
  have hpair : S.Pairwise (fun p q ↦ p.1 ≤ q.1) := by
    have hp := List.pairwise_mergeSort (le := le1) (l := L)
      (by intro a b c h1 h2; simp only [le1, decide_eq_true_eq] at h1 h2 ⊢; linarith)
      (by intro a b; simp only [le1, Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.1 b.1)
    exact hp.imp (fun h ↦ by simpa [le1] using h)
  have hS_valid : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ W := fun p hp ↦ hvalid p (hperm.subset hp)
  have hS_cov : ∀ x : ℝ, 0 ≤ x → x ≤ W → ∃ p ∈ S, p.1 ≤ x ∧ x ≤ p.2 := fun x h0 h1 ↦ by
    obtain ⟨p, hp, hpx⟩ := hcov x h0 h1; exact ⟨p, hperm.symm.subset hp, hpx⟩
  have hS_disj := perm_open_disjoint hperm hdisj
  have hS_ne : 0 < S.length := by
    obtain ⟨p, hp, _⟩ := hS_cov 0 le_rfl hW.le
    exact List.length_pos_of_mem hp
  have hmono : ∀ i j (hi : i < S.length) (hj : j < S.length), i ≤ j → S[i].1 ≤ S[j].1 := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair i j hi hj hlt
  have h0 : S[0].1 = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < S[0].1 :=
      lt_of_le_of_ne (hS_valid _ (List.getElem_mem hS_ne)).1 (Ne.symm hne)
    obtain ⟨p, hp, hp1, _⟩ := hS_cov (S[0].1 / 2) (by linarith) (by
      have hv0 := (hS_valid _ (List.getElem_mem hS_ne)).2; linarith [hv0.1, hv0.2])
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have := hmono 0 j hS_ne hj (Nat.zero_le j)
    linarith
  have hadj' : ∀ i (hi : i + 1 < S.length), S[i].2 = S[i + 1].1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hle : S[i].2 ≤ S[i + 1].1 := by
        by_contra hgt; push Not at hgt
        have hv1 := hS_valid _ (List.getElem_mem (by omega : i < S.length))
        have hv2 := hS_valid _ (List.getElem_mem hi)
        have h12 := hmono i (i + 1) (by omega) hi (by omega)
        let mid := (S[i + 1].1 + min S[i].2 S[i + 1].2) / 2
        have hmid : mid = (S[i + 1].1 + min S[i].2 S[i + 1].2) / 2 := rfl
        have hmin : S[i + 1].1 < min S[i].2 S[i + 1].2 := lt_min hgt hv2.2.1
        exact hS_disj i (i + 1) (by omega) hi (by omega) mid
          ⟨by linarith, by linarith [min_le_left S[i].2 S[i + 1].2],
           by linarith, by linarith [min_le_right S[i].2 S[i + 1].2]⟩
      have hge : S[i + 1].1 ≤ S[i].2 := by
        by_contra hlt; push Not at hlt
        have hv1 := hS_valid _ (List.getElem_mem (by omega : i < S.length))
        have hv2 := hS_valid _ (List.getElem_mem hi)
        let mid := (S[i].2 + S[i + 1].1) / 2
        have hmid : mid = (S[i].2 + S[i + 1].1) / 2 := rfl
        obtain ⟨p, hp, hp1, hp2⟩ := hS_cov mid (by linarith [hv1.1, hv1.2.1])
          (by linarith [hv2.2.1, hv2.2.2])
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        by_cases hji : j ≤ i
        · have hb_le : ∀ d k (hk_lt : k < S.length), k + d = i → S[k].2 ≤ S[i].2 := by
            intro d; induction d with
            | zero =>
              intro k hk_lt hk
              have hki : k = i := by omega
              simp only [hki]; exact le_rfl
            | succ d ihd =>
              intro k hk_lt hk
              have h1 := ih k (by omega) (by omega)
              have h2 := (hS_valid _ (List.getElem_mem (by omega : k + 1 < S.length))).2.1
              have h3 := ihd (k + 1) (by omega) (by omega)
              linarith
          have := hb_le (i - j) j hj (by omega); linarith
        · have := hmono (i + 1) j hi hj (by omega); linarith
      exact le_antisymm hle hge
  have hlast : S[S.length - 1].2 = W := by
    by_contra hne
    have hv := hS_valid _ (List.getElem_mem (by omega : S.length - 1 < S.length))
    have hlt : S[S.length - 1].2 < W := lt_of_le_of_ne hv.2.2 hne
    let mid := (S[S.length - 1].2 + W) / 2
    have hmid : mid = (S[S.length - 1].2 + W) / 2 := rfl
    obtain ⟨p, hp, _, hp2⟩ := hS_cov mid (by linarith [hv.1, hv.2.1]) (by linarith)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hb_le : ∀ d k (hk_lt : k < S.length), k + d = S.length - 1 →
        S[k].2 ≤ S[S.length - 1].2 := by
      intro d; induction d with
      | zero =>
        intro k hk_lt hk
        have hki : k = S.length - 1 := by omega
        simp only [hki]; exact le_rfl
      | succ d ihd =>
        intro k hk_lt hk
        have h1 := hadj' k (by omega)
        have h2 := (hS_valid _ (List.getElem_mem (by omega : k + 1 < S.length))).2.1
        have h3 := ihd (k + 1) (by omega) (by omega)
        linarith
    have := hb_le (S.length - 1 - j) j hj (by omega); linarith
  have hsum_S : (S.map fun p ↦ p.2 - p.1).sum = W := by
    have htelesc : ∀ (M : List (ℝ × ℝ)), (hM : 0 < M.length) →
        (∀ i (hi : i + 1 < M.length), M[i].2 = M[i + 1].1) →
        (M.map fun p ↦ p.2 - p.1).sum = M[M.length - 1].2 - M[0].1 := by
      intro M; induction M with
      | nil => intro h; simp at h
      | cons hd tl ih =>
        intro _ hcon
        cases tl with
        | nil => simp
        | cons hd2 tl2 =>
          have h01 : hd.2 = hd2.1 := hcon 0 (by simp)
          have htl := ih (by simp) (fun i hi ↦ hcon (i + 1) (by simp at hi ⊢; omega))
          simp only [List.map_cons, List.sum_cons] at htl ⊢
          rw [htl]
          have hlast_eq : (hd :: hd2 :: tl2)[(hd :: hd2 :: tl2).length - 1]'(by simp) =
              (hd2 :: tl2)[(hd2 :: tl2).length - 1]'(by simp) := by
            simp only [List.length_cons, Nat.add_sub_cancel]
            rfl
          rw [hlast_eq]; simp only [List.getElem_cons_zero] at h01 ⊢; linarith
    rw [htelesc S hS_ne hadj', hlast, h0, sub_zero]
  rw [← (hperm.map (fun p : ℝ × ℝ ↦ p.2 - p.1)).sum_eq]
  exact hsum_S

/-- Express any point of `ClosedTri A B C` as a convex combination of `A, B, C`. -/
theorem closedTri_convex_comb {A B C p : Point2D} (hD : 0 < cross2D A B C)
    (hp : p ∈ ClosedTri A B C) :
    ∃ wA wB wC : ℝ, 0 ≤ wA ∧ 0 ≤ wB ∧ 0 ≤ wC ∧ wA + wB + wC = 1 ∧
      p.1 = wA * A.1 + wB * B.1 + wC * C.1 ∧ p.2 = wA * A.2 + wB * B.2 + wC * C.2 := by
  set D := cross2D A B C
  refine ⟨cross2D B C p / D, cross2D C A p / D, cross2D A B p / D,
    div_nonneg hp.2.1 hD.le, div_nonneg hp.2.2 hD.le, div_nonneg hp.1 hD.le, ?_, ?_, ?_⟩
  · have hsum := cross2D_sum_eq A B C p
    field_simp [hD.ne']; linarith
  · obtain ⟨hx, _⟩ := barycentric_coords_eq A B C p
    field_simp [hD.ne']; linarith
  · obtain ⟨_, hy⟩ := barycentric_coords_eq A B C p
    field_simp [hD.ne']; linarith

/-- Positive-radius ball around a point in `OpenTri` stays in `OpenTri`. -/
theorem exists_radius_openTri {A B C p : Point2D} (hp : p ∈ OpenTri A B C) :
    ∃ r > 0, ∀ u : Point2D, |u.1| ≤ 1 → |u.2| ≤ 1 →
      ∀ ε : ℝ, 0 < ε → ε < r → (p.1 + ε * u.1, p.2 + ε * u.2) ∈ OpenTri A B C := by
  set M := |B.1 - A.1| + |B.2 - A.2| + |C.1 - B.1| + |C.2 - B.2| + |A.1 - C.1| + |A.2 - C.2| + 1
  have hM : 0 < M := by positivity
  set m := min (cross2D A B p) (min (cross2D B C p) (cross2D C A p))
  have hm : 0 < m := lt_min hp.1 (lt_min hp.2.1 hp.2.2)
  refine ⟨m / M, div_pos hm hM, fun u hu1 hu2 ε hε0 hεr ↦ ?_⟩
  have hεM : ε * M < m := (lt_div_iff₀ hM).mp hεr
  have hlin : ∀ X Y : Point2D,
      cross2D X Y (p.1 + ε * u.1, p.2 + ε * u.2) =
        cross2D X Y p + ε * ((Y.1 - X.1) * u.2 - (Y.2 - X.2) * u.1) := fun X Y ↦ by
    simp only [cross2D_eq]; ring
  have hbd : ∀ a b : ℝ, |a * u.2 - b * u.1| ≤ |a| + |b| := fun a b ↦
    calc |a * u.2 - b * u.1| ≤ |a * u.2| + |b * u.1| := abs_sub _ _
      _ = |a| * |u.2| + |b| * |u.1| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * 1 + |b| * 1 := add_le_add (mul_le_mul_of_nonneg_left hu2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _))
      _ = |a| + |b| := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hlin]
    have h1 := (abs_le.mp (hbd (B.1 - A.1) (B.2 - A.2))).1
    have h2 : |B.1 - A.1| + |B.2 - A.2| ≤ M := by
      have : 0 ≤ |C.1 - B.1| + |C.2 - B.2| + |A.1 - C.1| + |A.2 - C.2| + 1 := by positivity
      linarith
    have h3 : m ≤ cross2D A B p := min_le_left _ _
    nlinarith
  · rw [hlin]
    have h1 := (abs_le.mp (hbd (C.1 - B.1) (C.2 - B.2))).1
    have h2 : |C.1 - B.1| + |C.2 - B.2| ≤ M := by
      have : 0 ≤ |B.1 - A.1| + |B.2 - A.2| + |A.1 - C.1| + |A.2 - C.2| + 1 := by positivity
      linarith
    have h3 : m ≤ cross2D B C p := le_trans (min_le_right _ _) (min_le_left _ _)
    nlinarith
  · rw [hlin]
    have h1 := (abs_le.mp (hbd (A.1 - C.1) (A.2 - C.2))).1
    have h2 : |A.1 - C.1| + |A.2 - C.2| ≤ M := by
      have : 0 ≤ |B.1 - A.1| + |B.2 - A.2| + |C.1 - B.1| + |C.2 - B.2| + 1 := by positivity
      linarith
    have h3 : m ≤ cross2D C A p := le_trans (min_le_right _ _) (min_le_right _ _)
    nlinarith

/-- Positive-radius ball around a point outside `ClosedTri` stays outside. -/
theorem exists_radius_not_closedTri {A B C p : Point2D} (hp : p ∉ ClosedTri A B C) :
    ∃ r > 0, ∀ u : Point2D, |u.1| ≤ 1 → |u.2| ≤ 1 →
      ∀ ε : ℝ, 0 < ε → ε < r → (p.1 + ε * u.1, p.2 + ε * u.2) ∉ ClosedTri A B C := by
  have hneg : cross2D A B p < 0 ∨ cross2D B C p < 0 ∨ cross2D C A p < 0 := by
    by_contra hall; push Not at hall
    exact hp ⟨hall.1, hall.2.1, hall.2.2⟩
  have hlin : ∀ X Y : Point2D, ∀ u : Point2D, ∀ ε : ℝ,
      cross2D X Y (p.1 + ε * u.1, p.2 + ε * u.2) =
        cross2D X Y p + ε * ((Y.1 - X.1) * u.2 - (Y.2 - X.2) * u.1) := fun X Y u ε ↦ by
    simp only [cross2D_eq]; ring
  have hbd : ∀ a b : ℝ, ∀ u : Point2D, |u.1| ≤ 1 → |u.2| ≤ 1 →
      |a * u.2 - b * u.1| ≤ |a| + |b| := fun a b u hu1 hu2 ↦
    calc |a * u.2 - b * u.1| ≤ |a * u.2| + |b * u.1| := abs_sub _ _
      _ = |a| * |u.2| + |b| * |u.1| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * 1 + |b| * 1 := add_le_add (mul_le_mul_of_nonneg_left hu2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _))
      _ = |a| + |b| := by ring
  rcases hneg with h1 | h2 | h3
  · set M := |B.1 - A.1| + |B.2 - A.2| + 1
    have hM : 0 < M := by positivity
    refine ⟨(-cross2D A B p) / M, div_pos (by linarith) hM, fun u hu1 hu2 ε hε0 hεr hmem ↦ ?_⟩
    have hεM : ε * M < -cross2D A B p := (lt_div_iff₀ hM).mp hεr
    have hb := (abs_le.mp (hbd (B.1 - A.1) (B.2 - A.2) u hu1 hu2)).2
    have hpos := hmem.1; rw [hlin] at hpos; nlinarith
  · set M := |C.1 - B.1| + |C.2 - B.2| + 1
    have hM : 0 < M := by positivity
    refine ⟨(-cross2D B C p) / M, div_pos (by linarith) hM, fun u hu1 hu2 ε hε0 hεr hmem ↦ ?_⟩
    have hεM : ε * M < -cross2D B C p := (lt_div_iff₀ hM).mp hεr
    have hb := (abs_le.mp (hbd (C.1 - B.1) (C.2 - B.2) u hu1 hu2)).2
    have hpos := hmem.2.1; rw [hlin] at hpos; nlinarith
  · set M := |A.1 - C.1| + |A.2 - C.2| + 1
    have hM : 0 < M := by positivity
    refine ⟨(-cross2D C A p) / M, div_pos (by linarith) hM, fun u hu1 hu2 ε hε0 hεr hmem ↦ ?_⟩
    have hεM : ε * M < -cross2D C A p := (lt_div_iff₀ hM).mp hεr
    have hb := (abs_le.mp (hbd (A.1 - C.1) (A.2 - C.2) u hu1 hu2)).2
    have hpos := hmem.2.2; rw [hlin] at hpos; nlinarith

private theorem no_t_junction_corner {Q A B C P1 P2 : Point2D}
    (hΩc : 0 < cross2D Q P1 P2) (hD : 0 < cross2D A B C)
    (hmem : Q ∈ ClosedTri A B C)
    (hQ_ne : Q ≠ A ∧ Q ≠ B ∧ Q ≠ C)
    (hA : A ∈ ClosedTri Q P1 P2) (hB : B ∈ ClosedTri Q P1 P2) (hC : C ∈ ClosedTri Q P1 P2) :
    False := by
  have hLpos : ∀ X : Point2D, X ∈ ClosedTri Q P1 P2 → X ≠ Q →
      0 < cross2D Q P1 X + cross2D P2 Q X := by
    intro X hX hne
    by_contra hle; push Not at hle
    have h1 : cross2D Q P1 X = 0 := by linarith [hX.1, hX.2.2]
    have h2 : cross2D P2 Q X = 0 := by linarith [hX.1, hX.2.2]
    have hsum := cross2D_sum_eq Q P1 P2 X
    obtain ⟨hx, hy⟩ := barycentric_coords_eq Q P1 P2 X
    have hbc : cross2D P1 P2 X = cross2D Q P1 P2 := by linarith
    rw [h1, h2, hbc] at hx hy
    have hx' : X.1 = Q.1 := by nlinarith
    have hy' : X.2 = Q.2 := by nlinarith
    exact hne (Prod.ext hx' hy')
  obtain ⟨wA, wB, wC, hwA, hwB, hwC, hsum, hQx, hQy⟩ := closedTri_convex_comb hD hmem
  have hLA := hLpos A hA hQ_ne.1.symm
  have hLB := hLpos B hB hQ_ne.2.1.symm
  have hLC := hLpos C hC hQ_ne.2.2.symm
  have hid : ∀ X : Point2D, cross2D Q P1 X + cross2D P2 Q X =
      (P1.1 - P2.1) * (X.2 - Q.2) - (P1.2 - P2.2) * (X.1 - Q.1) := fun X ↦ by
    simp only [cross2D_eq]; ring
  have h1 : wA * (A.1 - Q.1) + wB * (B.1 - Q.1) + wC * (C.1 - Q.1) = 0 := by
    linear_combination -hQx - Q.1 * hsum
  have h2 : wA * (A.2 - Q.2) + wB * (B.2 - Q.2) + wC * (C.2 - Q.2) = 0 := by
    linear_combination -hQy - Q.2 * hsum
  have hlin : wA * (cross2D Q P1 A + cross2D P2 Q A) +
      wB * (cross2D Q P1 B + cross2D P2 Q B) +
      wC * (cross2D Q P1 C + cross2D P2 Q C) = 0 := by
    rw [hid A, hid B, hid C]
    linear_combination (P1.1 - P2.1) * h2 - (P1.2 - P2.2) * h1
  let m := min (cross2D Q P1 A + cross2D P2 Q A)
    (min (cross2D Q P1 B + cross2D P2 Q B) (cross2D Q P1 C + cross2D P2 Q C))
  have hm : 0 < m := lt_min hLA (lt_min hLB hLC)
  have h1m : m * wA ≤ wA * (cross2D Q P1 A + cross2D P2 Q A) := by
    nlinarith [min_le_left (cross2D Q P1 A + cross2D P2 Q A)
      (min (cross2D Q P1 B + cross2D P2 Q B) (cross2D Q P1 C + cross2D P2 Q C))]
  have h2m : m * wB ≤ wB * (cross2D Q P1 B + cross2D P2 Q B) := by
    have := le_trans (min_le_right (cross2D Q P1 A + cross2D P2 Q A) _)
      (min_le_left (cross2D Q P1 B + cross2D P2 Q B) (cross2D Q P1 C + cross2D P2 Q C))
    nlinarith
  have h3m : m * wC ≤ wC * (cross2D Q P1 C + cross2D P2 Q C) := by
    have := le_trans (min_le_right (cross2D Q P1 A + cross2D P2 Q A) _)
      (min_le_right (cross2D Q P1 B + cross2D P2 Q B) (cross2D Q P1 C + cross2D P2 Q C))
    nlinarith
  nlinarith

private theorem no_t_junction_ray_hit {Q R1 R2 U1 U2 U3 U4 : Point2D}
    (hrv_pos : 0 < cross2D Q R1 R2)
    (hc0 : cross2D U1 U2 Q = 0) (hc1 : 0 < cross2D U2 U3 Q) (hc2 : 0 < cross2D U3 U1 Q)
    (hpos_j : 0 < cross2D U2 U1 U4)
    (hQ_pos_j : 0 < cross2D U1 U4 Q ∧ 0 < cross2D U4 U2 Q) :
    ∃ p : Point2D, p ∈ OpenTri Q R1 R2 ∧ (p ∈ OpenTri U1 U2 U3 ∨ p ∈ OpenTri U2 U1 U4) := by
  have hray : ∀ α : ℝ, 0 < α → α < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 →
      let w : Point2D := ((1 - α) * R1.1 + α * R2.1, (1 - α) * R1.2 + α * R2.2)
      (Q.1 + ε * (w.1 - Q.1), Q.2 + ε * (w.2 - Q.2)) ∈ OpenTri Q R1 R2 := by
    intro α hα0 hα1 ε hε0 hε1
    refine ⟨?_, ?_, ?_⟩
    · have hid : cross2D Q R1
          (Q.1 + ε * ((1 - α) * R1.1 + α * R2.1 - Q.1),
           Q.2 + ε * ((1 - α) * R1.2 + α * R2.2 - Q.2)) =
          ε * α * cross2D Q R1 R2 := by simp only [cross2D_eq]; ring
      rw [hid]; positivity
    · have hid : cross2D R1 R2
          (Q.1 + ε * ((1 - α) * R1.1 + α * R2.1 - Q.1),
           Q.2 + ε * ((1 - α) * R1.2 + α * R2.2 - Q.2)) =
          (1 - ε) * cross2D Q R1 R2 := by simp only [cross2D_eq]; ring
      rw [hid]; exact mul_pos (by linarith) hrv_pos
    · have hid : cross2D R2 Q
          (Q.1 + ε * ((1 - α) * R1.1 + α * R2.1 - Q.1),
           Q.2 + ε * ((1 - α) * R1.2 + α * R2.2 - Q.2)) =
          ε * (1 - α) * cross2D Q R1 R2 := by simp only [cross2D_eq]; ring
      rw [hid]; exact mul_pos (mul_pos hε0 (by linarith)) hrv_pos
  have hpick_α : ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      cross2D U1 U2 ((1 - α) * R1.1 + α * R2.1, (1 - α) * R1.2 + α * R2.2) ≠ 0 := by
    by_cases h13 : cross2D U1 U2 ((2 / 3 : ℝ) * R1.1 + (1 / 3) * R2.1,
        (2 / 3) * R1.2 + (1 / 3) * R2.2) ≠ 0
    · exact ⟨1 / 3, by norm_num, by norm_num, by convert h13 using 2; norm_num⟩
    · push Not at h13
      refine ⟨2 / 3, by norm_num, by norm_num, fun h23 ↦ ?_⟩
      have hR1 : cross2D U1 U2 R1 = 0 := by
        have hid : cross2D U1 U2 R1 =
            2 * cross2D U1 U2 ((2 / 3 : ℝ) * R1.1 + (1 / 3) * R2.1,
              (2 / 3) * R1.2 + (1 / 3) * R2.2) -
            cross2D U1 U2 ((1 - (2 / 3 : ℝ)) * R1.1 + (2 / 3) * R2.1,
              (1 - (2 / 3 : ℝ)) * R1.2 + (2 / 3) * R2.2) := by simp only [cross2D_eq]; ring
        linarith
      have hR2 : cross2D U1 U2 R2 = 0 := by
        have hid : cross2D U1 U2 R2 =
            2 * cross2D U1 U2 ((1 - (2 / 3 : ℝ)) * R1.1 + (2 / 3) * R2.1,
              (1 - (2 / 3 : ℝ)) * R1.2 + (2 / 3) * R2.2) -
            cross2D U1 U2 ((2 / 3 : ℝ) * R1.1 + (1 / 3) * R2.1,
              (2 / 3) * R1.2 + (1 / 3) * R2.2) := by simp only [cross2D_eq]; ring
        linarith
      have hcol : ((U2.1 - U1.1) ^ 2 + (U2.2 - U1.2) ^ 2) * cross2D Q R1 R2 = 0 := by
        have h1 : (U2.1 - U1.1) * cross2D Q R1 R2 =
            (R2.1 - R1.1) * cross2D U1 U2 Q +
            (Q.1 - R2.1) * cross2D U1 U2 R1 + (R1.1 - Q.1) * cross2D U1 U2 R2 := by
          simp only [cross2D_eq]; ring
        have h2 : (U2.2 - U1.2) * cross2D Q R1 R2 =
            (R2.2 - R1.2) * cross2D U1 U2 Q +
            (Q.2 - R2.2) * cross2D U1 U2 R1 + (R1.2 - Q.2) * cross2D U1 U2 R2 := by
          simp only [cross2D_eq]; ring
        rw [hc0, hR1, hR2] at h1 h2
        linear_combination (U2.1 - U1.1) * h1 + (U2.2 - U1.2) * h2
      have hu12_ne : 0 < (U2.1 - U1.1) ^ 2 + (U2.2 - U1.2) ^ 2 := by
        by_contra hle
        have hx : U2.1 = U1.1 := by nlinarith [sq_nonneg (U2.1 - U1.1), sq_nonneg (U2.2 - U1.2)]
        have hy : U2.2 = U1.2 := by nlinarith [sq_nonneg (U2.1 - U1.1), sq_nonneg (U2.2 - U1.2)]
        have heq : U2 = U1 := Prod.ext hx hy
        rw [heq] at hpos_j; simp only [cross2D_eq] at hpos_j; linarith
      nlinarith
  obtain ⟨α, hα0, hα1, hcw_ne⟩ := hpick_α
  set w : Point2D := ((1 - α) * R1.1 + α * R2.1, (1 - α) * R1.2 + α * R2.2)
  have hlin_pt : ∀ X Y : Point2D, ∀ ε : ℝ,
      cross2D X Y (Q.1 + ε * (w.1 - Q.1), Q.2 + ε * (w.2 - Q.2)) =
        (1 - ε) * cross2D X Y Q + ε * cross2D X Y w := fun X Y ε ↦ by simp only [cross2D_eq]; ring
  rcases lt_or_gt_of_ne hcw_ne with hneg | hpos
  · have hQ1 : 0 < cross2D U1 U4 Q := hQ_pos_j.1
    have hQ2 : 0 < cross2D U4 U2 Q := hQ_pos_j.2
    set M := |cross2D U1 U4 w| + |cross2D U4 U2 w| +
      cross2D U1 U4 Q + cross2D U4 U2 Q + 1
    have hM : 0 < M := by positivity
    set m := min (cross2D U1 U4 Q) (cross2D U4 U2 Q)
    have hm : 0 < m := lt_min hQ1 hQ2
    set ε := min (1 / 2 : ℝ) (m / (2 * M))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hm (by positivity))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_le : ε * M ≤ m / 2 := by
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (m / (2 * M))) hM.le
      have heq : m / (2 * M) * M = m / 2 := by field_simp [hM.ne']
      linarith
    refine ⟨_, hray α hα0 hα1 ε hε0 hε1, Or.inr ⟨?_, ?_, ?_⟩⟩
    · have hcq : cross2D U2 U1 Q = 0 := by simp only [cross2D_eq] at hc0 ⊢; linarith
      have hcw : cross2D U2 U1 w = -cross2D U1 U2 w := by simp only [cross2D_eq]; ring
      rw [hlin_pt, hcq, hcw]; nlinarith
    · rw [hlin_pt]
      have h1' : -|cross2D U1 U4 w| ≤ cross2D U1 U4 w := neg_abs_le _
      have h2' : m ≤ cross2D U1 U4 Q := min_le_left _ _
      have h3' : |cross2D U1 U4 w| + cross2D U1 U4 Q ≤ M := by
        have : 0 ≤ |cross2D U4 U2 w| + cross2D U4 U2 Q + 1 := by positivity
        linarith
      nlinarith
    · rw [hlin_pt]
      have h1' : -|cross2D U4 U2 w| ≤ cross2D U4 U2 w := neg_abs_le _
      have h2' : m ≤ cross2D U4 U2 Q := min_le_right _ _
      have h3' : |cross2D U4 U2 w| + cross2D U4 U2 Q ≤ M := by
        have : 0 ≤ |cross2D U1 U4 w| + cross2D U1 U4 Q + 1 := by positivity
        linarith
      nlinarith
  · set M := |cross2D U2 U3 w| + |cross2D U3 U1 w| +
      cross2D U2 U3 Q + cross2D U3 U1 Q + 1
    have hM : 0 < M := by positivity
    set m := min (cross2D U2 U3 Q) (cross2D U3 U1 Q)
    have hm : 0 < m := lt_min hc1 hc2
    set ε := min (1 / 2 : ℝ) (m / (2 * M))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hm (by positivity))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_le : ε * M ≤ m / 2 := by
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (m / (2 * M))) hM.le
      have heq : m / (2 * M) * M = m / 2 := by field_simp [hM.ne']
      linarith
    refine ⟨_, hray α hα0 hα1 ε hε0 hε1, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rw [hlin_pt, hc0, mul_zero, zero_add]; exact mul_pos hε0 hpos
    · rw [hlin_pt]
      have h1' : -|cross2D U2 U3 w| ≤ cross2D U2 U3 w := neg_abs_le _
      have h2' : m ≤ cross2D U2 U3 Q := min_le_left _ _
      have h3' : |cross2D U2 U3 w| + cross2D U2 U3 Q ≤ M := by
        have : 0 ≤ |cross2D U3 U1 w| + cross2D U3 U1 Q + 1 := by positivity
        linarith
      nlinarith
    · rw [hlin_pt]
      have h1' : -|cross2D U3 U1 w| ≤ cross2D U3 U1 w := neg_abs_le _
      have h2' : m ≤ cross2D U3 U1 Q := min_le_right _ _
      have h3' : |cross2D U3 U1 w| + cross2D U3 U1 Q ≤ M := by
        have : 0 ≤ |cross2D U2 U3 w| + cross2D U2 U3 Q + 1 := by positivity
        linarith
      nlinarith

/-- No active vertex lies in `ClosedTri` of a non-incident triangle in an `EdgeBalanced`,
`OpenTri`-disjoint triangulation. -/
theorem no_t_junction {P : PlanarTri}
    (hΩ : (0 : ℝ) < cross2D P.verts[0]! P.verts[1]! P.verts[2]!)
    (hinj : ∀ u ∈ P.active, ∀ v ∈ P.active, P.verts[u]! = P.verts[v]! → u = v)
    (hint : ∀ v ∈ P.active, v ≠ 0 → v ≠ 1 → v ≠ 2 →
      P.verts[v]! ∈ OpenTri P.verts[0]! P.verts[1]! P.verts[2]!)
    (hused : ∀ v ∈ P.active, ∃ i < P.tris.size, triHasVert v P.tris[i]!)
    (htris : ∀ i < P.tris.size,
      let t := P.tris[i]!
      t.1 ∈ P.active ∧ t.2.1 ∈ P.active ∧ t.2.2 ∈ P.active ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      0 < cross2D P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]!)
    (hdisj : ∀ i j, i < P.tris.size → j < P.tris.size → i ≠ j →
      OpenTri P.verts[P.tris[i]!.1]! P.verts[P.tris[i]!.2.1]! P.verts[P.tris[i]!.2.2]! ∩
      OpenTri P.verts[P.tris[j]!.1]! P.verts[P.tris[j]!.2.1]! P.verts[P.tris[j]!.2.2]! = ∅)
    (hbal : EdgeBalanced [0, 1, 2] P.tris.toList)
    {v : ℕ} (hv : v ∈ P.active) {i : ℕ} (hi : i < P.tris.size) (hnot : ¬triHasVert v P.tris[i]!) :
    P.verts[v]! ∉ ClosedTri P.verts[P.tris[i]!.1]! P.verts[P.tris[i]!.2.1]!
      P.verts[P.tris[i]!.2.2]! := by
  intro hmem
  have hti := htris i hi
  set t := P.tris[i]!
  set A := P.verts[t.1]!; set B := P.verts[t.2.1]!; set C := P.verts[t.2.2]!
  set Q := P.verts[v]!
  have hQ_ne : Q ≠ A ∧ Q ≠ B ∧ Q ≠ C := by
    refine ⟨fun h ↦ hnot (Or.inl (hinj _ hti.1 _ hv h.symm)),
      fun h ↦ hnot (Or.inr (Or.inl (hinj _ hti.2.1 _ hv h.symm))),
      fun h ↦ hnot (Or.inr (Or.inr (hinj _ hti.2.2.1 _ hv h.symm)))⟩
  have hvert_in_Ω : ∀ u ∈ P.active,
      P.verts[u]! ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]! := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0
      exact ⟨by simp only [cross2D_eq]; linarith, by rw [← cross2D_cyc]; exact hΩ.le,
        by simp only [cross2D_eq]; linarith⟩
    by_cases h1 : u = 1
    · subst h1
      exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
        by rw [cross2D_cyc]; exact hΩ.le⟩
    by_cases h2 : u = 2
    · subst h2
      exact ⟨hΩ.le, by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith⟩
    exact openTri_subset_closedTri _ _ _ (hint u hu h0 h1 h2)
  by_cases hv0 : v = 0
  · subst hv0
    have hQ0 : Q = P.verts[0]! := rfl
    rw [hQ0] at hmem hQ_ne
    exact no_t_junction_corner hΩ hti.2.2.2.2.2.2 hmem hQ_ne
      (hvert_in_Ω _ hti.1) (hvert_in_Ω _ hti.2.1) (hvert_in_Ω _ hti.2.2.1)
  by_cases hv1 : v = 1
  · subst hv1
    have hQ1 : Q = P.verts[1]! := rfl
    rw [hQ1] at hmem hQ_ne
    have hrot : ∀ u ∈ P.active, P.verts[u]! ∈ ClosedTri P.verts[1]! P.verts[2]! P.verts[0]! :=
      fun u hu ↦ by have h := hvert_in_Ω u hu; exact ⟨h.2.1, h.2.2, h.1⟩
    exact no_t_junction_corner (by rw [← cross2D_cyc]; exact hΩ) hti.2.2.2.2.2.2 hmem hQ_ne
      (hrot _ hti.1) (hrot _ hti.2.1) (hrot _ hti.2.2.1)
  by_cases hv2 : v = 2
  · subst hv2
    have hQ2 : Q = P.verts[2]! := rfl
    rw [hQ2] at hmem hQ_ne
    have hrot : ∀ u ∈ P.active, P.verts[u]! ∈ ClosedTri P.verts[2]! P.verts[0]! P.verts[1]! :=
      fun u hu ↦ by have h := hvert_in_Ω u hu; exact ⟨h.2.2, h.1, h.2.1⟩
    exact no_t_junction_corner (by rw [cross2D_cyc]; exact hΩ) hti.2.2.2.2.2.2 hmem hQ_ne
      (hrot _ hti.1) (hrot _ hti.2.1) (hrot _ hti.2.2.1)
  obtain ⟨iv, hiv, hviv⟩ := hused v hv
  have htiv := htris iv hiv
  have hrot_g := rotTriTo_geom P.verts v P.tris[iv]!
  have hrot_1 := rotTriTo_fst hviv
  set rv := rotTriTo v P.tris[iv]!
  have hrv_pos : 0 < cross2D Q P.verts[rv.2.1]! P.verts[rv.2.2]! := by
    have := hrot_g.1; rw [hrot_1] at this; rw [this]; exact htiv.2.2.2.2.2.2
  have hne_iv : iv ≠ i := fun h ↦ by rw [h] at hviv; exact hnot hviv
  by_cases hop : Q ∈ OpenTri A B C
  · obtain ⟨r, hr, hball⟩ := exists_radius_openTri hop
    set w : Point2D := ((1 / 2 : ℝ) * P.verts[rv.2.1]!.1 + (1 / 2) * P.verts[rv.2.2]!.1,
      (1 / 2) * P.verts[rv.2.1]!.2 + (1 / 2) * P.verts[rv.2.2]!.2)
    set M := |w.1 - Q.1| + |w.2 - Q.2| + 1
    have hM : 0 < M := by positivity
    set ε := min (1 / 2 : ℝ) (r / (2 * M))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hr (by positivity))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1 : (Q.1 + ε * (w.1 - Q.1), Q.2 + ε * (w.2 - Q.2)) ∈
        OpenTri P.verts[P.tris[iv]!.1]! P.verts[P.tris[iv]!.2.1]! P.verts[P.tris[iv]!.2.2]! := by
      rw [← hrot_g.2.2, hrot_1]
      refine ⟨?_, ?_, ?_⟩
      · have hid : cross2D Q P.verts[rv.2.1]!
            (Q.1 + ε * (w.1 - Q.1), Q.2 + ε * (w.2 - Q.2)) =
            ε * (1 / 2) * cross2D Q P.verts[rv.2.1]! P.verts[rv.2.2]! := by
          simp only [cross2D_eq, w]; ring
        rw [hid]; positivity
      · have hid : cross2D P.verts[rv.2.1]! P.verts[rv.2.2]!
            (Q.1 + ε * (w.1 - Q.1), Q.2 + ε * (w.2 - Q.2)) =
            (1 - ε) * cross2D Q P.verts[rv.2.1]! P.verts[rv.2.2]! := by
          simp only [cross2D_eq, w]; ring
        rw [hid]; exact mul_pos (by linarith) hrv_pos
      · have hid : cross2D P.verts[rv.2.2]! Q
            (Q.1 + ε * (w.1 - Q.1), Q.2 + ε * (w.2 - Q.2)) =
            ε * (1 / 2) * cross2D Q P.verts[rv.2.1]! P.verts[rv.2.2]! := by
          simp only [cross2D_eq, w]; ring
        rw [hid]; positivity
    have h2 : (Q.1 + ε * (w.1 - Q.1), Q.2 + ε * (w.2 - Q.2)) ∈ OpenTri A B C := by
      have hscale : (Q.1 + ε * (w.1 - Q.1), Q.2 + ε * (w.2 - Q.2)) =
          (Q.1 + (ε * M) * ((w.1 - Q.1) / M), Q.2 + (ε * M) * ((w.2 - Q.2) / M)) := by
        ext <;> field_simp [hM.ne']
      rw [hscale]
      refine hball ((w.1 - Q.1) / M, (w.2 - Q.2) / M) ?_ ?_ (ε * M) (mul_pos hε0 hM) ?_
      · rw [abs_div, abs_of_pos hM, div_le_one hM]; have := abs_nonneg (w.2 - Q.2); linarith
      · rw [abs_div, abs_of_pos hM, div_le_one hM]; have := abs_nonneg (w.1 - Q.1); linarith
      · have hle : ε ≤ r / (2 * M) := min_le_right _ _
        have hlt : ε * M ≤ r / 2 := by
          have := mul_le_mul_of_nonneg_right hle hM.le
          have heq : r / (2 * M) * M = r / 2 := by field_simp [hM.ne']
          linarith
        linarith
    have hne_em : (OpenTri P.verts[P.tris[iv]!.1]! P.verts[P.tris[iv]!.2.1]!
        P.verts[P.tris[iv]!.2.2]! ∩ OpenTri A B C).Nonempty := ⟨_, h1, h2⟩
    rw [hdisj iv i hiv hi hne_iv] at hne_em
    exact Set.not_nonempty_empty hne_em
  have hedge : ∃ u1 u2 u3 : ℕ,
      (u1, u2) ∈ trisDirectedEdges [t] ∧
      OpenTri P.verts[u1]! P.verts[u2]! P.verts[u3]! = OpenTri A B C ∧
      cross2D P.verts[u1]! P.verts[u2]! Q = 0 ∧
      0 < cross2D P.verts[u2]! P.verts[u3]! Q ∧
      0 < cross2D P.verts[u3]! P.verts[u1]! Q := by
    have hzero : cross2D A B Q = 0 ∨ cross2D B C Q = 0 ∨ cross2D C A Q = 0 := by
      rcases eq_or_lt_of_le hmem.1 with h | h
      · exact Or.inl h.symm
      rcases eq_or_lt_of_le hmem.2.1 with h2 | h2
      · exact Or.inr (Or.inl h2.symm)
      rcases eq_or_lt_of_le hmem.2.2 with h3 | h3
      · exact Or.inr (Or.inr h3.symm)
      exact (hop ⟨h, h2, h3⟩).elim
    have hne_pair : ∀ X Y Z : Point2D, 0 < cross2D X Y Z →
        cross2D X Y Q = 0 → cross2D Y Z Q = 0 → Q = Y := fun X Y Z hD h1 h2 ↦ by
      have hsum := cross2D_sum_eq X Y Z Q
      obtain ⟨hx, hy⟩ := barycentric_coords_eq X Y Z Q
      rw [h1, h2] at hsum hx hy
      have hzx : cross2D Z X Q = cross2D X Y Z := by linarith
      rw [hzx] at hx hy
      exact Prod.ext (by nlinarith) (by nlinarith)
    rcases hzero with h1 | h2 | h3
    · refine ⟨t.1, t.2.1, t.2.2, by simp [trisDirectedEdges_eq], rfl, h1, ?_, ?_⟩
      · exact lt_of_le_of_ne hmem.2.1 (fun h ↦ hQ_ne.2.1 (hne_pair A B C hti.2.2.2.2.2.2 h1 h.symm))
      · exact lt_of_le_of_ne hmem.2.2 (fun h ↦ hQ_ne.1 (hne_pair C A B
          (by rw [cross2D_cyc]; exact hti.2.2.2.2.2.2) h.symm h1))
    · refine ⟨t.2.1, t.2.2, t.1, by simp [trisDirectedEdges_eq],
        by ext q; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto, h2, ?_, ?_⟩
      · exact lt_of_le_of_ne hmem.2.2 (fun h ↦ hQ_ne.2.2 (hne_pair B C A
          (by rw [← cross2D_cyc]; exact hti.2.2.2.2.2.2) h2 h.symm))
      · exact lt_of_le_of_ne hmem.1 (fun h ↦ hQ_ne.2.1 (hne_pair A B C
          hti.2.2.2.2.2.2 h.symm h2))
    · refine ⟨t.2.2, t.1, t.2.1, by simp [trisDirectedEdges_eq],
        by ext q; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto, h3, ?_, ?_⟩
      · exact lt_of_le_of_ne hmem.1 (fun h ↦ hQ_ne.1 (hne_pair C A B
          (by rw [cross2D_cyc]; exact hti.2.2.2.2.2.2) h3 h.symm))
      · exact lt_of_le_of_ne hmem.2.1 (fun h ↦ hQ_ne.2.2 (hne_pair B C A
          (by rw [← cross2D_cyc]; exact hti.2.2.2.2.2.2) h.symm h3))
  obtain ⟨u1, u2, u3, hu_in, hopen_i, hc0, hc1, hc2⟩ := hedge
  have hnot_ring : (u1, u2) ∉ ringDirectedEdges [0, 1, 2] := by
    intro hm
    have hQΩ := hint v hv hv0 hv1 hv2
    have hr : ringDirectedEdges [0, 1, 2] = [(0, 1), (1, 2), (2, 0)] := by decide
    rw [hr] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [hQΩ.1]
    · linarith [hQΩ.2.1]
    · linarith [hQΩ.2.2]
  have hrev_mem : (u2, u1) ∈ trisDirectedEdges P.tris.toList := by
    have hcnt_pos : 0 < (trisDirectedEdges P.tris.toList).count (u1, u2) := by
      refine List.count_pos_iff.mpr ?_
      have hi_mem : t ∈ P.tris.toList := by
        dsimp only [t]; rw [getElem!_pos P.tris i hi]; exact Array.getElem_mem_toList hi
      simp only [trisDirectedEdges_eq, List.mem_flatMap] at hu_in ⊢
      obtain ⟨_, h1, h2⟩ := hu_in
      simp only [List.mem_singleton] at h1; subst h1
      exact ⟨t, hi_mem, h2⟩
    have hring_zero : (ringDirectedEdges [0, 1, 2]).count (u1, u2) = 0 :=
      List.count_eq_zero.mpr hnot_ring
    have hbal_uv := hbal u1 u2
    rw [hring_zero] at hbal_uv
    have hpos2 : 0 < (trisDirectedEdges P.tris.toList).count (u2, u1) := by omega
    exact List.count_pos_iff.mp hpos2
  simp only [trisDirectedEdges_eq, List.mem_flatMap] at hrev_mem
  obtain ⟨tj, htj_mem, htj_ed⟩ := hrev_mem
  obtain ⟨j, hj', htj_eq⟩ := List.mem_iff_getElem.mp htj_mem
  have hj : j < P.tris.size := by simpa using hj'
  have hgj : P.tris[j]! = tj := by rw [getElem!_pos P.tris j hj]; exact htj_eq
  have htj := htris j hj
  have hpj : 0 < cross2D P.verts[tj.1]! P.verts[tj.2.1]! P.verts[tj.2.2]! := by
    rw [← hgj]; exact htj.2.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htj_ed
  have hne_jv : iv ≠ j := by
    intro h; subst h
    have hcu21 : cross2D P.verts[u2]! P.verts[u1]! Q = 0 := by rw [cross2D_swap12]; linarith
    have hv_ne1 : v ≠ u1 := fun hv' ↦ by
      have : Q = P.verts[u1]! := congrArg (fun x ↦ P.verts[x]!) hv'
      rw [this] at hc2; simp only [cross2D_eq] at hc2; linarith
    have hv_ne2 : v ≠ u2 := fun hv' ↦ by
      have : Q = P.verts[u2]! := congrArg (fun x ↦ P.verts[x]!) hv'
      rw [this] at hc1; simp only [cross2D_eq] at hc1; linarith
    rw [hgj] at hviv
    rcases htj_ed with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hviv with hv' | hv' | hv'
      · exact hv_ne2 (hv'.symm.trans h1.symm)
      · exact hv_ne1 (hv'.symm.trans h2.symm)
      · have hpos : 0 < cross2D P.verts[u2]! P.verts[u1]! Q := by
          dsimp only [Q]; rw [h1, h2, ← hv']; exact hpj
        linarith
    · rcases hviv with hv' | hv' | hv'
      · have hpos : 0 < cross2D P.verts[u2]! P.verts[u1]! Q := by
          dsimp only [Q]; rw [h1, h2, ← hv', ← cross2D_cyc]; exact hpj
        linarith
      · exact hv_ne2 (hv'.symm.trans h1.symm)
      · exact hv_ne1 (hv'.symm.trans h2.symm)
    · rcases hviv with hv' | hv' | hv'
      · exact hv_ne1 (hv'.symm.trans h2.symm)
      · have hpos : 0 < cross2D P.verts[u2]! P.verts[u1]! Q := by
          dsimp only [Q]; rw [h1, h2, ← hv', cross2D_cyc]; exact hpj
        linarith
      · exact hv_ne2 (hv'.symm.trans h1.symm)
  have hex_j : ∃ u4 : ℕ,
      OpenTri P.verts[u2]! P.verts[u1]! P.verts[u4]! =
        OpenTri P.verts[P.tris[j]!.1]! P.verts[P.tris[j]!.2.1]! P.verts[P.tris[j]!.2.2]! ∧
      0 < cross2D P.verts[u2]! P.verts[u1]! P.verts[u4]! := by
    rw [hgj]
    rcases htj_ed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨tj.2.2, rfl, hpj⟩
    · exact ⟨tj.1, by ext q; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto,
        by rw [← cross2D_cyc]; exact hpj⟩
    · exact ⟨tj.2.1, by ext q; simp only [openTri_eq, Set.mem_ofPred_eq]; tauto,
        by rw [cross2D_cyc]; exact hpj⟩
  obtain ⟨u4, hopen_j, hpos_j⟩ := hex_j
  have hQ_pos_j : 0 < cross2D P.verts[u1]! P.verts[u4]! Q ∧
      0 < cross2D P.verts[u4]! P.verts[u2]! Q := by
    have hD_i : 0 < cross2D P.verts[u1]! P.verts[u2]! P.verts[u3]! := by
      have h1 := cross2D_sum_eq P.verts[u1]! P.verts[u2]! P.verts[u3]! Q; linarith
    set t_par :=
      cross2D P.verts[u3]! P.verts[u1]! Q / cross2D P.verts[u1]! P.verts[u2]! P.verts[u3]!
    have ht0 : 0 < t_par := div_pos hc2 hD_i
    have ht1 : t_par < 1 := by
      rw [div_lt_one hD_i]
      have := cross2D_sum_eq P.verts[u1]! P.verts[u2]! P.verts[u3]! Q; linarith
    have h1mt : 1 - t_par =
        cross2D P.verts[u2]! P.verts[u3]! Q / cross2D P.verts[u1]! P.verts[u2]! P.verts[u3]! := by
      have := cross2D_sum_eq P.verts[u1]! P.verts[u2]! P.verts[u3]! Q
      dsimp only [t_par]; field_simp [hD_i.ne']; linarith
    obtain ⟨hx, hy⟩ := barycentric_coords_eq P.verts[u1]! P.verts[u2]! P.verts[u3]! Q
    rw [hc0, zero_mul, add_zero] at hx hy
    have hQx : Q.1 = (1 - t_par) * P.verts[u1]!.1 + t_par * P.verts[u2]!.1 := by
      rw [h1mt]; dsimp only [t_par]; field_simp [hD_i.ne']; linarith
    have hQy : Q.2 = (1 - t_par) * P.verts[u1]!.2 + t_par * P.verts[u2]!.2 := by
      rw [h1mt]; dsimp only [t_par]; field_simp [hD_i.ne']; linarith
    constructor
    · have hid : cross2D P.verts[u1]! P.verts[u4]! Q =
          t_par * cross2D P.verts[u2]! P.verts[u1]! P.verts[u4]! := by
        simp only [cross2D_eq, hQx, hQy]; ring
      rw [hid]; exact mul_pos ht0 hpos_j
    · have hid : cross2D P.verts[u4]! P.verts[u2]! Q =
          (1 - t_par) * cross2D P.verts[u2]! P.verts[u1]! P.verts[u4]! := by
        simp only [cross2D_eq, hQx, hQy]; ring
      rw [hid]; exact mul_pos (by linarith) hpos_j
  obtain ⟨p, hp_iv, hp_ij⟩ := no_t_junction_ray_hit hrv_pos hc0 hc1 hc2 hpos_j hQ_pos_j
  have hp_iv' : p ∈ OpenTri P.verts[P.tris[iv]!.1]! P.verts[P.tris[iv]!.2.1]!
      P.verts[P.tris[iv]!.2.2]! := by
    rw [← hrot_g.2.2, hrot_1]; exact hp_iv
  rcases hp_ij with hp_i | hp_j
  · rw [hopen_i] at hp_i
    have hne_em : (OpenTri P.verts[P.tris[iv]!.1]! P.verts[P.tris[iv]!.2.1]!
        P.verts[P.tris[iv]!.2.2]! ∩ OpenTri A B C).Nonempty := ⟨p, hp_iv', hp_i⟩
    rw [hdisj iv i hiv hi hne_iv] at hne_em
    exact Set.not_nonempty_empty hne_em
  · rw [hopen_j] at hp_j
    have hne_em : (OpenTri P.verts[P.tris[iv]!.1]! P.verts[P.tris[iv]!.2.1]!
        P.verts[P.tris[iv]!.2.2]! ∩
        OpenTri P.verts[P.tris[j]!.1]! P.verts[P.tris[j]!.2.1]!
        P.verts[P.tris[j]!.2.2]!).Nonempty := ⟨p, hp_iv', hp_j⟩
    rw [hdisj iv j hiv hj hne_jv] at hne_em
    exact Set.not_nonempty_empty hne_em

/-- Open-interior interval partition theorem on `(0, W)`. -/
theorem interval_partition_sum_open {W : ℝ} (hW : 0 < W) (L : List (ℝ × ℝ))
    (hvalid : ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ W)
    (hdisj : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
      ∀ x : ℝ, ¬(L[i].1 < x ∧ x < L[i].2 ∧ L[j].1 < x ∧ x < L[j].2))
    (hcov : ∀ x : ℝ, 0 < x → x < W → ∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2) :
    (L.map fun p ↦ p.2 - p.1).sum = W := by
  refine interval_partition_sum hW L hvalid hdisj (fun x h0 hW' ↦ ?_)
  by_cases hx0 : x = 0
  · subst hx0
    -- Take `min` of all positive `p.1` or `W`, pick midpoint: some interval must have `p.1 = 0`!
    by_contra hno
    have hpos : ∀ p ∈ L, 0 < p.1 := fun p hp ↦
      lt_of_le_of_ne (hvalid p hp).1 (fun h0' ↦
        hno ⟨p, hp, h0'.ge, by have := (hvalid p hp).2.1; linarith⟩)
    have hex_m : ∃ m > 0, m < W ∧ ∀ p ∈ L, m < p.1 := by
      have hmin : ∀ M : List (ℝ × ℝ), (∀ p ∈ M, 0 < p.1) →
          ∃ m > 0, m < W ∧ ∀ p ∈ M, m < p.1 := by
        intro M; induction M with
        | nil => intro _; exact ⟨W / 2, by linarith, by linarith, fun _ h ↦ by simp at h⟩
        | cons hd tl ih =>
          intro hM
          obtain ⟨m, hm0, hmW, hmtl⟩ := ih (fun p hp ↦ hM p (List.mem_cons_of_mem _ hp))
          have hhd := hM hd List.mem_cons_self
          exact ⟨min m (hd.1 / 2), lt_min hm0 (by linarith), lt_of_le_of_lt (min_le_left _ _) hmW,
            fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
              · exact lt_of_le_of_lt (min_le_left _ _) (hmtl p hp')⟩
      exact hmin L hpos
    obtain ⟨m, hm0, hmW, hmlt⟩ := hex_m
    obtain ⟨p, hp, hp1, _⟩ := hcov m hm0 hmW
    linarith [hmlt p hp]
  · by_cases hxW : x = W
    · rw [hxW]
      by_contra hno
      have hlt : ∀ p ∈ L, p.2 < W := fun p hp ↦
        lt_of_le_of_ne (hvalid p hp).2.2 (fun hW'' ↦
          hno ⟨p, hp, by have := (hvalid p hp).2.1; linarith, hW''.ge⟩)
      have hex_m : ∃ m < W, 0 < m ∧ ∀ p ∈ L, p.2 < m := by
        have hmax : ∀ M : List (ℝ × ℝ), (∀ p ∈ M, p.2 < W) →
            ∃ m < W, 0 < m ∧ ∀ p ∈ M, p.2 < m := by
          intro M; induction M with
          | nil => intro _; exact ⟨W / 2, by linarith, by linarith, fun _ h ↦ by simp at h⟩
          | cons hd tl ih =>
            intro hM
            obtain ⟨m, hmW, hm0, hmtl⟩ := ih (fun p hp ↦ hM p (List.mem_cons_of_mem _ hp))
            have hhd := hM hd List.mem_cons_self
            exact ⟨max m ((hd.2 + W) / 2), max_lt hmW (by linarith),
              lt_of_lt_of_le hm0 (le_max_left _ _), fun p hp ↦ by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
                · exact lt_of_lt_of_le (hmtl p hp') (le_max_left _ _)⟩
        exact hmax L hlt
      obtain ⟨m, hmW, hm0, hmgt⟩ := hex_m
      obtain ⟨p, hp, _, hp2⟩ := hcov m hm0 hmW
      linarith [hmgt p hp]
    · exact hcov x (lt_of_le_of_ne h0 (Ne.symm hx0)) (lt_of_le_of_ne hW' hxW)

/-- Strict-interior angular sector characterization around vertex `O` of a CCW triangle. -/
theorem sector_trig_strict {O A B : Point2D} (h : 0 < cross2D O A B) :
    let αA := arg0 (toC A - toC O)
    let α := ccwAngle O A B
    ∃ r > 0, ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ∀ ε : ℝ, 0 < ε → ε < r →
      let p : Point2D := (O.1 + ε * Real.cos θ, O.2 + ε * Real.sin θ)
      (((αA < θ ∧ θ < min (2 * Real.pi) (αA + α)) ∨
        (2 * Real.pi < αA + α ∧ 0 < θ ∧ θ < αA + α - 2 * Real.pi)) → p ∈ OpenTri O A B) ∧
      (p ∈ ClosedTri O A B →
        (αA ≤ θ ∧ θ ≤ min (2 * Real.pi) (αA + α)) ∨
        (2 * Real.pi < αA + α ∧ 0 ≤ θ ∧ θ ≤ αA + α - 2 * Real.pi)) := by
  set αA := arg0 (toC A - toC O)
  set α := ccwAngle O A B
  have hαA := arg0_bounds (toC A - toC O)
  have hαA0 : 0 ≤ αA := hαA.1
  have hαA2 : αA < 2 * Real.pi := hαA.2
  have hα := ccwAngle_bounds h
  have hα0 : 0 < α := hα.1
  have hαpi : α < Real.pi := hα.2
  have hne := toC_sub_ne_zero h
  have hnA : 0 < ‖toC A - toC O‖ := norm_pos_iff.mpr hne.1
  have hnB : 0 < ‖toC B - toC O‖ := norm_pos_iff.mpr hne.2
  have hpA := toC_polar (toC A - toC O)
  have hpB := toC_polar_rot h
  have hcA : ∀ θ ε : ℝ, cross2D O A (O.1 + ε * Real.cos θ, O.2 + ε * Real.sin θ) =
      ε * ‖toC A - toC O‖ * Real.sin (θ - αA) := fun θ ε ↦ by
    have h1 : A.1 - O.1 = ‖toC A - toC O‖ * Real.cos αA := hpA.1
    have h2 : A.2 - O.2 = ‖toC A - toC O‖ * Real.sin αA := hpA.2
    rw [Real.sin_sub]
    simp only [cross2D_eq]; linear_combination ε * Real.sin θ * h1 - ε * Real.cos θ * h2
  have hcB : ∀ θ ε : ℝ, cross2D B O (O.1 + ε * Real.cos θ, O.2 + ε * Real.sin θ) =
      ε * ‖toC B - toC O‖ * Real.sin (αA + α - θ) := fun θ ε ↦ by
    rw [Real.sin_sub]
    simp only [cross2D_eq]; linear_combination ε * Real.cos θ * hpB.2 - ε * Real.sin θ * hpB.1
  set M := |B.1 - A.1| + |B.2 - A.2| + 1
  have hM : 0 < M := by positivity
  refine ⟨cross2D O A B / M, div_pos h hM, fun θ hθ0 hθ2 ε hε0 hεr ↦ ?_⟩
  have hAB : 0 < cross2D A B (O.1 + ε * Real.cos θ, O.2 + ε * Real.sin θ) := by
    have hid : cross2D A B (O.1 + ε * Real.cos θ, O.2 + ε * Real.sin θ) =
        cross2D O A B + ε * ((B.1 - A.1) * Real.sin θ - (B.2 - A.2) * Real.cos θ) := by
      simp only [cross2D_eq]; ring
    have hbd : |(B.1 - A.1) * Real.sin θ - (B.2 - A.2) * Real.cos θ| ≤ M := by
      calc |(B.1 - A.1) * Real.sin θ - (B.2 - A.2) * Real.cos θ|
          ≤ |(B.1 - A.1) * Real.sin θ| + |(B.2 - A.2) * Real.cos θ| := abs_sub _ _
        _ = |B.1 - A.1| * |Real.sin θ| + |B.2 - A.2| * |Real.cos θ| := by rw [abs_mul, abs_mul]
        _ ≤ |B.1 - A.1| * 1 + |B.2 - A.2| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
        _ ≤ M := by linarith
    have hεM : ε * M < cross2D O A B := (lt_div_iff₀ hM).mp hεr
    rw [hid]; nlinarith [(abs_le.mp hbd).1]
  have hpi := Real.pi_pos
  constructor
  · rintro (⟨h1, h2⟩ | ⟨hwrap, h1, h2⟩)
    · have h2' : θ < αA + α := lt_of_lt_of_le h2 (min_le_right _ _)
      refine ⟨?_, hAB, ?_⟩
      · rw [hcA]; exact mul_pos (mul_pos hε0 hnA)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      · rw [hcB]; exact mul_pos (mul_pos hε0 hnB)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · refine ⟨?_, hAB, ?_⟩
      · rw [hcA, ← Real.sin_add_two_pi (θ - αA)]
        exact mul_pos (mul_pos hε0 hnA)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      · rw [hcB, ← Real.sin_sub_two_pi (αA + α - θ)]
        exact mul_pos (mul_pos hε0 hnB)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · intro hcl
    have hsA : 0 ≤ Real.sin (θ - αA) := by
      have h1 := hcl.1; rw [hcA] at h1
      exact nonneg_of_mul_nonneg_right h1 (mul_pos hε0 hnA)
    have hsB : 0 ≤ Real.sin (αA + α - θ) := by
      have h1 := hcl.2.2; rw [hcB] at h1
      exact nonneg_of_mul_nonneg_right h1 (mul_pos hε0 hnB)
    by_cases hge : αA ≤ θ
    · left
      refine ⟨hge, le_min hθ2.le ?_⟩
      by_contra hgt; push Not at hgt
      by_cases hlt : θ < αA + Real.pi
      · have hsn : Real.sin (αA + α - θ) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        linarith
      · push Not at hlt
        by_cases heq : θ = αA + Real.pi
        · have hsn : Real.sin (αA + α - θ) < 0 :=
            Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
          linarith
        · have hgt_pi : αA + Real.pi < θ := lt_of_le_of_ne hlt (Ne.symm heq)
          have h1 : θ - αA = (θ - αA - Real.pi) + Real.pi := by ring
          rw [h1, Real.sin_add_pi] at hsA
          have hp : 0 < Real.sin (θ - αA - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          linarith
    · push Not at hge
      have hle_pi : θ - αA ≤ -Real.pi := by
        by_contra hgt; push Not at hgt
        have hsn : Real.sin (θ - αA) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hgt
        linarith
      have hwrap_ge : 2 * Real.pi ≤ αA + α - θ := by
        by_contra hlt; push Not at hlt
        have h1 : αA + α - θ = (αA + α - θ - Real.pi) + Real.pi := by ring
        rw [h1, Real.sin_add_pi] at hsB
        have hp : 0 < Real.sin (αA + α - θ - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
      right; exact ⟨by linarith, hθ0.le, by linarith⟩

/-- Angular interval decomposition of a CCW triangle `(O, A, B)` in `[0, 2π]`. -/
@[expose] noncomputable def triIntervals (O A B : Point2D) : List (ℝ × ℝ) :=
  let αA := arg0 (toC A - toC O)
  let α := ccwAngle O A B
  if αA + α ≤ 2 * Real.pi then [(αA, αA + α)]
  else [(αA, 2 * Real.pi), (0, αA + α - 2 * Real.pi)]

/-- The lengths of `triIntervals O A B` sum to `ccwAngle O A B`. -/
theorem triIntervals_sum {O A B : Point2D} :
    ((triIntervals O A B).map fun p ↦ p.2 - p.1).sum = ccwAngle O A B := by
  simp only [triIntervals]; split_ifs <;> simp

/-- Each interval of `triIntervals O A B` lies in `[0, 2π]` with positive length. -/
theorem triIntervals_valid {O A B : Point2D} (h : 0 < cross2D O A B) :
    ∀ p ∈ triIntervals O A B, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2 * Real.pi := by
  have hαA := arg0_bounds (toC A - toC O)
  have hα := ccwAngle_bounds h
  simp only [triIntervals]; split_ifs with hle
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hαA.1, by linarith, hle⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hαA.1, hαA.2, le_rfl⟩
    · exact ⟨le_rfl, by linarith, by linarith [Real.pi_pos]⟩

/-- Rotate `P` around `O` so ray `O → A₀` maps to `(1, 0)`. -/
@[expose] noncomputable def rotAround (O A₀ P : Point2D) : Point2D :=
  let z := (toC P - toC O) / (toC A₀ - toC O)
  (z.re, z.im)

/-- Explicit formula for `triIntervals O A B`. -/
theorem triIntervals_eq (O A B : Point2D) :
    triIntervals O A B =
      let αA := arg0 (toC A - toC O)
      let α := ccwAngle O A B
      if αA + α ≤ 2 * Real.pi then [(αA, αA + α)]
      else [(αA, 2 * Real.pi), (0, αA + α - 2 * Real.pi)] := rfl

/-- Complex coordinate formula for `rotAround O A₀ P`. -/
theorem rotAround_eq (O A₀ P : Point2D) :
    rotAround O A₀ P =
      let z := (toC P - toC O) / (toC A₀ - toC O)
      (z.re, z.im) := rfl

/-- `rotAround O A₀` scales `cross2D` by `1 / ‖A₀ - O‖² > 0`. -/
theorem rotAround_cross2D {O A₀ X Y Z : Point2D} (hA : toC A₀ - toC O ≠ 0) :
    cross2D (rotAround O A₀ X) (rotAround O A₀ Y) (rotAround O A₀ Z) =
      cross2D X Y Z / ((A₀.1 - O.1) ^ 2 + (A₀.2 - O.2) ^ 2) := by
  have hden : (A₀.1 - O.1) ^ 2 + (A₀.2 - O.2) ^ 2 ≠ 0 := by
    intro h0
    have h1 : A₀.1 - O.1 = 0 := by nlinarith [sq_nonneg (A₀.1 - O.1), sq_nonneg (A₀.2 - O.2)]
    have h2 : A₀.2 - O.2 = 0 := by nlinarith [sq_nonneg (A₀.1 - O.1), sq_nonneg (A₀.2 - O.2)]
    exact hA (Complex.ext h1 h2)
  simp only [rotAround, cross2D_eq, Complex.div_re, Complex.div_im, toC,
    Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  field_simp [hden]; ring

/-- `rotAround O A₀` preserves `ccwAngle`. -/
theorem rotAround_ccwAngle {O A₀ A B : Point2D} (hA : toC A₀ - toC O ≠ 0) :
    ccwAngle (rotAround O A₀ O) (rotAround O A₀ A) (rotAround O A₀ B) = ccwAngle O A B := by
  have h0 : rotAround O A₀ O = (0, 0) := by simp [rotAround]
  have htoC : ∀ P : Point2D, toC (rotAround O A₀ P) = (toC P - toC O) / (toC A₀ - toC O) :=
    fun P ↦ Complex.ext rfl rfl
  simp only [ccwAngle, h0, htoC]
  have hsub : toC (0, 0) = (0 : ℂ) := Complex.ext rfl rfl
  rw [hsub, sub_zero, sub_zero, div_div_div_cancel_right₀ hA]

/-- Open-disjoint intervals in `[0, W]` have total length at most `W`. -/
theorem open_intervals_sum_le {W : ℝ} (hW : 0 ≤ W) (L : List (ℝ × ℝ))
    (hvalid : ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ W)
    (hdisj : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
      ∀ x : ℝ, ¬(L[i].1 < x ∧ x < L[i].2 ∧ L[j].1 < x ∧ x < L[j].2)) :
    (L.map fun p ↦ p.2 - p.1).sum ≤ W := by
  classical
  let le1 : ℝ × ℝ → ℝ × ℝ → Bool := fun p q ↦ decide (p.1 ≤ q.1)
  let S := L.mergeSort le1
  have hperm : S.Perm L := List.mergeSort_perm L le1
  have hpair : S.Pairwise (fun p q ↦ p.1 ≤ q.1) := by
    have hp := List.pairwise_mergeSort (le := le1) (l := L)
      (by intro a b c h1 h2; simp only [le1, decide_eq_true_eq] at h1 h2 ⊢; linarith)
      (by intro a b; simp only [le1, Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.1 b.1)
    exact hp.imp (fun h ↦ by simpa [le1] using h)
  have hS_valid : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ W := fun p hp ↦ hvalid p (hperm.subset hp)
  have hS_disj := perm_open_disjoint hperm hdisj
  have hchain : ∀ (M : List (ℝ × ℝ)),
      (∀ p ∈ M, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ W) →
      M.Pairwise (fun p q ↦ p.1 ≤ q.1) →
      (∀ i j (hi : i < M.length) (hj : j < M.length), i ≠ j →
        ∀ x : ℝ, ¬(M[i].1 < x ∧ x < M[i].2 ∧ M[j].1 < x ∧ x < M[j].2)) →
      ∀ lb : ℝ, (∀ p ∈ M, lb ≤ p.1) → lb ≤ W →
      (M.map fun p ↦ p.2 - p.1).sum ≤ W - lb := by
    intro M; induction M with
    | nil => intro _ _ _ lb _ hlb; simp; linarith
    | cons hd tl ih =>
      intro hv hp hdij lb hlb hlbW
      have hhd := hv hd List.mem_cons_self
      have hhd_lb : lb ≤ hd.1 := hlb hd List.mem_cons_self
      have htl_lb : ∀ p ∈ tl, hd.2 ≤ p.1 := by
        intro p hp_mem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp_mem
        have hp1 : hd.1 ≤ tl[j].1 := (List.pairwise_cons.mp hp).1 _ hp_mem
        have hvp := hv _ (List.mem_cons_of_mem _ hp_mem)
        by_contra hgt; push Not at hgt
        let mid := (tl[j].1 + min hd.2 tl[j].2) / 2
        have hmid : mid = (tl[j].1 + min hd.2 tl[j].2) / 2 := rfl
        have hmin : tl[j].1 < min hd.2 tl[j].2 := lt_min hgt hvp.2.1
        have hcon := hdij 0 (j + 1) (by simp) (by simp; omega) (by omega) mid
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcon
        exact hcon ⟨by linarith, by linarith [min_le_left hd.2 tl[j].2],
          by linarith, by linarith [min_le_right hd.2 tl[j].2]⟩
      have hrec := ih (fun p hp' ↦ hv p (List.mem_cons_of_mem _ hp'))
        (List.pairwise_cons.mp hp).2
        (fun i j hi hj hne x hx ↦
          hdij (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) x hx)
        hd.2 htl_lb hhd.2.2
      simp only [List.map_cons, List.sum_cons]
      linarith
  rw [← (hperm.map (fun p : ℝ × ℝ ↦ p.2 - p.1)).sum_eq]
  have := hchain S hS_valid hpair hS_disj 0 (fun p hp ↦ (hS_valid p hp).1) hW
  linarith

end

end Papers.arxiv_2007_08123
