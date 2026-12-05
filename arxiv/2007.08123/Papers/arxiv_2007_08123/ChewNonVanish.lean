module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.ChewCavity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vanishing Vertex Stars on Cavity Boundaries

Proves that every active site `v ∈ S` has at least one non-conflicting incident face when inserting
`r ∉ S` (`sphereTriValid_exists_nonconflict_at_vert`), and consequently that every active site
touched by a deleted cavity face lies on the directed horizon cycle (`cavity_vert_on_horizon`).

## Main results
* `sphereTriValid_exists_nonconflict_at_vert`, `cavity_vert_on_horizon`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-- **Opposite-ray non-conflict theorem**: every active site `v ∈ S` has at least one alive
incident face that does NOT conflict with `r ∉ S` (since `R[v]!` strictly maximizes `diagramFn`
at `q = R[v]!` over `insert r S`). -/
theorem sphereTriValid_exists_nonconflict_at_vert {R : Array Point2D} {S : Finset ℕ}
    {st : SphereTri} (hV : SphereTriValid R S st) {r v : ℕ} (hr : r < R.size) (hrS : r ∉ S)
    (hv : v ∈ S) :
    ∃ f ∈ vertStarSet st v, ¬faceConflicts R st.faces[f]! r := by
  classical
  have hv_lt : v < R.size := hV.2.2.1 v hv
  have hvr_ne : v ≠ r := fun h ↦ hrS (h ▸ hv)
  have hchain_lt : ∀ i j, i < R.size → j < R.size → i < j →
      R[i]!.1 < R[j]!.1 ∧ R[j]!.2 < R[i]!.2 := fun i j hi hj hij ↦ by
    rw [getElem!_pos R i hi, getElem!_pos R j hj]
    exact hV.1 i j (by simpa using hi) (by simpa using hj) hij
  let q : Point2D := R[v]!
  have hq_strict : ∀ m ∈ insert r S, m ≠ v → diagramFn R[m]! q < diagramFn R[v]! q := by
    intro m hm hmv
    suffices hsp : shiftedProduct q.1 q.2 R[m]! < shiftedProduct q.1 q.2 R[v]! by
      simp only [shiftedProduct_eq, diagramFn_eq] at hsp ⊢; linarith
    have hm_lt : m < R.size := by
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · exact hr
      · exact hV.2.2.1 m hmS
    simp only [shiftedProduct_eq, q, sub_self, mul_zero]
    rcases lt_or_gt_of_ne hmv with hlt | hgt
    · have := hchain_lt m v hm_lt hv_lt hlt; nlinarith
    · have := hchain_lt v m hv_lt hm_lt hgt; nlinarith
  let S' := (insert r S).erase v
  have hS'_ne : S'.Nonempty := ⟨r, Finset.mem_erase.mpr ⟨hvr_ne.symm, Finset.mem_insert_self r S⟩⟩
  obtain ⟨m₀, hm₀, hmin_g⟩ := Finset.exists_min_image S'
    (fun m ↦ diagramFn R[v]! q - diagramFn R[m]! q) hS'_ne
  set g := diagramFn R[v]! q - diagramFn R[m₀]! q
  have hg0 : 0 < g := by
    have h1 := Finset.mem_erase.mp hm₀
    dsimp only [g]; linarith [hq_strict m₀ h1.2 h1.1]
  let M_r : ℝ := ((insert r S).sum fun m ↦ |q.1| * R[m]!.1 ^ 2 + |R[m]!.1 ^ 3|) + 1
  have hM_r : 0 < M_r := by
    have hs : 0 ≤ (insert r S).sum fun m ↦ |q.1| * R[m]!.1 ^ 2 + |R[m]!.1 ^ 3| :=
      Finset.sum_nonneg fun m _ ↦ by positivity
    dsimp only [M_r]; positivity
  obtain ⟨ε₁, ε₂, hε₁0, hε₁_lt, hε₂0, hε₂_lt, h2D, h3D⟩ :=
    exists_eps_realizing_lex R (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne)
      (div_pos hg0 (show 0 < 4 * M_r by positivity))
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
  let Φ : Point2D × ℝ → ℝ := fun p ↦ q.1 * p.1.1 + q.2 * p.1.2 - p.2
  have hΦ_lt : ∀ m ∈ insert r S, m ≠ v → Φ (L3 m) < Φ (L3 v) := by
    intro m hm hmv
    have hbd : ∀ i ∈ insert r S, |Φ (L3 i) - diagramFn R[i]! q| < g / 4 := fun i hi ↦ by
      have heq : Φ (L3 i) - diagramFn R[i]! q = ε₁ * (q.1 * R[i]!.1 ^ 2) - ε₂ * R[i]!.1 ^ 3 := by
        simp only [Φ, L3, lift3DEps_eq, dual2DEps_eq, diagramFn_eq]; ring
      rw [heq]
      have hle_M : |q.1| * R[i]!.1 ^ 2 + |R[i]!.1 ^ 3| ≤ M_r := by
        have := Finset.single_le_sum (f := fun j ↦ |q.1| * R[j]!.1 ^ 2 + |R[j]!.1 ^ 3|)
          (fun j _ ↦ by positivity) hi
        dsimp only [M_r]; linarith
      have h1 : |ε₁ * (q.1 * R[i]!.1 ^ 2) - ε₂ * R[i]!.1 ^ 3| ≤
          max ε₁ ε₂ * (|q.1| * R[i]!.1 ^ 2 + |R[i]!.1 ^ 3|) := by
        calc |ε₁ * (q.1 * R[i]!.1 ^ 2) - ε₂ * R[i]!.1 ^ 3|
            ≤ |ε₁ * (q.1 * R[i]!.1 ^ 2)| + |ε₂ * R[i]!.1 ^ 3| := abs_sub _ _
          _ = ε₁ * (|q.1| * R[i]!.1 ^ 2) + ε₂ * |R[i]!.1 ^ 3| := by
              simp only [abs_mul, abs_of_pos hε₁0, abs_of_pos hε₂0,
                abs_of_nonneg (sq_nonneg R[i]!.1)]
          _ ≤ max ε₁ ε₂ * (|q.1| * R[i]!.1 ^ 2) + max ε₁ ε₂ * |R[i]!.1 ^ 3| := add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
          _ = max ε₁ ε₂ * (|q.1| * R[i]!.1 ^ 2 + |R[i]!.1 ^ 3|) := by ring
      have hmax_lt : max ε₁ ε₂ < g / (4 * M_r) := max_lt hε₁_lt hε₂_lt
      have hmul_lt : max ε₁ ε₂ * M_r < g / 4 := by
        have := (lt_div_iff₀ (show 0 < 4 * M_r by positivity)).mp hmax_lt; linarith
      calc |ε₁ * (q.1 * R[i]!.1 ^ 2) - ε₂ * R[i]!.1 ^ 3|
          ≤ max ε₁ ε₂ * (|q.1| * R[i]!.1 ^ 2 + |R[i]!.1 ^ 3|) := h1
        _ ≤ max ε₁ ε₂ * M_r := mul_le_mul_of_nonneg_left hle_M (le_trans hε₁0.le (le_max_left _ _))
        _ < g / 4 := hmul_lt
    have bv := abs_lt.mp (hbd v (Finset.mem_insert_of_mem hv))
    have bm := abs_lt.mp (hbd m hm)
    have hgm : g ≤ diagramFn R[v]! q - diagramFn R[m]! q :=
      hmin_g m (Finset.mem_erase.mpr ⟨hmv, hm⟩)
    linarith
  set Q : Point2D := (2 * (P v).1 - (P r).1, 2 * (P v).2 - (P r).2)
  have hQ_ne : Q ≠ P v := fun hEq ↦
    maximalChain_x_inj hV.1 hr hv_lt hvr_ne.symm (by
      have := congrArg Prod.snd hEq; simp only [Q, P, dual2DEps_eq] at this; linarith)
  by_contra hall_conf; push Not at hall_conf
  have hinf_out : ∀ f ∈ vertStarSet st v, st.faces[f]!.2.2 = R.size → st.faces[f]!.1 = v →
      cross2D (P v) (P st.faces[f]!.2.1) Q < 0 := by
    intro f hf hinf hv1
    have hc := hall_conf f hf
    simp only [faceConflicts_iff, hinf, ↓reduceIte] at hc
    have hfa := (Finset.mem_filter.mp hf).1
    have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
      (Finset.mem_filter.mp hfa).2
    rcases hsp.2.2.2 with hfin | hinf'
    · have := hV.2.2.1 _ hfin.2.2.1; omega
    · have hpos := (h2D _ _ _ (hV.2.2.1 _ hinf'.1) (hV.2.2.1 _ hinf'.2.1) hr hsp.1
        (fun h ↦ hrS (h ▸ hinf'.2.1)) (fun h ↦ hrS (h.symm ▸ hinf'.1))).2.mpr hc
      rw [hv1] at hpos
      have : cross2D (P v) (P st.faces[f]!.2.1) Q =
          -cross2D (P v) (P st.faces[f]!.2.1) (P r) := by simp only [Q, cross2D_eq]; ring
      linarith
  have hinf_in : ∀ f ∈ vertStarSet st v, st.faces[f]!.2.2 = R.size → st.faces[f]!.2.1 = v →
      0 ≤ cross2D (P v) (P st.faces[f]!.1) Q := by
    intro f hf hinf hv2
    have hc := hall_conf f hf
    simp only [faceConflicts_iff, hinf, ↓reduceIte] at hc
    have hfa := (Finset.mem_filter.mp hf).1
    have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
      (Finset.mem_filter.mp hfa).2
    rcases hsp.2.2.2 with hfin | hinf'
    · have := hV.2.2.1 _ hfin.2.2.1; omega
    · have hpos := (h2D _ _ _ (hV.2.2.1 _ hinf'.1) (hV.2.2.1 _ hinf'.2.1) hr hsp.1
        (fun h ↦ hrS (h ▸ hinf'.2.1)) (fun h ↦ hrS (h.symm ▸ hinf'.1))).2.mpr hc
      rw [hv2] at hpos
      have : cross2D (P v) (P st.faces[f]!.1) Q =
          cross2D (P st.faces[f]!.1) (P v) (P r) := by simp only [Q, cross2D_eq]; ring
      linarith
  obtain ⟨f, hf, hfin_f, s, hs, hsv, hc1, hc2⟩ :=
    sphereTriValid_exists_star_cone_containing_ray hV h2D h3D hv hQ_ne hinf_out hinf_in
  set a := triVert st.faces[f]! ((s + 1) % 3)
  set b := triVert st.faces[f]! ((s + 2) % 3)
  have hfa := (Finset.mem_filter.mp hf).1
  have hsp := hV.2.2.2.2.2.2.1 f (Finset.mem_range.mp (Finset.mem_filter.mp hfa).1)
    (Finset.mem_filter.mp hfa).2
  rcases hsp.2.2.2 with hfin | hinf
  · have hccw0 := (h2D _ _ _ (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1)
      hsp.1 hsp.2.1 hsp.2.2.1).2.mpr hfin.2.2.2.1
    have hc_f := hall_conf f hf
    simp only [faceConflicts_iff, show st.faces[f]!.2.2 ≠ R.size by omega, ↓reduceIte] at hc_f
    have h3r := h3D st.faces[f]!.1 st.faces[f]!.2.1 st.faces[f]!.2.2 r
      (hV.2.2.1 _ hfin.1) (hV.2.2.1 _ hfin.2.1) (hV.2.2.1 _ hfin.2.2.1) hr
      hsp.1 hsp.2.2.1.symm (fun h ↦ hrS (h ▸ hfin.1)) hsp.2.1
      (fun h ↦ hrS (h ▸ hfin.2.1)) (fun h ↦ hrS (h ▸ hfin.2.2.1))
    have hdet_neg : det4Pt (L3 st.faces[f]!.1) (L3 st.faces[f]!.2.1) (L3 st.faces[f]!.2.2)
        (L3 r) < 0 :=
      lt_of_le_of_ne (by by_contra hgt; push Not at hgt; exact hc_f (h3r.2.mp hgt)) h3r.1
    have hrot : 0 < cross2D (P v) (P a) (P b) ∧ det4Pt (L3 v) (L3 a) (L3 b) (L3 r) < 0 ∧
        a ∈ S ∧ a ≠ v ∧ b ∈ S ∧ b ≠ v := by
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
        simp only [triVert_eq] at hsv
      · subst hsv; exact ⟨hccw0, hdet_neg, hfin.2.1, hsp.1.symm, hfin.2.2.1, hsp.2.2.1⟩
      · subst hsv; refine ⟨by rw [← cross2D_cyc]; exact hccw0,
          by rw [det4Pt_cyc1]; exact hdet_neg, hfin.2.2.1, hsp.2.1.symm, hfin.1, hsp.1⟩
      · subst hsv; refine ⟨by rw [cross2D_cyc]; exact hccw0,
          by rw [det4Pt_cyc2]; exact hdet_neg, hfin.1, hsp.2.2.1.symm, hfin.2.1, hsp.2.1⟩
    set D := cross2D (P v) (P a) (P b)
    set α := cross2D (P v) Q (P b) / D
    set β := cross2D (P v) (P a) Q / D
    have hDne : D ≠ 0 := hrot.1.ne'
    have hα0 : 0 ≤ α := div_nonneg hc2 hrot.1.le
    have hβ0 : 0 ≤ β := div_nonneg hc1 hrot.1.le
    have hx : (P r).1 - (P v).1 = (-α) * ((P a).1 - (P v).1) + (-β) * ((P b).1 - (P v).1) := by
      simp only [α, β, Q]; field_simp; simp only [D, cross2D_eq]; ring
    have hy : (P r).2 - (P v).2 = (-α) * ((P a).2 - (P v).2) + (-β) * ((P b).2 - (P v).2) := by
      simp only [α, β, Q]; field_simp; simp only [D, cross2D_eq]; ring
    have hz_gt : (L3 r).2 < triPlaneVal (L3 v) (L3 a) (L3 b) (P r) := by
      have hd := hrot.2.1
      rw [det4Pt_eq_cross2D_mul_sub _ _ _ _ _ hrot.1.ne'] at hd
      have hposD : 0 < cross2D (L3 v).1 (L3 a).1 (L3 b).1 := hrot.1
      have hsub : (L3 r).2 - triPlaneVal (L3 v) (L3 a) (L3 b) (P r) < 0 := by
        by_contra hge; push Not at hge
        exact not_le.mpr hd (mul_nonneg hposD.le hge)
      linarith
    have htp : triPlaneVal (L3 v) (L3 a) (L3 b) (P r) =
        (L3 v).2 + (-α) * ((L3 a).2 - (L3 v).2) + (-β) * ((L3 b).2 - (L3 v).2) := by
      have h0 : D * (triPlaneVal (L3 v) (L3 a) (L3 b) (P r) -
          ((L3 v).2 + (-α) * ((L3 a).2 - (L3 v).2) + (-β) * ((L3 b).2 - (L3 v).2))) = 0 := by
        have h1 : (P r).1 = (P v).1 + (-α) * ((P a).1 - (P v).1) +
            (-β) * ((P b).1 - (P v).1) := by linarith
        have h2 : (P r).2 = (P v).2 + (-α) * ((P a).2 - (P v).2) +
            (-β) * ((P b).2 - (P v).2) := by linarith
        have hD_eq : cross2D (L3 v).1 (L3 a).1 (L3 b).1 = D := rfl
        have htp_mul : D * triPlaneVal (L3 v) (L3 a) (L3 b) (P r) =
            cross2D (P a) (P b) (P r) * (L3 v).2 + cross2D (P b) (P v) (P r) * (L3 a).2 +
            cross2D (P v) (P a) (P r) * (L3 b).2 := by
          rw [triPlaneVal_eq]; rw [hD_eq]; exact mul_div_cancel₀ _ hDne
        rw [mul_sub, htp_mul]
        dsimp only [D, cross2D_eq]
        rw [h1, h2]; ring
      have hsub0 : triPlaneVal (L3 v) (L3 a) (L3 b) (P r) -
          ((L3 v).2 + (-α) * ((L3 a).2 - (L3 v).2) + (-β) * ((L3 b).2 - (L3 v).2)) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hDne
      linarith
    have hΦ_a := hΦ_lt a (Finset.mem_insert_of_mem hrot.2.2.1) hrot.2.2.2.1
    have hΦ_b := hΦ_lt b (Finset.mem_insert_of_mem hrot.2.2.2.2.1) hrot.2.2.2.2.2
    have hΦ_r := hΦ_lt r (Finset.mem_insert_self r S) hvr_ne.symm
    have hid : (q.1 * (P r).1 + q.2 * (P r).2 - triPlaneVal (L3 v) (L3 a) (L3 b) (P r)) -
        Φ (L3 v) =
        (-α) * (Φ (L3 a) - Φ (L3 v)) + (-β) * (Φ (L3 b) - Φ (L3 v)) := by
      change (q.1 * (P r).1 + q.2 * (P r).2 - triPlaneVal (L3 v) (L3 a) (L3 b) (P r)) -
          (q.1 * (P v).1 + q.2 * (P v).2 - (L3 v).2) =
          (-α) * ((q.1 * (P a).1 + q.2 * (P a).2 - (L3 a).2) -
            (q.1 * (P v).1 + q.2 * (P v).2 - (L3 v).2)) +
          (-β) * ((q.1 * (P b).1 + q.2 * (P b).2 - (L3 b).2) -
            (q.1 * (P v).1 + q.2 * (P v).2 - (L3 v).2))
      linear_combination q.1 * hx + q.2 * hy - htp
    have hterm1 : 0 ≤ (-α) * (Φ (L3 a) - Φ (L3 v)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hterm2 : 0 ≤ (-β) * (Φ (L3 b) - Φ (L3 v)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hΦr_eq : Φ (L3 r) = q.1 * (P r).1 + q.2 * (P r).2 - (L3 r).2 := rfl
    linarith
  · omega

/-- Every site `v ∈ S` touched by a deleted cavity face `f ∈ C` must appear as the source of some
horizon edge `(v, u) ∈ cavityHorizon st C`. -/
theorem cavity_vert_on_horizon {R : Array Point2D} {S : Finset ℕ} {st : SphereTri}
    (hV : SphereTriValid R S st) {r v : ℕ} (hr : r < R.size) (hrS : r ∉ S) (hv : v ∈ S)
    {C : Finset ℕ} (hC : IsCavityComp R st r C)
    {f₀ : ℕ} (hf₀C : f₀ ∈ C) (hv_in : triHasVert v st.faces[f₀]!) :
    ∃ u, (v, u) ∈ cavityHorizon st C := by
  classical
  have hf₀_a := hC.2.1 hf₀C
  have hf₀_lt : f₀ < st.faces.size := Finset.mem_range.mp (Finset.mem_filter.mp hf₀_a).1
  have hf₀_al : st.alive[f₀]! = true := (Finset.mem_filter.mp hf₀_a).2
  obtain ⟨s₀, hs₀, hvs₀⟩ := (triHasVert_iff_exists_slot v _).mp hv_in
  have hcyc := sphereTriValid_star_single_cycle hV hv hf₀_lt hf₀_al hs₀ hvs₀
  obtain ⟨f₁, hf₁_star, hf₁_nc⟩ := sphereTriValid_exists_nonconflict_at_vert hV hr hrS hv
  obtain ⟨j₁, hj₁, hj₁_eq⟩ := hcyc.2.2.2 f₁ hf₁_star
  set step := nextAroundVert st
  obtain ⟨hpres, _, _⟩ := star_step_pres_inj hV v
  have hiter : ∀ n, (step^[n] (f₀, s₀)).1 < st.faces.size ∧
      st.alive[(step^[n] (f₀, s₀)).1]! = true ∧ (step^[n] (f₀, s₀)).2 < 3 ∧
      triVert st.faces[(step^[n] (f₀, s₀)).1]! (step^[n] (f₀, s₀)).2 = v := fun n ↦ by
    induction n with
    | zero => exact ⟨hf₀_lt, hf₀_al, hs₀, hvs₀⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
  have h0_in : (step^[0] (f₀, s₀)).1 ∈ C := hf₀C
  have hj1_not : (step^[j₁] (f₀, s₀)).1 ∉ C := fun h ↦ hf₁_nc (hC.2.2.1 _ (hj₁_eq ▸ h))
  obtain ⟨k, _, hk_in, hk_out⟩ :=
    exists_true_false_step (P := fun n ↦ (step^[n] (f₀, s₀)).1 ∈ C) h0_in hj1_not
  set p := step^[k] (f₀, s₀)
  have hp := hiter k
  have hnxt : (step^[k + 1] (f₀, s₀)).1 = (st.twins[3 * p.1 + p.2]!).1 := by
    rw [Function.iterate_succ_apply']; rfl
  rw [hnxt] at hk_out
  refine ⟨triVert st.faces[p.1]! ((p.2 + 1) % 3), ?_⟩
  simp only [cavityHorizon_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  refine ⟨p, ⟨⟨hk_in, hp.2.2.1⟩, hk_out⟩, ?_⟩
  rw [triEdge_eq_triVert _ hp.2.2.1, hp.2.2.2]

end

end Papers.arxiv_2007_08123
