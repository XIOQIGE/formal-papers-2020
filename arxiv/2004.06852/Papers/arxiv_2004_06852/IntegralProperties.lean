module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaroni Robles, José Sanabria, Rainier
   Sánchez, "On a Generalization of Strongly $\eta$-Convex Functions via Fractal Sets",
   arXiv:2004.06852v1, https://arxiv.org/abs/2004.06852, DOI:
   https://doi.org/10.1142/S0218348X21502030. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_06852.FractalCalculus

import Papers.arxiv_2004_06852.SubdivisionOps

/-!
# Affine Substitution, Symmetry, and Product Local Fractional Integrability

Auxiliary results extending `Papers.arxiv_2004_06852.FractalCalculus`:
positive affine change of variables (`hasLocalFracIntegral_comp_affine_pos`,
`hasLocalFracIntegral_of_comp_affine_pos`, `localFracIntegral_comp_affine_pos`), boundedness of
locally fractionally integrable functions (`bdd_of_hasLocalFracIntegral_Icc_left`,
`bdd_of_hasLocalFracIntegral_symm`), reflection symmetry of the integral
(`localFracIntegral_comp_symm_eq`), subinterval restriction and transitivity
(`IsLocalFracIntegrable.mono_Icc`, `HasLocalFracIntegral.trans_of_le_of_bdd`), and local
fractional integrability of products `g * w` where `g` is bounded and continuous on `(a, b)` and
`w` is locally fractionally integrable and bounded on `[a, b]`.

## Main declarations

- `Papers.arxiv_2004_06852.hasLocalFracIntegral_comp_affine_pos`: positive affine substitution
  ${}_u I_v^{(\alpha)} f(c t + d) = c^{-\alpha} \cdot {}_{cu+d} I_{cv+d}^{(\alpha)} f$.
- `Papers.arxiv_2004_06852.hasLocalFracIntegral_of_comp_affine_pos`: converse affine
  substitution.
- `Papers.arxiv_2004_06852.localFracIntegral_comp_affine_pos`: equality form of positive affine
  substitution for integrable `f`.
- `Papers.arxiv_2004_06852.bdd_of_hasLocalFracIntegral_Icc_left`: boundedness on `[a, c]`
  (`c < b`) of any locally fractionally integrable function, and symmetric variant
  `bdd_of_hasLocalFracIntegral_symm`.
- `Papers.arxiv_2004_06852.localFracIntegral_comp_symm_eq`: reflection invariance
  ${}_a I_b^{(\alpha)} f(a + b - x) = {}_a I_b^{(\alpha)} f(x)$ when both integrals exist.
- `Papers.arxiv_2004_06852.isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo`: automatic
  local fractional integrability of `g * w` when `g` is bounded and continuous on `(a, b)` and
  `w` is locally fractionally integrable and bounded on `[a, b]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2004_06852

/-! ### Positive affine change of variables for local fractional integrals -/

/-- Positive affine change of variables for `HasLocalFracIntegral`:
for `0 < c`, `${}_{cu+d} I_{cv+d}^{(\alpha)} f = L` implies
`${}_u I_v^{(\alpha)} f(ct + d) = (1/c)^\alpha \cdot L`. -/
theorem hasLocalFracIntegral_comp_affine_pos {α : ℝ} {f : ℝ → FractalReal α}
    {L : FractalReal α} {u v c d : ℝ} (hc : 0 < c)
    (hf : HasLocalFracIntegral α f L (c * u + d) (c * v + d)) :
    HasLocalFracIntegral α (fun t ↦ f (c * t + d))
      ((FractalReal.ofReal α c)⁻¹ * L) u v := by
  suffices H : ∀ {x y : ℝ} {M : FractalReal α}, x ≤ y →
      HasLocalFracIntegral α f M (c * x + d) (c * y + d) →
      HasLocalFracIntegral α (fun t ↦ f (c * t + d))
        ((FractalReal.ofReal α c)⁻¹ * M) x y by
    rcases le_total u v with huv | hvu
    · exact H huv hf
    · simpa [mul_neg, neg_neg] using (H hvu hf.symm).symm
  intro x y M hxy hM
  have hxy' : c * x + d ≤ c * y + d := by nlinarith
  rw [hasLocalFracIntegral_of_le hxy'] at hM
  rw [hasLocalFracIntegral_of_le hxy]
  intro ε hε
  obtain ⟨δ, hδ, hP⟩ := hM (c * ε) (mul_pos hc hε)
  refine ⟨δ / c, div_pos hδ hc, fun P hPm ↦ ?_⟩
  have hmesh : (pushforwardSubdivision c d hc P).mesh < δ := by
    rw [mesh_pushforwardSubdivision]
    exact (mul_lt_mul_of_pos_left hPm hc).trans_eq (mul_div_cancel₀ δ hc.ne')
  have hbound := hP (pushforwardSubdivision c d hc P) hmesh
  rw [localFracLeftSum_pushforwardSubdivision] at hbound
  have hc0 : FractalReal.ofReal α c ≠ 0 := fun h0 ↦ hc.ne' (congrArg FractalReal.val h0)
  have hdiff : localFracLeftSum α (fun t ↦ f (c * t + d)) P - (FractalReal.ofReal α c)⁻¹ * M =
      (FractalReal.ofReal α c)⁻¹ *
        (FractalReal.ofReal α c * localFracLeftSum α (fun t ↦ f (c * t + d)) P - M) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  rw [hdiff, norm_mul, FractalReal.norm_eq_abs_val, FractalReal.val_inv, FractalReal.val_ofReal,
    abs_inv, abs_of_pos hc]
  calc
    c⁻¹ * ‖FractalReal.ofReal α c * localFracLeftSum α (fun t ↦ f (c * t + d)) P - M‖
      < c⁻¹ * (c * ε) := mul_lt_mul_of_pos_left hbound (inv_pos.mpr hc)
    _ = ε := inv_mul_cancel_left₀ hc.ne' ε

/-- Converse direction of positive affine change of variables:
for `0 < c`, `${}_u I_v^{(\alpha)} f(c t + d) = L` implies
`${}_{cu+d} I_{cv+d}^{(\alpha)} f = c^\alpha \cdot L`. -/
theorem hasLocalFracIntegral_of_comp_affine_pos {α : ℝ} {f : ℝ → FractalReal α}
    {L : FractalReal α} {u v c d : ℝ} (hc : 0 < c)
    (hf : HasLocalFracIntegral α (fun t ↦ f (c * t + d)) L u v) :
    HasLocalFracIntegral α f (FractalReal.ofReal α c * L) (c * u + d) (c * v + d) := by
  have hu : c⁻¹ * (c * u + d) + -(d / c) = u := by field_simp; ring
  have hv : c⁻¹ * (c * v + d) + -(d / c) = v := by field_simp; ring
  have hf' : HasLocalFracIntegral α (fun t ↦ f (c * t + d)) L
      (c⁻¹ * (c * u + d) + -(d / c)) (c⁻¹ * (c * v + d) + -(d / c)) := by
    simpa [hu, hv] using hf
  have hinv := hasLocalFracIntegral_comp_affine_pos (f := fun t ↦ f (c * t + d))
    (u := c * u + d) (v := c * v + d) (c := c⁻¹) (d := -(d / c)) (inv_pos.mpr hc) hf'
  have heq : (fun s ↦ f (c * (c⁻¹ * s + -(d / c)) + d)) = f := by
    funext s; congr 1; field_simp; ring
  have hL : (FractalReal.ofReal α c⁻¹)⁻¹ * L = FractalReal.ofReal α c * L := by
    simp [FractalReal.ofReal_inv]
  rwa [heq, hL] at hinv

/-- Equivalence form of positive affine substitution for `IsLocalFracIntegrable`. -/
theorem isLocalFracIntegrable_comp_affine_pos_iff {α : ℝ} {f : ℝ → FractalReal α}
    {u v c d : ℝ} (hc : 0 < c) :
    IsLocalFracIntegrable α (fun t ↦ f (c * t + d)) u v ↔
      IsLocalFracIntegrable α f (c * u + d) (c * v + d) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨FractalReal.ofReal α c * L, hasLocalFracIntegral_of_comp_affine_pos hc hL⟩
  · rintro ⟨L, hL⟩
    exact ⟨(FractalReal.ofReal α c)⁻¹ * L, hasLocalFracIntegral_comp_affine_pos hc hL⟩

/-- Equality form of positive affine substitution for `localFracIntegral` when `f` is integrable on
`[c * u + d, c * v + d]`. -/
theorem localFracIntegral_comp_affine_pos {α : ℝ} {f : ℝ → FractalReal α}
    {u v c d : ℝ} (hc : 0 < c) (hf : IsLocalFracIntegrable α f (c * u + d) (c * v + d)) :
    localFracIntegral α (fun t ↦ f (c * t + d)) u v =
      (FractalReal.ofReal α c)⁻¹ * localFracIntegral α f (c * u + d) (c * v + d) :=
  (hasLocalFracIntegral_comp_affine_pos hc hf.hasLocalFracIntegral).localFracIntegral_eq

/-! ### Boundedness of integrable functions -/

/-- Any function `f : ℝ → FractalReal α` that is locally fractionally integrable on `[a, b]`
(`a < b`, `-1 < α`) is bounded on every closed subinterval `[a, c]` with `c < b`. -/
theorem bdd_of_hasLocalFracIntegral_Icc_left {α : ℝ} (hα : -1 < α) {f : ℝ → FractalReal α}
    {L : FractalReal α} {a b c : ℝ} (hab : a < b) (hcb : c < b)
    (hf : HasLocalFracIntegral α f L a b) :
    ∃ M : ℝ, ∀ x ∈ Icc a c, |(f x).val| ≤ M := by
  by_cases hac : a ≤ c
  swap
  · refine ⟨0, fun x hx ↦ False.elim (hac (hx.1.trans hx.2))⟩
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  rw [hasLocalFracIntegral_of_le hab.le] at hf
  obtain ⟨δ, hδ, hP⟩ := hf 1 one_pos
  have htend := IntervalSubdivision.tendsto_mesh_uniform hab.le
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (min δ ((b - c) / 2)) (lt_min hδ (half_pos (sub_pos.mpr hcb)))
  let N : ℕ := K + 4
  have hN_ge : 4 ≤ N := by omega
  let P₁ := IntervalSubdivision.uniform hab.le N (by omega)
  have hmesh₁_lt : P₁.mesh < min δ ((b - c) / 2) := by
    have := hK (K + 3) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (IntervalSubdivision.mesh_nonneg _)] at this
    exact this
  let h : ℝ := (b - a) / (N : ℝ)
  have hh_eq : P₁.mesh = h := IntervalSubdivision.mesh_uniform hab.le N (by omega)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hh_lt_δ : P₁.mesh < δ := hmesh₁_lt.trans_le (min_le_left _ _)
  have hh_lt_bc : h < (b - c) / 2 := hh_eq ▸ hmesh₁_lt.trans_le (min_le_right _ _)
  have hN_mul : (N : ℝ) * h = b - a := by
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    simp [h, mul_div_cancel₀ _ hN0]
  let pts₂Fun : Fin (N + 2) → ℝ := fun j ↦
    if (j : ℕ) = 0 then a
    else if (j : ℕ) = N + 1 then b
    else a + (((j : ℕ) : ℝ) - 1 / 2) * h
  have hpts₂_strict : StrictMono pts₂Fun := by
    have Hstep : ∀ m : ℕ, (hm : m + 1 ≤ N + 1) →
        pts₂Fun ⟨m, by omega⟩ < pts₂Fun ⟨m + 1, by omega⟩ := by
      intro m hm
      dsimp only [pts₂Fun]
      by_cases hm0 : m = 0
      · subst hm0
        have hm1 : ¬ (1 = N + 1) := by omega
        change a < if (1 : ℕ) = 0 then a else if (1 : ℕ) = N + 1 then b
          else a + (((1 : ℕ) : ℝ) - 1 / 2) * h
        simp only [one_ne_zero, hm1, ↓reduceIte]
        norm_num
        linarith
      · by_cases hmN : m = N
        · subst hmN
          have hm1 : ¬ (N + 1 = 0) := by omega
          have hN1 : ¬ (N = N + 1) := by omega
          simp only [hm0, hN1, hm1, ↓reduceIte]
          linarith
        · have h1 : ¬ (m + 1 = 0) := by omega
          have h2 : ¬ (m = N + 1) := by omega
          have h3 : ¬ (m + 1 = N + 1) := by omega
          simp only [hm0, h2, h1, h3, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          linarith
    intro i j hij
    change (i : ℕ) < (j : ℕ) at hij
    have Hmono_lt : ∀ (b' a' : ℕ) (hab' : a' < b') (hb : b' ≤ N + 1),
        pts₂Fun ⟨a', by omega⟩ < pts₂Fun ⟨b', by omega⟩ := by
      intro b'
      induction b' with
      | zero => intro _ h; omega
      | succ b' ih =>
        intro a' hab' hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hab' with hlt | rfl
        · exact (ih a' hlt (Nat.le_of_succ_le hb)).trans (Hstep b' hb)
        · exact Hstep a' hb
    exact Hmono_lt j i hij (Nat.lt_succ_iff.mp j.isLt)
  let P₂ : IntervalSubdivision a b :=
    { n := N + 1
      hn := Nat.succ_pos N
      pts := pts₂Fun
      monotone := hpts₂_strict.monotone
      pts_zero := by simp [pts₂Fun]
      pts_last := by simp [pts₂Fun] }
  have hP₂_mesh_le : P₂.mesh ≤ h := by
    rw [IntervalSubdivision.mesh_le_iff]
    intro i
    change pts₂Fun i.succ - pts₂Fun i.castSucc ≤ h
    have hi_lt' : (i : ℕ) < N + 1 := i.isLt
    dsimp only [pts₂Fun]
    simp only [Fin.val_succ, Fin.val_castSucc]
    have hsucc0 : ¬ ((i : ℕ) + 1 = 0) := Nat.succ_ne_zero _
    have hcastN : ¬ ((i : ℕ) = N + 1) := hi_lt'.ne
    simp only [hsucc0, hcastN, ↓reduceIte]
    split_ifs with hsN hc0 hc0'
    · exfalso; omega
    · have hi_eq : (i : ℕ) = N := by omega
      simp only [hi_eq]
      linarith
    · have hi0 : (i : ℕ) = 0 := hc0'
      simp only [hi0, zero_add, Nat.cast_one]
      linarith
    · simp only [Nat.cast_add, Nat.cast_one]
      linarith
  have hP₂_lt : P₂.mesh < δ := hP₂_mesh_le.trans_lt (hh_eq ▸ hh_lt_δ)
  have hS_P₁ : ‖localFracLeftSum α f P₁ - L‖ < 1 := hP P₁ hh_lt_δ
  have hS_P₂ : ‖localFracLeftSum α f P₂ - L‖ < 1 := hP P₂ hP₂_lt
  let M₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (P₁.n + 1) ↦ |(f (P₁.pts i)).val|
  let M₂ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (P₂.n + 1) ↦ |(f (P₂.pts i)).val|
  refine ⟨max M₁ M₂ + 2 * Real.Gamma (1 + α) / (h / 4), fun x hx ↦ ?_⟩
  have hx_ab : x ∈ Icc a b := ⟨hx.1, hx.2.trans hcb.le⟩
  let j₁ := P₁.cellIdx x
  have hm₁ := P₁.mem_Icc_cellIdx hx_ab
  have helper_bound : ∀ (P : IntervalSubdivision a b) (hP_lt : P.mesh < δ)
      (hSP : ‖localFracLeftSum α f P - L‖ < 1)
      (hwidth : h / 4 ≤ P.pts (P.cellIdx x).succ - x),
      |(f x).val - (f (P.pts (P.cellIdx x).castSucc)).val| < 2 * Real.Gamma (1 + α) / (h / 4) := by
    intro P hP_lt hSP hwidth
    let Q := insertPtSubdivision P hx_ab
    have hQ_mesh : Q.mesh < δ := (mesh_insertPtSubdivision_le P hx_ab).trans_lt hP_lt
    have hSQ : ‖localFracLeftSum α f Q - L‖ < 1 := hP Q hQ_mesh
    have hdiff_norm : ‖localFracLeftSum α f Q - localFracLeftSum α f P‖ < 2 := by
      calc
        ‖localFracLeftSum α f Q - localFracLeftSum α f P‖
          = ‖(localFracLeftSum α f Q - L) - (localFracLeftSum α f P - L)‖ := by congr 1; abel
        _ ≤ ‖localFracLeftSum α f Q - L‖ + ‖localFracLeftSum α f P - L‖ := norm_sub_le _ _
        _ < 1 + 1 := add_lt_add hSQ hSP
        _ = 2 := by norm_num
    rw [localFracLeftSum_insertPtSubdivision] at hdiff_norm
    have hx_le : x ≤ P.pts (P.cellIdx x).succ := (P.mem_Icc_cellIdx hx_ab).2
    rw [FractalReal.norm_eq_abs_val, FractalReal.val_smul, FractalReal.val_mul, FractalReal.val_sub,
      FractalReal.val_ofReal, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos),
      abs_of_nonneg (sub_nonneg.mpr hx_le)] at hdiff_norm
    have hfx_diff : |(f x).val - (f (P.pts (P.cellIdx x).castSucc)).val| * (h / 4) <
        2 * Real.Gamma (1 + α) := by
      calc
        |(f x).val - (f (P.pts (P.cellIdx x).castSucc)).val| * (h / 4)
          ≤ |(f x).val - (f (P.pts (P.cellIdx x).castSucc)).val| *
              (P.pts (P.cellIdx x).succ - x) := by gcongr
        _ < 2 * Real.Gamma (1 + α) := by
            rw [← mul_lt_mul_iff_right₀ (inv_pos.mpr hΓ_pos)]
            simpa [mul_assoc, mul_left_comm, mul_comm, hΓ_pos.ne'] using hdiff_norm
    exact (lt_div_iff₀ (by positivity : 0 < h / 4)).mpr hfx_diff
  by_cases hright : h / 4 ≤ P₁.pts j₁.succ - x
  · have hbd := helper_bound P₁ hh_lt_δ hS_P₁ hright
    have hnode : |(f (P₁.pts j₁.castSucc)).val| ≤ max M₁ M₂ :=
      (Finset.le_sup' (fun i : Fin (P₁.n + 1) ↦ |(f (P₁.pts i)).val|)
        (Finset.mem_univ _)).trans (le_max_left _ _)
    have htri : |(f x).val| ≤ |(f (P₁.pts j₁.castSucc)).val| +
        |(f x).val - (f (P₁.pts j₁.castSucc)).val| := by
      have := abs_add_le ((f (P₁.pts j₁.castSucc)).val) ((f x).val - (f (P₁.pts j₁.castSucc)).val)
      simpa [add_sub_cancel] using this
    linarith
  · have hlt_w : P₁.pts j₁.succ - x < h / 4 := not_le.mp hright
    have hpts1_succ : P₁.pts j₁.succ = a + (((j₁ : ℕ) : ℝ) + 1) * h := by
      change a + (((j₁.succ : ℕ) : ℝ)) * ((b - a) / (N : ℝ)) = _
      simp [Fin.val_succ, h]
    have hj1_lt : (j₁ : ℕ) + 1 < N := by
      have h1 : a + (((j₁ : ℕ) : ℝ) + 1) * h < x + h / 4 := by linarith
      have h2 : x + h / 4 ≤ c + h / 4 := by linarith [hx.2]
      have h3 : c + h / 4 < b - 7 * h / 4 := by linarith
      have h4 : b - 7 * h / 4 < a + (N : ℝ) * h := by linarith
      have h5 : (((j₁ : ℕ) : ℝ) + 1) * h < (N : ℝ) * h := by linarith
      have h6 : (((j₁ : ℕ) : ℝ) + 1) < (N : ℝ) := (mul_lt_mul_iff_left₀ hh_pos).mp h5
      exact_mod_cast h6
    let m : Fin P₂.n := ⟨(j₁ : ℕ) + 1, by dsimp [P₂]; omega⟩
    have hm_left : P₂.pts m.castSucc = a + (((j₁ : ℕ) : ℝ) + 1 / 2) * h := by
      change pts₂Fun ⟨(j₁ : ℕ) + 1, by omega⟩ = _
      have h1 : ¬ ((j₁ : ℕ) + 1 = 0) := by omega
      have h2 : ¬ ((j₁ : ℕ) + 1 = N + 1) := by omega
      simp only [pts₂Fun, h1, h2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    have hm_right : P₂.pts m.succ = a + (((j₁ : ℕ) : ℝ) + 3 / 2) * h := by
      change pts₂Fun ⟨(j₁ : ℕ) + 2, by omega⟩ = _
      have h1 : ¬ ((j₁ : ℕ) + 2 = 0) := by omega
      have h2 : ¬ ((j₁ : ℕ) + 2 = N + 1) := by omega
      simp only [pts₂Fun, h1, h2, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
      ring
    have hx_gt_left : P₂.pts m.castSucc < x := by linarith
    have hx_lt_right : x < P₂.pts m.succ := by linarith [hm₁.2]
    have hi₂_eq : P₂.cellIdx x = m := by
      let i₂ := P₂.cellIdx x
      have hi₂_mem := P₂.mem_Icc_cellIdx hx_ab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : i₂.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
        have hpts_le := P₂.monotone hle
        linarith [hi₂_mem.2]
      · have hle : m.succ ≤ i₂.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
        have hpts_le := P₂.monotone hle
        linarith [hi₂_mem.1]
    have hwidth₂ : h / 4 ≤ P₂.pts (P₂.cellIdx x).succ - x := by
      rw [hi₂_eq, hm_right]
      linarith [hm₁.2]
    have hbd := helper_bound P₂ hP₂_lt hS_P₂ hwidth₂
    have hnode : |(f (P₂.pts (P₂.cellIdx x).castSucc)).val| ≤ max M₁ M₂ :=
      (Finset.le_sup' (fun i : Fin (P₂.n + 1) ↦ |(f (P₂.pts i)).val|)
        (Finset.mem_univ _)).trans (le_max_right _ _)
    have htri : |(f x).val| ≤ |(f (P₂.pts (P₂.cellIdx x).castSucc)).val| +
        |(f x).val - (f (P₂.pts (P₂.cellIdx x).castSucc)).val| := by
      have := abs_add_le ((f (P₂.pts (P₂.cellIdx x).castSucc)).val)
        ((f x).val - (f (P₂.pts (P₂.cellIdx x).castSucc)).val)
      simpa [add_sub_cancel] using this
    linarith

/-- Any symmetric locally fractionally integrable function `w` on `[a, b]` (`a ≤ b`, `-1 < α`,
`w (a + b - x) = w x` for `x ∈ [a, b]`) is bounded on `[a, b]`. -/
theorem bdd_of_hasLocalFracIntegral_symm {α : ℝ} (hα : -1 < α) {w : ℝ → FractalReal α}
    {L : FractalReal α} {a b : ℝ} (hab : a ≤ b)
    (hsymm : ∀ x ∈ Icc a b, w (a + b - x) = w x)
    (hw : HasLocalFracIntegral α w L a b) :
    ∃ M : ℝ, ∀ x ∈ Icc a b, |(w x).val| ≤ M := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨|(w a).val|, fun x hx ↦ ?_⟩
    have hx_eq : x = a := le_antisymm hx.2 hx.1
    subst hx_eq
    exact le_rfl
  · have hcb : (a + b) / 2 < b := by linarith
    obtain ⟨M, hM⟩ := bdd_of_hasLocalFracIntegral_Icc_left hα hlt hcb hw
    refine ⟨M, fun x hx ↦ ?_⟩
    by_cases hx_left : x ≤ (a + b) / 2
    · exact hM x ⟨hx.1, hx_left⟩
    · have hrefl_mem : a + b - x ∈ Icc a ((a + b) / 2) := ⟨by linarith [hx.2], by linarith⟩
      have hsymm_x := hsymm x hx
      rw [← hsymm_x]
      exact hM (a + b - x) hrefl_mem

/-! ### Reflection symmetry for integrable functions -/

/-- When both `f` and `x ↦ f (a + b - x)` are locally fractionally integrable on `[a, b]`,
${}_a I_b^{(\alpha)} f(a + b - x) = {}_a I_b^{(\alpha)} f(x)$. -/
theorem hasLocalFracIntegral_comp_symm_eq {α : ℝ} {f : ℝ → FractalReal α}
    {L₁ L₂ : FractalReal α} {a b : ℝ}
    (h₁ : HasLocalFracIntegral α f L₁ a b)
    (h₂ : HasLocalFracIntegral α (fun x ↦ f (a + b - x)) L₂ a b) :
    L₂ = L₁ := by
  suffices H : ∀ {u v : ℝ} {M₁ M₂ : FractalReal α}, u ≤ v →
      HasLocalFracIntegral α f M₁ u v →
      HasLocalFracIntegral α (fun x ↦ f (u + v - x)) M₂ u v →
      M₂ = M₁ by
    rcases le_total a b with hab | hba
    · exact H hab h₁ h₂
    · have h1' := h₁.symm
      have h2' : HasLocalFracIntegral α (fun x ↦ f (b + a - x)) (-L₂) b a := by
        simpa only [add_comm] using h₂.symm
      exact neg_inj.mp (H hba h1' h2')
  intro u v M₁ M₂ huv hM₁ hM₂
  rw [hasLocalFracIntegral_of_le huv] at hM₁ hM₂
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hP₁⟩ := hM₁ (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, hP₂⟩ := hM₂ (ε / 3) (by linarith)
  let K0 : ℝ := |(Real.Gamma (1 + α))⁻¹ * ((f v).val - (f u).val)|
  let δ := min (min δ₁ δ₂) (if K0 = 0 then 1 else (ε / 3) / K0)
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min hδ₁ hδ₂) ?_
    split_ifs with hK0
    · exact one_pos
    · exact div_pos (by linarith) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hK0))
  obtain ⟨K, hmesh_lt⟩ := exists_uniform_mesh_lt huv hδ_pos
  let N : ℕ := K + 1
  let P := IntervalSubdivision.uniform huv N (Nat.succ_pos K)
  have hd1 := hP₁ P (hmesh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hd2 := hP₂ P (hmesh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  let h : ℝ := (v - u) / (N : ℝ)
  have hh_eq : P.mesh = h := IntervalSubdivision.mesh_uniform huv N (Nat.succ_pos K)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  have hpts_refl : ∀ i : Fin N, u + v - P.pts i.castSucc = P.pts (Fin.rev i).succ := by
    intro i
    change u + v - (u + (i : ℝ) * h) = u + (((Fin.rev i).succ : ℕ) : ℝ) * h
    have hrev_succ : ((Fin.rev i).succ : ℕ) = N - (i : ℕ) := by
      simp only [Fin.val_succ, Fin.val_rev]
      omega
    rw [hrev_succ, Nat.cast_sub i.isLt.le]
    have hNh : (N : ℝ) * h = v - u := by simp [h, mul_div_cancel₀ _ hN0]
    linarith
  have hdiff_sums :
      (localFracLeftSum α (fun x ↦ f (u + v - x)) P).val - (localFracLeftSum α f P).val =
        (Real.Gamma (1 + α))⁻¹ * ((f v).val - (f u).val) * h := by
    have hcell : ∀ j : Fin N, P.pts j.succ - P.pts j.castSucc = h := fun j ↦ by
      change (u + ((j.succ : ℕ) : ℝ) * h) - (u + ((j.castSucc : ℕ) : ℝ) * h) = h
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    simp only [localFracLeftSum_def, FractalReal.val_smul, FractalReal.val_sum,
      FractalReal.val_mul, FractalReal.val_ofReal]
    have hsum1 :
        ∑ i : Fin N, (f (u + v - P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) =
          (∑ i : Fin N, (f (u + v - P.pts i.castSucc)).val) * h := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcell i]
    have hsum2 :
        ∑ i : Fin N, (f (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) =
          (∑ i : Fin N, (f (P.pts i.castSucc)).val) * h := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcell i]
    change (Real.Gamma (1 + α))⁻¹ *
        ∑ i : Fin N, (f (u + v - P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) -
      (Real.Gamma (1 + α))⁻¹ *
        ∑ i : Fin N, (f (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) = _
    rw [hsum1, hsum2, ← mul_sub, ← sub_mul]
    have hswap : ∑ i : Fin N, (f (u + v - P.pts i.castSucc)).val =
        ∑ i : Fin N, (f (P.pts i.succ)).val := by
      have h1 : ∀ i : Fin N, (f (u + v - P.pts i.castSucc)).val =
          (f (P.pts (Fin.rev i).succ)).val := fun i ↦ by rw [hpts_refl i]
      simp_rw [h1]
      exact Fintype.sum_equiv Fin.revPerm _ (fun j ↦ (f (P.pts j.succ)).val) fun _ ↦ rfl
    have htele : ∑ i : Fin N, (f (P.pts i.succ)).val - ∑ i : Fin N, (f (P.pts i.castSucc)).val =
        (f v).val - (f u).val := by
      rw [← Finset.sum_sub_distrib]
      have ht := sum_sub_adjacent N (fun j ↦ (f (P.pts j)).val)
      have h0 : P.pts (0 : Fin (N + 1)) = u := P.pts_zero
      have hN : P.pts (Fin.last N) = v := P.pts_last
      exact ht.trans (by rw [h0, hN])
    rw [hswap, htele]
    ring
  have hnorm_diff_sums : ‖localFracLeftSum α (fun x ↦ f (u + v - x)) P -
      localFracLeftSum α f P‖ ≤ ε / 3 := by
    rw [FractalReal.norm_eq_abs_val, FractalReal.val_sub, hdiff_sums, abs_mul]
    have hh_nn : 0 ≤ h := hh_eq ▸ P.mesh_nonneg
    rw [abs_of_nonneg hh_nn]
    by_cases hK0 : K0 = 0
    · have h0 : |(Real.Gamma (1 + α))⁻¹ * ((f v).val - (f u).val)| = 0 := hK0
      rw [h0, zero_mul]
      linarith
    · have hK0_pos : 0 < K0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hK0)
      have hh_lt : h < (ε / 3) / K0 := by
        have h1 : P.mesh < if K0 = 0 then 1 else (ε / 3) / K0 :=
          hmesh_lt.trans_le (min_le_right _ _)
        simpa [hh_eq, hK0] using h1
      calc
        K0 * h ≤ K0 * ((ε / 3) / K0) := mul_le_mul_of_nonneg_left hh_lt.le hK0_pos.le
        _ = ε / 3 := mul_div_cancel₀ _ hK0
  calc
    dist M₂ M₁ = ‖M₂ - M₁‖ := dist_eq_norm _ _
    _ = ‖(localFracLeftSum α f P - M₁) - (localFracLeftSum α (fun x ↦ f (u + v - x)) P - M₂) +
        (localFracLeftSum α (fun x ↦ f (u + v - x)) P - localFracLeftSum α f P)‖ := by
      congr 1; abel
    _ ≤ ‖(localFracLeftSum α f P - M₁) -
          (localFracLeftSum α (fun x ↦ f (u + v - x)) P - M₂)‖ +
        ‖localFracLeftSum α (fun x ↦ f (u + v - x)) P - localFracLeftSum α f P‖ :=
      norm_add_le _ _
    _ ≤ (‖localFracLeftSum α f P - M₁‖ +
          ‖localFracLeftSum α (fun x ↦ f (u + v - x)) P - M₂‖) +
        ‖localFracLeftSum α (fun x ↦ f (u + v - x)) P - localFracLeftSum α f P‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := by linarith
    _ = ε := by ring

/-- Reflection invariance for `localFracIntegral` when both `f` and `x ↦ f (a + b - x)` are
locally fractionally integrable on `[a, b]`. -/
theorem localFracIntegral_comp_symm_eq {α : ℝ} {f : ℝ → FractalReal α} {a b : ℝ}
    (h₁ : IsLocalFracIntegrable α f a b)
    (h₂ : IsLocalFracIntegrable α (fun x ↦ f (a + b - x)) a b) :
    localFracIntegral α (fun x ↦ f (a + b - x)) a b = localFracIntegral α f a b :=
  hasLocalFracIntegral_comp_symm_eq h₁.hasLocalFracIntegral h₂.hasLocalFracIntegral

/-! ### Interval restriction, additivity, and product integrability -/

/-- Cauchy criterion: if `localFracLeftSum α f P` is Cauchy as `P.mesh → 0` on `[u, v]`
(`u ≤ v`), then `IsLocalFracIntegrable α f u v`. -/
private theorem isLocalFracIntegrable_of_cauchy {α : ℝ} {f : ℝ → FractalReal α}
    {u v : ℝ} (huv : u ≤ v)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ P₁ P₂ : IntervalSubdivision u v, P₁.mesh < δ → P₂.mesh < δ →
        ‖localFracLeftSum α f P₁ - localFracLeftSum α f P₂‖ < ε) :
    IsLocalFracIntegrable α f u v := by
  let seq : ℕ → FractalReal α := fun k ↦
    localFracLeftSum α f (IntervalSubdivision.uniform huv (k + 1) (Nat.succ_pos k))
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hP⟩ := hcauchy ε hε
    have htend := IntervalSubdivision.tendsto_mesh_uniform huv
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend δ hδ
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_lt : (IntervalSubdivision.uniform huv (m + 1) (Nat.succ_pos m)).mesh < δ := by
      have := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (IntervalSubdivision.mesh_nonneg _)] at this
    have hn_lt : (IntervalSubdivision.uniform huv (n + 1) (Nat.succ_pos n)).mesh < δ := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (IntervalSubdivision.mesh_nonneg _)] at this
    rw [dist_eq_norm]
    exact hP _ _ hm_lt hn_lt
  have hseqR_cauchy : CauchySeq (fun k ↦ (seq k).val) := by
    rw [Metric.cauchySeq_iff] at hseq_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hseq_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa [Real.dist_eq, FractalReal.dist_eq_abs_val] using hN m hm n hn
  obtain ⟨L0, hL0⟩ := cauchySeq_tendsto_of_complete hseqR_cauchy
  let L : FractalReal α := FractalReal.ofReal α L0
  have hL : Tendsto seq atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at hL0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hL0 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [L, Real.dist_eq, FractalReal.dist_eq_abs_val] using hN n hn
  refine ⟨L, (hasLocalFracIntegral_of_le huv).mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hP⟩ := hcauchy (ε / 2) (half_pos hε)
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N₁, hN₁⟩ := hL (ε / 2) (half_pos hε)
  have htend := IntervalSubdivision.tendsto_mesh_uniform huv
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₂, hN₂⟩ := htend δ hδ
  let k := max N₁ N₂
  let Pk := IntervalSubdivision.uniform huv (k + 1) (Nat.succ_pos k)
  have hPk_mesh : Pk.mesh < δ := by
    have := hN₂ k (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (IntervalSubdivision.mesh_nonneg _)] at this
  have hPk_L : ‖localFracLeftSum α f Pk - L‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hN₁ k (le_max_left _ _)
  refine ⟨δ, hδ, fun P hPm ↦ ?_⟩
  calc
    ‖localFracLeftSum α f P - L‖
      = ‖(localFracLeftSum α f P - localFracLeftSum α f Pk) + (localFracLeftSum α f Pk - L)‖ := by
        congr 1; abel
    _ ≤ ‖localFracLeftSum α f P - localFracLeftSum α f Pk‖ + ‖localFracLeftSum α f Pk - L‖ :=
      norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hP P Pk hPm hPk_mesh) hPk_L
    _ = ε := add_halves ε

/-- Subinterval restriction: if `f` is locally fractionally integrable on `[a, b]` and
`a ≤ u ≤ v ≤ b`, then `f` is locally fractionally integrable on `[u, v]`. -/
theorem IsLocalFracIntegrable.mono_Icc {α : ℝ} {f : ℝ → FractalReal α} {a b u v : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hf : IsLocalFracIntegrable α f a b) :
    IsLocalFracIntegrable α f u v := by
  obtain ⟨L, hL⟩ := hf
  rw [hasLocalFracIntegral_of_le (hau.trans (huv.trans hvb))] at hL
  refine isLocalFracIntegrable_of_cauchy huv fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hP⟩ := hL (ε / 2) (half_pos hε)
  obtain ⟨KL, hQL_mesh⟩ := exists_uniform_mesh_lt hau hδ
  obtain ⟨KR, hQR_mesh⟩ := exists_uniform_mesh_lt hvb hδ
  let QL := IntervalSubdivision.uniform hau (KL + 1) (Nat.succ_pos KL)
  let QR := IntervalSubdivision.uniform hvb (KR + 1) (Nat.succ_pos KR)
  refine ⟨δ, hδ, fun P₁ P₂ hP₁ hP₂ ↦ ?_⟩
  let R₁ := joinSubdivision (joinSubdivision QL P₁) QR
  let R₂ := joinSubdivision (joinSubdivision QL P₂) QR
  have hR₁_mesh : R₁.mesh < δ :=
    (mesh_joinSubdivision_le _ _).trans_lt (max_lt
      ((mesh_joinSubdivision_le _ _).trans_lt (max_lt hQL_mesh hP₁)) hQR_mesh)
  have hR₂_mesh : R₂.mesh < δ :=
    (mesh_joinSubdivision_le _ _).trans_lt (max_lt
      ((mesh_joinSubdivision_le _ _).trans_lt (max_lt hQL_mesh hP₂)) hQR_mesh)
  have hsum_eq : localFracLeftSum α f P₁ - localFracLeftSum α f P₂ =
      localFracLeftSum α f R₁ - localFracLeftSum α f R₂ := by
    simp only [R₁, R₂, localFracLeftSum_joinSubdivision]
    abel
  rw [hsum_eq]
  calc
    ‖localFracLeftSum α f R₁ - localFracLeftSum α f R₂‖
      = ‖(localFracLeftSum α f R₁ - L) - (localFracLeftSum α f R₂ - L)‖ := by congr 1; abel
    _ ≤ ‖localFracLeftSum α f R₁ - L‖ + ‖localFracLeftSum α f R₂ - L‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hP R₁ hR₁_mesh) (hP R₂ hR₂_mesh)
    _ = ε := add_halves ε

/-- `IsLocalFracIntegrable` implies `IsLocalFracIntegrableOn` (`f ∈ I_x^{(α)}[a, b]`) when
`a ≤ b`. -/
theorem IsLocalFracIntegrable.isLocalFracIntegrableOn {α : ℝ} {f : ℝ → FractalReal α}
    {a b : ℝ} (_hab : a ≤ b) (hf : IsLocalFracIntegrable α f a b) :
    IsLocalFracIntegrableOn α f a b :=
  fun _ hx ↦ hf.mono_Icc le_rfl hx.1 hx.2

/-- Additivity across a split point `a ≤ c ≤ b` for bounded functions:
`${}_a I_c^{(\alpha)} f = L_1` and `${}_c I_b^{(\alpha)} f = L_2` imply
`${}_a I_b^{(\alpha)} f = L_1 + L_2`. -/
theorem HasLocalFracIntegral.trans_of_le_of_bdd {α : ℝ} {f : ℝ → FractalReal α}
    {L₁ L₂ : FractalReal α} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |(f x).val| ≤ M)
    (h₁ : HasLocalFracIntegral α f L₁ a c) (h₂ : HasLocalFracIntegral α f L₂ c b) :
    HasLocalFracIntegral α f (L₁ + L₂) a b := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a ⟨le_rfl, hac.trans hcb⟩)
  have hab : a ≤ b := hac.trans hcb
  rw [hasLocalFracIntegral_of_le hac] at h₁
  rw [hasLocalFracIntegral_of_le hcb] at h₂
  rw [hasLocalFracIntegral_of_le hab]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁ (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂ (ε / 3) (by linarith)
  let K : ℝ := |(Real.Gamma (1 + α))⁻¹| * (2 * M)
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) (by linarith)
  let δ := min (min δ₁ δ₂) (if K = 0 then 1 else (ε / 3) / K)
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min hδ₁ hδ₂) ?_
    split_ifs with hK
    · exact one_pos
    · exact div_pos (by linarith) (lt_of_le_of_ne hK0 (Ne.symm hK))
  refine ⟨δ, hδ_pos, fun P hPm ↦ ?_⟩
  have hc_mem : c ∈ Icc a b := ⟨hac, hcb⟩
  have hL_mesh : (splitLeftSubdivision P hc_mem).mesh < δ₁ :=
    (mesh_splitLeftSubdivision_le P hc_mem).trans_lt
      (hPm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hR_mesh : (splitRightSubdivision P hc_mem).mesh < δ₂ :=
    (mesh_splitRightSubdivision_le P hc_mem).trans_lt
      (hPm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hL_err : ‖localFracLeftSum α f (splitLeftSubdivision P hc_mem) - L₁‖ < ε / 3 :=
    hP₁ _ hL_mesh
  have hR_err : ‖localFracLeftSum α f (splitRightSubdivision P hc_mem) - L₂‖ < ε / 3 :=
    hP₂ _ hR_mesh
  have hins_err : ‖localFracLeftSum α f (insertPtSubdivision P hc_mem) -
      localFracLeftSum α f P‖ ≤ ε / 3 := by
    rw [localFracLeftSum_insertPtSubdivision]
    rw [FractalReal.norm_eq_abs_val, FractalReal.val_smul, FractalReal.val_mul,
      FractalReal.val_sub, FractalReal.val_ofReal, abs_mul, abs_mul]
    have hc_le : c ≤ P.pts (P.cellIdx c).succ := (P.mem_Icc_cellIdx hc_mem).2
    have hpt_mem : P.pts (P.cellIdx c).castSucc ∈ Icc a b := P.pts_mem_Icc _
    have hdiff_le : |(f c).val - (f (P.pts (P.cellIdx c).castSucc)).val| ≤ 2 * M := by
      have h1 := hM c hc_mem
      have h2 := hM _ hpt_mem
      have := abs_sub ((f c).val) ((f (P.pts (P.cellIdx c).castSucc)).val)
      linarith
    have hlen_le : |P.pts (P.cellIdx c).succ - c| ≤ P.mesh := by
      rw [abs_of_nonneg (sub_nonneg.mpr hc_le)]
      exact (sub_le_sub_left (P.mem_Icc_cellIdx hc_mem).1 _).trans (P.sub_le_mesh _)
    have hbound_K : |(Real.Gamma (1 + α))⁻¹| *
        (|(f c).val - (f (P.pts (P.cellIdx c).castSucc)).val| *
          |P.pts (P.cellIdx c).succ - c|) ≤ K * P.mesh := by
      calc
        |(Real.Gamma (1 + α))⁻¹| *
            (|(f c).val - (f (P.pts (P.cellIdx c).castSucc)).val| *
              |P.pts (P.cellIdx c).succ - c|)
          ≤ |(Real.Gamma (1 + α))⁻¹| * (2 * M * P.mesh) := by
            gcongr
        _ = K * P.mesh := by ring
    refine hbound_K.trans ?_
    by_cases hK : K = 0
    · rw [hK, zero_mul]
      linarith
    · have hPm_K : P.mesh < (ε / 3) / K := by
        have h1 := hPm.trans_le (min_le_right _ _)
        simpa [hK] using h1
      have hK_pos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hK)
      calc
        K * P.mesh ≤ K * ((ε / 3) / K) := mul_le_mul_of_nonneg_left hPm_K.le hK_pos.le
        _ = ε / 3 := mul_div_cancel₀ _ hK
  have hcomb : localFracLeftSum α f P - (L₁ + L₂) =
      -(localFracLeftSum α f (insertPtSubdivision P hc_mem) - localFracLeftSum α f P) +
        ((localFracLeftSum α f (splitLeftSubdivision P hc_mem) - L₁) +
         (localFracLeftSum α f (splitRightSubdivision P hc_mem) - L₂)) := by
    rw [localFracLeftSum_split_add]
    abel
  calc
    ‖localFracLeftSum α f P - (L₁ + L₂)‖
      = ‖-(localFracLeftSum α f (insertPtSubdivision P hc_mem) - localFracLeftSum α f P) +
          ((localFracLeftSum α f (splitLeftSubdivision P hc_mem) - L₁) +
           (localFracLeftSum α f (splitRightSubdivision P hc_mem) - L₂))‖ := by rw [hcomb]
    _ ≤ ‖-(localFracLeftSum α f (insertPtSubdivision P hc_mem) - localFracLeftSum α f P)‖ +
          ‖(localFracLeftSum α f (splitLeftSubdivision P hc_mem) - L₁) +
           (localFracLeftSum α f (splitRightSubdivision P hc_mem) - L₂)‖ := norm_add_le _ _
    _ ≤ ‖localFracLeftSum α f (insertPtSubdivision P hc_mem) - localFracLeftSum α f P‖ +
          (‖localFracLeftSum α f (splitLeftSubdivision P hc_mem) - L₁‖ +
           ‖localFracLeftSum α f (splitRightSubdivision P hc_mem) - L₂‖) := by
        rw [norm_neg]
        gcongr
        exact norm_add_le _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- Changing values of a function on a finite set `S : Finset ℝ` preserves `HasLocalFracIntegral`.
-/
private theorem HasLocalFracIntegral.congr_finset {α : ℝ} {f₁ f₂ : ℝ → FractalReal α}
    {L : FractalReal α} {a b : ℝ} (hab : a ≤ b) (S : Finset ℝ)
    (hagree : ∀ x ∈ Icc a b, x ∉ S → f₁ x = f₂ x)
    (hf₁ : HasLocalFracIntegral α f₁ L a b) :
    HasLocalFracIntegral α f₂ L a b := by
  rw [hasLocalFracIntegral_of_le hab] at hf₁ ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hP₁⟩ := hf₁ (ε / 2) (half_pos hε)
  let M : ℝ := ∑ s ∈ S, |(f₂ s).val - (f₁ s).val|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K : ℝ := |(Real.Gamma (1 + α))⁻¹| * M
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) hM0
  let δ := min δ₁ (if K = 0 then 1 else (ε / 2) / K)
  have hδ_pos : 0 < δ := by
    refine lt_min hδ₁ ?_
    split_ifs with hK
    · exact one_pos
    · exact div_pos (half_pos hε) (lt_of_le_of_ne hK0 (Ne.symm hK))
  refine ⟨δ, hδ_pos, fun P hPm ↦ ?_⟩
  let A : Finset (Fin P.n) := Finset.univ.filter fun i : Fin P.n ↦ P.pts i.castSucc < P.pts i.succ
  have hinj : Set.InjOn (fun i : Fin P.n ↦ P.pts i.castSucc) (A : Set (Fin P.n)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      have hpts := P.monotone hle
      linarith [hi.2]
    · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
      have hpts := P.monotone hle
      linarith [hj.2]
  have hdiff_sum : ‖localFracLeftSum α f₂ P - localFracLeftSum α f₁ P‖ ≤ K * P.mesh := by
    rw [FractalReal.norm_eq_abs_val, FractalReal.val_sub, localFracLeftSum_def,
      localFracLeftSum_def]
    simp only [FractalReal.val_smul, FractalReal.val_sum, FractalReal.val_mul,
      FractalReal.val_ofReal, ← mul_sub, abs_mul]
    have hsum_le : |∑ i : Fin P.n, (f₂ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) -
        ∑ i : Fin P.n, (f₁ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc)| ≤
        M * P.mesh := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin P.n,
          |(f₂ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) -
            (f₁ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc)| ≤
            if i ∈ A ∧ P.pts i.castSucc ∈ S then
              |(f₂ (P.pts i.castSucc)).val - (f₁ (P.pts i.castSucc)).val| * P.mesh
            else 0 := by
        intro i
        have hlen_nn : 0 ≤ P.pts i.succ - P.pts i.castSucc := P.sub_nonneg_pts i
        have hlen_lt_or : P.pts i.castSucc = P.pts i.succ ∨ P.pts i.castSucc < P.pts i.succ :=
          eq_or_lt_of_le (P.pts_castSucc_le_succ i)
        rcases hlen_lt_or with heq | hlt
        · rw [heq, sub_self, mul_zero, mul_zero, sub_self, abs_zero]
          split_ifs
          · exact mul_nonneg (abs_nonneg _) P.mesh_nonneg
          · exact le_rfl
        · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          by_cases hiS : P.pts i.castSucc ∈ S
          · simp only [hiA, hiS, and_self, ↓reduceIte]
            rw [← sub_mul, abs_mul, abs_of_nonneg hlen_nn]
            exact mul_le_mul_of_nonneg_left (P.sub_le_mesh i) (abs_nonneg _)
          · have heqf := hagree (P.pts i.castSucc) (P.pts_mem_Icc i.castSucc) hiS
            simp [hiA, hiS, heqf]
      calc
        |∑ i : Fin P.n, ((f₂ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) -
            (f₁ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc))|
          ≤ ∑ i : Fin P.n, |(f₂ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) -
              (f₁ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin P.n, (if i ∈ A ∧ P.pts i.castSucc ∈ S then
              |(f₂ (P.pts i.castSucc)).val - (f₁ (P.pts i.castSucc)).val| * P.mesh else 0) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i ∈ A.filter (fun i : Fin P.n ↦ P.pts i.castSucc ∈ S),
              |(f₂ (P.pts i.castSucc)).val - (f₁ (P.pts i.castSucc)).val|) * P.mesh := by
            rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hmemA : i ∈ A ↔ P.pts i.castSucc < P.pts i.succ := by
              simp [A]
            by_cases hlt : P.pts i.castSucc < P.pts i.succ <;>
              by_cases hiS : P.pts i.castSucc ∈ S <;>
              simp [hmemA, hlt, hiS]
        _ ≤ M * P.mesh := by
            refine mul_le_mul_of_nonneg_right ?_ P.mesh_nonneg
            have himage : ∑ i ∈ A.filter (fun i : Fin P.n ↦ P.pts i.castSucc ∈ S),
                  |(f₂ (P.pts i.castSucc)).val - (f₁ (P.pts i.castSucc)).val| =
                ∑ s ∈ (A.filter (fun i : Fin P.n ↦ P.pts i.castSucc ∈ S)).image
                  (fun i : Fin P.n ↦ P.pts i.castSucc), |(f₂ s).val - (f₁ s).val| := by
              refine (Finset.sum_image (f := fun s ↦ |(f₂ s).val - (f₁ s).val|) ?_).symm
              intro i hi j hj hij
              exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
            rw [himage]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
            intro s hs
            rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
            exact (Finset.mem_filter.mp hi).2
    calc
      |(Real.Gamma (1 + α))⁻¹| * |∑ i : Fin P.n,
          (f₂ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) -
          ∑ i : Fin P.n, (f₁ (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc)|
        ≤ |(Real.Gamma (1 + α))⁻¹| * (M * P.mesh) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = K * P.mesh := by ring
  have hK_mesh : K * P.mesh ≤ ε / 2 := by
    by_cases hK : K = 0
    · rw [hK, zero_mul]
      exact (half_pos hε).le
    · have hK_pos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hK)
      have hPm_K : P.mesh < (ε / 2) / K := by
        have h1 := hPm.trans_le (min_le_right _ _)
        simpa [hK] using h1
      calc
        K * P.mesh ≤ K * ((ε / 2) / K) := mul_le_mul_of_nonneg_left hPm_K.le hK_pos.le
        _ = ε / 2 := mul_div_cancel₀ _ hK
  have hf1_err : ‖localFracLeftSum α f₁ P - L‖ < ε / 2 :=
    hP₁ P (hPm.trans_le (min_le_left _ _))
  calc
    ‖localFracLeftSum α f₂ P - L‖
      = ‖(localFracLeftSum α f₂ P - localFracLeftSum α f₁ P) +
          (localFracLeftSum α f₁ P - L)‖ := by congr 1; abel
    _ ≤ ‖localFracLeftSum α f₂ P - localFracLeftSum α f₁ P‖ + ‖localFracLeftSum α f₁ P - L‖ :=
      norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private theorem HasLocalFracIntegral.finset_sum {ι : Type*} (s : Finset ι)
    {α : ℝ} {f : ι → ℝ → FractalReal α} {L : ι → FractalReal α} {a b : ℝ}
    (hf : ∀ k ∈ s, HasLocalFracIntegral α (f k) (L k) a b) :
    HasLocalFracIntegral α (fun x ↦ ∑ k ∈ s, f k x) (∑ k ∈ s, L k) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasLocalFracIntegral_const α 0 a b
  | insert k s hk ih =>
    have hk_int := hf k (Finset.mem_insert_self _ _)
    have hs_int := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hk] using hk_int.add hs_int

/-- For bounded `w` locally fractionally integrable on `[a, b]` and `a ≤ u ≤ v ≤ b`, the
restriction `fun x ↦ if x ∈ Ico u v then w x else 0` is locally fractionally integrable on
`[a, b]`. -/
private theorem isLocalFracIntegrable_indicator_Ico_mul {α : ℝ} {w : ℝ → FractalReal α}
    {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hw_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |(w x).val| ≤ M)
    (hw_int : IsLocalFracIntegrable α w a b) :
    IsLocalFracIntegrable α (fun x ↦ if x ∈ Ico u v then w x else 0) a b := by
  obtain ⟨M, hM⟩ := hw_bdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a ⟨le_rfl, hau.trans (huv.trans hvb)⟩)
  let w_uv : ℝ → FractalReal α := fun x ↦ if x ∈ Ico u v then w x else 0
  have hw_uv_bdd : ∀ {x y : ℝ}, a ≤ x → y ≤ b → ∃ M' : ℝ, ∀ z ∈ Icc x y, |(w_uv z).val| ≤ M' := by
    intro x y hx hy
    refine ⟨M, fun z hz ↦ ?_⟩
    dsimp only [w_uv]
    split_ifs
    · exact hM z ⟨hx.trans hz.1, hz.2.trans hy⟩
    · simpa using hM0
  have h0_au : HasLocalFracIntegral α (fun _ ↦ (0 : FractalReal α)) 0 a u := by
    simpa using hasLocalFracIntegral_const α 0 a u
  have hint_au : HasLocalFracIntegral α w_uv 0 a u := by
    refine h0_au.congr_finset hau {u} (fun z hz hzu ↦ ?_)
    have hne : z ≠ u := fun h ↦ hzu (by simp [h])
    have hlt : z < u := lt_of_le_of_ne hz.2 hne
    have hnot : ¬ (z ∈ Ico u v) := fun hmem ↦ hlt.not_ge hmem.1
    simp only [w_uv, hnot, ↓reduceIte]
  obtain ⟨Luv, hLuv⟩ := hw_int.mono_Icc hau huv hvb
  have hint_uv : HasLocalFracIntegral α w_uv Luv u v := by
    refine hLuv.congr_finset huv {v} (fun z hz hzv ↦ ?_)
    have hne : z ≠ v := fun h ↦ hzv (by simp [h])
    have hlt : z < v := lt_of_le_of_ne hz.2 hne
    have hmem : z ∈ Ico u v := ⟨hz.1, hlt⟩
    simp only [w_uv, hmem, ↓reduceIte]
  have h0_vb : HasLocalFracIntegral α (fun _ ↦ (0 : FractalReal α)) 0 v b := by
    simpa using hasLocalFracIntegral_const α 0 v b
  have hint_vb : HasLocalFracIntegral α w_uv 0 v b := by
    refine h0_vb.congr_finset hvb {v} (fun z hz _ ↦ ?_)
    have hnot : ¬ (z ∈ Ico u v) := fun hmem ↦ hmem.2.not_ge hz.1
    simp only [w_uv, hnot, ↓reduceIte]
  have hint_av : HasLocalFracIntegral α w_uv (0 + Luv) a v :=
    hint_au.trans_of_le_of_bdd hau huv (hw_uv_bdd le_rfl hvb) hint_uv
  exact ⟨(0 + Luv) + 0, hint_av.trans_of_le_of_bdd (hau.trans huv) hvb (hw_uv_bdd le_rfl le_rfl)
    hint_vb⟩

private lemma sum_non_Icc_le {a b c d : ℝ} (P : IntervalSubdivision a b) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) (hca_mesh : P.mesh ≤ c - a) (hbd_mesh : P.mesh ≤ b - d) :
    ∑ i : Fin P.n, (if ¬ (P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d) then
        (P.pts i.succ - P.pts i.castSucc) else 0) ≤ 2 * ((c - a) + (b - d)) := by
  have hsplit : ∀ i : Fin P.n,
      (if ¬ (P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d) then
          (P.pts i.succ - P.pts i.castSucc) else 0) ≤
        (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0) +
        (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0) := by
    intro i
    have hsub_nn := P.sub_nonneg_pts i
    by_cases hc_i : P.pts i.castSucc < c
    · simp [not_le.mpr hc_i, hc_i]
      split_ifs <;> linarith
    · have hc_le : c ≤ P.pts i.castSucc := not_lt.mp hc_i
      have hc_s : c ≤ P.pts i.succ := hc_le.trans (P.pts_castSucc_le_succ i)
      by_cases hd_s : d < P.pts i.succ
      · simp [hc_i, hd_s, not_le.mpr hd_s]
      · have hd_le : P.pts i.succ ≤ d := not_lt.mp hd_s
        have hd_i : P.pts i.castSucc ≤ d := (P.pts_castSucc_le_succ i).trans hd_le
        have hin : P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d :=
          ⟨⟨hc_le, hd_i⟩, ⟨hc_s, hd_le⟩⟩
        simp [hin, hc_i, hd_s]
  have hleft_sum :
      ∑ i : Fin P.n, (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0) ≤
        2 * (c - a) := by
    have hcell_le : ∀ i : Fin P.n,
        (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0) ≤
          (min c (P.pts i.succ) - min c (P.pts i.castSucc)) +
          (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0) := by
      intro i
      split_ifs with hlt hboth
      · have hle : P.pts i.succ - P.pts i.castSucc ≤ P.mesh := P.sub_le_mesh i
        have hc1 : min c (P.pts i.succ) = c := min_eq_left hboth.2.le
        have hc2 : min c (P.pts i.castSucc) = P.pts i.castSucc := min_eq_right hlt.le
        linarith [P.sub_nonneg_pts i]
      · have hs_le : P.pts i.succ ≤ c := by
          by_contra h
          exact hboth ⟨hlt, not_le.mp h⟩
        rw [min_eq_right hs_le, min_eq_right hlt.le]
        linarith
      · exact add_nonneg (sub_nonneg.mpr (min_le_min_left c (P.pts_castSucc_le_succ i)))
          P.mesh_nonneg
      · exact add_nonneg (sub_nonneg.mpr (min_le_min_left c (P.pts_castSucc_le_succ i))) le_rfl
    have htele :
        ∑ i : Fin P.n, (min c (P.pts i.succ) - min c (P.pts i.castSucc)) = c - a := by
      have ht := sum_sub_adjacent P.n (fun j ↦ min c (P.pts j))
      have hcb : min c b = c := min_eq_left (hcd.trans hdb)
      have hca : min c a = a := min_eq_right hac
      simpa [P.pts_zero, P.pts_last, hcb, hca] using ht
    have hcross_le :
        ∑ i : Fin P.n, (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0) ≤
          P.mesh := by
      let S := Finset.univ.filter fun i : Fin P.n ↦ P.pts i.castSucc < c ∧ c < P.pts i.succ
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hij | hji
        · have h1 : P.pts i.succ ≤ P.pts j.castSucc :=
            P.monotone (Fin.succ_le_castSucc_iff.mpr hij)
          linarith
        · have h1 : P.pts j.succ ≤ P.pts i.castSucc :=
            P.monotone (Fin.succ_le_castSucc_iff.mpr hji)
          linarith
      calc
        ∑ i : Fin P.n, (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0)
          = ∑ i ∈ S, P.mesh := by rw [Finset.sum_filter]
        _ = (S.card : ℝ) * P.mesh := by simp
        _ ≤ 1 * P.mesh := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) P.mesh_nonneg
        _ = P.mesh := one_mul _
    calc
      ∑ i : Fin P.n, (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0)
        ≤ ∑ i : Fin P.n, ((min c (P.pts i.succ) - min c (P.pts i.castSucc)) +
            (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hcell_le i
      _ = (∑ i : Fin P.n, (min c (P.pts i.succ) - min c (P.pts i.castSucc))) +
          ∑ i : Fin P.n, (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0) :=
        Finset.sum_add_distrib
      _ ≤ (c - a) + P.mesh := by rw [htele]; exact add_le_add_right hcross_le _
      _ ≤ (c - a) + (c - a) := add_le_add_right hca_mesh _
      _ = 2 * (c - a) := by ring
  have hright_sum :
      ∑ i : Fin P.n, (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0) ≤
        2 * (b - d) := by
    have hcell_le : ∀ i : Fin P.n,
        (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0) ≤
          (max d (P.pts i.succ) - max d (P.pts i.castSucc)) +
          (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0) := by
      intro i
      split_ifs with hlt hboth
      · have hle : P.pts i.succ - P.pts i.castSucc ≤ P.mesh := P.sub_le_mesh i
        have hd1 : max d (P.pts i.succ) = P.pts i.succ := max_eq_right hlt.le
        have hd2 : max d (P.pts i.castSucc) = d := max_eq_left hboth.1.le
        linarith [P.sub_nonneg_pts i]
      · have hd_le : d ≤ P.pts i.castSucc := by
          by_contra h
          exact hboth ⟨not_le.mp h, hlt⟩
        rw [max_eq_right hlt.le, max_eq_right hd_le]
        linarith
      · exact add_nonneg (sub_nonneg.mpr (max_le_max_left d (P.pts_castSucc_le_succ i)))
          P.mesh_nonneg
      · exact add_nonneg (sub_nonneg.mpr (max_le_max_left d (P.pts_castSucc_le_succ i))) le_rfl
    have htele :
        ∑ i : Fin P.n, (max d (P.pts i.succ) - max d (P.pts i.castSucc)) = b - d := by
      have ht := sum_sub_adjacent P.n (fun j ↦ max d (P.pts j))
      have hda : max d a = d := max_eq_left (hac.trans hcd)
      have hdb' : max d b = b := max_eq_right hdb
      simpa [P.pts_zero, P.pts_last, hda, hdb'] using ht
    have hcross_le :
        ∑ i : Fin P.n, (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0) ≤
          P.mesh := by
      let S := Finset.univ.filter fun i : Fin P.n ↦ P.pts i.castSucc < d ∧ d < P.pts i.succ
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hij | hji
        · have h1 : P.pts i.succ ≤ P.pts j.castSucc :=
            P.monotone (Fin.succ_le_castSucc_iff.mpr hij)
          linarith
        · have h1 : P.pts j.succ ≤ P.pts i.castSucc :=
            P.monotone (Fin.succ_le_castSucc_iff.mpr hji)
          linarith
      calc
        ∑ i : Fin P.n, (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0)
          = ∑ i ∈ S, P.mesh := by rw [Finset.sum_filter]
        _ = (S.card : ℝ) * P.mesh := by simp
        _ ≤ 1 * P.mesh := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) P.mesh_nonneg
        _ = P.mesh := one_mul _
    calc
      ∑ i : Fin P.n, (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0)
        ≤ ∑ i : Fin P.n, ((max d (P.pts i.succ) - max d (P.pts i.castSucc)) +
            (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hcell_le i
      _ = (∑ i : Fin P.n, (max d (P.pts i.succ) - max d (P.pts i.castSucc))) +
          ∑ i : Fin P.n, (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0) :=
        Finset.sum_add_distrib
      _ ≤ (b - d) + P.mesh := by rw [htele]; exact add_le_add_right hcross_le _
      _ ≤ (b - d) + (b - d) := add_le_add_right hbd_mesh _
      _ = 2 * (b - d) := by ring
  calc
    ∑ i : Fin P.n, (if ¬ (P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d) then
        (P.pts i.succ - P.pts i.castSucc) else 0)
      ≤ ∑ i : Fin P.n, ((if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0) +
          (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0)) :=
        Finset.sum_le_sum fun i _ ↦ hsplit i
    _ = (∑ i : Fin P.n, (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0)) +
        ∑ i : Fin P.n, (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0) :=
      Finset.sum_add_distrib
    _ ≤ 2 * (c - a) + 2 * (b - d) := add_le_add hleft_sum hright_sum
    _ = 2 * ((c - a) + (b - d)) := by ring

/-- If `g` is bounded on `[a, b]` and continuous on `(a, b)`, and `w` is bounded and locally
fractionally integrable on `[a, b]` (`a ≤ b`, `-1 < α`), then `fun x ↦ g x * w x` is locally
fractionally integrable on `[a, b]`. -/
theorem isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo {α : ℝ} (hα : -1 < α)
    {g w : ℝ → FractalReal α} {a b : ℝ} (hab : a ≤ b)
    (hg_bdd : ∃ Mg : ℝ, ∀ x ∈ Icc a b, |(g x).val| ≤ Mg)
    (hg_cont : ContinuousOn g (Ioo a b))
    (hw_bdd : ∃ Mw : ℝ, ∀ x ∈ Icc a b, |(w x).val| ≤ Mw)
    (hw_int : IsLocalFracIntegrable α w a b) :
    IsLocalFracIntegrable α (fun x ↦ g x * w x) a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨0, hasLocalFracIntegral_self α _ a⟩
  obtain ⟨Mg, hMg⟩ := hg_bdd
  obtain ⟨Mw, hMw⟩ := hw_bdd
  have hMg0 : 0 ≤ Mg := le_trans (abs_nonneg _) (hMg a ⟨le_rfl, hab⟩)
  have hMw0 : 0 ≤ Mw := le_trans (abs_nonneg _) (hMw a ⟨le_rfl, hab⟩)
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hgv_cont : ContinuousOn (fun x ↦ (g x).val) (Ioo a b) :=
    (FractalReal.continuous_val α).comp_continuousOn hg_cont
  refine isLocalFracIntegrable_of_cauchy hab fun ε hε ↦ ?_
  let γ : ℝ := ε * Real.Gamma (1 + α)
  have hγ : 0 < γ := mul_pos hε hΓ_pos
  have hsub : ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧
      4 * (Mg + 1) * (Mw + 1) * ((c - a) + (b - d)) < γ / 8 := by
    let η : ℝ := min ((b - a) / 4) (γ / (128 * (Mg + 1) * (Mw + 1)))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hγ (by positivity))
    refine ⟨a + η, b - η, by linarith, ?_, by linarith, ?_⟩
    · have : η ≤ (b - a) / 4 := min_le_left _ _
      linarith
    · have h1 : η ≤ γ / (128 * (Mg + 1) * (Mw + 1)) := min_le_right _ _
      have hcalc : (a + η - a) + (b - (b - η)) = 2 * η := by ring
      rw [hcalc]
      calc
        4 * (Mg + 1) * (Mw + 1) * (2 * η) = 8 * (Mg + 1) * (Mw + 1) * η := by ring
        _ ≤ 8 * (Mg + 1) * (Mw + 1) * (γ / (128 * (Mg + 1) * (Mw + 1))) := by gcongr
        _ = γ / 16 := by field_simp; ring
        _ < γ / 8 := by linarith
  obtain ⟨c, d, hac, hcd, hdb, hcd_small⟩ := hsub
  have hIcc_sub : Icc c d ⊆ Ioo a b := fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  have huc : UniformContinuousOn (fun x ↦ (g x).val) (Icc c d) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hgv_cont.mono hIcc_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  have hε0 : 0 < γ / (8 * (b - a) * (Mw + 1)) := div_pos hγ (by positivity)
  obtain ⟨δ₀, hδ₀, huc_bound⟩ := huc (γ / (8 * (b - a) * (Mw + 1))) hε0
  obtain ⟨KU, hU_mesh⟩ := exists_uniform_mesh_lt hcd.le hδ₀
  let U := IntervalSubdivision.uniform hcd.le (KU + 1) (Nat.succ_pos KU)
  let gStep : ℝ → FractalReal α := fun x ↦
    ∑ k : Fin U.n, if x ∈ Ico (U.pts k.castSucc) (U.pts k.succ) then g (U.pts k.castSucc) else 0
  have hstep_int : IsLocalFracIntegrable α (fun x ↦ gStep x * w x) a b := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin U.n)),
        IsLocalFracIntegrable α
          (fun x ↦ g (U.pts k.castSucc) *
            (if x ∈ Ico (U.pts k.castSucc) (U.pts k.succ) then w x else 0)) a b := by
      intro k _
      have h1 : a ≤ U.pts k.castSucc := hac.le.trans (U.pts_mem_Icc k.castSucc).1
      have h2 : U.pts k.castSucc ≤ U.pts k.succ := U.pts_castSucc_le_succ k
      have h3 : U.pts k.succ ≤ b := (U.pts_mem_Icc k.succ).2.trans hdb.le
      obtain ⟨Lk, hLk⟩ := isLocalFracIntegrable_indicator_Ico_mul h1 h2 h3 ⟨Mw, hMw⟩ hw_int
      exact ⟨g (U.pts k.castSucc) * Lk, hLk.mul_left _⟩
    choose Lf hLf using fun k ↦ hterm k (Finset.mem_univ k)
    have hsum_eq : (fun x ↦ gStep x * w x) =
        fun x ↦ ∑ k : Fin U.n, g (U.pts k.castSucc) *
          (if x ∈ Ico (U.pts k.castSucc) (U.pts k.succ) then w x else 0) := by
      funext x
      simp only [gStep, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_eq]
    exact ⟨∑ k : Fin U.n, Lf k, HasLocalFracIntegral.finset_sum Finset.univ fun k _ ↦ hLf k⟩
  obtain ⟨Lstep, hLstep⟩ := hstep_int
  rw [hasLocalFracIntegral_of_le hab] at hLstep
  obtain ⟨δ_step, hδ_step, hP_step⟩ := hLstep (ε / 4) (by linarith)
  let δ := min δ_step (min (c - a) (b - d))
  have hδ_pos : 0 < δ := lt_min hδ_step (lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb))
  have happrox : ∀ P : IntervalSubdivision a b, P.mesh < δ →
      ‖localFracLeftSum α (fun x ↦ g x * w x) P - localFracLeftSum α (fun x ↦ gStep x * w x) P‖ <
        ε / 4 := by
    intro P hPm
    have hca_mesh : P.mesh ≤ c - a :=
      (hPm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hbd_mesh : P.mesh ≤ b - d :=
      (hPm.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    have hlen_sum : (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc)) = b - a := by
      simpa [P.pts_zero, P.pts_last] using sum_sub_adjacent P.n P.pts
    have hcell_bound : ∀ i : Fin P.n,
        |(g (P.pts i.castSucc) * w (P.pts i.castSucc) -
          gStep (P.pts i.castSucc) * w (P.pts i.castSucc)).val| *
          (P.pts i.succ - P.pts i.castSucc) ≤
          if P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d then
            (γ / (8 * (b - a))) * (P.pts i.succ - P.pts i.castSucc)
          else 2 * (Mg + 1) * (Mw + 1) * (P.pts i.succ - P.pts i.castSucc) := by
      intro i
      have hlen_nn : 0 ≤ P.pts i.succ - P.pts i.castSucc := P.sub_nonneg_pts i
      have hi_mem_ab : P.pts i.castSucc ∈ Icc a b := P.pts_mem_Icc i.castSucc
      have hwi : |(w (P.pts i.castSucc)).val| ≤ Mw := hMw _ hi_mem_ab
      split_ifs with hcd_cell
      · by_cases hxd : P.pts i.castSucc = d
        · have h1 : P.pts i.castSucc = P.pts i.succ := le_antisymm (P.pts_castSucc_le_succ i)
            (hxd ▸ hcd_cell.2.2)
          have hzero : P.pts i.succ - P.pts i.castSucc = 0 := sub_eq_zero.mpr h1.symm
          rw [hzero, mul_zero, mul_zero]
        · have hx_cd : P.pts i.castSucc ∈ Ico c d :=
            ⟨hcd_cell.1.1, lt_of_le_of_ne hcd_cell.1.2 hxd⟩
          have hex_k : ∃ k : Fin U.n, P.pts i.castSucc ∈ Ico (U.pts k.castSucc) (U.pts k.succ) := by
            let S := Finset.univ.filter fun k : Fin U.n ↦
              U.pts k.castSucc ≤ P.pts i.castSucc ∧ P.pts i.castSucc < U.pts k.succ
            have hS_ne : S.Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              have hle_all : ∀ k : ℕ, (hk : k ≤ U.n) →
                  U.pts ⟨k, Nat.lt_succ_of_le hk⟩ ≤ P.pts i.castSucc := by
                intro k hk
                induction k with
                | zero => simpa [U.pts_zero] using hx_cd.1
                | succ k ih =>
                  have hk_lt : k < U.n := hk
                  have hk_in : U.pts (⟨k, hk_lt⟩ : Fin U.n).castSucc ≤ P.pts i.castSucc :=
                    ih hk_lt.le
                  by_contra hnot
                  push Not at hnot
                  have hmem : (⟨k, hk_lt⟩ : Fin U.n) ∈ S :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_in, hnot⟩
                  rw [hempty] at hmem
                  exact Finset.notMem_empty _ hmem
              have hle_b := hle_all U.n le_rfl
              have heq_d : U.pts ⟨U.n, Nat.lt_succ_self _⟩ = d := U.pts_last
              linarith [hx_cd.2]
            exact ⟨S.min' hS_ne, (Finset.mem_filter.mp (S.min'_mem hS_ne)).2⟩
          obtain ⟨k, hk⟩ := hex_k
          have hdisj : ∀ j : Fin U.n, j ≠ k →
              ¬ (P.pts i.castSucc ∈ Ico (U.pts j.castSucc) (U.pts j.succ)) := by
            intro j hjk hmem_j
            rcases lt_or_gt_of_ne hjk with hlt_jk | hgt_jk
            · have hle : U.pts j.succ ≤ U.pts k.castSucc :=
                U.monotone (Fin.succ_le_castSucc_iff.mpr hlt_jk)
              linarith [hmem_j.2, hk.1]
            · have hle : U.pts k.succ ≤ U.pts j.castSucc :=
                U.monotone (Fin.succ_le_castSucc_iff.mpr hgt_jk)
              linarith [hk.2, hmem_j.1]
          have hgStep_val : gStep (P.pts i.castSucc) = g (U.pts k.castSucc) := by
            dsimp only [gStep]
            rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hdisj j hj])
              (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
            simp [hk]
          rw [hgStep_val, ← sub_mul, FractalReal.val_mul, FractalReal.val_sub, abs_mul]
          have hdist : dist (P.pts i.castSucc) (U.pts k.castSucc) < δ₀ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk.1)]
            exact (sub_le_sub_right hk.2.le _).trans_lt ((U.sub_le_mesh k).trans_lt hU_mesh)
          have huc_k := huc_bound (P.pts i.castSucc) hcd_cell.1 (U.pts k.castSucc)
            (U.pts_mem_Icc k.castSucc) hdist
          rw [Real.dist_eq] at huc_k
          have hgw_le : |(g (P.pts i.castSucc)).val - (g (U.pts k.castSucc)).val| *
              |(w (P.pts i.castSucc)).val| ≤ γ / (8 * (b - a)) := by
            calc
              |(g (P.pts i.castSucc)).val - (g (U.pts k.castSucc)).val| *
                  |(w (P.pts i.castSucc)).val|
                ≤ (γ / (8 * (b - a) * (Mw + 1))) * (Mw + 1) := by
                  gcongr
                  linarith
              _ = γ / (8 * (b - a)) := by
                  have : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
                  have : Mw + 1 ≠ 0 := by linarith
                  field_simp
          exact mul_le_mul_of_nonneg_right hgw_le hlen_nn
      · have hg1 : |(g (P.pts i.castSucc)).val| ≤ Mg := hMg _ hi_mem_ab
        have hg2 : |(gStep (P.pts i.castSucc)).val| ≤ Mg := by
          dsimp only [gStep]
          by_cases hex : ∃ k : Fin U.n, P.pts i.castSucc ∈ Ico (U.pts k.castSucc) (U.pts k.succ)
          · obtain ⟨k, hk⟩ := hex
            have hdisj : ∀ j : Fin U.n, j ≠ k →
                ¬ (P.pts i.castSucc ∈ Ico (U.pts j.castSucc) (U.pts j.succ)) := by
              intro j hjk hmem_j
              rcases lt_or_gt_of_ne hjk with hlt_jk | hgt_jk
              · have hle : U.pts j.succ ≤ U.pts k.castSucc :=
                  U.monotone (Fin.succ_le_castSucc_iff.mpr hlt_jk)
                linarith [hmem_j.2, hk.1]
              · have hle : U.pts k.succ ≤ U.pts j.castSucc :=
                  U.monotone (Fin.succ_le_castSucc_iff.mpr hgt_jk)
                linarith [hk.2, hmem_j.1]
            rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hdisj j hj])
              (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
            simp only [hk, ↓reduceIte]
            exact hMg _ (by
              have hm := U.pts_mem_Icc k.castSucc
              exact ⟨hac.le.trans hm.1, hm.2.trans hdb.le⟩)
          · have heq0 : (∑ k : Fin U.n, if P.pts i.castSucc ∈ Ico (U.pts k.castSucc) (U.pts k.succ)
                then g (U.pts k.castSucc) else 0) = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ by
                have hk' : P.pts i.castSucc ∉ Ico (U.pts k.castSucc) (U.pts k.succ) :=
                  fun hk ↦ hex ⟨k, hk⟩
                simp [hk']
            rw [heq0, FractalReal.val_zero, abs_zero]
            exact hMg0
        have hdiff_g : |(g (P.pts i.castSucc) - gStep (P.pts i.castSucc)).val| ≤ 2 * (Mg + 1) := by
          rw [FractalReal.val_sub]
          have := abs_sub ((g (P.pts i.castSucc)).val) ((gStep (P.pts i.castSucc)).val)
          linarith
        have hprod_le : |(g (P.pts i.castSucc) * w (P.pts i.castSucc) -
            gStep (P.pts i.castSucc) * w (P.pts i.castSucc)).val| ≤
            2 * (Mg + 1) * (Mw + 1) := by
          rw [← sub_mul, FractalReal.val_mul, abs_mul]
          calc
            |(g (P.pts i.castSucc) - gStep (P.pts i.castSucc)).val| *
                |(w (P.pts i.castSucc)).val|
              ≤ (2 * (Mg + 1)) * (Mw + 1) := by gcongr; linarith
            _ = 2 * (Mg + 1) * (Mw + 1) := by ring
        exact mul_le_mul_of_nonneg_right hprod_le hlen_nn
    rw [FractalReal.norm_eq_abs_val, FractalReal.val_sub, localFracLeftSum_def,
      localFracLeftSum_def]
    simp only [FractalReal.val_smul, FractalReal.val_sum, FractalReal.val_mul,
      FractalReal.val_ofReal, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
    have hsum_err : |∑ i : Fin P.n, (g (P.pts i.castSucc) * w (P.pts i.castSucc)).val *
          (P.pts i.succ - P.pts i.castSucc) -
        ∑ i : Fin P.n, (gStep (P.pts i.castSucc) * w (P.pts i.castSucc)).val *
          (P.pts i.succ - P.pts i.castSucc)| < γ / 4 := by
      calc
        |∑ i : Fin P.n, (g (P.pts i.castSucc) * w (P.pts i.castSucc)).val *
              (P.pts i.succ - P.pts i.castSucc) -
            ∑ i : Fin P.n, (gStep (P.pts i.castSucc) * w (P.pts i.castSucc)).val *
              (P.pts i.succ - P.pts i.castSucc)|
          = |∑ i : Fin P.n, ((g (P.pts i.castSucc) * w (P.pts i.castSucc) -
              gStep (P.pts i.castSucc) * w (P.pts i.castSucc)).val *
              (P.pts i.succ - P.pts i.castSucc))| := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [FractalReal.val_sub, sub_mul]
        _ ≤ ∑ i : Fin P.n, |(g (P.pts i.castSucc) * w (P.pts i.castSucc) -
              gStep (P.pts i.castSucc) * w (P.pts i.castSucc)).val| *
              (P.pts i.succ - P.pts i.castSucc) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (P.sub_nonneg_pts i)]
        _ ≤ ∑ i : Fin P.n, (if P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d then
              (γ / (8 * (b - a))) * (P.pts i.succ - P.pts i.castSucc)
            else 2 * (Mg + 1) * (Mw + 1) * (P.pts i.succ - P.pts i.castSucc)) :=
            Finset.sum_le_sum fun i _ ↦ hcell_bound i
        _ ≤ (γ / (8 * (b - a))) * (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc)) +
            2 * (Mg + 1) * (Mw + 1) * ∑ i : Fin P.n,
              (if ¬ (P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d) then
                (P.pts i.succ - P.pts i.castSucc) else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with hcd_cell
            · simp only [mul_zero, add_zero, le_refl]
            · have : 0 ≤ (γ / (8 * (b - a))) * (P.pts i.succ - P.pts i.castSucc) :=
                mul_nonneg (div_nonneg hγ.le (by linarith)) (P.sub_nonneg_pts i)
              linarith
        _ ≤ (γ / (8 * (b - a))) * (b - a) +
            2 * (Mg + 1) * (Mw + 1) * (2 * ((c - a) + (b - d))) := by
            rw [hlen_sum]
            gcongr
            exact sum_non_Icc_le P hac.le hcd.le hdb.le hca_mesh hbd_mesh
        _ = γ / 8 + 4 * (Mg + 1) * (Mw + 1) * ((c - a) + (b - d)) := by
            have : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
            field_simp; ring
        _ < γ / 8 + γ / 8 := by linarith
        _ = γ / 4 := by ring
    calc
      (Real.Gamma (1 + α))⁻¹ * |∑ i : Fin P.n, (g (P.pts i.castSucc) * w (P.pts i.castSucc)).val *
            (P.pts i.succ - P.pts i.castSucc) -
          ∑ i : Fin P.n, (gStep (P.pts i.castSucc) * w (P.pts i.castSucc)).val *
            (P.pts i.succ - P.pts i.castSucc)|
        < (Real.Gamma (1 + α))⁻¹ * (γ / 4) := mul_lt_mul_of_pos_left hsum_err (inv_pos.mpr hΓ_pos)
      _ = ε / 4 := by simp only [γ]; field_simp
  refine ⟨δ, hδ_pos, fun P₁ P₂ hP₁ hP₂ ↦ ?_⟩
  have h1 := happrox P₁ hP₁
  have h2 := happrox P₂ hP₂
  have h3 : ‖localFracLeftSum α (fun x ↦ gStep x * w x) P₁ - Lstep‖ < ε / 4 :=
    hP_step P₁ (hP₁.trans_le (min_le_left _ _))
  have h4 : ‖localFracLeftSum α (fun x ↦ gStep x * w x) P₂ - Lstep‖ < ε / 4 :=
    hP_step P₂ (hP₂.trans_le (min_le_left _ _))
  have hsplit_eq : localFracLeftSum α (fun x ↦ g x * w x) P₁ -
      localFracLeftSum α (fun x ↦ g x * w x) P₂ =
      (localFracLeftSum α (fun x ↦ g x * w x) P₁ -
        localFracLeftSum α (fun x ↦ gStep x * w x) P₁) +
      ((localFracLeftSum α (fun x ↦ gStep x * w x) P₁ - Lstep) -
        (localFracLeftSum α (fun x ↦ gStep x * w x) P₂ - Lstep)) -
      (localFracLeftSum α (fun x ↦ g x * w x) P₂ -
        localFracLeftSum α (fun x ↦ gStep x * w x) P₂) := by abel
  calc
    ‖localFracLeftSum α (fun x ↦ g x * w x) P₁ - localFracLeftSum α (fun x ↦ g x * w x) P₂‖
      ≤ ‖localFracLeftSum α (fun x ↦ g x * w x) P₁ -
          localFracLeftSum α (fun x ↦ gStep x * w x) P₁‖ +
        (‖(localFracLeftSum α (fun x ↦ gStep x * w x) P₁ - Lstep) -
          (localFracLeftSum α (fun x ↦ gStep x * w x) P₂ - Lstep)‖ +
        ‖localFracLeftSum α (fun x ↦ g x * w x) P₂ -
          localFracLeftSum α (fun x ↦ gStep x * w x) P₂‖) := by
        rw [hsplit_eq]
        have htri1 := norm_sub_le
          (localFracLeftSum α (fun x ↦ g x * w x) P₁ -
            localFracLeftSum α (fun x ↦ gStep x * w x) P₁ +
            (localFracLeftSum α (fun x ↦ gStep x * w x) P₁ - Lstep -
              (localFracLeftSum α (fun x ↦ gStep x * w x) P₂ - Lstep)))
          (localFracLeftSum α (fun x ↦ g x * w x) P₂ -
            localFracLeftSum α (fun x ↦ gStep x * w x) P₂)
        have htri2 := norm_add_le
          (localFracLeftSum α (fun x ↦ g x * w x) P₁ -
            localFracLeftSum α (fun x ↦ gStep x * w x) P₁)
          (localFracLeftSum α (fun x ↦ gStep x * w x) P₁ - Lstep -
            (localFracLeftSum α (fun x ↦ gStep x * w x) P₂ - Lstep))
        linarith
    _ ≤ ‖localFracLeftSum α (fun x ↦ g x * w x) P₁ -
          localFracLeftSum α (fun x ↦ gStep x * w x) P₁‖ +
        ((‖localFracLeftSum α (fun x ↦ gStep x * w x) P₁ - Lstep‖ +
          ‖localFracLeftSum α (fun x ↦ gStep x * w x) P₂ - Lstep‖) +
        ‖localFracLeftSum α (fun x ↦ g x * w x) P₂ -
          localFracLeftSum α (fun x ↦ gStep x * w x) P₂‖) := by
        gcongr
        exact norm_sub_le _ _
    _ < ε / 4 + ((ε / 4 + ε / 4) + ε / 4) := by linarith
    _ = ε := by ring

end Papers.arxiv_2004_06852
