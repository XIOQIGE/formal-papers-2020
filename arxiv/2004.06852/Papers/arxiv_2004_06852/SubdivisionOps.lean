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

/-!
# Subdivision Operations for Local Fractional Riemann Sums

Subdivision constructors and Riemann-sum transformation lemmas supporting change of variables,
refinement, concatenation, and splitting for `localFracLeftSum` on `IntervalSubdivision`.

## Main declarations

- `Papers.arxiv_2004_06852.pushforwardSubdivision`: affine pushforward of a subdivision under
  `t ↦ c * t + d` (`0 < c`).
- `Papers.arxiv_2004_06852.insertPtSubdivision`: single-point refinement inserting `x₀ ∈ [a, b]`.
- `Papers.arxiv_2004_06852.joinSubdivision`: concatenation of subdivisions of `[a, c]` and
  `[c, b]`.
- `Papers.arxiv_2004_06852.splitLeftSubdivision`,
  `Papers.arxiv_2004_06852.splitRightSubdivision`: left and right halves obtained by inserting
  `c ∈ [a, b]`.
- `Papers.arxiv_2004_06852.sum_sub_adjacent`: general finite telescoping sum identity.
- `Papers.arxiv_2004_06852.exists_uniform_mesh_lt`: uniform-subdivision mesh `< δ` witness.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2004_06852

/-! ### Telescoping and uniform-mesh helpers -/

/-- Telescoping sum of adjacent differences along `g : Fin (m + 1) → ℝ`. -/
theorem sum_sub_adjacent (m : ℕ) (g : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (g i.succ - g i.castSucc)) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hrec := ih (fun j ↦ g j.castSucc)
    simp_rw [← Fin.succ_castSucc] at hrec
    rw [hrec]
    change g (Fin.castSucc (Fin.last m)) - g 0 +
        (g (Fin.last (m + 1)) - g (Fin.castSucc (Fin.last m))) =
      g (Fin.last (m + 1)) - g 0
    ring

/-- Given `u ≤ v` and `0 < δ`, yields `K : ℕ` such that the uniform `(K + 1)`-cell subdivision
of `[u, v]` has mesh `< δ`. -/
theorem exists_uniform_mesh_lt {u v : ℝ} (huv : u ≤ v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, (IntervalSubdivision.uniform huv (K + 1) (Nat.succ_pos K)).mesh < δ := by
  have htend := IntervalSubdivision.tendsto_mesh_uniform huv
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend δ hδ
  refine ⟨K, ?_⟩
  have h1 := hK K le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (IntervalSubdivision.mesh_nonneg _)] at h1

/-! ### Positive affine pushforward -/

/-- Pushforward of a subdivision `P` of `[u, v]` along `t ↦ c * t + d` (`0 < c`) yields a
subdivision of `[c * u + d, c * v + d]`. -/
def pushforwardSubdivision {u v : ℝ} (c d : ℝ) (hc : 0 < c)
    (P : IntervalSubdivision u v) : IntervalSubdivision (c * u + d) (c * v + d) where
  n := P.n
  hn := P.hn
  pts i := c * P.pts i + d
  monotone _ _ hij := by
    change c * P.pts _ + d ≤ c * P.pts _ + d
    exact add_le_add_left (mul_le_mul_of_nonneg_left (P.monotone hij) hc.le) d
  pts_zero := by simp [P.pts_zero]
  pts_last := by simp [P.pts_last]

/-- Mesh scaling under `pushforwardSubdivision`. -/
theorem mesh_pushforwardSubdivision {u v : ℝ} (c d : ℝ) (hc : 0 < c)
    (P : IntervalSubdivision u v) :
    (pushforwardSubdivision c d hc P).mesh = c * P.mesh := by
  have : Nonempty (Fin P.n) := ⟨⟨0, P.hn⟩⟩
  rw [IntervalSubdivision.mesh_def, IntervalSubdivision.mesh_def]
  change (Finset.univ.sup' Finset.univ_nonempty fun i : Fin P.n ↦
      (c * P.pts i.succ + d) - (c * P.pts i.castSucc + d)) =
    c * (Finset.univ.sup' Finset.univ_nonempty fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc)
  have hcell : ∀ i : Fin P.n,
      (c * P.pts i.succ + d) - (c * P.pts i.castSucc + d) =
        c * (P.pts i.succ - P.pts i.castSucc) := fun i ↦ by ring
  simp_rw [hcell]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j : Fin P.n ↦ P.pts j.succ - P.pts j.castSucc) (Finset.mem_univ i))
      hc.le
  · have hrev : (Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc) ≤
      c⁻¹ * (Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin P.n ↦ c * (P.pts j.succ - P.pts j.castSucc)) := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      calc
        P.pts i.succ - P.pts i.castSucc
          = c⁻¹ * (c * (P.pts i.succ - P.pts i.castSucc)) := (inv_mul_cancel_left₀ hc.ne' _).symm
        _ ≤ c⁻¹ * (Finset.univ.sup' Finset.univ_nonempty
            fun j : Fin P.n ↦ c * (P.pts j.succ - P.pts j.castSucc)) :=
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin P.n ↦ c * (P.pts j.succ - P.pts j.castSucc))
              (Finset.mem_univ i))
            (inv_pos.mpr hc).le
    calc
      c * (Finset.univ.sup' Finset.univ_nonempty
          fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc)
        ≤ c * (c⁻¹ * (Finset.univ.sup' Finset.univ_nonempty
            fun j : Fin P.n ↦ c * (P.pts j.succ - P.pts j.castSucc))) :=
          mul_le_mul_of_nonneg_left hrev hc.le
      _ = Finset.univ.sup' Finset.univ_nonempty
            fun j : Fin P.n ↦ c * (P.pts j.succ - P.pts j.castSucc) :=
          mul_inv_cancel_left₀ hc.ne' _

/-- Riemann-sum transformation under `pushforwardSubdivision`. -/
theorem localFracLeftSum_pushforwardSubdivision (α : ℝ) (f : ℝ → FractalReal α)
    {u v : ℝ} (c d : ℝ) (hc : 0 < c) (P : IntervalSubdivision u v) :
    localFracLeftSum α f (pushforwardSubdivision c d hc P) =
      FractalReal.ofReal α c * localFracLeftSum α (fun t ↦ f (c * t + d)) P := by
  rw [FractalReal.ext_iff, localFracLeftSum_def, localFracLeftSum_def]
  simp only [FractalReal.val_mul, FractalReal.val_ofReal, FractalReal.val_smul,
    FractalReal.val_sum]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  let Q := pushforwardSubdivision c d hc P
  let e : Fin Q.n ≃ Fin P.n := (Fin.castOrderIso rfl).toEquiv
  refine Fintype.sum_equiv e
    (fun i : Fin Q.n ↦ (f (Q.pts i.castSucc)).val * (Q.pts i.succ - Q.pts i.castSucc))
    (fun j : Fin P.n ↦ c * ((f (c * P.pts j.castSucc + d)).val *
      (P.pts j.succ - P.pts j.castSucc))) fun i ↦ ?_
  have hi_cs : Q.pts i.castSucc = c * P.pts (e i).castSucc + d := rfl
  have hi_sc : Q.pts i.succ = c * P.pts (e i).succ + d := rfl
  rw [hi_cs, hi_sc]
  ring

/-! ### Inserting a point into a subdivision -/

/-- Insert a point `x₀ ∈ [a, b]` into a subdivision `P : IntervalSubdivision a b` as one extra node
by shifting cells around the cell index `i₀ := P.cellIdx x₀` (splitting that cell at `x₀`). -/
def insertPtSubdivision {a b : ℝ} (P : IntervalSubdivision a b) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) : IntervalSubdivision a b where
  n := P.n + 1
  hn := Nat.succ_pos P.n
  pts j :=
    if h1 : (j : ℕ) ≤ (P.cellIdx x₀ : ℕ) then
      P.pts ⟨j, by omega⟩
    else if (j : ℕ) = (P.cellIdx x₀ : ℕ) + 1 then
      x₀
    else
      P.pts ⟨(j : ℕ) - 1, by omega⟩
  monotone := by
    let k := (P.cellIdx x₀ : ℕ)
    have hk_def : k = (P.cellIdx x₀ : ℕ) := rfl
    have hmem := P.mem_Icc_cellIdx hx₀
    have hk_lt : k < P.n := (P.cellIdx x₀).isLt
    intro i j hij
    change (i : ℕ) ≤ (j : ℕ) at hij
    have Hstep : ∀ m : ℕ, (hm : m + 1 ≤ P.n + 1) →
        (if h1 : m ≤ k then P.pts ⟨m, by omega⟩
          else if m = k + 1 then x₀
          else P.pts ⟨m - 1, by omega⟩) ≤
        (if h1 : m + 1 ≤ k then P.pts ⟨m + 1, by omega⟩
          else if m + 1 = k + 1 then x₀
          else P.pts ⟨(m + 1) - 1, by omega⟩) := by
      intro m hm
      by_cases hm1 : m < k
      · have hm_le : m ≤ k := hm1.le
        have hm1_le : m + 1 ≤ k := hm1
        simp only [hm_le, hm1_le, ↓reduceDIte]
        exact P.monotone (Nat.le_succ m)
      · by_cases hm2 : m = k
        · subst hm2
          have hfalse : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
          simp only [le_rfl, hfalse, ↓reduceDIte]
          exact hmem.1
        · by_cases hm3 : m = k + 1
          · subst hm3
            have h1f : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
            have h2f : ¬ (k + 2 ≤ k) := by omega
            have h3f : ¬ (k + 2 = k + 1) := by omega
            simp only [h1f, h2f, h3f, ↓reduceDIte]
            have hsucc : (⟨(k + 1 + 1) - 1, by omega⟩ : Fin (P.n + 1)) = (P.cellIdx x₀).succ := by
              ext; simp [hk_def]
            rw [hsucc]
            exact hmem.2
          · have h1f : ¬ (m ≤ k) := by omega
            have h2f : ¬ (m + 1 ≤ k) := by omega
            have h3f : ¬ (m + 1 = k + 1) := by omega
            simp only [h1f, hm3, h2f, h3f, ↓reduceDIte]
            exact P.monotone (show m - 1 ≤ m + 1 - 1 by omega)
    have Hmono : ∀ (b' a' : ℕ) (hab' : a' ≤ b') (hb : b' ≤ P.n + 1),
        (if h1 : a' ≤ k then P.pts ⟨a', by omega⟩
          else if a' = k + 1 then x₀
          else P.pts ⟨a' - 1, by omega⟩) ≤
        (if h1 : b' ≤ k then P.pts ⟨b', by omega⟩
          else if b' = k + 1 then x₀
          else P.pts ⟨b' - 1, by omega⟩) := by
      intro b'
      induction b' with
      | zero =>
        intro a' hab' _
        have ha0 : a' = 0 := Nat.eq_zero_of_le_zero hab'
        subst ha0; exact le_rfl
      | succ b' ih =>
        intro a' hab' hb
        rcases eq_or_lt_of_le hab' with rfl | hlt
        · exact le_rfl
        · exact (ih a' (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)).trans (Hstep b' hb)
    exact Hmono j i hij (Nat.lt_succ_iff.mp j.isLt)
  pts_zero := by simp [P.pts_zero]
  pts_last := by
    have hk_lt : (P.cellIdx x₀ : ℕ) < P.n := (P.cellIdx x₀).isLt
    have h1f : ¬ (P.n + 1 ≤ (P.cellIdx x₀ : ℕ)) := by omega
    have h2f : ¬ (P.n + 1 = (P.cellIdx x₀ : ℕ) + 1) := by omega
    simp only [Fin.val_last, h1f, h2f, ↓reduceDIte, Nat.add_sub_cancel]
    exact P.pts_last

private lemma insertPtSubdivision_pts_le {a b : ℝ} (P : IntervalSubdivision a b) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (j : Fin (P.n + 2)) (hj : (j : ℕ) ≤ (P.cellIdx x₀ : ℕ)) :
    (insertPtSubdivision P hx₀).pts j = P.pts ⟨j, by omega⟩ := by
  change (if h1 : (j : ℕ) ≤ (P.cellIdx x₀ : ℕ) then P.pts ⟨j, by omega⟩
    else if (j : ℕ) = (P.cellIdx x₀ : ℕ) + 1 then x₀
    else P.pts ⟨(j : ℕ) - 1, by omega⟩) = _
  simp only [hj, ↓reduceDIte]

private lemma insertPtSubdivision_pts_mid {a b : ℝ} (P : IntervalSubdivision a b) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (j : Fin (P.n + 2)) (hj : (j : ℕ) = (P.cellIdx x₀ : ℕ) + 1) :
    (insertPtSubdivision P hx₀).pts j = x₀ := by
  change (if h1 : (j : ℕ) ≤ (P.cellIdx x₀ : ℕ) then P.pts ⟨j, by omega⟩
    else if (j : ℕ) = (P.cellIdx x₀ : ℕ) + 1 then x₀
    else P.pts ⟨(j : ℕ) - 1, by omega⟩) = _
  split_ifs with h1
  · omega
  · rfl

private lemma insertPtSubdivision_pts_gt {a b : ℝ} (P : IntervalSubdivision a b) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (j : Fin (P.n + 2)) (hj : (P.cellIdx x₀ : ℕ) + 1 < (j : ℕ)) :
    (insertPtSubdivision P hx₀).pts j = P.pts ⟨(j : ℕ) - 1, by omega⟩ := by
  have h1 : ¬ ((j : ℕ) ≤ (P.cellIdx x₀ : ℕ)) := by omega
  have h2 : ¬ ((j : ℕ) = (P.cellIdx x₀ : ℕ) + 1) := by omega
  change (if h1 : (j : ℕ) ≤ (P.cellIdx x₀ : ℕ) then P.pts ⟨j, by omega⟩
    else if (j : ℕ) = (P.cellIdx x₀ : ℕ) + 1 then x₀
    else P.pts ⟨(j : ℕ) - 1, by omega⟩) = _
  simp only [h1, h2, ↓reduceDIte, ↓reduceIte]

/-- Mesh bound for `insertPtSubdivision`. -/
theorem mesh_insertPtSubdivision_le {a b : ℝ} (P : IntervalSubdivision a b) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) :
    (insertPtSubdivision P hx₀).mesh ≤ P.mesh := by
  let Q := insertPtSubdivision P hx₀
  let k := (P.cellIdx x₀ : ℕ)
  have hk_def : k = (P.cellIdx x₀ : ℕ) := rfl
  have hk_lt : k < P.n := (P.cellIdx x₀).isLt
  have hmem := P.mem_Icc_cellIdx hx₀
  rw [IntervalSubdivision.mesh_le_iff]
  intro i
  change Q.pts i.succ - Q.pts i.castSucc ≤ P.mesh
  have hi_le_Pn : (i : ℕ) ≤ P.n := Nat.le_of_lt_succ i.isLt
  by_cases hi1 : (i : ℕ) < k
  · have hcs : Q.pts i.castSucc = P.pts ⟨i, by omega⟩ :=
      insertPtSubdivision_pts_le P hx₀ i.castSucc (by rw [← hk_def, Fin.val_castSucc]; omega)
    have hsc : Q.pts i.succ = P.pts ⟨(i : ℕ) + 1, by omega⟩ :=
      insertPtSubdivision_pts_le P hx₀ i.succ (by rw [← hk_def, Fin.val_succ]; omega)
    rw [hsc, hcs]
    have hiP : (⟨i, hi1.trans hk_lt⟩ : Fin P.n).succ = ⟨(i : ℕ) + 1, by omega⟩ := by ext; simp
    have hiP0 : (⟨i, hi1.trans hk_lt⟩ : Fin P.n).castSucc = ⟨i, by omega⟩ := by ext; simp
    rw [← hiP, ← hiP0]
    exact P.sub_le_mesh ⟨i, hi1.trans hk_lt⟩
  · by_cases hi2 : (i : ℕ) = k
    · have hcs : Q.pts i.castSucc = P.pts (P.cellIdx x₀).castSucc := by
        rw [insertPtSubdivision_pts_le P hx₀ i.castSucc
          (by rw [← hk_def, Fin.val_castSucc, hi2])]
        congr 1; ext; simp [← hk_def, hi2]
      have hsc : Q.pts i.succ = x₀ :=
        insertPtSubdivision_pts_mid P hx₀ i.succ (by rw [← hk_def, Fin.val_succ, hi2])
      rw [hsc, hcs]
      exact (sub_le_sub_right hmem.2 _).trans (P.sub_le_mesh (P.cellIdx x₀))
    · by_cases hi3 : (i : ℕ) = k + 1
      · have hcs : Q.pts i.castSucc = x₀ :=
          insertPtSubdivision_pts_mid P hx₀ i.castSucc (by rw [← hk_def, Fin.val_castSucc, hi3])
        have hsc : Q.pts i.succ = P.pts (P.cellIdx x₀).succ := by
          rw [insertPtSubdivision_pts_gt P hx₀ i.succ
            (by rw [← hk_def, Fin.val_succ, hi3]; omega)]
          congr 1; ext; simp [← hk_def, hi3]
        rw [hsc, hcs]
        exact (sub_le_sub_left hmem.1 _).trans (P.sub_le_mesh (P.cellIdx x₀))
      · have hpred_lt : (i : ℕ) - 1 < P.n := by omega
        have hcs : Q.pts i.castSucc = P.pts (⟨(i : ℕ) - 1, hpred_lt⟩ : Fin P.n).castSucc := by
          rw [insertPtSubdivision_pts_gt P hx₀ i.castSucc
            (by rw [← hk_def, Fin.val_castSucc]; omega)]
          rfl
        have hsc : Q.pts i.succ = P.pts (⟨(i : ℕ) - 1, hpred_lt⟩ : Fin P.n).succ := by
          rw [insertPtSubdivision_pts_gt P hx₀ i.succ (by rw [← hk_def, Fin.val_succ]; omega)]
          congr 1; ext; simp; omega
        rw [hsc, hcs]
        exact P.sub_le_mesh ⟨(i : ℕ) - 1, hpred_lt⟩

/-- Riemann-sum difference under inserting `x₀` into `P`. -/
theorem localFracLeftSum_insertPtSubdivision (α : ℝ) (f : ℝ → FractalReal α) {a b : ℝ}
    (P : IntervalSubdivision a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) :
    localFracLeftSum α f (insertPtSubdivision P hx₀) - localFracLeftSum α f P =
      (Real.Gamma (1 + α))⁻¹ •
        ((f x₀ - f (P.pts (P.cellIdx x₀).castSucc)) *
          FractalReal.ofReal α (P.pts (P.cellIdx x₀).succ - x₀)) := by
  let Q := insertPtSubdivision P hx₀
  let k := (P.cellIdx x₀ : ℕ)
  have hk_def : k = (P.cellIdx x₀ : ℕ) := rfl
  have hk_lt : k < P.n := (P.cellIdx x₀).isLt
  have hk1_lt : k + 1 < P.n + 1 := Nat.succ_lt_succ hk_lt
  rw [FractalReal.ext_iff]
  simp only [FractalReal.val_sub, localFracLeftSum_def, FractalReal.val_smul, FractalReal.val_sum,
    FractalReal.val_mul, FractalReal.val_ofReal]
  rw [← mul_sub]
  congr 1
  let termQ : Fin (P.n + 1) → ℝ := fun i ↦
    (f (Q.pts i.castSucc)).val * (Q.pts i.succ - Q.pts i.castSucc)
  let termP : Fin P.n → ℝ := fun i ↦
    (f (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc)
  have hbelow : ∀ j : Fin P.n, (j : ℕ) < k → termQ j.castSucc = termP j := by
    intro j hj
    dsimp only [termQ, termP]
    have hcs : Q.pts j.castSucc.castSucc = P.pts j.castSucc := by
      rw [insertPtSubdivision_pts_le P hx₀ _ (by rw [← hk_def]; simp; omega)]
      rfl
    have hsc : Q.pts j.castSucc.succ = P.pts j.succ := by
      rw [insertPtSubdivision_pts_le P hx₀ _ (by rw [← hk_def]; simp; omega)]
      rfl
    rw [hcs, hsc]
  have habove : ∀ j : Fin P.n, k < (j : ℕ) → termQ j.succ = termP j := by
    intro j hj
    dsimp only [termQ, termP]
    have hcs : Q.pts j.succ.castSucc = P.pts j.castSucc := by
      rw [insertPtSubdivision_pts_gt P hx₀ _ (by rw [← hk_def]; simp; omega)]
      rfl
    have hsc : Q.pts j.succ.succ = P.pts j.succ := by
      rw [insertPtSubdivision_pts_gt P hx₀ _ (by rw [← hk_def]; simp; omega)]
      rfl
    rw [hcs, hsc]
  have hk0 : termQ (P.cellIdx x₀).castSucc =
      (f (P.pts (P.cellIdx x₀).castSucc)).val * (x₀ - P.pts (P.cellIdx x₀).castSucc) := by
    dsimp only [termQ]
    have hcs : Q.pts (P.cellIdx x₀).castSucc.castSucc = P.pts (P.cellIdx x₀).castSucc := by
      rw [insertPtSubdivision_pts_le P hx₀ _ (by simp)]
      rfl
    have hsc : Q.pts (P.cellIdx x₀).castSucc.succ = x₀ :=
      insertPtSubdivision_pts_mid P hx₀ _ (by simp)
    rw [hcs, hsc]
  have hk1 : termQ ⟨k + 1, hk1_lt⟩ = (f x₀).val * (P.pts (P.cellIdx x₀).succ - x₀) := by
    dsimp only [termQ]
    have hcs : Q.pts (⟨k + 1, hk1_lt⟩ : Fin (P.n + 1)).castSucc = x₀ :=
      insertPtSubdivision_pts_mid P hx₀ _ (by rw [← hk_def]; simp)
    have hsc : Q.pts (⟨k + 1, hk1_lt⟩ : Fin (P.n + 1)).succ = P.pts (P.cellIdx x₀).succ := by
      rw [insertPtSubdivision_pts_gt P hx₀ _ (by rw [← hk_def]; simp)]
      rfl
    rw [hcs, hsc]
  have hsum_Q : ∑ i : Fin (P.n + 1), termQ i =
      ∑ i : Fin P.n, termQ ((⟨k + 1, hk1_lt⟩ : Fin (P.n + 1)).succAbove i) +
        termQ ⟨k + 1, hk1_lt⟩ := by
    simpa [add_comm] using Fin.sum_univ_succAbove termQ ⟨k + 1, hk1_lt⟩
  have hsum_P : ∑ i : Fin P.n, termQ ((⟨k + 1, hk1_lt⟩ : Fin (P.n + 1)).succAbove i) -
      ∑ i : Fin P.n, termP i =
      (f (P.pts (P.cellIdx x₀).castSucc)).val * (x₀ - P.pts (P.cellIdx x₀).castSucc) -
      (f (P.pts (P.cellIdx x₀).castSucc)).val *
        (P.pts (P.cellIdx x₀).succ - P.pts (P.cellIdx x₀).castSucc) := by
    rw [← Finset.sum_sub_distrib]
    have hcell : ∀ i : Fin P.n,
        termQ ((⟨k + 1, hk1_lt⟩ : Fin (P.n + 1)).succAbove i) - termP i =
          if i = P.cellIdx x₀ then
            (f (P.pts (P.cellIdx x₀).castSucc)).val * (x₀ - P.pts (P.cellIdx x₀).castSucc) -
            (f (P.pts (P.cellIdx x₀).castSucc)).val *
              (P.pts (P.cellIdx x₀).succ - P.pts (P.cellIdx x₀).castSucc)
          else 0 := by
      intro i
      rcases lt_trichotomy (i : ℕ) k with hik | hik | hik
      · have hne : i ≠ P.cellIdx x₀ := fun h ↦ hik.ne (congrArg Fin.val h)
        have hlt : i.castSucc < (⟨k + 1, hk1_lt⟩ : Fin (P.n + 1)) := by
          change (i : ℕ) < k + 1; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, hbelow i hik]
        simp [hne]
      · have hieq : i = P.cellIdx x₀ := Fin.ext hik
        subst hieq
        have hlt : (P.cellIdx x₀).castSucc < (⟨k + 1, hk1_lt⟩ : Fin (P.n + 1)) := by
          change (P.cellIdx x₀ : ℕ) < k + 1; exact Nat.lt_succ_self _
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, hk0]
        simp [termP]
      · have hne : i ≠ P.cellIdx x₀ := fun h ↦ hik.ne' (congrArg Fin.val h)
        have hle : (⟨k + 1, hk1_lt⟩ : Fin (P.n + 1)) ≤ i.castSucc := by
          change k + 1 ≤ (i : ℕ); exact hik
        rw [Fin.succAbove_of_le_castSucc _ _ hle, habove i hik]
        simp [hne]
    simp_rw [hcell]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change ∑ i : Fin (P.n + 1), termQ i - ∑ i : Fin P.n, termP i =
    ((f x₀).val - (f (P.pts (P.cellIdx x₀).castSucc)).val) * (P.pts (P.cellIdx x₀).succ - x₀)
  rw [hsum_Q, add_sub_right_comm, hsum_P, hk1]
  ring

/-! ### Concatenating and splitting subdivisions -/

/-- Concatenate two subdivisions `P : IntervalSubdivision a c` and `Q : IntervalSubdivision c b`
into a single subdivision of `[a, b]` sharing the split node `c`. -/
def joinSubdivision {a c b : ℝ} (P : IntervalSubdivision a c)
    (Q : IntervalSubdivision c b) : IntervalSubdivision a b where
  n := P.n + Q.n
  hn := Nat.add_pos_left P.hn Q.n
  pts j :=
    if h : (j : ℕ) ≤ P.n then P.pts ⟨j, by omega⟩
    else Q.pts ⟨(j : ℕ) - P.n, by omega⟩
  monotone := by
    have hac : a ≤ c := P.hab
    have hcb : c ≤ b := Q.hab
    have Hstep : ∀ m : ℕ, (hm : m + 1 ≤ P.n + Q.n) →
        (if h : m ≤ P.n then P.pts ⟨m, by omega⟩ else Q.pts ⟨m - P.n, by omega⟩) ≤
        (if h : m + 1 ≤ P.n then P.pts ⟨m + 1, by omega⟩
          else Q.pts ⟨(m + 1) - P.n, by omega⟩) := by
      intro m hm
      by_cases hm_lt : m < P.n
      · have hm_le : m ≤ P.n := hm_lt.le
        have hm1_le : m + 1 ≤ P.n := hm_lt
        simp only [hm_le, hm1_le, ↓reduceDIte]
        exact P.monotone (Nat.le_succ m)
      · by_cases hm_eq : m = P.n
        · subst hm_eq
          have hfalse : ¬ (P.n + 1 ≤ P.n) := Nat.not_succ_le_self _
          simp only [le_rfl, hfalse, ↓reduceDIte, Nat.add_sub_cancel_left]
          have hPlast : P.pts ⟨P.n, Nat.lt_succ_self P.n⟩ = c := P.pts_last
          rw [hPlast]
          exact (Q.pts_mem_Icc ⟨1, by omega⟩).1
        · have h1 : ¬ (m ≤ P.n) := by omega
          have h2 : ¬ (m + 1 ≤ P.n) := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact Q.monotone (show m - P.n ≤ (m + 1) - P.n by omega)
    have Hmono : ∀ (b' a' : ℕ) (hab' : a' ≤ b') (hb : b' ≤ P.n + Q.n),
        (if h : a' ≤ P.n then P.pts ⟨a', by omega⟩ else Q.pts ⟨a' - P.n, by omega⟩) ≤
        (if h : b' ≤ P.n then P.pts ⟨b', by omega⟩ else Q.pts ⟨b' - P.n, by omega⟩) := by
      intro b'
      induction b' with
      | zero =>
        intro a' hab' _
        have ha0 : a' = 0 := Nat.eq_zero_of_le_zero hab'
        subst ha0; exact le_rfl
      | succ b' ih =>
        intro a' hab' hb
        rcases eq_or_lt_of_le hab' with rfl | hlt
        · exact le_rfl
        · exact (ih a' (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)).trans (Hstep b' hb)
    intro i j hij
    exact Hmono j i hij (Nat.lt_succ_iff.mp j.isLt)
  pts_zero := by simp [P.pts_zero]
  pts_last := by
    have hfalse : ¬ (P.n + Q.n ≤ P.n) := by have := Q.hn; omega
    simp only [Fin.val_last, hfalse, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact Q.pts_last

/-- Mesh bound for `joinSubdivision`. -/
theorem mesh_joinSubdivision_le {a c b : ℝ} (P : IntervalSubdivision a c)
    (Q : IntervalSubdivision c b) :
    (joinSubdivision P Q).mesh ≤ max P.mesh Q.mesh := by
  let R := joinSubdivision P Q
  have hRn : R.n = P.n + Q.n := rfl
  rw [IntervalSubdivision.mesh_le_iff]
  intro i
  change R.pts i.succ - R.pts i.castSucc ≤ max P.mesh Q.mesh
  have hi_lt : (i : ℕ) < P.n + Q.n := hRn ▸ i.isLt
  have hcs_v : (i.castSucc : ℕ) = (i : ℕ) := rfl
  have hsc_v : (i.succ : ℕ) = (i : ℕ) + 1 := rfl
  change (if h : (i.succ : ℕ) ≤ P.n then P.pts ⟨(i.succ : ℕ), by omega⟩
        else Q.pts ⟨(i.succ : ℕ) - P.n, by omega⟩) -
      (if h : (i.castSucc : ℕ) ≤ P.n then P.pts ⟨(i.castSucc : ℕ), by omega⟩
        else Q.pts ⟨(i.castSucc : ℕ) - P.n, by omega⟩) ≤ max P.mesh Q.mesh
  by_cases hi_lt_P : (i : ℕ) < P.n
  · have h1 : (i.castSucc : ℕ) ≤ P.n := by rw [hcs_v]; exact hi_lt_P.le
    have h2 : (i.succ : ℕ) ≤ P.n := by rw [hsc_v]; exact hi_lt_P
    simp only [h1, h2, ↓reduceDIte]
    have hP0 : (⟨(i.castSucc : ℕ), by omega⟩ : Fin (P.n + 1)) =
        (⟨(i : ℕ), hi_lt_P⟩ : Fin P.n).castSucc := rfl
    have hP1 : (⟨(i.succ : ℕ), by omega⟩ : Fin (P.n + 1)) =
        (⟨(i : ℕ), hi_lt_P⟩ : Fin P.n).succ := rfl
    rw [hP0, hP1]
    exact (P.sub_le_mesh ⟨(i : ℕ), hi_lt_P⟩).trans (le_max_left _ _)
  · have hi_ge : P.n ≤ (i : ℕ) := not_lt.mp hi_lt_P
    by_cases hi_eq : (i : ℕ) = P.n
    · have h1 : (i.castSucc : ℕ) ≤ P.n := by rw [hcs_v, hi_eq]
      have h2 : ¬ ((i.succ : ℕ) ≤ P.n) := by rw [hsc_v, hi_eq]; omega
      simp only [h1, h2, ↓reduceDIte]
      have hcast : (⟨(i.castSucc : ℕ), by omega⟩ : Fin (P.n + 1)) = Fin.last P.n := by
        ext; change (i.castSucc : ℕ) = P.n; omega
      have hsucc : (⟨(i.succ : ℕ) - P.n, by omega⟩ : Fin (Q.n + 1)) =
          (⟨0, Q.hn⟩ : Fin Q.n).succ := by
        ext; change (i.succ : ℕ) - P.n = 0 + 1; omega
      rw [hcast, hsucc, P.pts_last]
      calc
        Q.pts (⟨0, Q.hn⟩ : Fin Q.n).succ - c
          = Q.pts (⟨0, Q.hn⟩ : Fin Q.n).succ - Q.pts (⟨0, Q.hn⟩ : Fin Q.n).castSucc := by
            rw [show Q.pts (⟨0, Q.hn⟩ : Fin Q.n).castSucc = c from Q.pts_zero]
        _ ≤ Q.mesh := Q.sub_le_mesh ⟨0, Q.hn⟩
        _ ≤ max P.mesh Q.mesh := le_max_right _ _
    · have hi_gt : P.n < (i : ℕ) := lt_of_le_of_ne hi_ge (Ne.symm hi_eq)
      have h1 : ¬ ((i.castSucc : ℕ) ≤ P.n) := by rw [hcs_v]; omega
      have h2 : ¬ ((i.succ : ℕ) ≤ P.n) := by rw [hsc_v]; omega
      simp only [h1, h2, ↓reduceDIte]
      have hq0 : (⟨(i.castSucc : ℕ) - P.n, by omega⟩ : Fin (Q.n + 1)) =
          (⟨(i : ℕ) - P.n, by omega⟩ : Fin Q.n).castSucc := by
        ext; change (i.castSucc : ℕ) - P.n = (i : ℕ) - P.n; omega
      have hq1 : (⟨(i.succ : ℕ) - P.n, by omega⟩ : Fin (Q.n + 1)) =
          (⟨(i : ℕ) - P.n, by omega⟩ : Fin Q.n).succ := by
        ext; change (i.succ : ℕ) - P.n = (i : ℕ) - P.n + 1; omega
      rw [hq0, hq1]
      exact (Q.sub_le_mesh ⟨(i : ℕ) - P.n, by omega⟩).trans (le_max_right _ _)

private lemma sum_localFracLeftSum_range {α : ℝ} (f : ℝ → FractalReal α) {a b : ℝ}
    (P : IntervalSubdivision a b) :
    ∑ i : Fin P.n, (f (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) =
      ∑ m ∈ Finset.range P.n,
        if hm : m < P.n then
          (f (P.pts ⟨m, by omega⟩)).val * (P.pts ⟨m + 1, by omega⟩ - P.pts ⟨m, by omega⟩)
        else 0 := by
  let F : ℕ → ℝ := fun m ↦
    if hm : m < P.n then
      (f (P.pts ⟨m, by omega⟩)).val * (P.pts ⟨m + 1, by omega⟩ - P.pts ⟨m, by omega⟩)
    else 0
  have hL : (∑ i : Fin P.n, (f (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc)) =
      ∑ i : Fin P.n, F i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [F, i.isLt]
    rfl
  rw [hL]
  exact Fin.sum_univ_eq_sum_range F P.n

/-- Riemann-sum additivity under `joinSubdivision`. -/
theorem localFracLeftSum_joinSubdivision (α : ℝ) (f : ℝ → FractalReal α) {a c b : ℝ}
    (P : IntervalSubdivision a c) (Q : IntervalSubdivision c b) :
    localFracLeftSum α f (joinSubdivision P Q) =
      localFracLeftSum α f P + localFracLeftSum α f Q := by
  let R := joinSubdivision P Q
  have hRn : R.n = P.n + Q.n := rfl
  rw [FractalReal.ext_iff, FractalReal.val_add, localFracLeftSum_def, localFracLeftSum_def,
    localFracLeftSum_def]
  simp only [FractalReal.val_smul, FractalReal.val_sum, FractalReal.val_mul,
    FractalReal.val_ofReal]
  rw [← mul_add]
  congr 1
  change ∑ i : Fin R.n, (f (R.pts i.castSucc)).val * (R.pts i.succ - R.pts i.castSucc) = _
  rw [sum_localFracLeftSum_range f R, sum_localFracLeftSum_range f P,
    sum_localFracLeftSum_range f Q]
  have hR_sum :
      (∑ m ∈ Finset.range R.n,
        if hm : m < R.n then
          (f (R.pts ⟨m, by omega⟩)).val * (R.pts ⟨m + 1, by omega⟩ - R.pts ⟨m, by omega⟩)
        else 0) =
      ∑ m ∈ Finset.range (P.n + Q.n),
        (if hm : m < P.n + Q.n then
          (f (R.pts ⟨m, by omega⟩)).val * (R.pts ⟨m + 1, by omega⟩ - R.pts ⟨m, by omega⟩)
        else 0) := by
    change (∑ m ∈ Finset.range (P.n + Q.n), _) = _
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < P.n + Q.n := Finset.mem_range.mp hm
    have hm_R : m < R.n := hRn ▸ hm_lt
    simp only [hm_lt, hm_R, ↓reduceDIte]
  rw [hR_sum, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < P.n := Finset.mem_range.mp hm
    have hsum_lt : m < P.n + Q.n := by omega
    simp only [hm_lt, hsum_lt, ↓reduceDIte]
    have h1 : R.pts ⟨m, by omega⟩ = P.pts ⟨m, by omega⟩ := by
      change (if h : m ≤ P.n then P.pts ⟨m, by omega⟩ else Q.pts _) = _
      simp [hm_lt.le]
    have h2 : R.pts ⟨m + 1, by omega⟩ = P.pts ⟨m + 1, by omega⟩ := by
      change (if h : m + 1 ≤ P.n then P.pts ⟨m + 1, by omega⟩ else Q.pts _) = _
      simp [show m + 1 ≤ P.n from hm_lt]
    rw [h1, h2]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < Q.n := Finset.mem_range.mp hm
    have hsum_lt : P.n + m < P.n + Q.n := Nat.add_lt_add_left hm_lt P.n
    simp only [hm_lt, hsum_lt, ↓reduceDIte]
    have h1 : R.pts ⟨P.n + m, by omega⟩ = Q.pts ⟨m, by omega⟩ := by
      change (if h : P.n + m ≤ P.n then P.pts _ else Q.pts ⟨(P.n + m) - P.n, by omega⟩) = _
      by_cases hm0 : m = 0
      · subst hm0
        simp only [add_zero, le_rfl, ↓reduceDIte]
        exact P.pts_last.trans Q.pts_zero.symm
      · have hnot : ¬ (P.n + m ≤ P.n) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    have h2 : R.pts ⟨P.n + m + 1, by omega⟩ = Q.pts ⟨m + 1, by omega⟩ := by
      change (if h : P.n + m + 1 ≤ P.n then P.pts _
        else Q.pts ⟨(P.n + m + 1) - P.n, by omega⟩) = _
      have hnot : ¬ (P.n + m + 1 ≤ P.n) := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨(P.n + m + 1) - P.n, by omega⟩ : Fin (Q.n + 1)) = ⟨m + 1, by omega⟩ := by
        ext; simp; omega
      rw [hidx]
    rw [h1, h2]

/-- Left half obtained by inserting `c ∈ [a, b]` into `P : IntervalSubdivision a b`. -/
def splitLeftSubdivision {a b c : ℝ} (P : IntervalSubdivision a b) (hc : c ∈ Icc a b) :
    IntervalSubdivision a c where
  n := (P.cellIdx c : ℕ) + 1
  hn := Nat.succ_pos _
  pts j := (insertPtSubdivision P hc).pts ⟨j, by
    have hk_lt : (P.cellIdx c : ℕ) < P.n := (P.cellIdx c).isLt
    have hn_eq : (insertPtSubdivision P hc).n = P.n + 1 := rfl
    omega⟩
  monotone i j hij :=
    (insertPtSubdivision P hc).monotone (show (⟨i, _⟩ : Fin _) ≤ ⟨j, _⟩ from hij)
  pts_zero := (insertPtSubdivision P hc).pts_zero
  pts_last := by
    have hk_lt : (P.cellIdx c : ℕ) < P.n := (P.cellIdx c).isLt
    have hn_eq : (insertPtSubdivision P hc).n = P.n + 1 := rfl
    exact insertPtSubdivision_pts_mid P hc ⟨(P.cellIdx c : ℕ) + 1, by omega⟩ rfl

/-- Right half obtained by inserting `c ∈ [a, b]` into `P : IntervalSubdivision a b`. -/
def splitRightSubdivision {a b c : ℝ} (P : IntervalSubdivision a b) (hc : c ∈ Icc a b) :
    IntervalSubdivision c b where
  n := P.n - (P.cellIdx c : ℕ)
  hn := Nat.sub_pos_of_lt (P.cellIdx c).isLt
  pts j := (insertPtSubdivision P hc).pts ⟨(P.cellIdx c : ℕ) + 1 + j, by
    have hk_lt : (P.cellIdx c : ℕ) < P.n := (P.cellIdx c).isLt
    have hn_eq : (insertPtSubdivision P hc).n = P.n + 1 := rfl
    omega⟩
  monotone i j hij := by
    refine (insertPtSubdivision P hc).monotone ?_
    change (P.cellIdx c : ℕ) + 1 + (i : ℕ) ≤ (P.cellIdx c : ℕ) + 1 + (j : ℕ)
    exact Nat.add_le_add_left hij _
  pts_zero := by
    have hk_lt : (P.cellIdx c : ℕ) < P.n := (P.cellIdx c).isLt
    have hn_eq : (insertPtSubdivision P hc).n = P.n + 1 := rfl
    exact insertPtSubdivision_pts_mid P hc ⟨(P.cellIdx c : ℕ) + 1 + 0, by omega⟩ rfl
  pts_last := by
    have hk_lt : (P.cellIdx c : ℕ) < P.n := (P.cellIdx c).isLt
    have hn_eq : (insertPtSubdivision P hc).n = P.n + 1 := rfl
    change (insertPtSubdivision P hc).pts
      ⟨(P.cellIdx c : ℕ) + 1 + (P.n - (P.cellIdx c : ℕ)), by omega⟩ = b
    have heq : (⟨(P.cellIdx c : ℕ) + 1 + (P.n - (P.cellIdx c : ℕ)), by omega⟩ :
        Fin ((insertPtSubdivision P hc).n + 1)) = Fin.last (insertPtSubdivision P hc).n := by
      ext; change (P.cellIdx c : ℕ) + 1 + (P.n - (P.cellIdx c : ℕ)) = P.n + 1; omega
    rw [heq]
    exact (insertPtSubdivision P hc).pts_last

/-- Mesh bound for `splitLeftSubdivision`. -/
theorem mesh_splitLeftSubdivision_le {a b c : ℝ} (P : IntervalSubdivision a b) (hc : c ∈ Icc a b) :
    (splitLeftSubdivision P hc).mesh ≤ P.mesh := by
  let Q := insertPtSubdivision P hc
  have hQn : Q.n = P.n + 1 := rfl
  have hk_lt : (P.cellIdx c : ℕ) < P.n := (P.cellIdx c).isLt
  have hLn : (splitLeftSubdivision P hc).n = (P.cellIdx c : ℕ) + 1 := rfl
  rw [IntervalSubdivision.mesh_le_iff]
  intro i
  have hi_lt : (i : ℕ) < (P.cellIdx c : ℕ) + 1 := hLn ▸ i.isLt
  change Q.pts ⟨(i.succ : ℕ), by omega⟩ - Q.pts ⟨(i.castSucc : ℕ), by omega⟩ ≤ P.mesh
  let j : Fin Q.n := ⟨i, by omega⟩
  have h1 : (⟨(i.succ : ℕ), by omega⟩ : Fin (Q.n + 1)) = j.succ := rfl
  have h2 : (⟨(i.castSucc : ℕ), by omega⟩ : Fin (Q.n + 1)) = j.castSucc := rfl
  rw [h1, h2]
  exact (Q.sub_le_mesh j).trans (mesh_insertPtSubdivision_le P hc)

/-- Mesh bound for `splitRightSubdivision`. -/
theorem mesh_splitRightSubdivision_le {a b c : ℝ} (P : IntervalSubdivision a b)
    (hc : c ∈ Icc a b) :
    (splitRightSubdivision P hc).mesh ≤ P.mesh := by
  let Q := insertPtSubdivision P hc
  have hQn : Q.n = P.n + 1 := rfl
  have hk_lt : (P.cellIdx c : ℕ) < P.n := (P.cellIdx c).isLt
  have hRn : (splitRightSubdivision P hc).n = P.n - (P.cellIdx c : ℕ) := rfl
  rw [IntervalSubdivision.mesh_le_iff]
  intro i
  have hi_lt : (i : ℕ) < P.n - (P.cellIdx c : ℕ) := hRn ▸ i.isLt
  change Q.pts ⟨(P.cellIdx c : ℕ) + 1 + (i.succ : ℕ), by omega⟩ -
      Q.pts ⟨(P.cellIdx c : ℕ) + 1 + (i.castSucc : ℕ), by omega⟩ ≤ P.mesh
  let j : Fin Q.n := ⟨(P.cellIdx c : ℕ) + 1 + i, by omega⟩
  have h1 : (⟨(P.cellIdx c : ℕ) + 1 + (i.succ : ℕ), by omega⟩ : Fin (Q.n + 1)) = j.succ := by
    ext; simp [j, Fin.val_succ]; omega
  have h2 : (⟨(P.cellIdx c : ℕ) + 1 + (i.castSucc : ℕ), by omega⟩ : Fin (Q.n + 1)) =
      j.castSucc := rfl
  rw [h1, h2]
  exact (Q.sub_le_mesh j).trans (mesh_insertPtSubdivision_le P hc)

/-- Riemann-sum splitting identity for `insertPtSubdivision`, `splitLeftSubdivision`, and
`splitRightSubdivision`. -/
theorem localFracLeftSum_split_add {a b c : ℝ} (α : ℝ) (f : ℝ → FractalReal α)
    (P : IntervalSubdivision a b) (hc : c ∈ Icc a b) :
    localFracLeftSum α f (insertPtSubdivision P hc) =
      localFracLeftSum α f (splitLeftSubdivision P hc) +
        localFracLeftSum α f (splitRightSubdivision P hc) := by
  let Q := insertPtSubdivision P hc
  let L := splitLeftSubdivision P hc
  let R := splitRightSubdivision P hc
  have hk_lt : (P.cellIdx c : ℕ) < P.n := (P.cellIdx c).isLt
  have hQn : Q.n = P.n + 1 := rfl
  have hLn : L.n = (P.cellIdx c : ℕ) + 1 := rfl
  have hRn : R.n = P.n - (P.cellIdx c : ℕ) := rfl
  have hQ_n : Q.n = L.n + R.n := by omega
  rw [FractalReal.ext_iff, FractalReal.val_add, localFracLeftSum_def, localFracLeftSum_def,
    localFracLeftSum_def]
  simp only [FractalReal.val_smul, FractalReal.val_sum, FractalReal.val_mul,
    FractalReal.val_ofReal]
  rw [← mul_add]
  congr 1
  change ∑ i : Fin Q.n, (f (Q.pts i.castSucc)).val * (Q.pts i.succ - Q.pts i.castSucc) =
    ∑ i : Fin L.n, (f (L.pts i.castSucc)).val * (L.pts i.succ - L.pts i.castSucc) +
      ∑ i : Fin R.n, (f (R.pts i.castSucc)).val * (R.pts i.succ - R.pts i.castSucc)
  rw [sum_localFracLeftSum_range f Q, sum_localFracLeftSum_range f L,
    sum_localFracLeftSum_range f R]
  have hQ_sum :
      (∑ m ∈ Finset.range Q.n,
        if hm : m < Q.n then
          (f (Q.pts ⟨m, by omega⟩)).val * (Q.pts ⟨m + 1, by omega⟩ - Q.pts ⟨m, by omega⟩)
        else 0) =
      ∑ m ∈ Finset.range (L.n + R.n),
        (if hm : m < L.n + R.n then
          (f (Q.pts ⟨m, by omega⟩)).val * (Q.pts ⟨m + 1, by omega⟩ - Q.pts ⟨m, by omega⟩)
        else 0) := by
    have hrange : Finset.range Q.n = Finset.range (L.n + R.n) := congrArg Finset.range hQ_n
    rw [hrange]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_sum : m < L.n + R.n := Finset.mem_range.mp hm
    have hm_Q : m < Q.n := hQ_n ▸ hm_sum
    simp only [hm_sum, hm_Q, ↓reduceDIte]
  rw [hQ_sum, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < L.n := Finset.mem_range.mp hm
    have hm_sum : m < L.n + R.n := by omega
    simp only [hm_lt, hm_sum, ↓reduceDIte]
    rfl
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < R.n := Finset.mem_range.mp hm
    have hm_sum : L.n + m < L.n + R.n := by omega
    simp only [hm_lt, hm_sum, ↓reduceDIte]
    have h1 : Q.pts ⟨L.n + m, by omega⟩ = R.pts ⟨m, by omega⟩ := by
      change Q.pts ⟨L.n + m, by omega⟩ = Q.pts ⟨(P.cellIdx c : ℕ) + 1 + m, by omega⟩
      have hi1 : (⟨L.n + m, by omega⟩ : Fin (Q.n + 1)) =
          ⟨(P.cellIdx c : ℕ) + 1 + m, by omega⟩ := by ext; simp [hLn]
      rw [hi1]
    have h2 : Q.pts ⟨L.n + m + 1, by omega⟩ = R.pts ⟨m + 1, by omega⟩ := by
      change Q.pts ⟨L.n + m + 1, by omega⟩ = Q.pts ⟨(P.cellIdx c : ℕ) + 1 + (m + 1), by omega⟩
      have hi2 : (⟨L.n + m + 1, by omega⟩ : Fin (Q.n + 1)) =
          ⟨(P.cellIdx c : ℕ) + 1 + (m + 1), by omega⟩ := by ext; simp [hLn]; omega
      rw [hi2]
    rw [h1, h2]

end Papers.arxiv_2004_06852
