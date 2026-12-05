module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Armaselu, "Improved Algorithm for
   Computing the Maximum-volume Bichromatic Separating Box", arXiv:2012.12846,
   https://arxiv.org/abs/2012.12846. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12846.CasesBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refutation of Lemma 1 (`main.tex:556-569`) and Standing-Hypothesis Non-Vacuity

Constructs a concrete 3D general-position bichromatic point set (`lemma1Red`, `lemma1Blue`,
2 red points and 19 blue points with all coordinates pairwise distinct integers and finite
`S_max`) and proves unconditionally under standard Lean axioms:

* `standing_hypotheses_nonvacuous`: `StandingHyps lemma1Red lemma1Blue` holds simultaneously
  (nonempty `R`, `B` disjoint from `S_min`, finite `S_max`, strict general position).
* `xzArea_monge` & `unblocked_case7_totally_monotone`: positive sanity check showing that in the
  *absence* of `BRK` blockers creating holes, the `XZ`-projection area
  `(xR j - xL) * (zT i - zB j)` is Monge and the unblocked 3D box volume matrix is totally
  monotone.
* `lemma_1_defined_not_contiguous`: refutes `main.tex:562` ("the defined portion of `M[k]` is
  contiguous"): in row 0 of the Case 7 depth slice `M[k]`, columns 0, 2, 3 are valid Case 7
  candidate boxes while middle column 1 contains the blocker `q ∈ BRK` in its open interior.
* `lemma_1_yz_projection_not_argmax_preserving`: refutes `main.tex:564-568` (projecting onto the
  plane supporting `H` preserves largest boxes): the `YZ`-projection strictly selects column 0 in
  every row, while the actual 3D volume is strictly maximized at columns `2, 1, 2, 3`.
* `lemma_1_no_totally_monotone_completion_fixed_rows`: refutes total (inverse) monotonicity of
  any row-maximum-preserving matrix `M'[k]` in the natural row order under *any* column
  permutation `σ : Equiv.Perm (Fin 4)`.
* `lemma_1_refuted`: **headline disproof of Lemma 1 (`main.tex:556-558`)**: even allowing
  arbitrary row permutations `π`, arbitrary column permutations `σ`, arbitrary strictly monotone
  per-row value transformations `f r` on defined entries, and arbitrary real padding strictly below
  each row's true valid maximum, *no* weakly totally monotone or weakly inverse totally monotone
  completion `M'[k]` of `M[k]` exists.
-/

public section

namespace Papers.arxiv_2012_12846

/-! ### Total Monotonicity and Unblocked `XZ`-Projection Monge Property -/

/-- A real matrix `A` is weakly totally monotone if `A i₁ j₁ < A i₁ j₂ → A i₂ j₁ ≤ A i₂ j₂`
for all `i₁ < i₂` and `j₁ < j₂` (Aggarwal–Klawe–Moran–Shor–Wilber 1987, `[Smawk]`). -/
def IsWeaklyTotallyMonotone {m n : ℕ} (A : Fin m → Fin n → ℝ) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ < i₂ → ∀ j₁ j₂ : Fin n, j₁ < j₂ →
    A i₁ j₁ < A i₁ j₂ → A i₂ j₁ ≤ A i₂ j₂

/-- Strict total monotonicity (`A i₁ j₁ < A i₁ j₂ → A i₂ j₁ < A i₂ j₂`). -/
def IsTotallyMonotone {m n : ℕ} (A : Fin m → Fin n → ℝ) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ < i₂ → ∀ j₁ j₂ : Fin n, j₁ < j₂ →
    A i₁ j₁ < A i₁ j₂ → A i₂ j₁ < A i₂ j₂

/-- Weak inverse total monotonicity (`A i₁ j₁ > A i₁ j₂ → A i₂ j₁ ≥ A i₂ j₂`). -/
def IsWeaklyInverseTotallyMonotone {m n : ℕ} (A : Fin m → Fin n → ℝ) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ < i₂ → ∀ j₁ j₂ : Fin n, j₁ < j₂ →
    A i₁ j₂ < A i₁ j₁ → A i₂ j₂ ≤ A i₂ j₁

/-- Strict inverse total monotonicity (`A i₁ j₁ > A i₁ j₂ → A i₂ j₁ > A i₂ j₂`). -/
def IsInverseTotallyMonotone {m n : ℕ} (A : Fin m → Fin n → ℝ) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ < i₂ → ∀ j₁ j₂ : Fin n, j₁ < j₂ →
    A i₁ j₂ < A i₁ j₁ → A i₂ j₂ < A i₂ j₁

theorem isTotallyMonotone_imp_weak {m n : ℕ} {A : Fin m → Fin n → ℝ}
    (h : IsTotallyMonotone A) : IsWeaklyTotallyMonotone A :=
  fun i₁ i₂ hi j₁ j₂ hj hlt => (h i₁ i₂ hi j₁ j₂ hj hlt).le

theorem isInverseTotallyMonotone_imp_weak {m n : ℕ} {A : Fin m → Fin n → ℝ}
    (h : IsInverseTotallyMonotone A) : IsWeaklyInverseTotallyMonotone A :=
  fun i₁ i₂ hi j₁ j₂ hj hlt => (h i₁ i₂ hi j₁ j₂ hj hlt).le

/-- Positive diagnostic: when `zT` is increasing in `i` and `xR` is increasing in `j`, the
`XZ`-projection area `A(i, j) = (xR j - xL) * (zT i - zB j)` satisfies the Monge (supermodular)
inequality, so in the *unblocked* setting the 3D volume matrix
`(xR j - xL) * (yF - yK i) * (zT i - zB j)` is totally monotone (unlike the `YZ`-projection
claimed at `main.tex:565` and unlike general Case 7 slices with `BRK` holes). -/
theorem xzArea_monge {m n : ℕ} (xL : ℝ) (zT : Fin m → ℝ) (xR zB : Fin n → ℝ)
    (hzT : Monotone zT) (hxR : Monotone xR)
    {i₁ i₂ : Fin m} (hi : i₁ ≤ i₂) {j₁ j₂ : Fin n} (hj : j₁ ≤ j₂) :
    (xR j₁ - xL) * (zT i₂ - zB j₁) + (xR j₂ - xL) * (zT i₁ - zB j₂) ≤
      (xR j₁ - xL) * (zT i₁ - zB j₁) + (xR j₂ - xL) * (zT i₂ - zB j₂) := by
  have h1 : 0 ≤ (xR j₂ - xR j₁) * (zT i₂ - zT i₁) :=
    mul_nonneg (sub_nonneg.mpr (hxR hj)) (sub_nonneg.mpr (hzT hi))
  linarith

/-- Positive diagnostic: multiplying rows of the unblocked `XZ`-area matrix by positive `y`-depths
`yF - yK i > 0` yields a strictly totally monotone 3D volume matrix. -/
theorem unblocked_case7_totally_monotone {m n : ℕ} (xL yF : ℝ) (yK zT : Fin m → ℝ)
    (xR zB : Fin n → ℝ) (hzT : Monotone zT) (hxR : Monotone xR)
    (hy : ∀ i, yK i < yF) :
    IsTotallyMonotone (fun i j => (xR j - xL) * (yF - yK i) * (zT i - zB j)) := by
  intro i₁ i₂ hi j₁ j₂ hj hlt
  have hy₁ : 0 < yF - yK i₁ := sub_pos.mpr (hy i₁)
  have hy₂ : 0 < yF - yK i₂ := sub_pos.mpr (hy i₂)
  have hltA : (xR j₁ - xL) * (zT i₁ - zB j₁) < (xR j₂ - xL) * (zT i₁ - zB j₂) := by
    have : (yF - yK i₁) * ((xR j₁ - xL) * (zT i₁ - zB j₁)) <
        (yF - yK i₁) * ((xR j₂ - xL) * (zT i₁ - zB j₂)) := by linarith
    exact lt_of_mul_lt_mul_left this hy₁.le
  have hmon := xzArea_monge xL zT xR zB hzT hxR hi.le hj.le
  have hltA₂ : (xR j₁ - xL) * (zT i₂ - zB j₁) < (xR j₂ - xL) * (zT i₂ - zB j₂) := by linarith
  have hmul : (yF - yK i₂) * ((xR j₁ - xL) * (zT i₂ - zB j₁)) <
      (yF - yK i₂) * ((xR j₂ - xL) * (zT i₂ - zB j₂)) :=
    mul_lt_mul_of_pos_left hltA₂ hy₂
  linarith

/-! ### Explicit 2-Red, 19-Blue General-Position Counterexample for Lemma 1 -/

/-- The 2 red points defining `S_min = [-10, 10]³`. -/
noncomputable def lemma1Red : Finset Point3 :=
  {mkPt (-10) (-10) (-10), mkPt 10 10 10}

/-- Layer-`k` front-left pair in edge region `LF`. -/
def l1_pL : Point3 := mkPt (-90) 20 (-1)
/-- Layer-`k` front support in edge region `LF`. -/
def l1_pF : Point3 := mkPt (-20) 100 1

/-- Five `BRF` corner points generating 4 consecutive bottom-right pairs. -/
def l1_b : Fin 5 → Point3
  | 0 => mkPt 30 11 (-1300)
  | 1 => mkPt 60 12 (-930)
  | 2 => mkPt 110 13 (-480)
  | 3 => mkPt 210 14 (-350)
  | 4 => mkPt 260 15 (-20)

/-- Five `TRK` corner points generating 4 consecutive top-back pairs. -/
def l1_t : Fin 5 → Point3
  | 0 => mkPt 11 (-150) 20
  | 1 => mkPt 12 (-80) 360
  | 2 => mkPt 13 (-60) 380
  | 3 => mkPt 14 (-40) 425
  | 4 => mkPt 15 (-20) 600

/-- Single `BRK` blocker point creating a middle hole at `(row 0, col 1)`. -/
def l1_q : Point3 := mkPt 80 (-100) (-700)

/-- Six side-region bounding points ensuring finite `S_max` with pairwise distinct coordinates. -/
def l1_sL : Point3 := mkPt (-1000) (-2) (-3)
/-- Right `S_max` bounding point. -/
def l1_sR : Point3 := mkPt 1000 2 3
/-- Back `S_max` bounding point. -/
def l1_sK : Point3 := mkPt (-3) (-1000) (-4)
/-- Front `S_max` bounding point. -/
def l1_sF : Point3 := mkPt 3 1000 4
/-- Bottom `S_max` bounding point. -/
def l1_sB : Point3 := mkPt (-4) 5 (-2000)
/-- Top `S_max` bounding point. -/
def l1_sT : Point3 := mkPt 4 (-5) 2000

/-- The 19 blue points of the Lemma 1 counterexample (indexed by `Fin 19` for verification). -/
def l1_blueVec (n : Fin 19) : Point3 :=
  match n.val with
  | 0 => l1_pL
  | 1 => l1_pF
  | 2 => l1_b 0
  | 3 => l1_b 1
  | 4 => l1_b 2
  | 5 => l1_b 3
  | 6 => l1_b 4
  | 7 => l1_t 0
  | 8 => l1_t 1
  | 9 => l1_t 2
  | 10 => l1_t 3
  | 11 => l1_t 4
  | 12 => l1_q
  | 13 => l1_sL
  | 14 => l1_sR
  | 15 => l1_sK
  | 16 => l1_sF
  | 17 => l1_sB
  | _ => l1_sT

/-- The finite set of 19 blue points for the Lemma 1 counterexample. -/
noncomputable def lemma1Blue : Finset Point3 := by
  classical
  exact Finset.univ.image l1_blueVec

theorem lemma1Red_nonempty : lemma1Red.Nonempty :=
  ⟨mkPt (-10) (-10) (-10), by simp [lemma1Red]⟩

private theorem lemma1_minBox_eq :
    minEnclosingBox lemma1Red lemma1Red_nonempty =
      AxisBox.mk6 (-10) 10 (-10) 10 (-10) 10 (by norm_num) (by norm_num) (by norm_num) := by
  have h0 : mkPt (-10) (-10) (-10) ∈ lemma1Red := by simp [lemma1Red]
  have h1 : mkPt 10 10 10 ∈ lemma1Red := by simp [lemma1Red]
  have hle : minEnclosingBox lemma1Red lemma1Red_nonempty ≤
      AxisBox.mk6 (-10) 10 (-10) 10 (-10) 10 (by norm_num) (by norm_num) (by norm_num) :=
    minEnclosingBox_le_of_enclosing lemma1Red_nonempty fun r hr => by
      simp only [lemma1Red, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> rw [AxisBox.mem_iff] <;> intro i <;>
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp
  ext i
  · apply le_antisymm
    · exact (AxisBox.mem_iff.mp (mem_minEnclosingBox_of_mem lemma1Red_nonempty h0) i).1.trans
        (by rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp)
    · exact (AxisBox.le_iff.mp hle i).1
  · apply le_antisymm
    · exact (AxisBox.le_iff.mp hle i).2
    · exact (by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp :
        (AxisBox.mk6 (-10) 10 (-10) 10 (-10) 10 (by norm_num) (by norm_num)
          (by norm_num)).upper i ≤ mkPt 10 10 10 i).trans
        (AxisBox.mem_iff.mp (mem_minEnclosingBox_of_mem lemma1Red_nonempty h1) i).2

/-- Integer coordinates of all 21 points in `lemma1Red ∪ lemma1Blue` for decidable distinctness. -/
private def l1_allInt (n : Fin 21) : Fin 3 → ℤ :=
  match n.val with
  | 0 => ![-10, -10, -10]
  | 1 => ![10, 10, 10]
  | 2 => ![-90, 20, -1]
  | 3 => ![-20, 100, 1]
  | 4 => ![30, 11, -1300]
  | 5 => ![60, 12, -930]
  | 6 => ![110, 13, -480]
  | 7 => ![210, 14, -350]
  | 8 => ![260, 15, -20]
  | 9 => ![11, -150, 20]
  | 10 => ![12, -80, 360]
  | 11 => ![13, -60, 380]
  | 12 => ![14, -40, 425]
  | 13 => ![15, -20, 600]
  | 14 => ![80, -100, -700]
  | 15 => ![-1000, -2, -3]
  | 16 => ![1000, 2, 3]
  | 17 => ![-3, -1000, -4]
  | 18 => ![3, 1000, 4]
  | 19 => ![-4, 5, -2000]
  | _ => ![4, -5, 2000]

private theorem l1_allInt_distinct :
    ∀ a b : Fin 21, a ≠ b → ∀ i : Fin 3, l1_allInt a i ≠ l1_allInt b i := by
  decide

private theorem l1_mem_union_int {p : Point3} (hp : p ∈ lemma1Red ∪ lemma1Blue) :
    ∃ k : Fin 21, ∀ i : Fin 3, p i = (l1_allInt k i : ℝ) := by
  classical
  rcases Finset.mem_union.mp hp with hr | hb
  · simp only [lemma1Red, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, fun i => by fin_cases i <;> simp [l1_allInt]⟩
    · exact ⟨1, fun i => by fin_cases i <;> simp [l1_allInt]⟩
  · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨⟨m.1 + 2, by omega⟩, fun i => ?_⟩
    fin_cases m <;> fin_cases i <;>
      simp [l1_blueVec, l1_pL, l1_pF, l1_b, l1_t, l1_q, l1_sL, l1_sR, l1_sK, l1_sF, l1_sB, l1_sT,
        l1_allInt]

/-- **Public Standing-Hypothesis Non-Vacuity Theorem**: All standing hypotheses of Sections 1–2
(nonempty `R`, blue points disjoint from `S_min`, finite `S_max`, and strict general position with
pairwise distinct `x, y, z` coordinates) are jointly inhabited on `(lemma1Red, lemma1Blue)`. -/
theorem standing_hypotheses_nonvacuous : StandingHyps lemma1Red lemma1Blue where
  red_nonempty := lemma1Red_nonempty
  blue_disjoint_minBox := by
    classical
    intro b hb hmem
    rw [lemma1_minBox_eq, AxisBox.mem_iff] at hmem
    have h0 := hmem 0; have h1 := hmem 1; have h2 := hmem 2
    simp only [AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero,
      AxisBox.mk6_lower_one, AxisBox.mk6_upper_one,
      AxisBox.mk6_lower_two, AxisBox.mk6_upper_two] at h0 h1 h2
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hb
    fin_cases m <;>
      simp [l1_blueVec, l1_pL, l1_pF, l1_b, l1_t, l1_q, l1_sL, l1_sR, l1_sK, l1_sF, l1_sB,
        l1_sT] at h0 h1 h2 <;> linarith
  finite_maxBox := by
    classical
    rw [hasFiniteMaxBox_iff]
    intro f
    rw [lemma1_minBox_eq]
    cases f with
    | left =>
      refine ⟨l1_sL, Finset.mem_image.mpr ⟨13, Finset.mem_univ _, rfl⟩,
        mem_openHalfPrism_iff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_halfspace_iff]; simp [l1_sL]; norm_num
      · intro j hj; fin_cases j
        · exact absurd rfl hj
        · simp [l1_sL]; norm_num
        · simp [l1_sL]; norm_num
    | right =>
      refine ⟨l1_sR, Finset.mem_image.mpr ⟨14, Finset.mem_univ _, rfl⟩,
        mem_openHalfPrism_iff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_halfspace_iff]; simp [l1_sR]; norm_num
      · intro j hj; fin_cases j
        · exact absurd rfl hj
        · simp [l1_sR]; norm_num
        · simp [l1_sR]; norm_num
    | back =>
      refine ⟨l1_sK, Finset.mem_image.mpr ⟨15, Finset.mem_univ _, rfl⟩,
        mem_openHalfPrism_iff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_halfspace_iff]; simp [l1_sK]; norm_num
      · intro j hj; fin_cases j
        · simp [l1_sK]; norm_num
        · exact absurd rfl hj
        · simp [l1_sK]; norm_num
    | front =>
      refine ⟨l1_sF, Finset.mem_image.mpr ⟨16, Finset.mem_univ _, rfl⟩,
        mem_openHalfPrism_iff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_halfspace_iff]; simp [l1_sF]; norm_num
      · intro j hj; fin_cases j
        · simp [l1_sF]; norm_num
        · exact absurd rfl hj
        · simp [l1_sF]; norm_num
    | bottom =>
      refine ⟨l1_sB, Finset.mem_image.mpr ⟨17, Finset.mem_univ _, rfl⟩,
        mem_openHalfPrism_iff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_halfspace_iff]; simp [l1_sB]; norm_num
      · intro j hj; fin_cases j
        · simp [l1_sB]; norm_num
        · simp [l1_sB]; norm_num
        · exact absurd rfl hj
    | top =>
      refine ⟨l1_sT, Finset.mem_image.mpr ⟨18, Finset.mem_univ _, rfl⟩,
        mem_openHalfPrism_iff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_halfspace_iff]; simp [l1_sT]; norm_num
      · intro j hj; fin_cases j
        · simp [l1_sT]; norm_num
        · simp [l1_sT]; norm_num
        · exact absurd rfl hj
  general_position := by
    rw [isGeneralPosition_iff]
    intro p hp q hq hpq i heq
    obtain ⟨kp, hkp⟩ := l1_mem_union_int hp
    obtain ⟨kq, hkq⟩ := l1_mem_union_int hq
    have hkne : kp ≠ kq := by
      intro hkeq
      apply hpq
      ext j
      rw [hkp j, hkq j, hkeq]
    have hint : l1_allInt kp i = l1_allInt kq i := by
      exact_mod_cast (hkp i).symm.trans (heq.trans (hkq i))
    exact l1_allInt_distinct kp kq hkne i hint

/-! ### The Case 7 Depth Slice `M[k]` on `(lemma1Red, lemma1Blue)` -/

/-- Row `i` (`TRK` top-back pair `(t_i, t_{i+1})`) and column `j` (`BRF` bottom-right pair
`(b_j, b_{j+1})`) determine the candidate box `lemma1Box i j` for layer `k = (l1_pL, l1_pF)`. -/
def lemma1Box (i j : Fin 4) : AxisBox :=
  AxisBox.mk6 (-90) (l1_b j.succ 0) (l1_t i.castSucc 1) 100 (l1_b j.castSucc 2) (l1_t i.succ 2)
    (by fin_cases j <;> simp [l1_b] <;> norm_num)
    (by fin_cases i <;> simp [l1_t] <;> norm_num)
    (by fin_cases i <;> fin_cases j <;> simp [l1_b, l1_t] <;> norm_num)

/-- Entry `(0, 1)` of `M[k]` is NOT a separating box because `l1_q ∈ BRK` lies in its interior. -/
theorem lemma1Box_0_1_not_separating :
    ¬ IsSeparatingBox lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box 0 1) := by
  classical
  intro hSep
  have hqB : l1_q ∈ lemma1Blue := Finset.mem_image.mpr ⟨12, Finset.mem_univ _, rfl⟩
  have hqInt : l1_q ∈ (lemma1Box 0 1).interior := by
    rw [AxisBox.mem_interior_iff]
    intro i
    fin_cases i <;> (dsimp [lemma1Box, l1_q, l1_b, l1_t]; norm_num)
  exact standing_hypotheses_nonvacuous.blue_disjoint_minBox l1_q hqB
    ((isSeparatingBox_iff.mp hSep).2 l1_q hqB hqInt)

private def l1_boxIntLo (i j : Fin 4) (c : Fin 3) : ℤ :=
  match c.val with
  | 0 => -90
  | 1 => l1_allInt ⟨i.val + 9, by omega⟩ 1
  | _ => l1_allInt ⟨j.val + 4, by omega⟩ 2

private def l1_boxIntHi (i j : Fin 4) (c : Fin 3) : ℤ :=
  match c.val with
  | 0 => l1_allInt ⟨j.val + 5, by omega⟩ 0
  | 1 => 100
  | _ => l1_allInt ⟨i.val + 10, by omega⟩ 2

private theorem l1_boxInt_disjoint :
    ∀ i j : Fin 4, ¬ (i = 0 ∧ j = 1) → ∀ m : Fin 19,
      ¬ (∀ c : Fin 3, l1_boxIntLo i j c < l1_allInt ⟨m.val + 2, by omega⟩ c ∧
          l1_allInt ⟨m.val + 2, by omega⟩ c < l1_boxIntHi i j c) := by
  decide

private theorem l1_box_lower_eq_int (i j : Fin 4) (c : Fin 3) :
    (lemma1Box i j).lower c = (l1_boxIntLo i j c : ℝ) := by
  fin_cases c
  · simp [lemma1Box, l1_boxIntLo]
  · fin_cases i <;> simp [lemma1Box, l1_boxIntLo, l1_t, l1_allInt]
  · fin_cases j <;> simp [lemma1Box, l1_boxIntLo, l1_b, l1_allInt]

private theorem l1_box_upper_eq_int (i j : Fin 4) (c : Fin 3) :
    (lemma1Box i j).upper c = (l1_boxIntHi i j c : ℝ) := by
  fin_cases c
  · fin_cases j <;> simp [lemma1Box, l1_boxIntHi, l1_b, l1_allInt]
  · simp [lemma1Box, l1_boxIntHi]
  · fin_cases i <;> simp [lemma1Box, l1_boxIntHi, l1_t, l1_allInt]

private theorem l1_blueVec_eq_int (m : Fin 19) (c : Fin 3) :
    l1_blueVec m c = (l1_allInt ⟨m.val + 2, by omega⟩ c : ℝ) := by
  fin_cases m <;> fin_cases c <;>
    simp [l1_blueVec, l1_pL, l1_pF, l1_b, l1_t, l1_q, l1_sL, l1_sR, l1_sK, l1_sF, l1_sB, l1_sT,
      l1_allInt]

/-- Every entry `(i, j) ≠ (0, 1)` of `M[k]` is a genuine Case 7 candidate box (supported by
`pL, pF ∈ LF`, `t_i, t_{i+1} ∈ TRK`, and `b_j, b_{j+1} ∈ BRF`). -/
theorem lemma1Box_isCase7 {i j : Fin 4} (hne : ¬ (i = 0 ∧ j = 1)) :
    InCase7 lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box i j) := by
  classical
  let sup : Face → Point3
    | .left => l1_pL
    | .right => l1_b j.succ
    | .back => l1_t i.castSucc
    | .front => l1_pF
    | .bottom => l1_b j.castSucc
    | .top => l1_t i.succ
  have hSep : IsSeparatingBox lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box i j) := by
    rw [isSeparatingBox_iff]
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [lemma1Red, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;>
        · rw [AxisBox.mem_iff]; intro a
          fin_cases i <;> fin_cases j <;> fin_cases a <;>
            (dsimp [lemma1Box, l1_b, l1_t]; norm_num)
    · intro b hb hbInt
      exfalso
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hb
      refine l1_boxInt_disjoint i j hne m fun c => ?_
      have hc := AxisBox.mem_interior_iff.mp hbInt c
      rw [l1_box_lower_eq_int, l1_box_upper_eq_int, l1_blueVec_eq_int] at hc
      exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
  have hSupAll : ∀ f : Face, sup f ∈ lemma1Blue ∧ SupportsFace (lemma1Box i j) f (sup f) := by
    intro f
    cases f with
    | left =>
      refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
        supportsFace_mk6_mkPt (by rfl) (fun h => absurd rfl h) (fun _ => ?_) (fun _ => ?_)⟩
      · fin_cases i <;> (dsimp [l1_t, l1_pL]; norm_num)
      · fin_cases i <;> fin_cases j <;> (dsimp [l1_b, l1_t, l1_pL]; norm_num)
    | right =>
      refine ⟨Finset.mem_image.mpr ⟨⟨j.succ.1 + 2, by omega⟩, Finset.mem_univ _,
          by fin_cases j <;> rfl⟩, ?_⟩
      rw [supportsFace_iff]
      refine ⟨by rfl, fun a ha => ?_⟩
      fin_cases a
      · exact absurd rfl ha
      · fin_cases i <;> fin_cases j <;> (dsimp [sup, lemma1Box, l1_b, l1_t]; norm_num)
      · fin_cases i <;> fin_cases j <;> (dsimp [sup, lemma1Box, l1_b, l1_t]; norm_num)
    | back =>
      refine ⟨Finset.mem_image.mpr ⟨⟨i.castSucc.1 + 7, by omega⟩, Finset.mem_univ _,
          by fin_cases i <;> rfl⟩, ?_⟩
      rw [supportsFace_iff]
      refine ⟨by rfl, fun a ha => ?_⟩
      fin_cases a
      · fin_cases i <;> fin_cases j <;> (dsimp [sup, lemma1Box, l1_b, l1_t]; norm_num)
      · exact absurd rfl ha
      · fin_cases i <;> fin_cases j <;> (dsimp [sup, lemma1Box, l1_b, l1_t]; norm_num)
    | front =>
      refine ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩,
        supportsFace_mk6_mkPt (by rfl) (fun _ => ?_) (fun h => absurd rfl h) (fun _ => ?_)⟩
      · fin_cases j <;> (dsimp [l1_b, l1_pF]; norm_num)
      · fin_cases i <;> fin_cases j <;> (dsimp [l1_b, l1_t, l1_pF]; norm_num)
    | bottom =>
      refine ⟨Finset.mem_image.mpr ⟨⟨j.castSucc.1 + 2, by omega⟩, Finset.mem_univ _,
          by fin_cases j <;> rfl⟩, ?_⟩
      rw [supportsFace_iff]
      refine ⟨by rfl, fun a ha => ?_⟩
      fin_cases a
      · fin_cases j <;> (dsimp [sup, lemma1Box, l1_b]; norm_num)
      · fin_cases i <;> fin_cases j <;> (dsimp [sup, lemma1Box, l1_b, l1_t]; norm_num)
      · exact absurd rfl ha
    | top =>
      refine ⟨Finset.mem_image.mpr ⟨⟨i.succ.1 + 7, by omega⟩, Finset.mem_univ _,
          by fin_cases i <;> rfl⟩, ?_⟩
      rw [supportsFace_iff]
      refine ⟨by rfl, fun a ha => ?_⟩
      fin_cases a
      · fin_cases i <;> fin_cases j <;> (dsimp [sup, lemma1Box, l1_b, l1_t]; norm_num)
      · fin_cases i <;> (dsimp [sup, lemma1Box, l1_t]; norm_num)
      · exact absurd rfl ha
  have hCand : IsCandidateBox lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box i j) := by
    rw [isCandidateBox_iff]
    refine ⟨hSep, fun a => ?_, fun f => ⟨sup f, hSupAll f⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> (dsimp [lemma1Box, l1_b, l1_t]; norm_num)
  rw [inCase7_iff]
  refine ⟨sup, isSupportTuple_iff.mpr ⟨hCand, hSupAll⟩, .right, .back, by decide, ?_,
    Region26.TRK, by decide, by decide, by decide, ?_⟩
  · rw [supportCountIn_eq_card_filter
      (fun f : Face => f = .right ∨ f = .back ∨ f = .bottom ∨ f = .top)]
    · decide
    · intro f
      rw [lemma1_minBox_eq, mem_halfspace_iff]
      cases f <;> simp only [reduceCtorEq, or_false, or_true, iff_true, iff_false,
        Face.isUpper_right, Face.axis_right, ↓reduceIte]
      · dsimp [sup, l1_pL]; norm_num
      · fin_cases j <;> (dsimp [sup, l1_b]; norm_num)
      · fin_cases i <;> (dsimp [sup, l1_t]; norm_num)
      · dsimp [sup, l1_pF]; norm_num
      · fin_cases j <;> (dsimp [sup, l1_b]; norm_num)
      · fin_cases i <;> (dsimp [sup, l1_t]; norm_num)
  · rw [supportCountIn_eq_card_filter (fun f : Face => f = .back ∨ f = .top)]
    · decide
    · have fin3_all : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ a : Fin 3, P a := by
        intro P h0 h1 h2 a; fin_cases a <;> assumption
      intro f
      rw [lemma1_minBox_eq, Region26.mem_zone_iff]
      cases f <;> simp only [reduceCtorEq, or_false, or_true, iff_true, iff_false]
      · intro h0; have := h0 0
        rw [show Region26.TRK.sign 0 = .pos from rfl, Region26.coordInSign_pos] at this
        dsimp [sup, l1_pL] at this; norm_num at this
      · intro h2; have := h2 2
        rw [show Region26.TRK.sign 2 = .pos from rfl, Region26.coordInSign_pos] at this
        fin_cases j <;> (dsimp [sup, l1_b] at this; norm_num at this)
      · refine fin3_all ?_ ?_ ?_
        · rw [show Region26.TRK.sign 0 = .pos from rfl, Region26.coordInSign_pos]
          fin_cases i <;> (dsimp [sup, l1_t]; norm_num)
        · rw [show Region26.TRK.sign 1 = .neg from rfl, Region26.coordInSign_neg]
          fin_cases i <;> (dsimp [sup, l1_t]; norm_num)
        · rw [show Region26.TRK.sign 2 = .pos from rfl, Region26.coordInSign_pos]
          fin_cases i <;> (dsimp [sup, l1_t]; norm_num)
      · intro h0; have := h0 0
        rw [show Region26.TRK.sign 0 = .pos from rfl, Region26.coordInSign_pos] at this
        dsimp [sup, l1_pF] at this; norm_num at this
      · intro h2; have := h2 2
        rw [show Region26.TRK.sign 2 = .pos from rfl, Region26.coordInSign_pos] at this
        fin_cases j <;> (dsimp [sup, l1_b] at this; norm_num at this)
      · refine fin3_all ?_ ?_ ?_
        · rw [show Region26.TRK.sign 0 = .pos from rfl, Region26.coordInSign_pos]
          fin_cases i <;> (dsimp [sup, l1_t]; norm_num)
        · rw [show Region26.TRK.sign 1 = .neg from rfl, Region26.coordInSign_neg]
          fin_cases i <;> (dsimp [sup, l1_t]; norm_num)
        · rw [show Region26.TRK.sign 2 = .pos from rfl, Region26.coordInSign_pos]
          fin_cases i <;> (dsimp [sup, l1_t]; norm_num)

/-! ### Exact Volumes and `YZ`-Projection Areas on `(lemma1Red, lemma1Blue)` -/

/-- Volume `(xR - xL) * (yF - yK) * (zT - zB)` of `lemma1Box i j`. -/
def lemma1Vol (i j : Fin 4) : ℝ := (lemma1Box i j).volume

/-- Area `(yF - yK) * (zT - zB)` of the projection of `lemma1Box i j` onto the `YZ`-plane
supporting `H = H_R` (`main.tex:565-568`). -/
def lemma1YZArea (i j : Fin 4) : ℝ :=
  ((lemma1Box i j).yF - (lemma1Box i j).yK) * ((lemma1Box i j).zT - (lemma1Box i j).zB)

private theorem lemma1Vol_eval (i j : Fin 4) :
    lemma1Vol i j = (l1_b j.succ 0 - (-90)) * (100 - l1_t i.castSucc 1) *
      (l1_t i.succ 2 - l1_b j.castSucc 2) := by
  simp [lemma1Vol, AxisBox.volume_eq_mul, lemma1Box, AxisBox.xR_eq_upper, AxisBox.xL_eq_lower,
    AxisBox.yF_eq_upper, AxisBox.yK_eq_lower, AxisBox.zT_eq_upper, AxisBox.zB_eq_lower]

private theorem lemma1YZArea_eval (i j : Fin 4) :
    lemma1YZArea i j = (100 - l1_t i.castSucc 1) * (l1_t i.succ 2 - l1_b j.castSucc 2) := by
  simp [lemma1YZArea, lemma1Box, AxisBox.yF_eq_upper, AxisBox.yK_eq_lower,
    AxisBox.zT_eq_upper, AxisBox.zB_eq_lower]

/-! ### Refutation Theorems for Lemma 1 (`main.tex:556-569`) -/

/-- **Refutation of Lemma 1 Proof Claim 1 (`main.tex:562`)**: The defined portion of the Case 7
depth slice `M[k]` is *not* contiguous — in row 0, columns 0, 2, and 3 are valid Case 7 candidate
boxes while the intermediate column 1 is invalid (blocked by `l1_q ∈ BRK`). -/
theorem lemma_1_defined_not_contiguous :
    StandingHyps lemma1Red lemma1Blue ∧
      InCase7 lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box 0 0) ∧
      ¬ IsSeparatingBox lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box 0 1) ∧
      InCase7 lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box 0 2) ∧
      InCase7 lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box 0 3) :=
  ⟨standing_hypotheses_nonvacuous,
    lemma1Box_isCase7 (by decide),
    lemma1Box_0_1_not_separating,
    lemma1Box_isCase7 (by decide),
    lemma1Box_isCase7 (by decide)⟩

/-- **Refutation of Lemma 1 Proof Claim 2 (`main.tex:564-568`)**: Replacing 3D box volumes by the
areas of their projections onto the plane supporting `H` (the `YZ`-plane) does *not* preserve
row maxima — in every row `i : Fin 4`, the `YZ`-projection area is strictly maximized at column
`0`, whereas the actual 3D volume of `lemma1Box i j` is strictly larger at another valid column. -/
theorem lemma_1_yz_projection_not_argmax_preserving :
    StandingHyps lemma1Red lemma1Blue ∧
      ∀ i : Fin 4, ∃ j : Fin 4,
        InCase7 lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box i 0) ∧
        InCase7 lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box i j) ∧
        lemma1YZArea i j < lemma1YZArea i 0 ∧
        lemma1Vol i 0 < lemma1Vol i j := by
  refine ⟨standing_hypotheses_nonvacuous, fun i => ?_⟩
  fin_cases i
  · exact ⟨2, lemma1Box_isCase7 (by decide), lemma1Box_isCase7 (by decide),
      by rw [lemma1YZArea_eval, lemma1YZArea_eval]; dsimp [l1_b, l1_t]; norm_num,
      by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [l1_b, l1_t]; norm_num⟩
  · exact ⟨1, lemma1Box_isCase7 (by decide), lemma1Box_isCase7 (by decide),
      by rw [lemma1YZArea_eval, lemma1YZArea_eval]; dsimp [l1_b, l1_t]; norm_num,
      by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [l1_b, l1_t]; norm_num⟩
  · exact ⟨2, lemma1Box_isCase7 (by decide), lemma1Box_isCase7 (by decide),
      by rw [lemma1YZArea_eval, lemma1YZArea_eval]; dsimp [l1_b, l1_t]; norm_num,
      by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [l1_b, l1_t]; norm_num⟩
  · exact ⟨3, lemma1Box_isCase7 (by decide), lemma1Box_isCase7 (by decide),
      by rw [lemma1YZArea_eval, lemma1YZArea_eval]; dsimp [l1_b, l1_t]; norm_num,
      by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [l1_b, l1_t]; norm_num⟩

/-- True volume-maximizing valid column index in each row `i : Fin 4` of `M[k]`. -/
def lemma1BestCol : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 1
  | 2 => 2
  | 3 => 3

/-- Verify `lemma1BestCol i` is the unique strict volume maximizer among all valid columns in
row `i`. -/
theorem lemma1BestCol_strict_max (i j : Fin 4) (hvalid : ¬ (i = 0 ∧ j = 1))
    (hne : j ≠ lemma1BestCol i) :
    lemma1Vol i j < lemma1Vol i (lemma1BestCol i) := by
  rw [lemma1Vol_eval, lemma1Vol_eval]
  fin_cases i <;> fin_cases j <;>
    simp only [lemma1BestCol, ne_eq] at hvalid hne ⊢ <;>
    (try exact absurd rfl hne) <;>
    (try exact absurd ⟨rfl, rfl⟩ hvalid) <;>
    (dsimp [l1_b, l1_t]; norm_num)

/-- **Refutation of Lemma 1 in Fixed Row Order (`main.tex:556-558`)**: In the natural row order
of `M[k]`, *no* column permutation `σ : Equiv.Perm (Fin 4)` and *no* real matrix `M'` whose
strict row maxima match the true optimal valid columns (`lemma1BestCol`, namely `(2, 1, 2, 3)`)
can be weakly totally monotone or weakly inverse totally monotone. -/
theorem lemma_1_no_totally_monotone_completion_fixed_rows
    (σ : Equiv.Perm (Fin 4)) (M' : Fin 4 → Fin 4 → ℝ)
    (hmax : ∀ i : Fin 4, ∀ c : Fin 4, c ≠ σ.symm (lemma1BestCol i) →
      M' i c < M' i (σ.symm (lemma1BestCol i))) :
    ¬ IsWeaklyTotallyMonotone M' ∧ ¬ IsWeaklyInverseTotallyMonotone M' := by
  let c1 : Fin 4 := σ.symm 1
  let c2 : Fin 4 := σ.symm 2
  have hcne : c1 ≠ c2 := fun h => by
    have := σ.symm.injective h
    exact absurd this (by decide)
  have h0 : M' 0 c1 < M' 0 c2 := hmax 0 c1 hcne
  have h1 : M' 1 c2 < M' 1 c1 := hmax 1 c2 hcne.symm
  have h2 : M' 2 c1 < M' 2 c2 := hmax 2 c1 hcne
  constructor
  · intro hTM
    rcases lt_or_gt_of_ne hcne with hlt | hgt
    · have hle := hTM 0 1 (by decide) c1 c2 hlt h0
      linarith
    · have hle := hTM 1 2 (by decide) c2 c1 hgt h1
      linarith
  · intro hITM
    rcases lt_or_gt_of_ne hcne with hlt | hgt
    · have hle := hITM 1 2 (by decide) c1 c2 hlt h1
      linarith
    · have hle := hITM 0 1 (by decide) c2 c1 hgt h0
      linarith

/-- The 3-row sub-index selecting rows `0`, `1`, and `3` of `M[k]`. -/
def lemma1SubRow : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3

/-- Core obstruction on the 3×4 submatrix (rows `{0, 1, 3}`, columns `Fin 4`) under arbitrary row
and column permutations: rules out weak total monotonicity. -/
private theorem lemma_1_no_weakTM_any_perm
    (π : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 4))
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ r, StrictMono (f r))
    (M' : Fin 3 → Fin 4 → ℝ)
    (hagree : ∀ (a : Fin 3) (b : Fin 4), ¬ (π a = 0 ∧ σ b = 1) →
      M' a b = f (π a) (lemma1Vol (lemma1SubRow (π a)) (σ b)))
    (hpad : M' (π.symm 0) (σ.symm 1) < f 0 (lemma1Vol (lemma1SubRow 0) 2)) :
    ¬ IsWeaklyTotallyMonotone M' := by
  intro hTM
  let i0 : Fin 3 := π.symm 0
  let i1 : Fin 3 := π.symm 1
  let i2 : Fin 3 := π.symm 2
  let jA : Fin 4 := σ.symm 0
  let jB : Fin 4 := σ.symm 1
  let jC : Fin 4 := σ.symm 2
  let jD : Fin 4 := σ.symm 3
  -- Evaluate M' on the relevant defined entries.
  have hval : ∀ (r : Fin 3) (c : Fin 4), ¬ (r = 0 ∧ c = 1) →
      M' (π.symm r) (σ.symm c) = f r (lemma1Vol (lemma1SubRow r) c) := by
    intro r c hne
    have := hagree (π.symm r) (σ.symm c) (by simpa using hne)
    simpa using this
  -- Exact pairwise comparisons inside rows r0, r1, r2 (preserved by strictly monotone f r).
  have h0_DA : M' i0 jD < M' i0 jA := by
    rw [hval 0 3 (by decide), hval 0 0 (by decide)]
    exact hf 0 (by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [lemma1SubRow, l1_b, l1_t]; norm_num)
  have h0_DC : M' i0 jD < M' i0 jC := by
    rw [hval 0 3 (by decide), hval 0 2 (by decide)]
    exact hf 0 (by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [lemma1SubRow, l1_b, l1_t]; norm_num)
  have h0_BC : M' i0 jB < M' i0 jC := by
    rw [hval 0 2 (by decide)]; exact hpad
  have h1_AD : M' i1 jA < M' i1 jD := by
    rw [hval 1 0 (by decide), hval 1 3 (by decide)]
    exact hf 1 (by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [lemma1SubRow, l1_b, l1_t]; norm_num)
  have h1_DC : M' i1 jD < M' i1 jC := by
    rw [hval 1 3 (by decide), hval 1 2 (by decide)]
    exact hf 1 (by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [lemma1SubRow, l1_b, l1_t]; norm_num)
  have h1_CB : M' i1 jC < M' i1 jB := by
    rw [hval 1 2 (by decide), hval 1 1 (by decide)]
    exact hf 1 (by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [lemma1SubRow, l1_b, l1_t]; norm_num)
  have h2_AD : M' i2 jA < M' i2 jD := by
    rw [hval 2 0 (by decide), hval 2 3 (by decide)]
    exact hf 2 (by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [lemma1SubRow, l1_b, l1_t]; norm_num)
  have h2_BC : M' i2 jB < M' i2 jC := by
    rw [hval 2 1 (by decide), hval 2 2 (by decide)]
    exact hf 2 (by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [lemma1SubRow, l1_b, l1_t]; norm_num)
  have h2_CD : M' i2 jC < M' i2 jD := by
    rw [hval 2 2 (by decide), hval 2 3 (by decide)]
    exact hf 2 (by rw [lemma1Vol_eval, lemma1Vol_eval]; dsimp [lemma1SubRow, l1_b, l1_t]; norm_num)
  -- Helper: in a weakly TM matrix, no column pair can strictly flip twice.
  have no_double_flip : ∀ (a b c : Fin 3) (x y : Fin 4),
      a < b → b < c → x ≠ y →
      ((M' a x < M' a y ∧ M' b y < M' b x ∧ M' c x < M' c y) → False) := by
    intro a b c x y hab hbc hxy ⟨h1, h2, h3⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · linarith [hTM a b hab x y hlt h1]
    · linarith [hTM b c hbc y x hgt h2]
  have hne_01 : i0 ≠ i1 := fun h => by exact absurd (π.symm.injective h) (by decide)
  have hne_02 : i0 ≠ i2 := fun h => by exact absurd (π.symm.injective h) (by decide)
  have hne_12 : i1 ≠ i2 := fun h => by exact absurd (π.symm.injective h) (by decide)
  have hne_AD : jA ≠ jD := fun h => by exact absurd (σ.symm.injective h) (by decide)
  have hne_CD : jC ≠ jD := fun h => by exact absurd (σ.symm.injective h) (by decide)
  have hne_BC : jB ≠ jC := fun h => by exact absurd (σ.symm.injective h) (by decide)
  -- Determine the row order among the 6 permutations of {i0, i1, i2}.
  have horder : (i0 < i1 ∧ i1 < i2) ∨ (i2 < i1 ∧ i1 < i0) := by
    rcases lt_or_gt_of_ne hne_01 with h01 | h10
    · rcases lt_or_gt_of_ne hne_12 with h12 | h21
      · exact Or.inl ⟨h01, h12⟩
      · rcases lt_or_gt_of_ne hne_02 with h02 | h20
        · -- i0 < i2 < i1 contradicts (C, D): C > D at i0, D > C at i2, C > D at i1
          exact absurd ⟨h0_DC, h2_CD, h1_DC⟩ (no_double_flip i0 i2 i1 jD jC h02 h21 hne_CD.symm)
        · -- i2 < i0 < i1 contradicts (A, D): D > A at i2, A > D at i0, D > A at i1
          exact absurd ⟨h2_AD, h0_DA, h1_AD⟩ (no_double_flip i2 i0 i1 jA jD h20 h01 hne_AD)
    · rcases lt_or_gt_of_ne hne_12 with h12 | h21
      · rcases lt_or_gt_of_ne hne_02 with h02 | h20
        · -- i1 < i0 < i2 contradicts (A, D): D > A at i1, A > D at i0, D > A at i2
          exact absurd ⟨h1_AD, h0_DA, h2_AD⟩ (no_double_flip i1 i0 i2 jA jD h10 h02 hne_AD)
        · -- i1 < i2 < i0 contradicts (C, D): C > D at i1, D > C at i2, C > D at i0
          exact absurd ⟨h1_DC, h2_CD, h0_DC⟩ (no_double_flip i1 i2 i0 jD jC h12 h20 hne_CD.symm)
      · exact Or.inr ⟨h21, h10⟩
  rcases horder with ⟨h01, h12⟩ | ⟨h21, h10⟩
  · -- i0 < i1 < i2: on (B, C), r0 has B < C, r1 has C < B, r2 has B < C!
    exact no_double_flip i0 i1 i2 jB jC h01 h12 hne_BC ⟨h0_BC, h1_CB, h2_BC⟩
  · -- i2 < i1 < i0: on (B, C), r2 has B < C, r1 has C < B, r0 has B < C!
    exact no_double_flip i2 i1 i0 jB jC h21 h10 hne_BC ⟨h2_BC, h1_CB, h0_BC⟩

/-- **HEADLINE DISPROOF OF LEMMA 1 (`main.tex:556-558`)**: On the general-position 3D instance
`(lemma1Red, lemma1Blue)` satisfying all standing hypotheses (`StandingHyps`), *no* row
permutation `π`, *no* column permutation `σ`, *no* family of strictly monotone per-row value
transforms `f r` on defined entries, and *no* real padding value for the undefined entry `(0, 1)`
strictly below row `0`'s valid maximum can turn the Case 7 depth slice `M[k]` (even restricted to
its 3×4 submatrix on rows `{0, 1, 3}`) into a weakly totally monotone or weakly inverse totally
monotone matrix `M'[k]`. -/
theorem lemma_1_refuted :
    StandingHyps lemma1Red lemma1Blue ∧
      (∀ (r : Fin 3) (c : Fin 4), ¬ (r = 0 ∧ c = 1) →
        InCase7 lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box (lemma1SubRow r) c)) ∧
      ¬ IsSeparatingBox lemma1Red lemma1Blue lemma1Red_nonempty (lemma1Box (lemma1SubRow 0) 1) ∧
      ∀ (π : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 4))
        (f : Fin 3 → ℝ → ℝ) (_ : ∀ r, StrictMono (f r))
        (M' : Fin 3 → Fin 4 → ℝ),
        (∀ (a : Fin 3) (b : Fin 4), ¬ (π a = 0 ∧ σ b = 1) →
          M' a b = f (π a) (lemma1Vol (lemma1SubRow (π a)) (σ b))) →
        M' (π.symm 0) (σ.symm 1) < f 0 (lemma1Vol (lemma1SubRow 0) 2) →
        ¬ IsWeaklyTotallyMonotone M' ∧ ¬ IsWeaklyInverseTotallyMonotone M' := by
  refine ⟨standing_hypotheses_nonvacuous, fun r c hne => lemma1Box_isCase7 ?_,
    lemma1Box_0_1_not_separating, fun π σ f hf M' hagree hpad => ?_⟩
  · rintro ⟨hr, hc⟩
    apply hne
    fin_cases r <;> simp_all [lemma1SubRow]
  · refine ⟨lemma_1_no_weakTM_any_perm π σ f hf M' hagree hpad, fun hITM => ?_⟩
    -- Reversing columns converts weak inverse total monotonicity to weak total monotonicity!
    let rev4 : Equiv.Perm (Fin 4) := Fin.revPerm
    let σ' : Equiv.Perm (Fin 4) := rev4.trans σ
    let M'' : Fin 3 → Fin 4 → ℝ := fun a b => M' a (rev4 b)
    have hTM'' : IsWeaklyTotallyMonotone M'' := by
      intro i₁ i₂ hi j₁ j₂ hj hlt
      have hrev : rev4 j₂ < rev4 j₁ := Fin.rev_lt_rev.mpr hj
      exact hITM i₁ i₂ hi (rev4 j₂) (rev4 j₁) hrev hlt
    have hagree'' : ∀ (a : Fin 3) (b : Fin 4), ¬ (π a = 0 ∧ σ' b = 1) →
        M'' a b = f (π a) (lemma1Vol (lemma1SubRow (π a)) (σ' b)) :=
      fun a b hne => hagree a (rev4 b) hne
    have hpad'' : M'' (π.symm 0) (σ'.symm 1) < f 0 (lemma1Vol (lemma1SubRow 0) 2) := by
      simpa [M'', σ', rev4] using hpad
    exact lemma_1_no_weakTM_any_perm π σ' f hf M'' hagree'' hpad'' hTM''

end Papers.arxiv_2012_12846
