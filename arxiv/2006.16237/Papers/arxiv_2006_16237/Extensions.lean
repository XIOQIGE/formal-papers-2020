module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomin Li, "Webster Sequences,
   Apportionment Problems, and Just-In-Time Sequencing", arXiv:2006.16237v4,
   https://arxiv.org/abs/2006.16237, DOI: https://doi.org/10.1016/j.dam.2021.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_16237.Defs
public import Papers.arxiv_2006_16237.Auxiliary
public import Papers.arxiv_2006_16237.Quota

/-!
# Extensions, Necessity Analysis, and Commensurable Two-Exact Partitions

Formalizes Section 8 (`Concluding Remarks`) of `main.tex`
(`arXiv:2006.16237v4`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with supplementary analysis of the necessity remarks for Theorem 2.2 with and without
$\mathbb{Q}$-linear independence of $1, \alpha, \beta$.

## Main declarations

- Necessity regime witnesses without $\mathbb{Q}$-linear independence:
  - `Papers.arxiv_2006_16237.necessity_counterexample_alpha_gt_gamma`: explicit triple with
    $\alpha > \gamma$, $\beta < 1/2$, irrational positive densities summing to $1$ on the
    resonance line $2\alpha + 3\beta = 2$, where Algorithm 2.3 generates a strictly increasing
    three-part partition of $\mathbb{N}_{>0}$ with $\widetilde{c}(n) = c(n)$ identically (so
    $\sup |\widetilde{c}(n) - c(n)| = 0 < 2$).
  - `Papers.arxiv_2006_16237.necessity_counterexample_beta_gt_half`: explicit triple with
    $\beta > 1/2$, $\alpha < \gamma$, irrational positive densities summing to $1$ on
    $2\alpha + 3\beta = 2$, where Algorithm 2.3 generates a strictly increasing three-part
    partition of $\mathbb{N}_{>0}$ with $|\widetilde{c}(n) - c(n)| \le 1$ for all $n \ge 1$.
- Necessity theorems under $\mathbb{Q}$-linear independence of $1, \alpha, \beta$:
  - `Papers.arxiv_2006_16237.alg1_not_disjoint_of_half_lt_alpha`: if $1/2 < \alpha < 1$,
    $0 < \beta < 1$, $\alpha \notin \mathbb{Q}$, and $1, \alpha, \beta$ are
    $\mathbb{Q}$-linearly independent, then $W_\alpha$ and $\widetilde{W_\beta}$ are not disjoint.
  - `Papers.arxiv_2006_16237.alg1C_discrepancy_ge_two_of_necessity`: if $0 < \alpha < 1/2$,
    $0 < \beta, \gamma < 1$ are irrational summing to $1$ with $1, \alpha, \beta$
    $\mathbb{Q}$-linearly independent, and either $\beta > 1/2$ or $\gamma < \alpha$, then
    $(W_\alpha, \widetilde{W_\beta}, \widetilde{W_\gamma})$ partitions $\mathbb{N}_{>0}$,
    $\widetilde{W_\gamma}$ is infinite, and there exists $n \ge 1$ with
    $|\widetilde{c}(n) - c(n)| \ge 2$.
- Commensurable two-exact-one-almost partitions (Theorem 8.1):
  - `Papers.arxiv_2006_16237.twoExactRestSet`,
    `Papers.arxiv_2006_16237.twoExactRestSeq`,
    `Papers.arxiv_2006_16237.disjoint_websterSet_of_rel`,
    `Papers.arxiv_2006_16237.two_exact_one_almost_of_rel`,
    `Papers.arxiv_2006_16237.two_exact_one_almost_witness`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2006.16237v4`, Section 8):

- Supplementary necessity analysis accompanying Theorem 2.2 and Section 8 remarks:
  `necessity_counterexample_alpha_gt_gamma`, `necessity_counterexample_beta_gt_half`,
  `alg1_not_disjoint_of_half_lt_alpha`, `alg1C_discrepancy_ge_two_of_necessity`.
- Theorem 8.1: `twoExactRestSet`, `twoExactRestSeq`, `disjoint_websterSet_of_rel`,
  `two_exact_one_almost_of_rel`, `two_exact_one_almost_witness`.
-/

public section

namespace Papers.arxiv_2006_16237

/-! ### Shared helpers for `shiftFract`, Algorithm 1 bounds, and linear relations -/

private lemma fract_inv_and_floor_of_half_lt {θ : ℝ} (hθ_half : 1 / 2 < θ) (hθ1 : θ < 1) :
    Int.fract (1 / θ) = 1 / θ - 1 ∧ ⌊1 / θ⌋₊ = 1 := by
  have hθ0 : 0 < θ := by linarith
  have hlo : 0 ≤ 1 / θ - 1 := sub_nonneg.mpr ((one_le_div hθ0).mpr hθ1.le)
  have hhi : 1 / θ - 1 < 1 := sub_lt_iff_lt_add.mpr
    (by rw [one_add_one_eq_two]; exact (div_lt_iff₀ hθ0).mpr (by linarith))
  have hfr : Int.fract (1 / θ) = 1 / θ - 1 := by
    conv_lhs => rw [show (1 / θ : ℝ) = ((1 : ℤ) : ℝ) + (1 / θ - 1) by push_cast; ring]
    rw [Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨hlo, hhi⟩
  have hfl : ⌊1 / θ⌋₊ = 1 :=
    (Nat.floor_eq_iff (div_nonneg zero_le_one hθ0.le)).mpr
      ⟨by exact_mod_cast ((one_le_div hθ0).mpr hθ1.le),
        by exact_mod_cast ((div_lt_iff₀ hθ0).mpr (by linarith : 1 < 2 * θ))⟩
  exact ⟨hfr, hfl⟩

private lemma fract_sub_half_of_lt_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    Int.fract (x - 1 / 2) = x + 1 / 2 := by
  conv_lhs => rw [show x - 1 / 2 = ((-1 : ℤ) : ℝ) + (x + 1 / 2) by push_cast; ring]
  rw [Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private lemma fract_add_Ico_eq {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    Int.fract (x + y) = x + y - (carryDelta x y : ℝ) := by
  have h := fract_add_eq x y
  rwa [Int.fract_eq_self.mpr hx, Int.fract_eq_self.mpr hy] at h

private lemma fract_sub_half_of_gt_three_halves {x : ℝ} (hx0 : 3 / 2 ≤ x) (hx1 : x < 5 / 2) :
    Int.fract (x - 1 / 2) = x - 3 / 2 := by
  conv_lhs => rw [show x - 1 / 2 = ((1 : ℤ) : ℝ) + (x - 3 / 2) by push_cast; ring]
  rw [Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private lemma shiftFract_add_nat_eq (θ : ℝ) (m k : ℕ) :
    shiftFract θ (m + k) = Int.fract (shiftFract θ m + (k : ℝ) * θ) := by
  have hfl := Int.floor_add_fract ((m : ℝ) * θ + 1 / 2)
  rw [← shiftFract_def θ m] at hfl
  have heq : ((m + k : ℕ) : ℝ) * θ + 1 / 2 =
      (⌊(m : ℝ) * θ + 1 / 2⌋ : ℝ) + (shiftFract θ m + (k : ℝ) * θ) := by
    push_cast; linarith
  rw [shiftFract_def, heq, Int.fract_intCast_add]

private lemma countingFun_pred_of_lt_eq_sub_one {s : ℕ → ℕ} {A : Set ℕ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hsA : s '' Set.Ioi 0 = A) {n m : ℕ} (hn : 1 ≤ n) (hlt : m < s n) :
    countingFun A m ≤ n - 1 := by
  have h := (countingFun_lt_iff_of_strictMono hs hs0 hsA n m).mpr hlt
  omega

private lemma countingFun_pred_self_eq_sub_one {s : ℕ → ℕ} {A : Set ℕ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hsA : s '' Set.Ioi 0 = A) {n : ℕ} (hn : 1 ≤ n) :
    countingFun A (s n - 1) = n - 1 := by
  have hlt_c := (countingFun_lt_iff_of_strictMono hs hs0 hsA n (s n - 1)).mpr
    (by have := hs0 ▸ hs hn; omega)
  have hle_c := (le_countingFun_iff_of_strictMono hs hs0 hsA (n - 1) (s n - 1)).mp
    (by have := hs (by omega : n - 1 < n); omega)
  omega

private lemma infinite_of_linear_density {C : Set ℕ} {c γ : ℝ} (hγ0 : 0 < γ)
    (hle : ∀ n : ℕ, (n : ℝ) * γ - c ≤ (countingFun C n : ℝ)) : C.Infinite := by
  classical
  intro hfin
  set M : ℕ := hfin.toFinset.card
  obtain ⟨n, hn⟩ := exists_nat_gt (((M : ℝ) + c) / γ)
  have hc_le : countingFun C n ≤ M := by
    rw [countingFun_eq_card_filter]
    exact Finset.card_le_card fun x hx ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hM : (countingFun C n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hc_le
  have hng : (M : ℝ) + c < (n : ℝ) * γ := (div_lt_iff₀ hγ0).mp hn
  linarith [hle n]

private lemma shiftFract_websterSeq_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n : ℕ} (hn : 0 < n) :
    shiftFract β (websterSeq β n) = (websterSeq β n : ℝ) * β + 1 / 2 - (n : ℝ) := by
  set m := websterSeq β n
  have hceil_eq : m = ⌈((n : ℝ) - 1 / 2) / β⌉₊ := websterSeq_of_pos β hn
  have hmpos : 0 < m := websterSeq_pos hβ0 hn
  have hle_m : ((n : ℝ) - 1 / 2) / β ≤ (m : ℝ) := hceil_eq ▸ Nat.le_ceil _
  have hm_lt : (m : ℝ) - 1 < ((n : ℝ) - 1 / 2) / β := by
    have hlt := Nat.lt_ceil.mp (hceil_eq ▸ Nat.sub_lt hmpos Nat.one_pos)
    rw [← hceil_eq, Nat.cast_sub hmpos, Nat.cast_one] at hlt
    exact hlt
  have hlo : (n : ℝ) ≤ (m : ℝ) * β + 1 / 2 := by linarith [(div_le_iff₀ hβ0).mp hle_m]
  have hhi : (m : ℝ) * β + 1 / 2 < (n : ℝ) + 1 := by
    have := (lt_div_iff₀ hβ0).mp hm_lt; nlinarith
  have hfl : ⌊(m : ℝ) * β + 1 / 2⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [shiftFract_def, Int.fract, hfl, Int.cast_natCast]

private lemma sqrt_two_bounds : (1.41 : ℝ) < √2 ∧ √2 < 1.42 :=
  ⟨Real.lt_sqrt (by norm_num) |>.mpr (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

private lemma irrational_sub_rat_mul_sqrt_two {p q : ℚ} (hq : q ≠ 0) :
    Irrational ((p : ℝ) - (q : ℝ) * √2) := by
  intro ⟨r, hr⟩
  have hsq : √2 = (((p - r) / q : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff (Rat.cast_ne_zero.mpr hq)]
    linarith
  exact irrational_sqrt_two ⟨(p - r) / q, hsq.symm⟩

private lemma irrational_add_rat_mul_sqrt_two {p q : ℚ} (hq : q ≠ 0) :
    Irrational ((p : ℝ) + (q : ℝ) * √2) := by
  have h := irrational_sub_rat_mul_sqrt_two (p := p) (q := -q) (neg_ne_zero.mpr hq)
  simpa using h

private lemma two_mul_shiftFract_add_three_mul_shiftFract_mem {α β : ℝ}
    (hrel : 2 * α + 3 * β = 2) (m : ℕ) :
    ∃ k : ℤ, (1 ≤ k ∧ k ≤ 5) ∧
      2 * shiftFract α m + 3 * shiftFract β m = (k : ℝ) - 1 / 2 := by
  have hu0 : 0 ≤ shiftFract α m := shiftFract_nonneg α m
  have hu1 : shiftFract α m < 1 := shiftFract_lt_one α m
  have hv0 : 0 ≤ shiftFract β m := shiftFract_nonneg β m
  have hv1 : shiftFract β m < 1 := shiftFract_lt_one β m
  have hfl_a := Int.floor_add_fract ((m : ℝ) * α + 1 / 2)
  have hfl_b := Int.floor_add_fract ((m : ℝ) * β + 1 / 2)
  rw [← shiftFract_def α m] at hfl_a
  rw [← shiftFract_def β m] at hfl_b
  set K : ℤ := 2 * (m : ℤ) + 3 - 2 * ⌊(m : ℝ) * α + 1 / 2⌋ - 3 * ⌊(m : ℝ) * β + 1 / 2⌋
  have heq : 2 * shiftFract α m + 3 * shiftFract β m = (K : ℝ) - 1 / 2 := by
    dsimp only [K]; push_cast
    have hm_rel : (m : ℝ) * (2 * α + 3 * β) = (m : ℝ) * 2 := by rw [hrel]
    linarith
  have hk1 : (1 : ℤ) ≤ K := by
    by_contra hle; push Not at hle
    have hK0 : (K : ℝ) ≤ 0 := by exact_mod_cast (by omega : K ≤ 0)
    linarith
  have hk5 : K ≤ 5 := by
    by_contra hgt; push Not at hgt
    have hK6 : (6 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 6 ≤ K)
    linarith
  exact ⟨K, ⟨hk1, hk5⟩, heq⟩

private lemma carryDelta_diff_cases {α β : ℝ} (hα_irr : Irrational α) (hβ_irr : Irrational β)
    (hαβ_irr : Irrational (α + β)) (n : ℕ) :
    let u := shiftFract α n
    let v := shiftFract β n
    let d := carryDelta u v - carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2)
    (0 < u + v ∧ u + v < 1 / 2 ∧ d = -1) ∨
      (1 / 2 < u + v ∧ u + v < 3 / 2 ∧ d = 0) ∨
      (3 / 2 < u + v ∧ u + v < 2 ∧ d = 1) := by
  set u := shiftFract α n
  set v := shiftFract β n
  have hu0 : 0 < u := shiftFract_pos_of_irrational hα_irr n
  have hu1 : u < 1 := shiftFract_lt_one α n
  have hv0 : 0 < v := shiftFract_pos_of_irrational hβ_irr n
  have hv1 : v < 1 := shiftFract_lt_one β n
  have hne1 : u + v ≠ 1 / 2 := shiftFract_add_ne_one_half hαβ_irr n
  have hne3 : u + v ≠ 3 / 2 := shiftFract_add_ne_three_halves hαβ_irr n
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
  · left
    have hd1 : carryDelta u v = 0 := carryDelta_eq_zero_iff.mpr (by linarith)
    have hfr := fract_sub_half_of_lt_half (by linarith) hlt1
    have hd2 : carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2) = 1 :=
      carryDelta_eq_one_iff.mpr (by rw [hfr]; linarith)
    exact ⟨by linarith, hlt1, by rw [hd1, hd2]; norm_num⟩
  · rcases lt_or_gt_of_ne hne3 with hlt3 | hgt3
    · right; left
      have hfr : Int.fract (u + v - 1 / 2) = u + v - 1 / 2 :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      by_cases h1 : u + v < 1
      · have hd1 : carryDelta u v = 0 := carryDelta_eq_zero_iff.mpr h1
        have hd2 : carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2) = 0 :=
          carryDelta_eq_zero_iff.mpr (by rw [hfr]; linarith)
        exact ⟨hgt1, hlt3, by rw [hd1, hd2]; norm_num⟩
      · have hd1 : carryDelta u v = 1 := carryDelta_eq_one_iff.mpr (not_lt.mp h1)
        have hd2 : carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2) = 1 :=
          carryDelta_eq_one_iff.mpr (by rw [hfr]; linarith)
        exact ⟨hgt1, hlt3, by rw [hd1, hd2]; norm_num⟩
    · right; right
      have hd1 : carryDelta u v = 1 := carryDelta_eq_one_iff.mpr (by linarith)
      have hfr := fract_sub_half_of_gt_three_halves (x := u + v) (by linarith) (by linarith)
      have hd2 : carryDelta (Int.fract (u + v - 1 / 2)) (1 / 2) = 0 :=
        carryDelta_eq_zero_iff.mpr (by rw [hfr]; linarith)
      exact ⟨hgt3, by linarith, by rw [hd1, hd2]; norm_num⟩

private lemma alg1BSeq_pos_of_beta_lt_one {α β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n : ℕ} (hn : 0 < n) : 0 < alg1BSeq α β n := by
  have hm : 1 ≤ websterSeq β n := websterSeq_pos hβ0 hn
  rcases Nat.lt_or_ge (websterSeq β n) 2 with hm1 | hm2
  · have hm_eq1 : websterSeq β n = 1 := by omega
    have hn1 : n = 1 := by
      by_contra hne
      have hlt := websterSeq_strictMono hβ0 hβ1 (by omega : 1 < n)
      have h1pos := websterSeq_pos hβ0 Nat.one_pos
      omega
    have hshift : shiftFract β 1 = β - 1 / 2 := by
      have h1 := shiftFract_websterSeq_eq hβ0 hβ1 Nat.one_pos
      subst hn1; rw [hm_eq1] at h1; linarith
    have hvm_lt : shiftFract β (websterSeq β n) ≤ β / 2 := by
      rw [hm_eq1, hshift]; linarith
    rw [alg1BSeq_of_pos α β hn]
    split_ifs with h1 h2
    · linarith
    · omega
    · omega
  · rw [alg1BSeq_of_pos α β hn]; split_ifs <;> omega

private lemma disjoint_websterSet_alg1BSet_of_lt_half {α β : ℝ} (hα0 : 0 < α)
    (hα_half : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Disjoint (websterSet α) (alg1BSet α β) := by
  have hα1 : α < 1 := hα_half.trans (by norm_num)
  rw [Set.disjoint_left]
  intro k hkA hkB
  obtain ⟨n, hn, hbn⟩ := (mem_alg1BSet_iff).mp hkB
  have hk_pos : 0 < k := hbn ▸ alg1BSeq_pos_of_beta_lt_one hβ0 hβ1 hn
  have huk_lt : shiftFract α k < α := (mem_websterSet_iff_shiftFract hα0 hα1 hk_pos).mp hkA
  set m := websterSeq β n
  have hm_pos : 0 < m := websterSeq_pos hβ0 hn
  rw [← hbn, alg1BSeq_of_pos α β hn] at huk_lt
  split_ifs at huk_lt with h1 h2
  · have hfl := Int.floor_add_fract ((m : ℝ) * α + 1 / 2)
    rw [← shiftFract_def α m] at hfl
    have heq : ((m - 1 : ℕ) : ℝ) * α + 1 / 2 =
        ((⌊(m : ℝ) * α + 1 / 2⌋ - 1 : ℤ) : ℝ) + (1 + shiftFract α m - α) := by
      rw [Nat.cast_sub hm_pos]; push_cast; linarith
    have hfr : shiftFract α (m - 1) = 1 + shiftFract α m - α := by
      rw [shiftFract_def, heq, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith [shiftFract_nonneg α m], by linarith⟩
    rw [hfr] at huk_lt
    linarith [shiftFract_nonneg α m]
  · have hfr : shiftFract α (m + 1) = shiftFract α m + α := by
      rw [shiftFract_add_nat_eq, Nat.cast_one, one_mul]
      exact Int.fract_eq_self.mpr ⟨by linarith [shiftFract_nonneg α m], by linarith⟩
    rw [hfr] at huk_lt
    linarith [shiftFract_nonneg α m]
  · exact h1 huk_lt

private lemma isNatPartition₃_alg1_of_lt_half {α β : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsNatPartition₃ (websterSet α) (alg1BSet α β) (alg1CSet α β) := by
  have hB_sub : alg1BSet α β ⊆ Set.Ioi 0 := by
    intro _ hx
    obtain ⟨n, hn, rfl⟩ := mem_alg1BSet_iff.mp hx
    exact alg1BSeq_pos_of_beta_lt_one hβ0 hβ1 hn
  rw [isNatPartition₃_def]
  refine ⟨websterSet_subset_Ioi hα0, hB_sub, alg1CSet_subset_Ioi α β,
    disjoint_websterSet_alg1BSet_of_lt_half hα0 hα_half hβ0 hβ1, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ ha hc ↦ (mem_alg1CSet_iff.mp hc).2.1 ha
  · exact Set.disjoint_left.mpr fun _ hb hc ↦ (mem_alg1CSet_iff.mp hc).2.2 hb
  · rw [alg1CSet_def]
    exact Set.union_sdiff_cancel (Set.union_subset (websterSet_subset_Ioi hα0) hB_sub)

private lemma errorCountC_eq_sub_of_lt_half {α β γ : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ_irr : Irrational γ) (hγ0 : 0 < γ) (hsum : α + β + γ = 1)
    (n : ℕ) :
    errorCountC α β γ n =
      carryDelta (shiftFract α n) (shiftFract β n) -
        carryDelta (Int.fract (shiftFract α n + shiftFract β n - 1 / 2)) (1 / 2) -
        errorCountB α β n := by
  have hα1 : α < 1 := hα_half.trans (by norm_num)
  have hγ1 : γ < 1 := by linarith
  have hcf := (isNatPartition₃_alg1_of_lt_half hα0 hα_half hβ0 hβ1).countingFun_add_eq n
  have hws := countingFun_webster_sum hα0 hα1 hβ0 hβ1 hγ0 hγ1 hγ_irr hsum n
  rw [errorCountC_def, errorCountB_def]; omega

private lemma alg1CSet_infinite_of_lt_half {α β γ : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ0 : 0 < γ) (hsum : α + β + γ = 1) :
    (alg1CSet α β).Infinite := by
  have hα1 : α < 1 := hα_half.trans (by norm_num)
  have hpart := isNatPartition₃_alg1_of_lt_half hα0 hα_half hβ0 hβ1
  refine infinite_of_linear_density (c := 2) hγ0 fun n ↦ ?_
  have ha_le : (countingFun (websterSet α) n : ℝ) ≤ (n : ℝ) * α + 1 / 2 := by
    rw [countingFun_websterSet hα0 hα1 n]
    exact Nat.floor_le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hα0.le) (by norm_num))
  have hB_card_le : countingFun (alg1BSet α β) n ≤ countingFun (websterSet β) (n + 1) := by
    classical
    rw [countingFun_eq_card_filter, countingFun_eq_card_filter]
    set S_b := Finset.Icc 1 (countingFun (websterSet β) (n + 1))
    have hsub : (Finset.Icc 1 n).filter (· ∈ alg1BSet α β) ⊆ S_b.image (alg1BSeq α β) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨j, hj, hbj⟩ := mem_alg1BSet_iff.mp hx.2
      have habs := abs_le.mp (alg1BSeq_abs_sub_le_one α β j)
      have hj_le : j ≤ countingFun (websterSet β) (n + 1) :=
        (le_countingFun_iff_of_strictMono (websterSeq_strictMono hβ0 hβ1)
          (websterSeq_zero β) (websterSet_def β).symm j (n + 1)).mp (by omega)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hj_le⟩, hbj⟩
    have hcard_b : S_b.card = ((Finset.Icc 1 (n + 1)).filter (· ∈ websterSet β)).card := by
      rw [← countingFun_eq_card_filter]; dsimp only [S_b]; simp
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_b.le)
  have hb_le : (countingFun (alg1BSet α β) n : ℝ) ≤ (n : ℝ) * β + 3 / 2 := by
    have h1 : (countingFun (alg1BSet α β) n : ℝ) ≤
        (countingFun (websterSet β) (n + 1) : ℝ) := by exact_mod_cast hB_card_le
    rw [countingFun_websterSet hβ0 hβ1 (n + 1)] at h1
    have h2 : (⌊((n + 1 : ℕ) : ℝ) * β + 1 / 2⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * β + 1 / 2 :=
      Nat.floor_le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ0.le) (by norm_num))
    push_cast at h1 h2; linarith
  have hsum_real : (countingFun (websterSet α) n : ℝ) +
      (countingFun (alg1BSet α β) n : ℝ) +
      (countingFun (alg1CSet α β) n : ℝ) = (n : ℝ) := by
    exact_mod_cast hpart.countingFun_add_eq n
  have hlin : (n : ℝ) * α + (n : ℝ) * β + (n : ℝ) * γ = (n : ℝ) := by
    linear_combination (n : ℝ) * hsum
  linarith

private lemma errorCountB_iff_of_strictMono {α β : ℝ} (hα_irr : Irrational α) (hα0 : 0 < α)
    (hα_half : α < 1 / 2) (hβ_irr : Irrational β) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hB_mono : StrictMono (alg1BSeq α β)) (n : ℕ) :
    (errorCountB α β n = 1 ∨ errorCountB α β n = -1 ∨ errorCountB α β n = 0) ∧
      (errorCountB α β n = 1 ↔ 1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n) ∧
      (errorCountB α β n = -1 ↔ shiftFract α n < α ∧ shiftFract β n < β / 2) := by
  have hα1 : α < 1 := hα_half.trans (by norm_num)
  set N := countingFun (websterSet β) n
  have hle_succ : countingFun (alg1BSet α β) n ≤ N + 1 := by
    by_contra hlt; push Not at hlt
    have hbt := (le_countingFun_iff_of_strictMono hB_mono (alg1BSeq_zero α β)
      (alg1BSet_def α β).symm (N + 2) n).mpr hlt
    have hb_gt := (countingFun_lt_iff_of_strictMono (websterSeq_strictMono hβ0 hβ1)
      (websterSeq_zero β) (websterSet_def β).symm (N + 1) n).mp (by omega)
    have hstep : websterSeq β (N + 1) < websterSeq β (N + 2) :=
      websterSeq_strictMono hβ0 hβ1 (by omega : N + 1 < N + 2)
    have habs := abs_le.mp (alg1BSeq_abs_sub_le_one α β (N + 2))
    omega
  have hge_pred : N ≤ countingFun (alg1BSet α β) n + 1 := by
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · omega
    · have hb_le := (le_countingFun_iff_of_strictMono (websterSeq_strictMono hβ0 hβ1)
        (websterSeq_zero β) (websterSet_def β).symm N n).mpr le_rfl
      have hstep := websterSeq_strictMono hβ0 hβ1 (by omega : N - 1 < N)
      have habs := abs_le.mp (alg1BSeq_abs_sub_le_one α β (N - 1))
      have hle := (le_countingFun_iff_of_strictMono hB_mono (alg1BSeq_zero α β)
        (alg1BSet_def α β).symm (N - 1) n).mp (by omega)
      omega
  have hvals : errorCountB α β n = 1 ∨ errorCountB α β n = -1 ∨ errorCountB α β n = 0 := by
    rw [errorCountB_def]; omega
  refine ⟨hvals, ?_, ?_⟩
  · have hs1 : errorCountB α β n = 1 ↔ alg1BSeq α β (N + 1) ≤ n := by
      rw [errorCountB_def, le_countingFun_iff_of_strictMono hB_mono (alg1BSeq_zero α β)
        (alg1BSet_def α β).symm (N + 1) n]
      omega
    have hb_gt := (countingFun_lt_iff_of_strictMono (websterSeq_strictMono hβ0 hβ1)
      (websterSeq_zero β) (websterSet_def β).symm (N + 1) n).mp (by omega)
    have habs := abs_le.mp (alg1BSeq_abs_sub_le_one α β (N + 1))
    have hs2 : alg1BSeq α β (N + 1) ≤ n ↔
        websterSeq β (N + 1) = n + 1 ∧ alg1BSeq α β (N + 1) = websterSeq β (N + 1) - 1 :=
      ⟨fun hbt ↦ ⟨by omega, by omega⟩, fun ⟨hb, hbt⟩ ↦ by omega⟩
    have hs3 : (websterSeq β (N + 1) = n + 1 ∧
          alg1BSeq α β (N + 1) = websterSeq β (N + 1) - 1) ↔
        (n + 1 ∈ websterSet β ∧
          shiftFract α (n + 1) < α ∧ β / 2 < shiftFract β (n + 1)) := by
      constructor
      · rintro ⟨hb, hbt⟩
        have hmem : n + 1 ∈ websterSet β := mem_websterSet_iff.mpr ⟨N + 1, Nat.succ_pos N, hb⟩
        have hcond := (alg1BSeq_eq_sub_one hβ0 (Nat.succ_pos N)).mp hbt
        rw [hb] at hcond; exact ⟨hmem, hcond⟩
      · rintro ⟨hmem, ha, hb2⟩
        obtain ⟨k, hk, hkb⟩ := mem_websterSet_iff.mp hmem
        have hN_lt_k := (countingFun_lt_iff_of_strictMono (websterSeq_strictMono hβ0 hβ1)
          (websterSeq_zero β) (websterSet_def β).symm k n).mpr (by omega)
        have hk_le := (le_countingFun_iff_of_strictMono (websterSeq_strictMono hβ0 hβ1)
          (websterSeq_zero β) (websterSet_def β).symm k (n + 1)).mp (by omega)
        have hcount : countingFun (websterSet β) (n + 1) = N + 1 := countingFun_succ_of_mem hmem
        have hk_eq : k = N + 1 := by omega
        subst hk_eq
        exact ⟨hkb, (alg1BSeq_eq_sub_one hβ0 hk).mpr ⟨hkb ▸ ha, hkb ▸ hb2⟩⟩
    have hs4 : (n + 1 ∈ websterSet β ∧
          shiftFract α (n + 1) < α ∧ β / 2 < shiftFract β (n + 1)) ↔
        (1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n) := by
      rw [mem_websterSet_iff_shiftFract hβ0 hβ1 (Nat.succ_pos n),
        shiftFract_succ_lt_iff hα_irr hα0 hα1 n, shiftFract_succ_lt_iff hβ_irr hβ0 hβ1 n]
      constructor
      · rintro ⟨hb, ha, hb2⟩
        rw [shiftFract_succ_of_gt hβ_irr hβ0 hβ1 hb] at hb2
        exact ⟨ha, by linarith⟩
      · rintro ⟨ha, hb2⟩
        have hb : 1 - β < shiftFract β n := by linarith
        rw [shiftFract_succ_of_gt hβ_irr hβ0 hβ1 hb]
        exact ⟨hb, ha, by linarith⟩
    exact hs1.trans (hs2.trans (hs3.trans hs4))
  · have hs1 : errorCountB α β n = -1 ↔ 1 ≤ N ∧ n < alg1BSeq α β N := by
      rw [errorCountB_def, ← countingFun_lt_iff_of_strictMono hB_mono (alg1BSeq_zero α β)
        (alg1BSet_def α β).symm N n]
      omega
    have hs2 : (1 ≤ N ∧ n < alg1BSeq α β N) ↔
        (1 ≤ N ∧ websterSeq β N = n ∧ alg1BSeq α β N = websterSeq β N + 1) := by
      constructor
      · rintro ⟨hN, hbt⟩
        have hb_le := (le_countingFun_iff_of_strictMono (websterSeq_strictMono hβ0 hβ1)
          (websterSeq_zero β) (websterSet_def β).symm N n).mpr le_rfl
        have habs := abs_le.mp (alg1BSeq_abs_sub_le_one α β N)
        exact ⟨hN, by omega, by omega⟩
      · rintro ⟨hN, hb, hbt⟩; exact ⟨hN, by omega⟩
    have hs3 : (1 ≤ N ∧ websterSeq β N = n ∧ alg1BSeq α β N = websterSeq β N + 1) ↔
        (0 < n ∧ n ∈ websterSet β ∧ shiftFract α n < α ∧ shiftFract β n < β / 2) := by
      constructor
      · rintro ⟨hN, hb, hbt⟩
        have hn_pos : 0 < n := hb ▸ websterSeq_pos hβ0 hN
        have hmem : n ∈ websterSet β := mem_websterSet_iff.mpr ⟨N, hN, hb⟩
        have hcond := (alg1BSeq_eq_add_one hβ_irr hβ0 hN).mp hbt
        rw [hb] at hcond; exact ⟨hn_pos, hmem, hcond⟩
      · rintro ⟨_, hmem, ha, hb2⟩
        obtain ⟨k, hk, hkb⟩ := mem_websterSet_iff.mp hmem
        have hN_eq : N = k := by
          dsimp only [N]; rw [← hkb]
          exact countingFun_eq_of_strictMono (websterSeq_strictMono hβ0 hβ1)
            (websterSeq_zero β) (websterSet_def β).symm k
        subst hN_eq
        exact ⟨hk, hkb, (alg1BSeq_eq_add_one hβ_irr hβ0 hk).mpr ⟨hkb ▸ ha, hkb ▸ hb2⟩⟩
    have hs4 : (0 < n ∧ n ∈ websterSet β ∧ shiftFract α n < α ∧ shiftFract β n < β / 2) ↔
        (shiftFract α n < α ∧ shiftFract β n < β / 2) := by
      constructor
      · rintro ⟨_, _, ha, hb2⟩; exact ⟨ha, hb2⟩
      · rintro ⟨ha, hb2⟩
        have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, shiftFract_zero] at ha; linarith
        exact ⟨hn_pos, (mem_websterSet_iff_shiftFract hβ0 hβ1 hn_pos).mpr (hb2.trans (by linarith)),
          ha, hb2⟩
    exact hs1.trans (hs2.trans (hs3.trans hs4))

private lemma alg1BSeq_strictMono_of_alpha_lt_third_beta_lt_two_thirds {α β : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 3) (hβ0 : 0 < β) (hβ : β < 2 / 3) :
    StrictMono (alg1BSeq α β) := by
  have hβ1 : β < 1 := hβ.trans (by norm_num)
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [alg1BSeq_zero] using alg1BSeq_pos_of_beta_lt_one hβ0 hβ1 Nat.one_pos
  · set m := websterSeq β n
    set m' := websterSeq β (n + 1)
    have hm_lt_m' : m < m' := websterSeq_strictMono hβ0 hβ1 (Nat.lt_succ_self n)
    have hbn_le : alg1BSeq α β n ≤ m + 1 := by
      have h := abs_le.mp (alg1BSeq_abs_sub_le_one α β n); omega
    have hle_bn1 : m' - 1 ≤ alg1BSeq α β (n + 1) := by
      have h := abs_le.mp (alg1BSeq_abs_sub_le_one α β (n + 1)); omega
    have hv1 := shiftFract_websterSeq_eq hβ0 hβ1 hn
    have hv2 := shiftFract_websterSeq_eq hβ0 hβ1 (Nat.succ_pos n)
    rcases (by omega : m + 3 ≤ m' ∨ m' = m + 2 ∨ m' = m + 1) with h3 | h2 | h1
    · omega
    · by_contra hle; push Not at hle
      have hbn_eq : alg1BSeq α β n = m + 1 := by omega
      have hbn1_eq : alg1BSeq α β (n + 1) = m' - 1 := by omega
      have hum_lt : shiftFract α m < α := by
        rw [alg1BSeq_of_pos α β hn] at hbn_eq
        split_ifs at hbn_eq with h1' h2'
        · exact absurd hbn_eq (by omega)
        · exact h1'
        · exact absurd hbn_eq (by omega)
      have hum'_lt : shiftFract α m' < α := by
        rw [alg1BSeq_of_pos α β (Nat.succ_pos n)] at hbn1_eq
        by_cases h1' : shiftFract α m' < α
        · exact h1'
        · change (if shiftFract α m' < α then
              if β / 2 < shiftFract β m' then m' - 1 else m' + 1 else m') = m' - 1 at hbn1_eq
          simp only [h1', ↓reduceIte] at hbn1_eq
          have hm'_pos : 1 ≤ m' := websterSeq_pos hβ0 (Nat.succ_pos n)
          omega
      have hfr : shiftFract α m' = shiftFract α m + 2 * α := by
        rw [show m' = m + 2 from h2, shiftFract_add_nat_eq, Nat.cast_ofNat]
        exact Int.fract_eq_self.mpr ⟨by linarith [shiftFract_nonneg α m], by linarith⟩
      linarith [shiftFract_nonneg α m]
    · have hvm'_eq : shiftFract β m' = shiftFract β m + β - 1 := by
        rw [hv1, hv2]; dsimp only [m, m'] at h1; rw [h1]; push_cast; ring
      have hvm_lt_b : shiftFract β m < β := shiftFract_websterSeq_lt hβ0 hβ1 hn
      have hvm'_le_half : shiftFract β m' < β / 2 := by linarith
      have hvm_gt_half : β / 2 < shiftFract β m := by linarith [shiftFract_nonneg β m']
      have hbn_le_m : alg1BSeq α β n ≤ m := by
        rw [alg1BSeq_of_pos α β hn]
        by_cases h1' : shiftFract α m < α
        · by_cases h2' : β / 2 < shiftFract β m
          · change (if shiftFract α m < α then
              if β / 2 < shiftFract β m then m - 1 else m + 1 else m) ≤ m
            simp only [h1', ↓reduceIte, h2']; exact Nat.sub_le m 1
          · exact absurd hvm_gt_half h2'
        · change (if shiftFract α m < α then
              if β / 2 < shiftFract β m then m - 1 else m + 1 else m) ≤ m
          simp only [h1', ↓reduceIte]; exact le_rfl
      have hm'_le_bn1 : m' ≤ alg1BSeq α β (n + 1) := by
        rw [alg1BSeq_of_pos α β (Nat.succ_pos n)]
        change m' ≤ if shiftFract α m' < α then
          if β / 2 < shiftFract β m' then m' - 1 else m' + 1 else m'
        by_cases h1' : shiftFract α m' < α
        · by_cases h2' : β / 2 < shiftFract β m'
          · exact absurd h2' (not_lt_of_gt hvm'_le_half)
          · simp only [h1', ↓reduceIte, h2']; exact Nat.le_succ m'
        · simp only [h1', ↓reduceIte]; exact le_rfl
      omega

/-! ### Resonance-line partition witnesses without $\mathbb{Q}$-linear independence -/

private lemma errorCountC_eq_zero_of_rel {α β γ : ℝ} (hα_irr : Irrational α) (hα0 : 0 < α)
    (hα_lt_third : α < 1 / 3) (hβ_irr : Irrational β) (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    (hγ_irr : Irrational γ) (hγ0 : 0 < γ) (hsum : α + β + γ = 1)
    (hrel : 2 * α + 3 * β = 2) (n : ℕ) :
    errorCountC α β γ n = 0 := by
  have hα_half : α < 1 / 2 := hα_lt_third.trans (by norm_num)
  have hβ1 : β < 1 := hβ_half.trans (by norm_num)
  have hE_eq := errorCountC_eq_sub_of_lt_half hα0 hα_half hβ0 hβ1 hγ_irr hγ0 hsum n
  obtain ⟨hBvals, hB1, hBm1⟩ := errorCountB_iff_of_strictMono hα_irr hα0 hα_half hβ_irr hβ0 hβ1
    (alg1BSeq_strictMono α hβ0 hβ_half) n
  have hsum_irr : Irrational (α + β) := by
    rw [show α + β = ((1 : ℚ) : ℝ) - γ by push_cast; linarith]
    exact hγ_irr.ratCast_sub 1
  obtain ⟨k, ⟨hk1, hk5⟩, h2u3v⟩ := two_mul_shiftFract_add_three_mul_shiftFract_mem hrel n
  have hd_eval := carryDelta_diff_cases hα_irr hβ_irr hsum_irr n
  have hu0 := shiftFract_pos_of_irrational hα_irr n
  have hu1 := shiftFract_lt_one α n
  have hv0 := shiftFract_pos_of_irrational hβ_irr n
  have hv1 := shiftFract_lt_one β n
  rw [hE_eq]
  rcases (by omega : k = 1 ∨ (2 ≤ k ∧ k ≤ 4) ∨ k = 5) with rfl | ⟨hk2, hk4⟩ | rfl
  · have hB_neg1 : errorCountB α β n = -1 := hBm1.mpr ⟨by linarith, by linarith⟩
    rcases hd_eval with ⟨_, _, hd⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> [skip; linarith; linarith]
    rw [hd, hB_neg1]; norm_num
  · have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk4' : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
    have hB_eq0 : errorCountB α β n = 0 := by
      rcases hBvals with hb | hb | hb
      · obtain ⟨_, _⟩ := hB1.mp hb; linarith
      · obtain ⟨_, _⟩ := hBm1.mp hb; linarith
      · exact hb
    rcases hd_eval with ⟨_, _, _⟩ | ⟨_, _, hd⟩ | ⟨_, _, _⟩ <;> [linarith; skip; linarith]
    rw [hd, hB_eq0]; norm_num
  · have hB_one : errorCountB α β n = 1 := hB1.mpr ⟨by linarith, by linarith⟩
    rcases hd_eval with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hd⟩ <;> [linarith; linarith; skip]
    rw [hd, hB_one]; norm_num

/-- Resonance-line witness (branch $\alpha > \gamma$): taking $\alpha = \sqrt{2}/5$,
$\beta = (2 - 2\alpha)/3$, $\gamma = (1 - \alpha)/3$, all three are positive irrational numbers
summing to $1$ with $\beta < 1/2$ and $\alpha > \gamma$, Algorithm 2.3 generates a strictly
increasing three-part partition of $\mathbb{N}_{>0}$, yet $\widetilde{c}(n) = c(n)$ for every
$n \in \mathbb{N}$ (hence $\sup_n |\widetilde{c}(n) - c(n)| = 0 < 2$). -/
theorem necessity_counterexample_alpha_gt_gamma :
    let α : ℝ := √2 / 5
    let β : ℝ := (2 - 2 * α) / 3
    let γ : ℝ := (1 - α) / 3
    Irrational α ∧ Irrational β ∧ Irrational γ ∧
      0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ β < 1 / 2 ∧ γ < α ∧
      IsNatPartition₃ (websterSet α) (alg1BSet α β) (alg1CSet α β) ∧
      StrictMono (alg1BSeq α β) ∧ (alg1CSet α β).Infinite ∧ StrictMono (alg1CSeq α β) ∧
      (alg1CSeq α β '' Set.Ioi 0 = alg1CSet α β) ∧
      ∀ n : ℕ, alg1CSeq α β n = websterSeq γ n := by
  set α : ℝ := √2 / 5
  set β : ℝ := (2 - 2 * α) / 3
  set γ : ℝ := (1 - α) / 3
  obtain ⟨h2lo, h2hi⟩ := sqrt_two_bounds
  have hα_irr : Irrational α := by
    rw [show α = ((0 : ℚ) : ℝ) + ((1 / 5 : ℚ) : ℝ) * √2 by dsimp only [α]; push_cast; ring]
    exact irrational_add_rat_mul_sqrt_two (by norm_num)
  have hβ_irr : Irrational β := by
    rw [show β = ((2 / 3 : ℚ) : ℝ) - ((2 / 15 : ℚ) : ℝ) * √2 by dsimp only [α, β]; push_cast; ring]
    exact irrational_sub_rat_mul_sqrt_two (by norm_num)
  have hγ_irr : Irrational γ := by
    rw [show γ = ((1 / 3 : ℚ) : ℝ) - ((1 / 15 : ℚ) : ℝ) * √2 by dsimp only [α, γ]; push_cast; ring]
    exact irrational_sub_rat_mul_sqrt_two (by norm_num)
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα_third : α < 1 / 3 := by dsimp only [α]; linarith
  have hα_half : α < 1 / 2 := hα_third.trans (by norm_num)
  have hβ0 : 0 < β := by dsimp only [α, β]; linarith
  have hβ_half : β < 1 / 2 := by dsimp only [α, β]; linarith
  have hβ1 : β < 1 := hβ_half.trans (by norm_num)
  have hγ0 : 0 < γ := by dsimp only [α, γ]; linarith
  have hγ1 : γ < 1 := by dsimp only [α, γ]; linarith
  have hsum : α + β + γ = 1 := by dsimp only [β, γ]; ring
  have hγ_lt_α : γ < α := by dsimp only [α, γ]; linarith
  have hrel : 2 * α + 3 * β = 2 := by dsimp only [β]; ring
  have hpart := isNatPartition₃_alg1_of_lt_half hα0 hα_half hβ0 hβ1
  have hB_mono := alg1BSeq_strictMono α hβ0 hβ_half
  have hC_inf := alg1CSet_infinite_of_lt_half hα0 hα_half hβ0 hβ1 hγ0 hsum
  have hC_mono := alg1CSeq_strictMono_of_infinite hC_inf
  have hC_img := alg1CSeq_image_of_infinite hC_inf
  have hc_eq : ∀ n : ℕ, alg1CSeq α β n = websterSeq γ n := by
    intro n
    have hE0 : ∀ m : ℕ, countingFun (alg1CSet α β) m = countingFun (websterSet γ) m := by
      intro m
      have h0 := errorCountC_eq_zero_of_rel hα_irr hα0 hα_third hβ_irr hβ0 hβ_half
        hγ_irr hγ0 hsum hrel m
      rw [errorCountC_def] at h0; omega
    have h1 : alg1CSeq α β n ≤ websterSeq γ n :=
      (le_countingFun_iff_of_strictMono hC_mono (alg1CSeq_zero α β) hC_img n
        (websterSeq γ n)).mpr (by
          rw [hE0 (websterSeq γ n),
            countingFun_eq_of_strictMono (websterSeq_strictMono hγ0 hγ1) (websterSeq_zero γ)
              (websterSet_def γ).symm n])
    have h2 : websterSeq γ n ≤ alg1CSeq α β n :=
      (le_countingFun_iff_of_strictMono (websterSeq_strictMono hγ0 hγ1) (websterSeq_zero γ)
        (websterSet_def γ).symm n (alg1CSeq α β n)).mpr (by
          rw [← hE0 (alg1CSeq α β n),
            countingFun_eq_of_strictMono hC_mono (alg1CSeq_zero α β) hC_img n])
    exact le_antisymm h1 h2
  exact ⟨hα_irr, hβ_irr, hγ_irr, hα0, hβ0, hγ0, hsum, hβ_half, hγ_lt_α,
    hpart, hB_mono, hC_inf, hC_mono, hC_img, hc_eq⟩

private lemma errorCountC_properties_of_beta_gt_half {α β γ : ℝ} (hα_irr : Irrational α)
    (hα0 : 0 < α) (hα_lt_third : α < 1 / 3) (hβ_irr : Irrational β) (hβ0 : 0 < β)
    (hβ_lt_two_thirds : β < 2 / 3) (hγ_irr : Irrational γ)
    (hγ0 : 0 < γ) (hsum : α + β + γ = 1) (hrel : 2 * α + 3 * β = 2) (n : ℕ) :
    (errorCountC α β γ n = 1 ∨ errorCountC α β γ n = -1 ∨ errorCountC α β γ n = 0) ∧
      (errorCountC α β γ n = -1 → n ∈ websterSet γ) ∧
      (errorCountC α β γ n = 1 →
        3 / 2 < shiftFract α n + shiftFract β n ∧
          shiftFract α n + shiftFract β n < 3 / 2 + γ) := by
  have hα_half : α < 1 / 2 := hα_lt_third.trans (by norm_num)
  have hβ1 : β < 1 := hβ_lt_two_thirds.trans (by norm_num)
  have hγ1 : γ < 1 := by linarith
  have hE_eq := errorCountC_eq_sub_of_lt_half hα0 hα_half hβ0 hβ1 hγ_irr hγ0 hsum n
  have hB_mono := alg1BSeq_strictMono_of_alpha_lt_third_beta_lt_two_thirds hα0 hα_lt_third
    hβ0 hβ_lt_two_thirds
  obtain ⟨hBvals, hB1, hBm1⟩ := errorCountB_iff_of_strictMono hα_irr hα0 hα_half
    hβ_irr hβ0 hβ1 hB_mono n
  have hsum_irr : Irrational (α + β) := by
    rw [show α + β = ((1 : ℚ) : ℝ) - γ by push_cast; linarith]
    exact hγ_irr.ratCast_sub 1
  have hu0 := shiftFract_pos_of_irrational hα_irr n
  have hu1 := shiftFract_lt_one α n
  have hv0 := shiftFract_pos_of_irrational hβ_irr n
  have hv1 := shiftFract_lt_one β n
  set u := shiftFract α n
  set v := shiftFract β n
  have hγ_eq : γ = (1 - α) / 3 := by linarith
  obtain ⟨k, ⟨hk1, hk5⟩, h2u3v⟩ := two_mul_shiftFract_add_three_mul_shiftFract_mem hrel n
  have hB1_imp : errorCountB α β n = 1 → 3 / 2 < u + v := by
    intro hb; obtain ⟨_, _⟩ := hB1.mp hb
    have h4 : (4 : ℝ) - α < (k : ℝ) - 1 / 2 := by linarith
    have hk_eq : k = 5 := by
      by_contra hne
      have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
      linarith
    rw [hk_eq] at h2u3v; push_cast at h2u3v; linarith
  have hBm1_imp : errorCountB α β n = -1 → u + v < 1 / 2 := by
    intro hb; obtain ⟨_, _⟩ := hBm1.mp hb
    have h4 : (k : ℝ) - 1 / 2 < 1 + α := by linarith
    have hk_eq : k = 1 := by
      by_contra hne
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    rw [hk_eq] at h2u3v; push_cast at h2u3v; linarith
  have hd_eval := carryDelta_diff_cases hα_irr hβ_irr hsum_irr n
  have hvals : errorCountC α β γ n = 1 ∨ errorCountC α β γ n = -1 ∨ errorCountC α β γ n = 0 := by
    rw [hE_eq]
    rcases hd_eval with ⟨_, hhi, hd⟩ | ⟨hlo, hhi, hd⟩ | ⟨hlo, _, hd⟩
    · rw [hd]
      rcases hBvals with hb | hb | hb
      · linarith [hB1_imp hb]
      · right; right; omega
      · right; left; omega
    · rw [hd]
      rcases hBvals with hb | hb | hb
      · linarith [hB1_imp hb]
      · linarith [hBm1_imp hb]
      · right; right; omega
    · rw [hd]
      rcases hBvals with hb | hb | hb
      · right; right; omega
      · linarith [hBm1_imp hb]
      · left; omega
  refine ⟨hvals, fun hm1 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [hE_eq] at hm1
    rcases hd_eval with ⟨hlo, hhi, hd⟩ | ⟨hlo, hhi, hd⟩ | ⟨hlo, _, hd⟩
    · rw [hd] at hm1
      have hb0 : errorCountB α β n = 0 := by
        rcases hBvals with hb | hb | hb
        · linarith [hB1_imp hb]
        · omega
        · exact hb
      have hk1_eq : k = 1 := by
        by_contra hne
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        linarith
      have h2u3v_1 : 2 * u + 3 * v = 1 / 2 := by rw [hk1_eq] at h2u3v; push_cast at h2u3v; linarith
      have hu_lt : u < 1 / 4 := by linarith
      have hu_gt_a : α < u := by
        by_contra hle
        have hua : u < α := lt_of_le_of_ne (not_lt.mp hle) (shiftFract_ne_alpha hα_irr n)
        have hb_m1 : errorCountB α β n = -1 := hBm1.mpr ⟨hua, by linarith⟩
        omega
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
        have h0a : shiftFract α 0 = 1 / 2 := shiftFract_zero α
        have h0b : shiftFract β 0 = 1 / 2 := shiftFract_zero β
        dsimp only [u, v] at h2u3v_1; rw [h0] at h2u3v_1; linarith
      have hfr := fract_sub_half_of_lt_half (by linarith) hhi
      have hw : shiftFract γ n = (1 - u) / 3 := by
        rw [shiftFract_gamma_eq hsum hγ_irr n, hfr]; linarith
      exact (mem_websterSet_iff_shiftFract hγ0 hγ1 hn_pos).mpr (by rw [hw, hγ_eq]; linarith)
    · rw [hd] at hm1
      rcases hBvals with hb | hb | hb
      · linarith [hB1_imp hb]
      · linarith [hBm1_imp hb]
      · omega
    · rw [hd] at hm1
      rcases hBvals with hb | hb | hb <;> omega
  · rw [hE_eq] at h1
    rcases hd_eval with ⟨_, _, hd⟩ | ⟨_, _, hd⟩ | ⟨hlo, hhi, hd⟩
    · rw [hd] at h1
      rcases hBvals with hb | hb | hb <;> omega
    · rw [hd] at h1
      rcases hBvals with hb | hb | hb
      · linarith [hB1_imp hb]
      · linarith [hBm1_imp hb]
      · omega
    · rw [hd] at h1
      have hb0 : errorCountB α β n = 0 := by
        rcases hBvals with hb | hb | hb
        · omega
        · linarith [hBm1_imp hb]
        · exact hb
      have hk5_eq : k = 5 := by
        by_contra hne
        have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
        linarith
      have h2u3v_5 : 2 * u + 3 * v = 9 / 2 := by rw [hk5_eq] at h2u3v; push_cast at h2u3v; linarith
      have hu_lt_1a : u < 1 - α := by
        by_contra hle
        have hua : 1 - α < u := lt_of_le_of_ne (not_lt.mp hle)
          (shiftFract_ne_one_sub_alpha hα_irr n).symm
        have hb_one : errorCountB α β n = 1 := hB1.mpr ⟨hua, by linarith⟩
        omega
      exact ⟨hlo, by linarith⟩

/-- Resonance-line witness (branch $\beta > 1/2$): taking $\alpha = \sqrt{2}/10$,
$\beta = (2 - 2\alpha)/3$, $\gamma = (1 - \alpha)/3$, all three are positive irrational numbers
summing to $1$ with $\beta > 1/2$ and $\alpha < \gamma$, Algorithm 2.3 generates a strictly
increasing three-part partition of $\mathbb{N}_{>0}$, yet $|\widetilde{c}(n) - c(n)| \le 1$
for every $n \ge 1$. -/
theorem necessity_counterexample_beta_gt_half :
    let α : ℝ := √2 / 10
    let β : ℝ := (2 - 2 * α) / 3
    let γ : ℝ := (1 - α) / 3
    Irrational α ∧ Irrational β ∧ Irrational γ ∧
      0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ 1 / 2 < β ∧ α < γ ∧
      IsNatPartition₃ (websterSet α) (alg1BSet α β) (alg1CSet α β) ∧
      StrictMono (alg1BSeq α β) ∧ (alg1CSet α β).Infinite ∧ StrictMono (alg1CSeq α β) ∧
      (alg1CSeq α β '' Set.Ioi 0 = alg1CSet α β) ∧
      ∀ n : ℕ, 1 ≤ n → |(alg1CSeq α β n : ℤ) - (websterSeq γ n : ℤ)| ≤ 1 := by
  set α : ℝ := √2 / 10
  set β : ℝ := (2 - 2 * α) / 3
  set γ : ℝ := (1 - α) / 3
  obtain ⟨h2lo, h2hi⟩ := sqrt_two_bounds
  have hα_irr : Irrational α := by
    rw [show α = ((0 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ) * √2 by dsimp only [α]; push_cast; ring]
    exact irrational_add_rat_mul_sqrt_two (by norm_num)
  have hβ_irr : Irrational β := by
    rw [show β = ((2 / 3 : ℚ) : ℝ) - ((1 / 15 : ℚ) : ℝ) * √2 by dsimp only [α, β]; push_cast; ring]
    exact irrational_sub_rat_mul_sqrt_two (by norm_num)
  have hγ_irr : Irrational γ := by
    rw [show γ = ((1 / 3 : ℚ) : ℝ) - ((1 / 30 : ℚ) : ℝ) * √2 by dsimp only [α, γ]; push_cast; ring]
    exact irrational_sub_rat_mul_sqrt_two (by norm_num)
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα_lt_third : α < 1 / 3 := by dsimp only [α]; linarith
  have hα_half : α < 1 / 2 := hα_lt_third.trans (by norm_num)
  have hα1 : α < 1 := hα_half.trans (by norm_num)
  have hβ0 : 0 < β := by dsimp only [α, β]; linarith
  have hβ_gt_half : 1 / 2 < β := by dsimp only [α, β]; linarith
  have hβ_lt_two_thirds : β < 2 / 3 := by dsimp only [α, β]; linarith
  have hβ1 : β < 1 := hβ_lt_two_thirds.trans (by norm_num)
  have hγ0 : 0 < γ := by dsimp only [α, γ]; linarith
  have hγ1 : γ < 1 := by dsimp only [α, γ]; linarith
  have hγ_lt_half : γ < 1 / 2 := by dsimp only [α, γ]; linarith
  have hsum : α + β + γ = 1 := by dsimp only [β, γ]; ring
  have hα_lt_γ : α < γ := by dsimp only [α, γ]; linarith
  have hrel : 2 * α + 3 * β = 2 := by dsimp only [β]; ring
  have hpart := isNatPartition₃_alg1_of_lt_half hα0 hα_half hβ0 hβ1
  have hB_mono := alg1BSeq_strictMono_of_alpha_lt_third_beta_lt_two_thirds hα0 hα_lt_third
    hβ0 hβ_lt_two_thirds
  have hC_inf := alg1CSet_infinite_of_lt_half hα0 hα_half hβ0 hβ1 hγ0 hsum
  have hC_mono := alg1CSeq_strictMono_of_infinite hC_inf
  have hC_img := alg1CSeq_image_of_infinite hC_inf
  have hE := errorCountC_properties_of_beta_gt_half hα_irr hα0 hα_lt_third
    hβ_irr hβ0 hβ_lt_two_thirds hγ_irr hγ0 hsum hrel
  have hbound : ∀ n : ℕ, 1 ≤ n → |(alg1CSeq α β n : ℤ) - (websterSeq γ n : ℤ)| ≤ 1 := by
    intro n hn
    have hlo : websterSeq γ n ≤ alg1CSeq α β n + 1 := by
      by_contra hlt; push Not at hlt
      have hct_le : alg1CSeq α β n ≤ websterSeq γ n - 2 := by omega
      have hc2 : 2 ≤ websterSeq γ n := two_le_websterSeq_of_lt_half hγ0 hγ_lt_half hn
      set m' : ℕ := websterSeq γ n - 2
      have hm'_add2 : m' + 2 = websterSeq γ n := by omega
      have hcount_ct : n ≤ countingFun (alg1CSet α β) m' :=
        (le_countingFun_iff_of_strictMono hC_mono (alg1CSeq_zero α β) hC_img n m').mp hct_le
      have hcount_c : countingFun (websterSet γ) m' ≤ n - 1 :=
        countingFun_pred_of_lt_eq_sub_one (websterSeq_strictMono hγ0 hγ1) (websterSeq_zero γ)
          (websterSet_def γ).symm hn (by omega)
      have hEm'1 : errorCountC α β γ m' = 1 := by
        have hvals := (hE m').1; rw [errorCountC_def] at hvals ⊢; omega
      obtain ⟨h32, hlt_sum⟩ := (hE m').2.2 hEm'1
      have hwm2 : shiftFract γ (m' + 2) < γ :=
        hm'_add2 ▸ shiftFract_websterSeq_lt hγ0 hγ1 hn
      have hum_eq : shiftFract α (m' + 2) =
          shiftFract α m' + 2 * α - (carryDelta (shiftFract α m') (2 * α) : ℝ) := by
        rw [shiftFract_add_nat_eq, Nat.cast_ofNat]
        exact fract_add_Ico_eq (shiftFract_mem_Ico α m') ⟨by linarith, by linarith⟩
      have hvm_eq : shiftFract β (m' + 2) =
          shiftFract β m' + 2 * β - 1 - (carryDelta (shiftFract β m') (2 * β - 1) : ℝ) := by
        rw [shiftFract_add_nat_eq, Nat.cast_ofNat,
          show shiftFract β m' + 2 * β = ((1 : ℤ) : ℝ) + (shiftFract β m' + (2 * β - 1)) by
            push_cast; ring, Int.fract_intCast_add,
          fract_add_Ico_eq (shiftFract_mem_Ico β m') (y := 2 * β - 1) ⟨by linarith, by linarith⟩]
        ring
      have hx : shiftFract α (m' + 2) + shiftFract β (m' + 2) - 1 / 2 =
          ((1 - carryDelta (shiftFract α m') (2 * α) -
            carryDelta (shiftFract β m') (2 * β - 1) : ℤ) : ℝ) +
            (shiftFract α m' + shiftFract β m' - 2 * γ - 1 / 2) := by
        rw [hum_eq, hvm_eq]; push_cast
        have : 2 * α + 2 * β = 2 - 2 * γ := by linarith
        linarith
      have hfr_m2 : Int.fract (shiftFract α (m' + 2) + shiftFract β (m' + 2) - 1 / 2) =
          shiftFract α m' + shiftFract β m' - 2 * γ - 1 / 2 := by
        rw [hx, Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [shiftFract_gamma_eq hsum hγ_irr (m' + 2), hfr_m2] at hwm2
      linarith
    have hhi : alg1CSeq α β n ≤ websterSeq γ n + 1 := by
      by_contra hlt; push Not at hlt
      have h1 := countingFun_pred_self_eq_sub_one hC_mono (alg1CSeq_zero α β) hC_img hn
      have h2 : countingFun (alg1CSet α β) (websterSeq γ n + 1) ≤ n - 1 :=
        (countingFun_mono (alg1CSet α β) (by omega : websterSeq γ n + 1 ≤ alg1CSeq α β n - 1)).trans
          h1.le
      have hc_le : n ≤ countingFun (websterSet γ) (websterSeq γ n + 1) :=
        (le_countingFun_iff_of_strictMono (websterSeq_strictMono hγ0 hγ1) (websterSeq_zero γ)
          (websterSet_def γ).symm n (websterSeq γ n + 1)).mp (by omega)
      have hEm1 : errorCountC α β γ (websterSeq γ n + 1) = -1 := by
        have hvals := (hE (websterSeq γ n + 1)).1; rw [errorCountC_def] at hvals ⊢; omega
      have hmem := (hE (websterSeq γ n + 1)).2.1 hEm1
      have hc_succ : countingFun (websterSet γ) (websterSeq γ n + 1) = n + 1 := by
        rw [countingFun_succ_of_mem hmem]
        exact congrArg (· + 1) (countingFun_eq_of_strictMono (websterSeq_strictMono hγ0 hγ1)
          (websterSeq_zero γ) (websterSet_def γ).symm n)
      rw [errorCountC_def] at hEm1; omega
    rw [abs_le]; omega
  exact ⟨hα_irr, hβ_irr, hγ_irr, hα0, hβ0, hγ0, hsum, hβ_gt_half, hα_lt_γ,
    hpart, hB_mono, hC_inf, hC_mono, hC_img, hbound⟩

/-! ### Necessity theorems under $\mathbb{Q}$-linear independence -/

/-- Necessity condition (regime $\alpha > 1/2$): when $1/2 < \alpha < 1$, $0 < \beta < 1$,
$\alpha$ is irrational, and $1, \alpha, \beta$ are $\mathbb{Q}$-linearly independent,
$W_\alpha$ and $\widetilde{W_\beta}$ are not disjoint, so Algorithm 2.3 does not yield a
partition. -/
theorem alg1_not_disjoint_of_half_lt_alpha {α β : ℝ} (hα_irr : Irrational α)
    (hα_half : 1 / 2 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    ¬ Disjoint (websterSet α) (alg1BSet α β) := by
  intro hdisj
  have hα0 : 0 < α := by linarith
  obtain ⟨hfr_eq, hfl⟩ := fract_inv_and_floor_of_half_lt hα_half hα1
  have hcut : Int.fract (1 / α) * α = 1 - α := by
    rw [hfr_eq, sub_mul, one_div_mul_cancel hα0.ne', one_mul]
  obtain ⟨m, hm_pos, hum_lo, hum_hi, _, hvm_hi⟩ :=
    exists_shiftFract_pair_mem_Ioo hli (by linarith : 0 ≤ 1 - α) (by linarith : 1 - α < α)
      hα1.le le_rfl (by linarith : 0 < β / 2) (by linarith : β / 2 ≤ 1)
  have hm_short := (websterSet_gap_short_iff hα_irr hα0 hα1 hm_pos).mpr
    ⟨by rw [hcut]; exact hum_lo, hum_hi⟩
  obtain ⟨_, k, hk, _, hsucc⟩ := hm_short
  rw [hfl] at hsucc
  have hm1_a : m + 1 ∈ websterSet α := hsucc ▸ mem_websterSet_iff.mpr ⟨k + 1, Nat.succ_pos k, rfl⟩
  have hm_b : m ∈ websterSet β :=
    (mem_websterSet_iff_shiftFract hβ0 hβ1 hm_pos).mpr (hvm_hi.trans (by linarith))
  obtain ⟨n, hn, hbn⟩ := mem_websterSet_iff.mp hm_b
  have hβ_irr : Irrational β := by
    intro ⟨q, hq⟩
    have hsum : ∑ i : Fin 3, ![-q, 0, 1] i • (Fin.cons (1 : ℝ) ![α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      change (-q : ℚ) • (1 : ℝ) + (0 : ℚ) • α + (1 : ℚ) • β = 0
      simp only [Rat.smul_def, mul_one]; push_cast; linarith
    have hzero := Fintype.linearIndependent_iff.mp hli ![-q, 0, 1] hsum 2
    norm_num at hzero
  have hbt_eq : alg1BSeq α β n = m + 1 := by
    rw [← hbn]
    exact (alg1BSeq_eq_add_one hβ_irr hβ0 hn).mpr ⟨hbn ▸ hum_hi, hbn ▸ hvm_hi⟩
  exact Set.disjoint_left.mp hdisj hm1_a (mem_alg1BSet_iff.mpr ⟨n, hn, hbt_eq⟩)

private lemma alg1C_discrepancy_ge_two_of_beta_gt_half {α β γ : ℝ} (hα_irr : Irrational α)
    (hβ_irr : Irrational β) (hγ_irr : Irrational γ) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hβ0 : 0 < β) (hβ_gt_half : 1 / 2 < β) (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsum : α + β + γ = 1) (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ |(alg1CSeq α β n : ℤ) - (websterSeq γ n : ℤ)| := by
  have hα1 : α < 1 := hα_half.trans (by norm_num)
  have hC_inf := alg1CSet_infinite_of_lt_half hα0 hα_half hβ0 hβ1 hγ0 hsum
  set b₂ : ℝ := min (β / 2) (2 * β - 1)
  have hb₂_pos : 0 < b₂ := lt_min (by linarith) (by linarith)
  have hb₂_gt : β - 1 / 2 < b₂ := lt_min (by linarith) (by linarith)
  have hlo_lt_hi : max (0 : ℝ) (1 / 2 - γ) < min (1 / 2) (α + b₂) :=
    max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
  set t : ℝ := (max (0 : ℝ) (1 / 2 - γ) + min (1 / 2) (α + b₂)) / 2
  have ht_lo : max (0 : ℝ) (1 / 2 - γ) < t := by dsimp only [t]; linarith
  have ht_hi : t < min (1 / 2) (α + b₂) := by dsimp only [t]; linarith
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht_lo
  have ht_gt_c : 1 / 2 - γ < t := lt_of_le_of_lt (le_max_right _ _) ht_lo
  have ht_lt_half : t < 1 / 2 := lt_of_lt_of_le ht_hi (min_le_left _ _)
  have ht_lt_sum : t < α + b₂ := lt_of_lt_of_le ht_hi (min_le_right _ _)
  set s : ℝ := t / (α + b₂)
  have hs_pos : 0 < s := div_pos ht_pos (by linarith)
  have hs_lt1 : s < 1 := (div_lt_one (by linarith)).mpr ht_lt_sum
  set u₀ : ℝ := s * α
  set v₀ : ℝ := s * b₂
  have hu₀_pos : 0 < u₀ := mul_pos hs_pos hα0
  have hu₀_lt : u₀ < α := mul_lt_of_lt_one_left hα0 hs_lt1
  have hv₀_pos : 0 < v₀ := mul_pos hs_pos hb₂_pos
  have hv₀_lt : v₀ < b₂ := mul_lt_of_lt_one_left hb₂_pos hs_lt1
  have huv₀_eq : u₀ + v₀ = t := by
    dsimp only [u₀, v₀, s]; rw [← mul_add, div_mul_cancel₀ _ (by linarith)]
  set δ : ℝ := min (min u₀ (α - u₀)) (min (min v₀ (b₂ - v₀))
    (min ((t - (1 / 2 - γ)) / 3) ((1 / 2 - t) / 3)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hu₀_pos (by linarith))
      (lt_min (lt_min hv₀_pos (by linarith)) (lt_min (by linarith) (by linarith)))
  have hu_lo_nn : 0 ≤ u₀ - δ / 2 := by
    have : δ ≤ u₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hu_hi_le : u₀ + δ / 2 ≤ 1 := by
    have : δ ≤ α - u₀ := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hv_lo_nn : 0 ≤ v₀ - δ / 2 := by
    have : δ ≤ v₀ := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  have hv_hi_le : v₀ + δ / 2 ≤ 1 := by
    have : δ ≤ b₂ - v₀ :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have : b₂ ≤ β / 2 := min_le_left _ _
    linarith
  obtain ⟨m, hm2, _, hum_lo, hum_hi, hvm_lo, hvm_hi⟩ :=
    exists_ge_shiftFract_pair_mem_Ioo hli hu_lo_nn (by linarith : u₀ - δ / 2 < u₀ + δ / 2)
      hu_hi_le hv_lo_nn (by linarith : v₀ - δ / 2 < v₀ + δ / 2) hv_hi_le 2
  have hum_lt_a : shiftFract α m < α := by
    have : δ ≤ α - u₀ := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hvm_lt_b2 : shiftFract β m < b₂ := by
    have : δ ≤ b₂ - v₀ :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hvm_lt_half_b : shiftFract β m < β / 2 := lt_of_lt_of_le hvm_lt_b2 (min_le_left _ _)
  have hvm_lt_2b1 : shiftFract β m < 2 * β - 1 := lt_of_lt_of_le hvm_lt_b2 (min_le_right _ _)
  have huv_lo : 1 / 2 - γ < shiftFract α m + shiftFract β m := by
    have : δ ≤ (t - (1 / 2 - γ)) / 3 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have huv_hi : shiftFract α m + shiftFract β m < 1 / 2 := by
    have : δ ≤ (1 / 2 - t) / 3 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  have hm_a : m ∈ websterSet α :=
    (mem_websterSet_iff_shiftFract hα0 hα1 (by omega)).mpr hum_lt_a
  have hm_notC : m ∉ alg1CSet α β := fun hc ↦ (mem_alg1CSet_iff.mp hc).2.1 hm_a
  have hm_b : m ∈ websterSet β :=
    (mem_websterSet_iff_shiftFract hβ0 hβ1 (by omega)).mpr (hvm_lt_half_b.trans (by linarith))
  obtain ⟨k, hk, hbk⟩ := mem_websterSet_iff.mp hm_b
  have hbt_add : alg1BSeq α β k = m + 1 := by
    rw [← hbk]
    exact (alg1BSeq_eq_add_one hβ_irr hβ0 hk).mpr ⟨hbk ▸ hum_lt_a, hbk ▸ hvm_lt_half_b⟩
  have hm1_notC : m + 1 ∉ alg1CSet α β :=
    fun hc ↦ (mem_alg1CSet_iff.mp hc).2.2 (mem_alg1BSet_iff.mpr ⟨k, hk, hbt_add⟩)
  have hvm_pred : shiftFract β (m - 1) = 1 + shiftFract β m - β :=
    shiftFract_pred_of_lt hβ_irr hβ0 hβ1 (by omega) (hvm_lt_half_b.trans (by linarith))
  have hm_pred_b : m - 1 ∈ websterSet β :=
    (mem_websterSet_iff_shiftFract hβ0 hβ1 (by omega)).mpr (by rw [hvm_pred]; linarith)
  obtain ⟨k', hk', hbk'⟩ := mem_websterSet_iff.mp hm_pred_b
  have hum_pred : shiftFract α (m - 1) = 1 + shiftFract α m - α :=
    shiftFract_pred_of_lt hα_irr hα0 hα1 (by omega) hum_lt_a
  have hum_pred_gt : α < shiftFract α (m - 1) := by
    rw [hum_pred]; linarith [shiftFract_pos_of_irrational hα_irr m]
  have hbt_pred : alg1BSeq α β k' = m - 1 := by
    rw [← hbk']
    exact (alg1BSeq_eq_self hα_irr hβ0 hk').mpr (hbk' ▸ hum_pred_gt)
  have hm_pred_notC : m - 1 ∉ alg1CSet α β :=
    fun hc ↦ (mem_alg1CSet_iff.mp hc).2.2 (mem_alg1BSet_iff.mpr ⟨k', hk', hbt_pred⟩)
  have hfr_uv := fract_sub_half_of_lt_half
    (add_nonneg (shiftFract_nonneg α m) (shiftFract_nonneg β m)) huv_hi
  have hwm_lt : shiftFract γ m < γ := by
    rw [shiftFract_gamma_eq hsum hγ_irr m, hfr_uv]; linarith
  have hm_c : m ∈ websterSet γ :=
    (mem_websterSet_iff_shiftFract hγ0 hγ1 (by omega)).mpr hwm_lt
  obtain ⟨n, hn, hcn⟩ := mem_websterSet_iff.mp hm_c
  have hct_mem : alg1CSeq α β n ∈ alg1CSet α β := alg1CSeq_mem_of_infinite hC_inf hn
  refine ⟨n, hn, ?_⟩
  have hne0 : alg1CSeq α β n ≠ m := fun heq ↦ hm_notC (heq ▸ hct_mem)
  have hne_p1 : alg1CSeq α β n ≠ m + 1 := fun heq ↦ hm1_notC (heq ▸ hct_mem)
  have hne_m1 : alg1CSeq α β n ≠ m - 1 := fun heq ↦ hm_pred_notC (heq ▸ hct_mem)
  rw [hcn]
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · have hle : (alg1CSeq α β n : ℤ) ≤ (m : ℤ) - 2 := by omega
    rw [abs_of_nonpos (by omega), neg_sub]; omega
  · have hge : (m : ℤ) + 2 ≤ (alg1CSeq α β n : ℤ) := by omega
    rw [abs_of_nonneg (by omega)]; omega

private lemma alg1C_discrepancy_ge_two_of_gamma_lt_alpha {α β γ : ℝ} (hα_irr : Irrational α)
    (hβ_irr : Irrational β) (hγ_irr : Irrational γ) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hβ0 : 0 < β) (hβ_half : β < 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hsum : α + β + γ = 1)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) (hγ_lt_α : γ < α) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ |(alg1CSeq α β n : ℤ) - (websterSeq γ n : ℤ)| := by
  have hα1 : α < 1 := hα_half.trans (by norm_num)
  have hβ1 : β < 1 := hβ_half.trans (by norm_num)
  have hpart := isNatPartition₃_alg1_of_lt_half hα0 hα_half hβ0 hβ1
  have hC_inf := alg1CSet_infinite_of_lt_half hα0 hα_half hβ0 hβ1 hγ0 hsum
  have hC_mono := alg1CSeq_strictMono_of_infinite hC_inf
  have hC_img := alg1CSeq_image_of_infinite hC_inf
  set v₀ : ℝ := (β / 2 + (1 / 2 - γ)) / 2
  have hv₀_gt : β / 2 < v₀ := by dsimp only [v₀]; linarith
  have hv₀_lt : v₀ < 1 / 2 - γ := by dsimp only [v₀]; linarith
  set δ : ℝ := min (min (v₀ - β / 2) ((1 / 2 - γ - v₀) / 2)) α
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) hα0
  have hv_lo_nn : 0 ≤ v₀ - δ / 2 := by
    have : δ ≤ v₀ - β / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hv_hi_le : v₀ + δ / 2 ≤ 1 := by
    have : δ ≤ (1 / 2 - γ - v₀) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  obtain ⟨m, hm_ge, hm_pos, _, hum_lt, _, hvm_hi⟩ :=
    exists_ge_shiftFract_pair_mem_Ioo hli le_rfl (by linarith : 0 < δ / 2)
      (by have : δ ≤ α := min_le_right _ _; linarith)
      hv_lo_nn (by linarith : v₀ - δ / 2 < v₀ + δ / 2) hv_hi_le (max 1 (websterSeq γ 1))
  have hum_lt_a : shiftFract α m < α := by
    have : δ ≤ α := min_le_right _ _
    linarith
  have hvm_gt_b2 : β / 2 < shiftFract β m := by
    have : δ ≤ v₀ - β / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have huv_lt : shiftFract α m + shiftFract β m < 1 / 2 - γ := by
    have : δ ≤ (1 / 2 - γ - v₀) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have huv_lt_half : shiftFract α m + shiftFract β m < 1 / 2 := by linarith
  have hsum_irr : Irrational (α + β) := by
    rw [show α + β = ((1 : ℚ) : ℝ) - γ by push_cast; linarith]
    exact hγ_irr.ratCast_sub 1
  have hE_sub := errorCountC_eq_sub_of_lt_half hα0 hα_half hβ0 hβ1 hγ_irr hγ0 hsum m
  have hB_char := errorCountB_iff_of_strictMono hα_irr hα0 hα_half hβ_irr hβ0 hβ1
    (alg1BSeq_strictMono α hβ0 hβ_half) m
  have hB0 : errorCountB α β m = 0 := by
    rcases hB_char.1 with hb | hb | hb
    · obtain ⟨_, _⟩ := hB_char.2.1.mp hb; linarith
    · obtain ⟨_, _⟩ := hB_char.2.2.mp hb; linarith
    · exact hb
  have hd_eval := carryDelta_diff_cases hα_irr hβ_irr hsum_irr m
  have hEm1 : errorCountC α β γ m = -1 := by
    rcases hd_eval with ⟨_, _, hd⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> [skip; linarith; linarith]
    rw [hE_sub, hd, hB0]; norm_num
  have hfr_uv := fract_sub_half_of_lt_half
    (add_nonneg (shiftFract_nonneg α m) (shiftFract_nonneg β m)) huv_lt_half
  have hwm_gt : γ < shiftFract γ m := by
    rw [shiftFract_gamma_eq hsum hγ_irr m, hfr_uv]; linarith
  have hm_not_c : m ∉ websterSet γ := fun hm_c ↦ by
    have hlt := (mem_websterSet_iff_shiftFract hγ0 hγ1 hm_pos).mp hm_c
    linarith
  set n : ℕ := countingFun (websterSet γ) m
  have hn_pos : 1 ≤ n :=
    (le_countingFun_iff_of_strictMono (websterSeq_strictMono hγ0 hγ1) (websterSeq_zero γ)
      (websterSet_def γ).symm 1 m).mp (le_trans (le_max_right _ _) hm_ge)
  have hc_le : websterSeq γ n ≤ m :=
    (le_countingFun_iff_of_strictMono (websterSeq_strictMono hγ0 hγ1) (websterSeq_zero γ)
      (websterSet_def γ).symm n m).mpr le_rfl
  have hc_ne : websterSeq γ n ≠ m := fun heq ↦ hm_not_c (mem_websterSet_iff.mpr ⟨n, hn_pos, heq⟩)
  have hc_lt : websterSeq γ n ≤ m - 1 := by omega
  have hct_cnt : countingFun (alg1CSet α β) m < n := by
    rw [errorCountC_def] at hEm1; omega
  have hm_lt_ct : m < alg1CSeq α β n :=
    (countingFun_lt_iff_of_strictMono hC_mono (alg1CSeq_zero α β) hC_img n m).mp hct_cnt
  refine ⟨n, hn_pos, ?_⟩
  rw [abs_of_nonneg (by omega)]; omega

/-- Necessity theorem under $\mathbb{Q}$-linear independence: when $0 < \alpha < 1/2$,
$0 < \beta, \gamma < 1$ are irrational summing to $1$ with $1, \alpha, \beta$ $\mathbb{Q}$-linearly
independent, and either $1/2 < \beta$ or $\gamma < \alpha$, Algorithm 2.3 produces a three-part
partition of $\mathbb{N}_{>0}$ with infinite third part $\widetilde{W_\gamma}$ and strictly
increasing enumeration $\widetilde{c}$ satisfying
$|\widetilde{c}(n) - c(n)| \ge 2$ for some $n \ge 1$. -/
theorem alg1C_discrepancy_ge_two_of_necessity {α β γ : ℝ} (hα_irr : Irrational α)
    (hβ_irr : Irrational β) (hγ_irr : Irrational γ) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hsum : α + β + γ = 1)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]))
    (hfail : 1 / 2 < β ∨ γ < α) :
    IsNatPartition₃ (websterSet α) (alg1BSet α β) (alg1CSet α β) ∧
      (alg1CSet α β).Infinite ∧ StrictMono (alg1CSeq α β) ∧
      (alg1CSeq α β '' Set.Ioi 0 = alg1CSet α β) ∧
      ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ |(alg1CSeq α β n : ℤ) - (websterSeq γ n : ℤ)| := by
  have hpart := isNatPartition₃_alg1_of_lt_half hα0 hα_half hβ0 hβ1
  have hC_inf := alg1CSet_infinite_of_lt_half hα0 hα_half hβ0 hβ1 hγ0 hsum
  have hC_mono := alg1CSeq_strictMono_of_infinite hC_inf
  have hC_img := alg1CSeq_image_of_infinite hC_inf
  refine ⟨hpart, hC_inf, hC_mono, hC_img, ?_⟩
  rcases hfail with hβ_gt_half | hγ_lt_α
  · exact alg1C_discrepancy_ge_two_of_beta_gt_half hα_irr hβ_irr hγ_irr hα0 hα_half hβ0
      hβ_gt_half hβ1 hγ0 hγ1 hsum hli
  · by_cases hβ_half : β < 1 / 2
    · exact alg1C_discrepancy_ge_two_of_gamma_lt_alpha hα_irr hβ_irr hγ_irr hα0 hα_half hβ0
        hβ_half hγ0 hγ1 hsum hli hγ_lt_α
    · have hβ_gt_half : 1 / 2 < β := by
        have hne : β ≠ 1 / 2 := fun h ↦ hβ_irr ⟨1 / 2, by push_cast; linarith⟩
        exact lt_of_le_of_ne (not_lt.mp hβ_half) hne.symm
      exact alg1C_discrepancy_ge_two_of_beta_gt_half hα_irr hβ_irr hγ_irr hα0 hα_half hβ0
        hβ_gt_half hβ1 hγ0 hγ1 hsum hli

/-! ### Commensurable two-exact-one-almost theorem (Theorem 8.1) -/

/-- Third part $C = \mathbb{N}_{>0} \setminus (W_\alpha \cup W_\beta)$ in Theorem 8.1. -/
noncomputable def twoExactRestSet (α β : ℝ) : Set ℕ :=
  Set.Ioi 0 \ (websterSet α ∪ websterSet β)

/-- Definitional unfolding of `twoExactRestSet`. -/
theorem twoExactRestSet_def (α β : ℝ) :
    twoExactRestSet α β = Set.Ioi 0 \ (websterSet α ∪ websterSet β) := by rfl

/-- Membership characterization for `twoExactRestSet`. -/
theorem mem_twoExactRestSet_iff {α β : ℝ} {m : ℕ} :
    m ∈ twoExactRestSet α β ↔ 0 < m ∧ m ∉ websterSet α ∧ m ∉ websterSet β := by
  simp [twoExactRestSet, not_or]

/-- `twoExactRestSet α β` is a subset of $\mathbb{N}_{>0}$. -/
theorem twoExactRestSet_subset_Ioi (α β : ℝ) : twoExactRestSet α β ⊆ Set.Ioi 0 :=
  Set.sdiff_subset

/-- Increasing enumeration of `twoExactRestSet α β`, sending $0 \mapsto 0$ and $n \ge 1$ to the
$(n - 1)$-th element of `twoExactRestSet α β`. -/
noncomputable def twoExactRestSeq (α β : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth (· ∈ twoExactRestSet α β) (n - 1)

/-- Definitional unfolding of `twoExactRestSeq`. -/
theorem twoExactRestSeq_def (α β : ℝ) (n : ℕ) :
    twoExactRestSeq α β n = if n = 0 then 0 else Nat.nth (· ∈ twoExactRestSet α β) (n - 1) := by
  rfl

/-- At index $0$, `twoExactRestSeq` evaluates to $0$. -/
@[simp, grind =]
theorem twoExactRestSeq_zero (α β : ℝ) : twoExactRestSeq α β 0 = 0 := by
  simp [twoExactRestSeq]

/-- At positive indices $n > 0$, `twoExactRestSeq α β n` equals
`Nat.nth (· ∈ twoExactRestSet α β) (n - 1)`. -/
theorem twoExactRestSeq_of_pos (α β : ℝ) {n : ℕ} (hn : 0 < n) :
    twoExactRestSeq α β n = Nat.nth (· ∈ twoExactRestSet α β) (n - 1) := by
  simp [twoExactRestSeq, hn.ne']

/-- When $\alpha, \beta \in (0, 1)$ are irrational and $r\alpha + s\beta = 1$ with
$r, s \in \mathbb{N}$ of the same parity, $W_\alpha$ and $W_\beta$ are disjoint. -/
theorem disjoint_websterSet_of_rel {α β : ℝ} (hα_irr : Irrational α) (hβ_irr : Irrational β)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {r s : ℕ}
    (hrs : (r : ℝ) * α + (s : ℝ) * β = 1) (hmod : (r : ℤ) ≡ (s : ℤ) [ZMOD 2]) :
    Disjoint (websterSet α) (websterSet β) := by
  rw [Set.disjoint_left]
  intro m hmA hmB
  have hmpos : 0 < m := pos_of_mem_websterSet hα0 hmA
  have hu_lt := (mem_websterSet_iff_shiftFract hα0 hα1 hmpos).mp hmA
  have hv_lt := (mem_websterSet_iff_shiftFract hβ0 hβ1 hmpos).mp hmB
  have hu_pos := shiftFract_pos_of_irrational hα_irr m
  have hv_pos := shiftFract_pos_of_irrational hβ_irr m
  have hsum_pos : 0 < (r : ℝ) * shiftFract α m + (s : ℝ) * shiftFract β m := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hs_pos : 0 < s := by
        by_contra h0; have : s = 0 := by omega
        subst this; simp at hrs
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact mul_pos (by exact_mod_cast hs_pos) hv_pos
    · have h1 : 0 < (r : ℝ) * shiftFract α m := mul_pos (by exact_mod_cast hr_pos) hu_pos
      have h2 : 0 ≤ (s : ℝ) * shiftFract β m := mul_nonneg (Nat.cast_nonneg s) hv_pos.le
      linarith
  have hsum_lt_one : (r : ℝ) * shiftFract α m + (s : ℝ) * shiftFract β m < 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hs_pos : 0 < s := by
        by_contra h0; have : s = 0 := by omega
        subst this; simp at hrs
      simp only [Nat.cast_zero, zero_mul, zero_add] at hrs ⊢
      exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left hv_lt (by exact_mod_cast hs_pos)) hrs
    · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp only [Nat.cast_zero, zero_mul, add_zero] at hrs ⊢
        exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left hu_lt (by exact_mod_cast hr_pos)) hrs
      · have h1 := mul_lt_mul_of_pos_left hu_lt (by exact_mod_cast hr_pos : (0 : ℝ) < (r : ℝ))
        have h2 := mul_lt_mul_of_pos_left hv_lt (by exact_mod_cast hs_pos : (0 : ℝ) < (s : ℝ))
        linarith
  have hfl_a := Int.floor_add_fract ((m : ℝ) * α + 1 / 2)
  have hfl_b := Int.floor_add_fract ((m : ℝ) * β + 1 / 2)
  rw [← shiftFract_def α m] at hfl_a
  rw [← shiftFract_def β m] at hfl_b
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have hk_eq : (r : ℤ) + (s : ℤ) = 2 * ((r : ℤ) + k) := by linarith
  set N : ℤ := (m : ℤ) + ((r : ℤ) + k) - (r : ℤ) * ⌊(m : ℝ) * α + 1 / 2⌋ -
    (s : ℤ) * ⌊(m : ℝ) * β + 1 / 2⌋
  have hN_eq : (r : ℝ) * shiftFract α m + (s : ℝ) * shiftFract β m = (N : ℝ) := by
    dsimp only [N]; push_cast
    have hkr : ((r : ℝ) + (s : ℝ)) / 2 = (r : ℝ) + (k : ℝ) := by
      have hkr' : (r : ℝ) + (s : ℝ) = 2 * ((r : ℝ) + (k : ℝ)) := by exact_mod_cast hk_eq
      linarith
    have hrs_m : (m : ℝ) * ((r : ℝ) * α + (s : ℝ) * β) = (m : ℝ) := by rw [hrs, mul_one]
    have hfl_a' := congrArg ((r : ℝ) * ·) hfl_a
    have hfl_b' := congrArg ((s : ℝ) * ·) hfl_b
    linarith
  have hN_pos : 0 < N := by exact_mod_cast (hN_eq ▸ hsum_pos)
  have hN_lt : N < 1 := by exact_mod_cast (hN_eq ▸ hsum_lt_one)
  omega

/-- Two-exact-one-almost theorem (Theorem 8.1): if `AbcCondition α β γ` holds and
there exist integers $r, s \ge 2$ with $r\alpha + s\beta = 1$ and $r \equiv s \pmod 2$, then
`C = twoExactRestSet α β` yields a three-part partition `(websterSet α, websterSet β, C)` of
$\mathbb{N}_{>0}$ whose third sequence `ct = twoExactRestSeq α β` satisfies
$|\widetilde{c}(n) - c(n)| \le 1$ for all $n \ge 1$ (so `IsAlmostWebster γ ct`). -/
theorem two_exact_one_almost_of_rel {α β γ : ℝ} (h : AbcCondition α β γ)
    (hrel : ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ (r : ℝ) * α + (s : ℝ) * β = 1 ∧
      (r : ℤ) ≡ (s : ℤ) [ZMOD 2]) :
    let C := twoExactRestSet α β
    let ct := twoExactRestSeq α β
    IsNatPartition₃ (websterSet α) (websterSet β) C ∧
      C.Infinite ∧ StrictMono ct ∧ ct 0 = 0 ∧ (ct '' Set.Ioi 0 = C) ∧
      IsAlmostWebster γ ct := by
  obtain ⟨r, s, hr2, hs2, hrs, hmod⟩ := hrel
  have hα0 := h.alpha_pos
  have hα1 := h.alpha_lt_one
  have hβ0 := h.beta_pos
  have hβ1 := h.beta_lt_one
  have hγ0 := h.gamma_pos
  have hγ1 := h.gamma_lt_one
  have hγ_irr := h.irrational_gamma
  have hsum := h.sum_eq_one
  have hdisj_ab : Disjoint (websterSet α) (websterSet β) :=
    disjoint_websterSet_of_rel h.irrational_alpha h.irrational_beta hα0 hα1 hβ0 hβ1 hrs hmod
  have hpart : IsNatPartition₃ (websterSet α) (websterSet β) (twoExactRestSet α β) := by
    rw [isNatPartition₃_def]
    refine ⟨websterSet_subset_Ioi hα0, websterSet_subset_Ioi hβ0,
      twoExactRestSet_subset_Ioi α β, hdisj_ab, ?_, ?_, ?_⟩
    · exact Set.disjoint_left.mpr fun _ ha hc ↦ (mem_twoExactRestSet_iff.mp hc).2.1 ha
    · exact Set.disjoint_left.mpr fun _ hb hc ↦ (mem_twoExactRestSet_iff.mp hc).2.2 hb
    · rw [twoExactRestSet_def]
      exact Set.union_sdiff_cancel (Set.union_subset (websterSet_subset_Ioi hα0)
        (websterSet_subset_Ioi hβ0))
  have hC_inf : (twoExactRestSet α β).Infinite := by
    refine infinite_of_linear_density (c := 1) hγ0 fun n ↦ ?_
    have ha_le : (countingFun (websterSet α) n : ℝ) ≤ (n : ℝ) * α + 1 / 2 := by
      rw [countingFun_websterSet hα0 hα1 n]
      exact Nat.floor_le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hα0.le) (by norm_num))
    have hb_le : (countingFun (websterSet β) n : ℝ) ≤ (n : ℝ) * β + 1 / 2 := by
      rw [countingFun_websterSet hβ0 hβ1 n]
      exact Nat.floor_le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ0.le) (by norm_num))
    have hsum_real : (countingFun (websterSet α) n : ℝ) +
        (countingFun (websterSet β) n : ℝ) +
        (countingFun (twoExactRestSet α β) n : ℝ) = (n : ℝ) := by
      exact_mod_cast hpart.countingFun_add_eq n
    have hlin : (n : ℝ) * α + (n : ℝ) * β + (n : ℝ) * γ = (n : ℝ) := by
      linear_combination (n : ℝ) * hsum
    linarith
  have hct_mono : StrictMono (twoExactRestSeq α β) := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [twoExactRestSeq_zero, twoExactRestSeq_of_pos α β hmn]
      exact twoExactRestSet_subset_Ioi α β (Nat.nth_mem_of_infinite hC_inf (n - 1))
    · rw [twoExactRestSeq_of_pos α β hm, twoExactRestSeq_of_pos α β (hm.trans hmn)]
      exact Nat.nth_strictMono hC_inf (by omega)
  have hct_zero : twoExactRestSeq α β 0 = 0 := twoExactRestSeq_zero α β
  have hct_img : twoExactRestSeq α β '' Set.Ioi 0 = twoExactRestSet α β := by
    ext m
    refine ⟨fun ⟨n, hn, hnm⟩ ↦ ?_, fun hm ↦ ?_⟩
    · rw [← hnm, twoExactRestSeq_of_pos α β hn]
      exact Nat.nth_mem_of_infinite hC_inf (n - 1)
    · classical
      refine ⟨Nat.count (· ∈ twoExactRestSet α β) m + 1, Nat.succ_pos _, ?_⟩
      simpa [twoExactRestSeq_of_pos α β (Nat.succ_pos _)] using Nat.nth_count hm
  have hγ_half : 1 / 2 < γ := by
    have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hs2' : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    have hsum_ab_le : α + β ≤ 1 / 2 := by nlinarith
    have hle : 1 / 2 ≤ γ := by linarith
    exact lt_of_le_of_ne hle (fun h ↦ hγ_irr ⟨1 / 2, by push_cast; linarith⟩)
  have hE_eq : ∀ m : ℕ,
      (countingFun (twoExactRestSet α β) m : ℤ) - (countingFun (websterSet γ) m : ℤ) =
        carryDelta (shiftFract α m) (shiftFract β m) -
          carryDelta (Int.fract (shiftFract α m + shiftFract β m - 1 / 2)) (1 / 2) := by
    intro m
    have hcf := hpart.countingFun_add_eq m
    have hw := countingFun_webster_sum_of_abc h m
    omega
  have hE_cases : ∀ m : ℕ,
      let E := (countingFun (twoExactRestSet α β) m : ℤ) - (countingFun (websterSet γ) m : ℤ)
      (E = 1 ∨ E = -1 ∨ E = 0) ∧
        (E = 1 → 3 / 2 < shiftFract α m + shiftFract β m ∧
          shiftFract α m + shiftFract β m < 2) ∧
        (E = -1 → m ∈ websterSet γ) := by
    intro m
    have hEq := hE_eq m
    set u := shiftFract α m
    set v := shiftFract β m
    have hd := carryDelta_diff_cases h.irrational_alpha h.irrational_beta
      h.irrational_alpha_add_beta m
    rcases hd with ⟨_, hlt1, hd_eq⟩ | ⟨_, _, hd_eq⟩ | ⟨hgt3, hlt2, hd_eq⟩
    · have hEm1 : (countingFun (twoExactRestSet α β) m : ℤ) -
          (countingFun (websterSet γ) m : ℤ) = -1 := by rw [hEq, hd_eq]
      refine ⟨Or.inr (Or.inl hEm1), fun h1 ↦ by omega, fun _ ↦ ?_⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
        have h0a : shiftFract α 0 = 1 / 2 := shiftFract_zero α
        have h0b : shiftFract β 0 = 1 / 2 := shiftFract_zero β
        have : shiftFract α m + shiftFract β m < 1 / 2 := hlt1
        rw [h0] at this; linarith
      have hfr := fract_sub_half_of_lt_half
        (add_nonneg (shiftFract_nonneg α m) (shiftFract_nonneg β m)) hlt1
      have hw : shiftFract γ m = 1 / 2 - (u + v) := by
        rw [shiftFract_gamma_eq hsum hγ_irr m, hfr]; linarith
      have hsum_ab_lt : α + β < 1 / 2 := by linarith
      exact (mem_websterSet_iff_shiftFract hγ0 hγ1 hm_pos).mpr (by rw [hw]; linarith)
    · have hE0 : (countingFun (twoExactRestSet α β) m : ℤ) -
          (countingFun (websterSet γ) m : ℤ) = 0 := by rw [hEq, hd_eq]
      exact ⟨Or.inr (Or.inr hE0), fun h1 ↦ by omega, fun h1 ↦ by omega⟩
    · have hE1 : (countingFun (twoExactRestSet α β) m : ℤ) -
          (countingFun (websterSet γ) m : ℤ) = 1 := by rw [hEq, hd_eq]
      exact ⟨Or.inl hE1, fun _ ↦ ⟨hgt3, hlt2⟩, fun h1 ↦ by omega⟩
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(twoExactRestSeq α β n : ℤ) - (websterSeq γ n : ℤ)| ≤ 1 := by
    intro n hn
    have hlo : websterSeq γ n ≤ twoExactRestSeq α β n + 1 := by
      by_contra hlt; push Not at hlt
      have hct_le : twoExactRestSeq α β n ≤ websterSeq γ n - 2 := by omega
      have hc_pred_le : websterSeq γ (n - 1) ≤ twoExactRestSeq α β n := by
        by_contra hlt'; push Not at hlt'
        have hle1 : twoExactRestSeq α β n ≤ websterSeq γ (n - 1) - 1 := by omega
        have hc_ct : n ≤ countingFun (twoExactRestSet α β) (websterSeq γ (n - 1) - 1) :=
          (le_countingFun_iff_of_strictMono hct_mono hct_zero hct_img n
            (websterSeq γ (n - 1) - 1)).mp hle1
        have hlt_c : countingFun (websterSet γ) (websterSeq γ (n - 1) - 1) < n - 1 :=
          (countingFun_lt_iff_of_strictMono (websterSeq_strictMono hγ0 hγ1) (websterSeq_zero γ)
            (websterSet_def γ).symm (n - 1) (websterSeq γ (n - 1) - 1)).mpr (by
              have h1pos : 1 ≤ websterSeq γ (n - 1) := by
                by_contra h0
                have hct_pos : 0 < twoExactRestSeq α β n := hct_zero ▸ hct_mono hn
                omega
              omega)
        have hvals := (hE_cases (websterSeq γ (n - 1) - 1)).1; omega
      obtain ⟨hfr_inv, hfl⟩ := fract_inv_and_floor_of_half_lt hγ_half hγ1
      have hgap_c : websterSeq γ n ≤ websterSeq γ (n - 1) + 2 := by
        rcases Nat.eq_or_lt_of_le hn with rfl | hn2
        · have hc1 : websterSeq γ 1 = 1 := by
            have h1pos := websterSeq_pos hγ0 Nat.one_pos
            have h1le : websterSeq γ 1 ≤ 1 := by
              rw [websterSeq_of_pos γ Nat.one_pos, Nat.ceil_le]
              have : (1 / 2 : ℝ) / γ < 1 := (div_lt_iff₀ hγ0).mpr (by linarith)
              linarith
            omega
          simp [websterSeq_zero, hc1]
        · have hsucc :=
            websterSeq_succ_eq_add_floor_or_add_one hγ_irr hγ0 hγ1 (by omega : 0 < n - 1)
          rw [Nat.sub_add_cancel hn, hfl] at hsucc
          rcases hsucc with h_eq | h_eq <;> omega
      have hct_eq_pred : twoExactRestSeq α β n = websterSeq γ (n - 1) := by omega
      have hc_gap2 : websterSeq γ n = websterSeq γ (n - 1) + 2 := by omega
      have hm_pos : 0 < twoExactRestSeq α β n := hct_zero ▸ hct_mono hn
      have hn1_pos : 0 < n - 1 := by
        by_contra h0
        have hn1_0 : n - 1 = 0 := by omega
        rw [hn1_0, websterSeq_zero] at hct_eq_pred; omega
      set m := websterSeq γ (n - 1)
      have hE1 : (countingFun (twoExactRestSet α β) m : ℤ) -
          (countingFun (websterSet γ) m : ℤ) = 1 := by
        have hct_m : countingFun (twoExactRestSet α β) m = n := by
          rw [← hct_eq_pred]; exact countingFun_eq_of_strictMono hct_mono hct_zero hct_img n
        have hc_m : countingFun (websterSet γ) m = n - 1 :=
          countingFun_eq_of_strictMono (websterSeq_strictMono hγ0 hγ1) (websterSeq_zero γ)
            (websterSet_def γ).symm (n - 1)
        omega
      obtain ⟨hsum_lo, hsum_hi⟩ := (hE_cases m).2.1 hE1
      have hlong := (websterSet_gap_long_iff hγ_irr hγ0 hγ1 (by omega : 0 < m)).mp
        ⟨mem_websterSet_iff.mpr ⟨n - 1, hn1_pos, rfl⟩, n - 1, hn1_pos, rfl,
          by rw [Nat.sub_add_cancel hn, hfl]; exact hc_gap2⟩
      have hwm_lt : shiftFract γ m < 1 - γ := by
        rw [hfr_inv, sub_mul, one_div_mul_cancel hγ0.ne', one_mul] at hlong; exact hlong
      have hfr_uv := fract_sub_half_of_gt_three_halves hsum_lo.le (by linarith)
      rw [shiftFract_gamma_eq hsum hγ_irr m, hfr_uv] at hwm_lt
      linarith
    have hhi : twoExactRestSeq α β n ≤ websterSeq γ n + 1 := by
      by_contra hlt; push Not at hlt
      have h1 := countingFun_pred_self_eq_sub_one hct_mono hct_zero hct_img hn
      have h2 : countingFun (twoExactRestSet α β) (websterSeq γ n + 1) ≤ n - 1 :=
        (countingFun_mono (twoExactRestSet α β)
          (by omega : websterSeq γ n + 1 ≤ twoExactRestSeq α β n - 1)).trans h1.le
      have hc_le : n ≤ countingFun (websterSet γ) (websterSeq γ n + 1) :=
        (le_countingFun_iff_of_strictMono (websterSeq_strictMono hγ0 hγ1) (websterSeq_zero γ)
          (websterSet_def γ).symm n (websterSeq γ n + 1)).mp (by omega)
      have hEm1 : (countingFun (twoExactRestSet α β) (websterSeq γ n + 1) : ℤ) -
          (countingFun (websterSet γ) (websterSeq γ n + 1) : ℤ) = -1 := by
        have hvals := (hE_cases (websterSeq γ n + 1)).1; omega
      have hmem := (hE_cases (websterSeq γ n + 1)).2.2 hEm1
      have hc_succ : countingFun (websterSet γ) (websterSeq γ n + 1) = n + 1 := by
        rw [countingFun_succ_of_mem hmem]
        exact congrArg (· + 1) (countingFun_eq_of_strictMono (websterSeq_strictMono hγ0 hγ1)
          (websterSeq_zero γ) (websterSet_def γ).symm n)
      omega
    rw [abs_le]; omega
  exact ⟨hpart, hC_inf, hct_mono, hct_zero, hct_img,
    (isAlmostWebster_def γ (twoExactRestSeq α β)).mpr ⟨hct_mono, hct_zero, hbound⟩⟩

/-- Non-vacuous witness for `two_exact_one_almost_of_rel` with $r = 2, s = 4$,
$\alpha = \sqrt{2}/10$, $\beta = (1 - 2\alpha)/4$, $\gamma = 1 - \alpha - \beta$. -/
theorem two_exact_one_almost_witness :
    let α : ℝ := √2 / 10
    let β : ℝ := (1 - 2 * α) / 4
    let γ : ℝ := 1 - α - β
    AbcCondition α β γ ∧
      ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ (r : ℝ) * α + (s : ℝ) * β = 1 ∧
        (r : ℤ) ≡ (s : ℤ) [ZMOD 2] := by
  set α : ℝ := √2 / 10
  set β : ℝ := (1 - 2 * α) / 4
  set γ : ℝ := 1 - α - β
  obtain ⟨h2lo, h2hi⟩ := sqrt_two_bounds
  have hα_irr : Irrational α := by
    rw [show α = ((0 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ) * √2 by dsimp only [α]; push_cast; ring]
    exact irrational_add_rat_mul_sqrt_two (by norm_num)
  have hβ_irr : Irrational β := by
    rw [show β = ((1 / 4 : ℚ) : ℝ) - ((1 / 20 : ℚ) : ℝ) * √2 by dsimp only [α, β]; push_cast; ring]
    exact irrational_sub_rat_mul_sqrt_two (by norm_num)
  have hγ_irr : Irrational γ := by
    rw [show γ = ((3 / 4 : ℚ) : ℝ) - ((1 / 20 : ℚ) : ℝ) * √2 by
      dsimp only [α, β, γ]; push_cast; ring]
    exact irrational_sub_rat_mul_sqrt_two (by norm_num)
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hβ0 : 0 < β := by dsimp only [α, β]; linarith
  have hγ0 : 0 < γ := by dsimp only [α, β, γ]; linarith
  have hsum : α + β + γ = 1 := by dsimp only [γ]; ring
  have hβ_half : β < 1 / 2 := by dsimp only [α, β]; linarith
  have hα_lt_γ : α < γ := by dsimp only [α, β, γ]; linarith
  refine ⟨(abcCondition_def α β γ).mpr
    ⟨hα_irr, hβ_irr, hγ_irr, hα0, hβ0, hγ0, hsum, hβ_half, hα_lt_γ⟩, 2, 4, le_rfl,
    by decide, ?_, by decide⟩
  push_cast; ring

end Papers.arxiv_2006_16237
