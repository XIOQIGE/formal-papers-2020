module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altug Alkan, Nathan Fox, Orhan Ozgur Aybar,
   Zehra Akdeniz, "On Some Solutions to Hofstadter's $V$-Recurrence", arXiv:2002.03396,
   https://arxiv.org/abs/2002.03396v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2002_03396.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Slow Solutions to Specific Golomb-Like Recurrence Systems

This module formalizes under standard Lean axioms the three concrete slow solutions to
Golomb-like nested recurrence systems studied by Altug Alkan, Nathan Fox, Orhan Ozgur Aybar, and
Zehra Akdeniz in "On Some Solutions to Hofstadter's $V$-Recurrence" (`arXiv:2002.03396`), together
with their contiguous quadratic block decompositions, exact level-set multiplicities, linear
index bounds for downstream nested-recurrence families, and $\sqrt{(d_f + d_g)n}$ asymptotic
growth rates.

## Main declarations

- `Papers.arxiv_2002_03396.golombF1`, `Papers.arxiv_2002_03396.golombG1`,
  `Papers.arxiv_2002_03396.golombF1_block`, `Papers.arxiv_2002_03396.golombG1_block`,
  `Papers.arxiv_2002_03396.prop_fg1`, `Papers.arxiv_2002_03396.golombF1_bounds`,
  `Papers.arxiv_2002_03396.golombF1_prev_bounds`, `Papers.arxiv_2002_03396.golombG1_bounds`,
  `Papers.arxiv_2002_03396.hasGolombAsymptoticGrowth_fg1`: slow solution $(f, g)$ to the
  $(0, 0, 0, 1)$ Golomb-like system from $f(1) = 0$ with multiplicities $2i + 1$ and $2i$ and
  asymptotic growth $\sqrt{n}$.
- `Papers.arxiv_2002_03396.golombF2`, `Papers.arxiv_2002_03396.golombG2`,
  `Papers.arxiv_2002_03396.golombF2_odd_block`, `Papers.arxiv_2002_03396.golombF2_even_block`,
  `Papers.arxiv_2002_03396.golombG2_odd_block`, `Papers.arxiv_2002_03396.golombG2_even_block`,
  `Papers.arxiv_2002_03396.prop_fg2`, `Papers.arxiv_2002_03396.golombF2_bounds`,
  `Papers.arxiv_2002_03396.golombG2_bounds`,
  `Papers.arxiv_2002_03396.hasGolombAsymptoticGrowth_fg2`: slow solution $(f, g)$ to the
  $(0, 0, 0, 2)$ Golomb-like system with parity-stratified multiplicities and asymptotic growth
  $\sqrt{2n}$.
- `Papers.arxiv_2002_03396.golombF3`, `Papers.arxiv_2002_03396.golombG3`,
  `Papers.arxiv_2002_03396.golombF3_mod0_block`, `Papers.arxiv_2002_03396.golombF3_mod1_block`,
  `Papers.arxiv_2002_03396.golombF3_mod2_block`, `Papers.arxiv_2002_03396.golombG3_mod0_block`,
  `Papers.arxiv_2002_03396.golombG3_mod1_block`, `Papers.arxiv_2002_03396.golombG3_mod2_block`,
  `Papers.arxiv_2002_03396.prop_fg12`, `Papers.arxiv_2002_03396.golombF3_prev_bounds`,
  `Papers.arxiv_2002_03396.golombF3_bounds`, `Papers.arxiv_2002_03396.golombG3_prev_bounds`,
  `Papers.arxiv_2002_03396.hasGolombAsymptoticGrowth_fg12`: slow solution $(f, g)$ to the
  $(0, 1, 0, 2)$ Golomb-like system with mod-$3$-stratified multiplicities and asymptotic growth
  $\sqrt{3n}$.

## Source correspondence

- `AANFOOAZA_Vpaper.tex`, Section 3.1.1:
  - Proposition 1 (, lines 537–608): `golombF1`, `golombG1`, `golombF1_block`,
    `golombG1_block`, `prop_fg1`, `hasGolombAsymptoticGrowth_fg1`.
  - Proposition 2 (, lines 610–628): `golombF2`, `golombG2`,
    `golombF2_odd_block`, `golombF2_even_block`, `golombG2_odd_block`, `golombG2_even_block`,
    `prop_fg2`, `hasGolombAsymptoticGrowth_fg2`.
  - Proposition 3 (, lines 629–647): `golombF3`, `golombG3`,
    `golombF3_mod0_block`, `golombF3_mod1_block`, `golombF3_mod2_block`, `golombG3_mod0_block`,
    `golombG3_mod1_block`, `golombG3_mod2_block`, `prop_fg12`, `hasGolombAsymptoticGrowth_fg12`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_03396

/-! ### Private infrastructure for step rules, slow sequences, multiplicities, and asymptotics -/

private lemma stepF0 {df dg : ℤ} {fIc gIc : List ℤ} {n m q₁ : ℕ} {z₁ z₂ v : ℤ}
    (hlen : fIc.length < n) (hm1 : 1 ≤ m) (hq₁ : 1 ≤ q₁) (hm : m + q₁ = n) (hz₁ : z₁ = (q₁ : ℤ))
    (hg₁ : golombIntG 0 df 0 dg fIc gIc (n - 1) = some z₁)
    (hg₂ : golombIntG 0 df 0 dg fIc gIc m = some z₂) (hv : v = z₂ + df) :
    golombIntF 0 df 0 dg fIc gIc n = some v := by
  have hto : ((n : ℤ) - z₁ - 0).toNat = m := by omega
  rw [hv, ← golombIntF_eq_some_of_step hlen (by omega) hg₁ (by omega) (by omega) (hto ▸ hg₂)]

private lemma stepG0 {df dg : ℤ} {fIc gIc : List ℤ} {n m q₁ : ℕ} {z₁ z₂ v : ℤ}
    (hlen : gIc.length < n) (hm1 : 1 ≤ m) (hm : m + q₁ = n) (hz₁ : z₁ = (q₁ : ℤ))
    (hf₁ : golombIntF 0 df 0 dg fIc gIc n = some z₁)
    (hf₂ : golombIntF 0 df 0 dg fIc gIc m = some z₂) (hv : v = z₂ + dg) :
    golombIntG 0 df 0 dg fIc gIc n = some v := by
  have hto : ((n : ℤ) - z₁ - 0).toNat = m := by omega
  rw [hv, ← golombIntG_eq_some_of_step hlen hf₁ (by omega) (by omega) (hto ▸ hf₂)]

private lemma isSlowSeq_of_step {seq : ℕ → Option ℤ}
    (hstep : ∀ n : ℕ, 1 ≤ n → ∃ a b : ℤ, seq n = some a ∧ seq (n + 1) = some b ∧
      (b = a ∨ b = a + 1))
    (hunb : ∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ ∃ v : ℤ, seq n = some v ∧ M ≤ v) :
    IsSlowSeq seq := by
  rw [isSlowSeq_iff, isInfiniteSeq_iff]
  refine ⟨fun n hn => ?_, ?_, hunb⟩
  · obtain ⟨a, _, ha, _⟩ := hstep n hn; exact ⟨a, ha⟩
  · intro n hn a b ha hb
    obtain ⟨a', b', ha', hb', hab⟩ := hstep n hn
    rw [ha, Option.some.injEq] at ha'; rw [hb, Option.some.injEq] at hb'
    subst ha'; subst hb'; exact hab

private lemma eq_some_shift_one {seq : ℕ → Option ℤ} {a r : ℕ} {v : ℤ}
    (h : seq (a + (r + 1)) = some v) : seq (a + r + 1) = some v := by
  rwa [Nat.add_assoc a r 1]

private lemma slowSeq_levelSet_eq_Ico {seq : ℕ → Option ℤ} (hslow : IsSlowSeq seq)
    (a L : ℕ) (v : ℤ) (ha : 1 ≤ a) (hmem : ∀ r : ℕ, r < L → seq (a + r) = some v)
    (hprev : a = 1 ∨ ∃ vp : ℤ, seq (a - 1) = some vp ∧ vp < v)
    (hnext : ∃ vn : ℤ, seq (a + L) = some vn ∧ v < vn) :
    {n : ℕ | 1 ≤ n ∧ seq n = some v} = Set.Ico a (a + L) := by
  ext n; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  refine ⟨fun ⟨hn1, hnv⟩ => ⟨?_, ?_⟩, fun ⟨han, hnL⟩ => ⟨by omega, ?_⟩⟩
  · by_contra hlt; rcases hprev with rfl | ⟨vp, hvp, hvplt⟩
    · omega
    · have := hslow.monotone hn1 (by omega) hnv hvp; omega
  · by_contra hge; obtain ⟨vn, hvn, hvnlt⟩ := hnext
    have := hslow.monotone (by omega) (by omega) hvn hnv; omega
  · have heq : a + (n - a) = n := by omega
    rw [← heq]; exact hmem (n - a) (by omega)

private lemma slowSeq_finite_ncard {seq : ℕ → Option ℤ} (hslow : IsSlowSeq seq)
    (a L : ℕ) (v : ℤ) (ha : 1 ≤ a) (hmem : ∀ r : ℕ, r < L → seq (a + r) = some v)
    (hprev : a = 1 ∨ ∃ vp : ℤ, seq (a - 1) = some vp ∧ vp < v)
    (hnext : ∃ vn : ℤ, seq (a + L) = some vn ∧ v < vn) :
    {n : ℕ | 1 ≤ n ∧ seq n = some v}.Finite ∧
      {n : ℕ | 1 ≤ n ∧ seq n = some v}.ncard = L := by
  rw [slowSeq_levelSet_eq_Ico hslow a L v ha hmem hprev hnext, ← Finset.coe_Ico]
  exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset, Nat.card_Ico]; omega⟩

private lemma slowSeq_ncard_one {seq : ℕ → Option ℤ} (hslow : IsSlowSeq seq)
    {a : ℕ} {vp v vn : ℤ} (ha : 2 ≤ a)
    (hp : seq (a - 1) = some vp) (hv : seq a = some v) (hn : seq (a + 1) = some vn)
    (hpv : vp < v) (hvn : v < vn) :
    {n : ℕ | 1 ≤ n ∧ seq n = some v}.Finite ∧ {n : ℕ | 1 ≤ n ∧ seq n = some v}.ncard = 1 :=
  slowSeq_finite_ncard hslow a 1 v (by omega)
    (fun r hr => by obtain rfl : r = 0 := (by omega); simpa using hv)
    (Or.inr ⟨vp, hp, hpv⟩) ⟨vn, hn, hvn⟩

private lemma slowSeq_ncard_two {seq : ℕ → Option ℤ} (hslow : IsSlowSeq seq)
    {a : ℕ} {v vn : ℤ} (ha : 1 ≤ a) (h0 : seq a = some v) (h1 : seq (a + 1) = some v)
    (hprev : a = 1 ∨ ∃ vp : ℤ, seq (a - 1) = some vp ∧ vp < v)
    (hn : seq (a + 2) = some vn) (hvn : v < vn) :
    {n : ℕ | 1 ≤ n ∧ seq n = some v}.Finite ∧ {n : ℕ | 1 ≤ n ∧ seq n = some v}.ncard = 2 :=
  slowSeq_finite_ncard hslow a 2 v ha
    (fun r hr => by
      rcases eq_or_ne r 0 with rfl | _
      · simpa using h0
      · obtain rfl : r = 1 := (by omega); exact h1)
    hprev ⟨vn, hn, hvn⟩

private lemma slowSeq_level_zero_singleton {seq : ℕ → Option ℤ} (hslow : IsSlowSeq seq)
    (h1 : seq 1 = some 0) (h2 : seq 2 = some 1) :
    {n : ℕ | 1 ≤ n ∧ seq n = some 0} = {1} := by
  have hIco := slowSeq_levelSet_eq_Ico hslow 1 1 0 le_rfl
    (fun r hr => by obtain rfl : r = 0 := (by omega); simpa using h1)
    (Or.inl rfl) ⟨1, h2, by omega⟩
  rw [hIco]; ext n; simp; omega

private lemma slowSeq_level_zero_empty {seq : ℕ → Option ℤ} (hslow : IsSlowSeq seq)
    (h1 : seq 1 = some 1) : {n : ℕ | 1 ≤ n ∧ seq n = some 0} = ∅ := by
  simpa using slowSeq_levelSet_eq_Ico hslow 1 0 0 le_rfl
    (fun _ hr => by omega) (Or.inl rfl) ⟨1, h1, by omega⟩

private lemma hasGolombAsymptoticGrowth_of_quad_bounds {df dg : ℤ} (hdfg : 0 < df + dg)
    {seq : ℕ → Option ℤ} (hslow : IsSlowSeq seq) (N₀ : ℕ) (C₁ C₂ : ℤ)
    (hbnd : ∀ n : ℕ, N₀ ≤ n → ∃ v : ℤ, seq n = some v ∧ 0 ≤ v + C₂ ∧
      (df + dg) * (n : ℤ) ≤ (v + C₂) ^ 2 ∧ (v - C₁) ^ 2 ≤ (df + dg) * (n : ℤ)) :
    HasGolombAsymptoticGrowth df dg seq := by
  rw [hasGolombAsymptoticGrowth_iff]
  let u : ℕ → ℤ := fun n => (seq n).getD 0
  have hu : ∀ n : ℕ, 1 ≤ n → seq n = some (u n) := fun n hn => by
    obtain ⟨v, hv⟩ := (isInfiniteSeq_iff seq).1 ((isSlowSeq_iff seq).1 hslow).1 n hn
    simp [u, hv]
  refine ⟨hdfg, u, hu, ?_⟩
  have hApos : (0 : ℝ) < ((df + dg : ℤ) : ℝ) := Int.cast_pos.2 hdfg
  let S : ℕ → ℝ := fun n => Real.sqrt (((df + dg : ℤ) : ℝ) * (n : ℝ))
  have hS_atTop : Filter.Tendsto S Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop hApos tendsto_natCast_atTop_atTop)
  have hdiv_zero : ∀ c : ℝ, Filter.Tendsto (fun n : ℕ => c / S n) Filter.atTop (nhds 0) :=
    fun c => by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (Filter.Tendsto.inv_tendsto_atTop hS_atTop)
  have hlo_lim : Filter.Tendsto (fun n : ℕ => 1 - (C₂ : ℝ) / S n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hdiv_zero (C₂ : ℝ))
  have hhi_lim : Filter.Tendsto (fun n : ℕ => 1 + (C₁ : ℝ) / S n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hdiv_zero (C₁ : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (Filter.eventually_atTop.2 ⟨max N₀ 1, fun n hn => ?_⟩)
    (Filter.eventually_atTop.2 ⟨max N₀ 1, fun n hn => ?_⟩)
  · obtain ⟨v, hv, h0, hsq, _⟩ := hbnd n (le_trans (le_max_left _ _) hn)
    have huv : u n = v := by simp [u, hv]
    rw [huv]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (le_trans (le_max_right _ _) hn)
    have hSpos : 0 < S n := Real.sqrt_pos.2 (mul_pos hApos (by linarith))
    have h0R : (0 : ℝ) ≤ (v : ℝ) + (C₂ : ℝ) := by
      simpa only [Int.cast_zero, Int.cast_add] using Int.cast_le (R := ℝ).2 h0
    have hsqR : ((df + dg : ℤ) : ℝ) * (n : ℝ) ≤ ((v : ℝ) + (C₂ : ℝ)) ^ 2 := by
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_add] using
        Int.cast_le (R := ℝ).2 hsq
    have hSle : S n ≤ (v : ℝ) + (C₂ : ℝ) := by
      have := Real.sqrt_le_sqrt hsqR; rwa [Real.sqrt_sq h0R] at this
    rw [one_sub_div hSpos.ne', div_le_div_iff_of_pos_right hSpos]; linarith
  · obtain ⟨v, hv, _, _, hsq⟩ := hbnd n (le_trans (le_max_left _ _) hn)
    have huv : u n = v := by simp [u, hv]
    rw [huv]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (le_trans (le_max_right _ _) hn)
    have hSpos : 0 < S n := Real.sqrt_pos.2 (mul_pos hApos (by linarith))
    have hsqR : ((v : ℝ) - (C₁ : ℝ)) ^ 2 ≤ ((df + dg : ℤ) : ℝ) * (n : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_sub] using
        Int.cast_le (R := ℝ).2 hsq
    have habs : |(v : ℝ) - (C₁ : ℝ)| ≤ S n := by
      have := Real.sqrt_le_sqrt hsqR; rwa [Real.sqrt_sq_eq_abs] at this
    have hule : (v : ℝ) ≤ S n + (C₁ : ℝ) := by linarith [le_abs_self ((v : ℝ) - (C₁ : ℝ))]
    rw [one_add_div hSpos.ne', div_le_div_iff_of_pos_right hSpos]; linarith

private lemma sq_ge_self (i : ℕ) : i ≤ i ^ 2 := by
  cases i with | zero => omega | succ _ => nlinarith
private lemma sq_ge_two_mul {i : ℕ} (hi : 2 ≤ i) : 2 * i ≤ i ^ 2 := by nlinarith
private lemma three_sq_ge_two (k : ℕ) : 2 * k ≤ 3 * k ^ 2 := by have := sq_ge_self k; nlinarith
private lemma kp1_sq (k : ℕ) : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
private lemma k_sq_pred {k : ℕ} (hk : 1 ≤ k) : k ^ 2 = (k - 1) ^ 2 + 2 * (k - 1) + 1 := by
  have h1 : k - 1 + 1 = k := by omega
  calc k ^ 2 = (k - 1 + 1) ^ 2 := by rw [h1]
    _ = (k - 1) ^ 2 + 2 * (k - 1) + 1 := by ring

/-! ### First Golomb-like system: $(c_f, d_f, c_g, d_g) = (0, 0, 0, 1)$ -/

/-- First component sequence $f(n)$ of the $(0, 0, 0, 1)$ Golomb-like system from $f(1) = 0$. -/
def golombF1 : ℕ → Option ℤ := golombIntF 0 0 0 1 [0] []
/-- Second component sequence $g(n)$ of the $(0, 0, 0, 1)$ Golomb-like system from $f(1) = 0$. -/
def golombG1 : ℕ → Option ℤ := golombIntG 0 0 0 1 [0] []
/-- Unfolding identity for `golombF1`. -/
theorem golombF1_def : golombF1 = golombIntF 0 0 0 1 [0] [] := by rfl
/-- Pointwise unfolding identity for `golombF1`. -/
theorem golombF1_apply (n : ℕ) : golombF1 n = golombIntF 0 0 0 1 [0] [] n := by rfl
/-- Unfolding identity for `golombG1`. -/
theorem golombG1_def : golombG1 = golombIntG 0 0 0 1 [0] [] := by rfl
/-- Pointwise unfolding identity for `golombG1`. -/
theorem golombG1_apply (n : ℕ) : golombG1 n = golombIntG 0 0 0 1 [0] [] n := by rfl
/-- `golombF1` evaluates to `none` at index `0`. -/
@[simp] theorem golombF1_zero : golombF1 0 = none := by rw [golombF1_apply, golombIntF_zero]
/-- `golombG1` evaluates to `none` at index `0`. -/
@[simp] theorem golombG1_zero : golombG1 0 = none := by rw [golombG1_apply, golombIntG_zero]

private lemma golombFG1_blocks_aux :
    ∀ n : ℕ,
      (∀ i r : ℕ, r < 2 * i + 1 → n = i ^ 2 + 1 + r → golombF1 n = some (i : ℤ)) ∧
      (∀ i r : ℕ, 1 ≤ i → r < 2 * i → n = i ^ 2 - i + 1 + r → golombG1 n = some (i : ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hF : ∀ i r : ℕ, r < 2 * i + 1 → n = i ^ 2 + 1 + r → golombF1 n = some (i : ℤ) := by
      intro i r hr hn
      rcases eq_or_ne i 0 with rfl | hi0
      · obtain rfl : r = 0 := by omega
        subst hn; rw [golombF1_apply, golombIntF_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
      · have hi1 : 1 ≤ i := by omega
        have hi_sq := sq_ge_self i
        rw [golombF1_apply]
        by_cases hri : r ≤ i
        · exact stepF0 (q₁ := i) (by simp; omega) (by omega) hi1 (by omega) rfl
            ((ih (n - 1) (by omega)).2 i (r + (i - 1)) hi1 (by omega) (by omega))
            ((ih (i ^ 2 - i + 1 + r) (by omega)).2 i r hi1 (by omega) rfl) (by omega)
        · have hip1_sq := sq_ge_self (i + 1); have hsq := kp1_sq i
          exact stepF0 (q₁ := i + 1) (by simp; omega) (by omega) (by omega) (by omega) rfl
            ((ih (n - 1) (by omega)).2 (i + 1) (r - (i + 1)) (by omega) (by omega) (by omega))
            ((ih (i ^ 2 - i + 1 + (r - 1)) (by omega)).2 i (r - 1) hi1 (by omega) rfl) (by omega)
    refine ⟨hF, fun i r hi hr hn => ?_⟩
    have hi_sq := sq_ge_self i; have hj_sq := k_sq_pred hi
    rw [golombG1_apply]
    by_cases hri : r < i
    · have hf₁ := hF (i - 1) (r + (i - 1)) (by omega) (by omega)
      let m := (i - 1) ^ 2 + 1 + r
      have hf₂ : golombF1 m = some ((i - 1 : ℕ) : ℤ) := by
        by_cases hmn : m = n
        · rw [hmn]; exact hf₁
        · exact (ih m (by dsimp [m]; omega)).1 (i - 1) r (by omega) rfl
      exact stepG0 (q₁ := i - 1) (by simp; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)
        rfl hf₁ hf₂ (by omega)
    · exact stepG0 (q₁ := i) (by simp; omega) (by omega) (by omega) rfl
        (hF i (r - i) (by omega) (by omega))
        ((ih ((i - 1) ^ 2 + 1 + (r - 1)) (by omega)).1 (i - 1) (r - 1) (by omega) rfl) (by omega)

/-- Contiguous quadratic block decomposition for `golombF1`: for every `i : ℕ` and
`0 ≤ r < 2 * i + 1`, `golombF1 (i ^ 2 + 1 + r) = some i`. -/
theorem golombF1_block (i r : ℕ) (hr : r < 2 * i + 1) :
    golombF1 (i ^ 2 + 1 + r) = some (i : ℤ) :=
  (golombFG1_blocks_aux (i ^ 2 + 1 + r)).1 i r hr rfl

/-- Contiguous quadratic block decomposition for `golombG1`: for every `i ≥ 1` and
`0 ≤ r < 2 * i`, `golombG1 (i ^ 2 - i + 1 + r) = some i`. -/
theorem golombG1_block (i r : ℕ) (hi : 1 ≤ i) (hr : r < 2 * i) :
    golombG1 (i ^ 2 - i + 1 + r) = some (i : ℤ) :=
  (golombFG1_blocks_aux (i ^ 2 - i + 1 + r)).2 i r hi hr rfl

/-- Evaluation `golombF1 1 = some 0`. -/
theorem golombF1_one : golombF1 1 = some 0 := by simpa using golombF1_block 0 0 (by omega)
/-- Evaluation `golombF1 2 = some 1`. -/
theorem golombF1_two : golombF1 2 = some 1 := by simpa using golombF1_block 1 0 (by omega)
/-- Evaluation `golombG1 1 = some 1`. -/
theorem golombG1_one : golombG1 1 = some 1 := by
  simpa using golombG1_block 1 0 (by omega) (by omega)
/-- Evaluation `golombG1 2 = some 1`. -/
theorem golombG1_two : golombG1 2 = some 1 := by
  simpa using golombG1_block 1 1 (by omega) (by omega)

private lemma exists_f1_block (n : ℕ) (hn : 1 ≤ n) :
    ∃ i r : ℕ, r < 2 * i + 1 ∧ n = i ^ 2 + 1 + r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact ⟨0, 0, by omega, by omega⟩
  | succ d ih =>
    obtain ⟨i, r, hr, heq⟩ := ih (by omega)
    by_cases hr1 : r + 1 < 2 * i + 1
    · exact ⟨i, r + 1, hr1, by omega⟩
    · have := kp1_sq i; exact ⟨i + 1, 0, by omega, by omega⟩

private lemma exists_g1_block (n : ℕ) (hn : 1 ≤ n) :
    ∃ i r : ℕ, 1 ≤ i ∧ r < 2 * i ∧ n = i ^ 2 - i + 1 + r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact ⟨1, 0, by omega, by omega, by omega⟩
  | succ d ih =>
    obtain ⟨i, r, hi, hr, heq⟩ := ih (by omega)
    by_cases hr1 : r + 1 < 2 * i
    · exact ⟨i, r + 1, hi, hr1, by omega⟩
    · have := sq_ge_self i; have := sq_ge_self (i + 1); have := kp1_sq i
      exact ⟨i + 1, 0, by omega, by omega, by omega⟩

/-- `golombF1` is a slow sequence. -/
theorem isSlowSeq_golombF1 : IsSlowSeq golombF1 := by
  refine isSlowSeq_of_step ?_ fun M =>
    ⟨M.toNat ^ 2 + 1 + 0, by omega, (M.toNat : ℤ), golombF1_block M.toNat 0 (by omega), by omega⟩
  intro n hn; obtain ⟨i, r, hr, rfl⟩ := exists_f1_block n hn
  by_cases hr1 : r + 1 < 2 * i + 1
  · exact ⟨(i : ℤ), (i : ℤ), golombF1_block i r hr,
      eq_some_shift_one (golombF1_block i (r + 1) hr1), Or.inl rfl⟩
  · have := kp1_sq i; have hEq : i ^ 2 + 1 + r + 1 = (i + 1) ^ 2 + 1 + 0 := by omega
    exact ⟨(i : ℤ), ((i + 1 : ℕ) : ℤ), golombF1_block i r hr,
      by rw [hEq]; exact golombF1_block (i + 1) 0 (by omega), Or.inr (by omega)⟩

/-- `golombG1` is a slow sequence. -/
theorem isSlowSeq_golombG1 : IsSlowSeq golombG1 := by
  refine isSlowSeq_of_step ?_ fun M => by
    let i : ℕ := M.toNat + 1; have := sq_ge_self i
    exact ⟨i ^ 2 - i + 1 + 0, by omega, (i : ℤ), golombG1_block i 0 (by omega) (by omega), by omega⟩
  intro n hn; obtain ⟨i, r, hi, hr, rfl⟩ := exists_g1_block n hn
  by_cases hr1 : r + 1 < 2 * i
  · exact ⟨(i : ℤ), (i : ℤ), golombG1_block i r hi hr,
      eq_some_shift_one (golombG1_block i (r + 1) hi hr1), Or.inl rfl⟩
  · have := sq_ge_self i; have := sq_ge_self (i + 1); have := kp1_sq i
    have hEq : i ^ 2 - i + 1 + r + 1 = (i + 1) ^ 2 - (i + 1) + 1 + 0 := by omega
    exact ⟨(i : ℤ), ((i + 1 : ℕ) : ℤ), golombG1_block i r hi hr,
      by rw [hEq]; exact golombG1_block (i + 1) 0 (by omega) (by omega), Or.inr (by omega)⟩

/-- `(golombF1, golombG1)` is an infinite solution to the `(0, 0, 0, 1)` Golomb-like system. -/
theorem isGolombLikeSolution_fg1 : IsGolombLikeSolution 0 0 0 1 golombF1 golombG1 := by
  rw [isGolombLikeSolution_iff]
  exact ⟨by omega, (isSlowSeq_iff _).1 isSlowSeq_golombF1 |>.1,
    (isSlowSeq_iff _).1 isSlowSeq_golombG1 |>.1, [0], [], golombF1_def, golombG1_def⟩

/-- Exact multiplicity of every nonnegative integer `i` in `golombF1`: `2 * i + 1` occurrences. -/
theorem golombF1_multiplicity (i : ℕ) :
    {n : ℕ | 1 ≤ n ∧ golombF1 n = some (i : ℤ)}.Finite ∧
      {n : ℕ | 1 ≤ n ∧ golombF1 n = some (i : ℤ)}.ncard = 2 * i + 1 := by
  refine slowSeq_finite_ncard isSlowSeq_golombF1 (i ^ 2 + 1) (2 * i + 1) (i : ℤ) (by omega)
    (fun r hr => golombF1_block i r hr) ?_ ?_
  · cases i with
    | zero => exact Or.inl rfl
    | succ j =>
      have := kp1_sq j; have hEq : (j + 1) ^ 2 + 1 - 1 = j ^ 2 + 1 + 2 * j := by omega
      exact Or.inr ⟨(j : ℤ), by rw [hEq]; exact golombF1_block j (2 * j) (by omega), by omega⟩
  · have hEq : i ^ 2 + 1 + (2 * i + 1) = (i + 1) ^ 2 + 1 + 0 := by ring
    exact ⟨((i + 1 : ℕ) : ℤ), by rw [hEq]; exact golombF1_block (i + 1) 0 (by omega), by omega⟩

/-- Zero does not occur at any positive index of `golombG1`. -/
theorem golombG1_level_zero_empty : {n : ℕ | 1 ≤ n ∧ golombG1 n = some 0} = ∅ :=
  slowSeq_level_zero_empty isSlowSeq_golombG1 golombG1_one

/-- Exact multiplicity of every nonnegative integer `i` in `golombG1`: `2 * i` occurrences. -/
theorem golombG1_multiplicity (i : ℕ) :
    {n : ℕ | 1 ≤ n ∧ golombG1 n = some (i : ℤ)}.Finite ∧
      {n : ℕ | 1 ≤ n ∧ golombG1 n = some (i : ℤ)}.ncard = 2 * i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simpa using slowSeq_finite_ncard isSlowSeq_golombG1 1 0 0 le_rfl
      (fun _ hr => by omega) (Or.inl rfl) ⟨1, golombG1_one, by omega⟩
  · have hi1 : 1 ≤ i := by omega
    have := sq_ge_self i
    refine slowSeq_finite_ncard isSlowSeq_golombG1 (i ^ 2 - i + 1) (2 * i) (i : ℤ) (by omega)
      (fun r hr => golombG1_block i r hi1 hr) ?_ ?_
    · rcases eq_or_ne i 1 with rfl | hi2
      · exact Or.inl rfl
      · have := sq_ge_self (i - 1); have := k_sq_pred hi1
        have hEq : i ^ 2 - i + 1 - 1 = (i - 1) ^ 2 - (i - 1) + 1 + (2 * (i - 1) - 1) := by omega
        exact Or.inr ⟨((i - 1 : ℕ) : ℤ),
          by rw [hEq]; exact golombG1_block (i - 1) (2 * (i - 1) - 1) (by omega) (by omega),
          by omega⟩
    · have := sq_ge_self (i + 1); have := kp1_sq i
      have hEq : i ^ 2 - i + 1 + 2 * i = (i + 1) ^ 2 - (i + 1) + 1 + 0 := by omega
      exact ⟨((i + 1 : ℕ) : ℤ),
        by rw [hEq]; exact golombG1_block (i + 1) 0 (by omega) (by omega), by omega⟩

/-- Slow-solution and multiplicity theorem for the `(0, 0, 0, 1)` Golomb-like system with initial
condition `f(1) = 0`: both `golombF1` and `golombG1` are slow, `(golombF1, golombG1)` solves the
system, and every nonnegative integer `i` occurs `2 * i + 1` times in `golombF1` and `2 * i` times
in `golombG1` (with `0` absent from `golombG1`). -/
theorem prop_fg1 :
    IsSlowSeq golombF1 ∧
    IsSlowSeq golombG1 ∧
    IsGolombLikeSolution 0 0 0 1 golombF1 golombG1 ∧
    (∀ i : ℕ, {n : ℕ | 1 ≤ n ∧ golombF1 n = some (i : ℤ)}.Finite ∧
      {n : ℕ | 1 ≤ n ∧ golombF1 n = some (i : ℤ)}.ncard = 2 * i + 1) ∧
    (∀ i : ℕ, {n : ℕ | 1 ≤ n ∧ golombG1 n = some (i : ℤ)}.Finite ∧
      {n : ℕ | 1 ≤ n ∧ golombG1 n = some (i : ℤ)}.ncard = 2 * i) ∧
    {n : ℕ | 1 ≤ n ∧ golombG1 n = some 0} = ∅ :=
  ⟨isSlowSeq_golombF1, isSlowSeq_golombG1, isGolombLikeSolution_fg1,
    golombF1_multiplicity, golombG1_multiplicity, golombG1_level_zero_empty⟩

/-- Linear upper and nonnegativity bounds on `golombF1 n` for `n ≥ 2`. -/
theorem golombF1_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : ℤ, golombF1 n = some v ∧ 0 ≤ v ∧ v ≤ (n : ℤ) - 1 := by
  obtain ⟨i, r, hr, rfl⟩ := exists_f1_block n (by omega); have := sq_ge_self i
  exact ⟨(i : ℤ), golombF1_block i r hr, by omega, by omega⟩

/-- Linear upper and nonnegativity bounds on `golombF1 (n - 1)` for `n ≥ 3`. -/
theorem golombF1_prev_bounds {n : ℕ} (hn : 3 ≤ n) :
    ∃ v : ℤ, golombF1 (n - 1) = some v ∧ 0 ≤ v ∧ v ≤ (n : ℤ) - 2 := by
  obtain ⟨v, hv, h0, hle⟩ := golombF1_bounds (n := n - 1) (by omega)
  exact ⟨v, hv, h0, by omega⟩

/-- Linear upper and positivity bounds on `golombG1 n` for `n ≥ 2`. -/
theorem golombG1_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : ℤ, golombG1 n = some v ∧ 1 ≤ v ∧ v ≤ (n : ℤ) - 1 := by
  obtain ⟨i, r, hi, hr, rfl⟩ := exists_g1_block n (by omega)
  refine ⟨(i : ℤ), golombG1_block i r hi hr, by omega, ?_⟩
  rcases eq_or_ne i 1 with rfl | _
  · omega
  · have := sq_ge_two_mul (i := i) (by omega); omega

/-- Both components `(golombF1, golombG1)` grow asymptotically like $\sqrt{n}$. -/
theorem hasGolombAsymptoticGrowth_fg1 :
    HasGolombAsymptoticGrowth 0 1 golombF1 ∧ HasGolombAsymptoticGrowth 0 1 golombG1 := by
  constructor
  · refine hasGolombAsymptoticGrowth_of_quad_bounds (by omega) isSlowSeq_golombF1 1 0 1 ?_
    intro n hn; obtain ⟨i, r, hr, rfl⟩ := exists_f1_block n hn
    have hrZ : (r : ℤ) ≤ 2 * (i : ℤ) := by omega
    refine ⟨(i : ℤ), golombF1_block i r hr, by omega, ?_, ?_⟩ <;> push_cast <;> nlinarith
  · refine hasGolombAsymptoticGrowth_of_quad_bounds (by omega) isSlowSeq_golombG1 1 1 1 ?_
    intro n hn; obtain ⟨i, r, hi, hr, rfl⟩ := exists_g1_block n hn
    have hi_sq := sq_ge_self i
    have hcast : ((i ^ 2 - i + 1 + r : ℕ) : ℤ) = (i : ℤ) ^ 2 - (i : ℤ) + 1 + (r : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hi_sq]; push_cast; ring
    have hrZ : (r : ℤ) ≤ 2 * (i : ℤ) - 1 := by omega
    refine ⟨(i : ℤ), golombG1_block i r hi hr, by omega, ?_, ?_⟩ <;> rw [hcast] <;> nlinarith

/-! ### Second Golomb-like system: $(c_f, d_f, c_g, d_g) = (0, 0, 0, 2)$ -/

/-- First component sequence $f(n)$ of the $(0, 0, 0, 2)$ Golomb-like system with initial
conditions `[0, 1, 1]` and `[1, 1, 2]`. -/
def golombF2 : ℕ → Option ℤ := golombIntF 0 0 0 2 [0, 1, 1] [1, 1, 2]
/-- Second component sequence $g(n)$ of the $(0, 0, 0, 2)$ Golomb-like system with initial
conditions `[0, 1, 1]` and `[1, 1, 2]`. -/
def golombG2 : ℕ → Option ℤ := golombIntG 0 0 0 2 [0, 1, 1] [1, 1, 2]
/-- Unfolding identity for `golombF2`. -/
theorem golombF2_def : golombF2 = golombIntF 0 0 0 2 [0, 1, 1] [1, 1, 2] := by rfl
/-- Pointwise unfolding identity for `golombF2`. -/
theorem golombF2_apply (n : ℕ) :
    golombF2 n = golombIntF 0 0 0 2 [0, 1, 1] [1, 1, 2] n := by rfl
/-- Unfolding identity for `golombG2`. -/
theorem golombG2_def : golombG2 = golombIntG 0 0 0 2 [0, 1, 1] [1, 1, 2] := by rfl
/-- Pointwise unfolding identity for `golombG2`. -/
theorem golombG2_apply (n : ℕ) :
    golombG2 n = golombIntG 0 0 0 2 [0, 1, 1] [1, 1, 2] n := by rfl
/-- `golombF2` evaluates to `none` at index `0`. -/
@[simp] theorem golombF2_zero : golombF2 0 = none := by rw [golombF2_apply, golombIntF_zero]
/-- `golombG2` evaluates to `none` at index `0`. -/
@[simp] theorem golombG2_zero : golombG2 0 = none := by rw [golombG2_apply, golombIntG_zero]

/-- Evaluation `golombF2 1 = some 0`. -/
theorem golombF2_one : golombF2 1 = some 0 := by
  rw [golombF2_apply, golombIntF_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombF2 2 = some 1`. -/
theorem golombF2_two : golombF2 2 = some 1 := by
  rw [golombF2_apply, golombIntF_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombF2 3 = some 1`. -/
theorem golombF2_three : golombF2 3 = some 1 := by
  rw [golombF2_apply, golombIntF_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombG2 1 = some 1`. -/
theorem golombG2_one : golombG2 1 = some 1 := by
  rw [golombG2_apply, golombIntG_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombG2 2 = some 1`. -/
theorem golombG2_two : golombG2 2 = some 1 := by
  rw [golombG2_apply, golombIntG_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombG2 3 = some 2`. -/
theorem golombG2_three : golombG2 3 = some 2 := by
  rw [golombG2_apply, golombIntG_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl

private lemma golombFG2_blocks_aux :
    ∀ n : ℕ,
      ((∀ k r : ℕ, r < 4 * k + 3 → n = 2 * k ^ 2 + 2 * k + 3 + r →
          golombF2 n = some (2 * (k : ℤ) + 1)) ∧
        (∀ k : ℕ, n = 2 * k ^ 2 + 6 * k + 6 → golombF2 n = some (2 * (k : ℤ) + 2))) ∧
      ((∀ k r : ℕ, r < 4 * k + 1 → n = 2 * k ^ 2 + 2 + r →
          golombG2 n = some (2 * (k : ℤ) + 1)) ∧
        (∀ k : ℕ, n = 2 * k ^ 2 + 4 * k + 3 → golombG2 n = some (2 * (k : ℤ) + 2))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hF_odd : ∀ k r : ℕ, r < 4 * k + 3 → n = 2 * k ^ 2 + 2 * k + 3 + r →
        golombF2 n = some (2 * (k : ℤ) + 1) := by
      intro k r hr hn
      by_cases hn3 : n ≤ 3
      · obtain rfl : k = 0 := by nlinarith
        obtain rfl : r = 0 := by omega
        subst hn; simpa using golombF2_three
      · rw [golombF2_apply]
        by_cases hr1 : r ≤ 2 * k
        · exact stepF0 (q₁ := 2 * k + 1) (by simp; omega) (by omega) (by omega) (by omega)
            (by omega) ((ih (n - 1) (by omega)).2.1 k (2 * k + r) (by omega) (by omega))
            ((ih (2 * k ^ 2 + 2 + r) (by omega)).2.1 k r (by omega) rfl) (by omega)
        · by_cases hr2 : r = 2 * k + 1
          · exact stepF0 (q₁ := 2 * k + 2) (by simp; omega) (by omega) (by omega) (by omega)
              (by omega) ((ih (n - 1) (by omega)).2.2 k (by omega))
              ((ih (2 * k ^ 2 + 2 + 2 * k) (by omega)).2.1 k (2 * k) (by omega) rfl) (by omega)
          · have := kp1_sq k
            exact stepF0 (q₁ := 2 * k + 3) (by simp; omega) (by omega) (by omega) (by omega)
              (by omega)
              ((ih (n - 1) (by omega)).2.1 (k + 1) (r - (2 * k + 2)) (by omega) (by omega))
              ((ih (2 * k ^ 2 + 2 + (r - 2)) (by omega)).2.1 k (r - 2) (by omega) rfl) (by omega)
    have hF_even : ∀ k : ℕ, n = 2 * k ^ 2 + 6 * k + 6 →
        golombF2 n = some (2 * (k : ℤ) + 2) := by
      intro k hn; rw [golombF2_apply]; have := kp1_sq k
      exact stepF0 (q₁ := 2 * k + 3) (by simp; omega) (by omega) (by omega) (by omega) (by omega)
        ((ih (n - 1) (by omega)).2.1 (k + 1) (2 * k + 1) (by omega) (by omega))
        ((ih (2 * k ^ 2 + 4 * k + 3) (by omega)).2.2 k rfl) (by omega)
    refine ⟨⟨hF_odd, hF_even⟩, ?_, ?_⟩
    · intro k r hr hn
      rcases eq_or_ne k 0 with rfl | hk0
      · obtain rfl : r = 0 := by omega
        subst hn; simpa using golombG2_two
      · have hk1 : 1 ≤ k := by omega
        let j := k - 1; have : k ^ 2 = j ^ 2 + 2 * j + 1 := k_sq_pred hk1
        rw [golombG2_apply]
        by_cases hr1 : r ≤ 2 * j + 1
        · exact stepG0 (q₁ := 2 * j + 1) (by simp; omega) (by omega) (by omega) (by omega)
            (hF_odd j (2 * j + 1 + r) (by omega) (by omega))
            ((ih (2 * j ^ 2 + 2 * j + 3 + r) (by omega)).1.1 j r (by omega) rfl) (by omega)
        · by_cases hr2 : r = 2 * j + 2
          · exact stepG0 (q₁ := 2 * j + 2) (by simp; omega) (by omega) (by omega) (by omega)
              (hF_even j (by omega))
              ((ih (2 * j ^ 2 + 2 * j + 3 + (2 * j + 1)) (by omega)).1.1 j (2 * j + 1)
                (by omega) rfl) (by omega)
          · exact stepG0 (q₁ := 2 * k + 1) (by simp; omega) (by omega) (by omega) (by omega)
              (hF_odd k (r - (2 * j + 3)) (by omega) (by omega))
              ((ih (2 * j ^ 2 + 2 * j + 3 + (r - 2)) (by omega)).1.1 j (r - 2) (by omega) rfl)
              (by omega)
    · intro k hn
      rcases eq_or_ne k 0 with rfl | hk0
      · subst hn; simpa using golombG2_three
      · have hk1 : 1 ≤ k := by omega
        have := k_sq_pred hk1; rw [golombG2_apply]
        exact stepG0 (q₁ := 2 * k + 1) (by simp; omega) (by omega) (by omega) (by omega)
          (hF_odd k (2 * k) (by omega) (by omega))
          ((ih (2 * (k - 1) ^ 2 + 6 * (k - 1) + 6) (by omega)).1.2 (k - 1) rfl) (by omega)

/-- Odd-value quadratic block formula for `golombF2`: for all `k : ℕ` and `0 ≤ r < 4 * k + 3`,
`golombF2 (2 * k ^ 2 + 2 * k + 3 + r) = some (2 * k + 1)`. -/
theorem golombF2_odd_block (k r : ℕ) (hr : r < 4 * k + 3) :
    golombF2 (2 * k ^ 2 + 2 * k + 3 + r) = some (2 * (k : ℤ) + 1) :=
  (golombFG2_blocks_aux (2 * k ^ 2 + 2 * k + 3 + r)).1.1 k r hr rfl

/-- Even-value quadratic singleton formula for `golombF2`: for all `k : ℕ`,
`golombF2 (2 * k ^ 2 + 6 * k + 6) = some (2 * k + 2)`. -/
theorem golombF2_even_block (k : ℕ) :
    golombF2 (2 * k ^ 2 + 6 * k + 6) = some (2 * (k : ℤ) + 2) :=
  (golombFG2_blocks_aux (2 * k ^ 2 + 6 * k + 6)).1.2 k rfl

/-- Odd-value quadratic block formula for `golombG2`: for all `k : ℕ` and `0 ≤ r < 4 * k + 1`,
`golombG2 (2 * k ^ 2 + 2 + r) = some (2 * k + 1)`. -/
theorem golombG2_odd_block (k r : ℕ) (hr : r < 4 * k + 1) :
    golombG2 (2 * k ^ 2 + 2 + r) = some (2 * (k : ℤ) + 1) :=
  (golombFG2_blocks_aux (2 * k ^ 2 + 2 + r)).2.1 k r hr rfl

/-- Even-value quadratic singleton formula for `golombG2`: for all `k : ℕ`,
`golombG2 (2 * k ^ 2 + 4 * k + 3) = some (2 * k + 2)`. -/
theorem golombG2_even_block (k : ℕ) :
    golombG2 (2 * k ^ 2 + 4 * k + 3) = some (2 * (k : ℤ) + 2) :=
  (golombFG2_blocks_aux (2 * k ^ 2 + 4 * k + 3)).2.2 k rfl

/-- Evaluation `golombF2 4 = some 1`. -/
theorem golombF2_four : golombF2 4 = some 1 := by simpa using golombF2_odd_block 0 1 (by omega)
/-- Evaluation `golombF2 5 = some 1`. -/
theorem golombF2_five : golombF2 5 = some 1 := by simpa using golombF2_odd_block 0 2 (by omega)
/-- Evaluation `golombF2 6 = some 2`. -/
theorem golombF2_six : golombF2 6 = some 2 := by simpa using golombF2_even_block 0
/-- Evaluation `golombG2 4 = some 3`. -/
theorem golombG2_four : golombG2 4 = some 3 := by simpa using golombG2_odd_block 1 0 (by omega)

private lemma exists_f2_block (n : ℕ) (hn : 3 ≤ n) :
    ∃ k : ℕ, (∃ r : ℕ, r < 4 * k + 3 ∧ n = 2 * k ^ 2 + 2 * k + 3 + r) ∨
      n = 2 * k ^ 2 + 6 * k + 6 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact ⟨0, Or.inl ⟨0, by omega, by omega⟩⟩
  | succ d ih =>
    obtain ⟨k, ⟨r, hr, heq⟩ | heq⟩ := ih (by omega)
    · by_cases hr1 : r + 1 < 4 * k + 3
      · exact ⟨k, Or.inl ⟨r + 1, hr1, by omega⟩⟩
      · exact ⟨k, Or.inr (by omega)⟩
    · have := kp1_sq k; exact ⟨k + 1, Or.inl ⟨0, by omega, by omega⟩⟩

private lemma exists_g2_block (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, (∃ r : ℕ, r < 4 * k + 1 ∧ n = 2 * k ^ 2 + 2 + r) ∨
      n = 2 * k ^ 2 + 4 * k + 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact ⟨0, Or.inl ⟨0, by omega, by omega⟩⟩
  | succ d ih =>
    obtain ⟨k, ⟨r, hr, heq⟩ | heq⟩ := ih (by omega)
    · by_cases hr1 : r + 1 < 4 * k + 1
      · exact ⟨k, Or.inl ⟨r + 1, hr1, by omega⟩⟩
      · exact ⟨k, Or.inr (by omega)⟩
    · have := kp1_sq k; exact ⟨k + 1, Or.inl ⟨0, by omega, by omega⟩⟩

/-- `golombF2` is a slow sequence. -/
theorem isSlowSeq_golombF2 : IsSlowSeq golombF2 := by
  refine isSlowSeq_of_step ?_ fun M =>
    ⟨2 * M.toNat ^ 2 + 6 * M.toNat + 6, by omega, 2 * (M.toNat : ℤ) + 2,
      golombF2_even_block M.toNat, by omega⟩
  intro n hn; by_cases hn3 : 3 ≤ n
  · obtain ⟨k, ⟨r, hr, rfl⟩ | rfl⟩ := exists_f2_block n hn3
    · by_cases hr1 : r + 1 < 4 * k + 3
      · exact ⟨2 * (k : ℤ) + 1, 2 * (k : ℤ) + 1, golombF2_odd_block k r hr,
          eq_some_shift_one (golombF2_odd_block k (r + 1) hr1), Or.inl rfl⟩
      · have hEq : 2 * k ^ 2 + 2 * k + 3 + r + 1 = 2 * k ^ 2 + 6 * k + 6 := by omega
        exact ⟨2 * (k : ℤ) + 1, 2 * (k : ℤ) + 2, golombF2_odd_block k r hr,
          by rw [hEq]; exact golombF2_even_block k, Or.inr (by omega)⟩
    · have hEq : 2 * k ^ 2 + 6 * k + 6 + 1 = 2 * (k + 1) ^ 2 + 2 * (k + 1) + 3 + 0 := by ring
      exact ⟨2 * (k : ℤ) + 2, 2 * ((k + 1 : ℕ) : ℤ) + 1, golombF2_even_block k,
        by rw [hEq]; exact golombF2_odd_block (k + 1) 0 (by omega), Or.inr (by omega)⟩
  · interval_cases n
    · exact ⟨0, 1, golombF2_one, golombF2_two, Or.inr rfl⟩
    · exact ⟨1, 1, golombF2_two, golombF2_three, Or.inl rfl⟩

/-- `golombG2` is a slow sequence. -/
theorem isSlowSeq_golombG2 : IsSlowSeq golombG2 := by
  refine isSlowSeq_of_step ?_ fun M =>
    ⟨2 * M.toNat ^ 2 + 4 * M.toNat + 3, by omega, 2 * (M.toNat : ℤ) + 2,
      golombG2_even_block M.toNat, by omega⟩
  intro n hn; by_cases hn2 : 2 ≤ n
  · obtain ⟨k, ⟨r, hr, rfl⟩ | rfl⟩ := exists_g2_block n hn2
    · by_cases hr1 : r + 1 < 4 * k + 1
      · exact ⟨2 * (k : ℤ) + 1, 2 * (k : ℤ) + 1, golombG2_odd_block k r hr,
          eq_some_shift_one (golombG2_odd_block k (r + 1) hr1), Or.inl rfl⟩
      · have hEq : 2 * k ^ 2 + 2 + r + 1 = 2 * k ^ 2 + 4 * k + 3 := by omega
        exact ⟨2 * (k : ℤ) + 1, 2 * (k : ℤ) + 2, golombG2_odd_block k r hr,
          by rw [hEq]; exact golombG2_even_block k, Or.inr (by omega)⟩
    · have hEq : 2 * k ^ 2 + 4 * k + 3 + 1 = 2 * (k + 1) ^ 2 + 2 + 0 := by ring
      exact ⟨2 * (k : ℤ) + 2, 2 * ((k + 1 : ℕ) : ℤ) + 1, golombG2_even_block k,
        by rw [hEq]; exact golombG2_odd_block (k + 1) 0 (by omega), Or.inr (by omega)⟩
  · obtain rfl : n = 1 := by omega
    exact ⟨1, 1, golombG2_one, golombG2_two, Or.inl rfl⟩

/-- `(golombF2, golombG2)` is an infinite solution to the `(0, 0, 0, 2)` Golomb-like system. -/
theorem isGolombLikeSolution_fg2 : IsGolombLikeSolution 0 0 0 2 golombF2 golombG2 := by
  rw [isGolombLikeSolution_iff]
  exact ⟨by omega, (isSlowSeq_iff _).1 isSlowSeq_golombF2 |>.1,
    (isSlowSeq_iff _).1 isSlowSeq_golombG2 |>.1,
    [0, 1, 1], [1, 1, 2], golombF2_def, golombG2_def⟩

/-- Slow-solution and multiplicity theorem for the `(0, 0, 0, 2)` Golomb-like system:
both `golombF2` and `golombG2` are slow, `(golombF2, golombG2)` solves the system, each odd
`i ≥ 3` appears `2 * i + 1` times in `golombF2` and `2 * i - 1` times in `golombG2`, each even
`i ≥ 2` appears once in each sequence, `0` appears only at `golombF2 1`, and `1` appears `4` times
in `golombF2` and `2` times in `golombG2`. -/
theorem prop_fg2 :
    IsSlowSeq golombF2 ∧
    IsSlowSeq golombG2 ∧
    IsGolombLikeSolution 0 0 0 2 golombF2 golombG2 ∧
    (∀ i : ℤ, 3 ≤ i → i % 2 = 1 →
      ({n : ℕ | 1 ≤ n ∧ golombF2 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombF2 n = some i}.ncard = (2 * i + 1).toNat) ∧
      ({n : ℕ | 1 ≤ n ∧ golombG2 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombG2 n = some i}.ncard = (2 * i - 1).toNat)) ∧
    (∀ i : ℤ, 2 ≤ i → i % 2 = 0 →
      ({n : ℕ | 1 ≤ n ∧ golombF2 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombF2 n = some i}.ncard = 1) ∧
      ({n : ℕ | 1 ≤ n ∧ golombG2 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombG2 n = some i}.ncard = 1)) ∧
    ({n : ℕ | 1 ≤ n ∧ golombF2 n = some 0} = {1} ∧
      {n : ℕ | 1 ≤ n ∧ golombG2 n = some 0} = ∅) ∧
    (({n : ℕ | 1 ≤ n ∧ golombF2 n = some 1}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombF2 n = some 1}.ncard = 4) ∧
      ({n : ℕ | 1 ≤ n ∧ golombG2 n = some 1}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombG2 n = some 1}.ncard = 2)) := by
  refine ⟨isSlowSeq_golombF2, isSlowSeq_golombG2, isGolombLikeSolution_fg2, ?_, ?_, ?_, ?_⟩
  · intro i hi hodd
    obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ i = 2 * (k : ℤ) + 1 :=
      ⟨((i - 1) / 2).toNat, by omega, by omega⟩
    have := k_sq_pred hk1
    constructor
    · have hL : (2 * (2 * (k : ℤ) + 1) + 1).toNat = 4 * k + 3 := by omega
      rw [hL]
      refine slowSeq_finite_ncard isSlowSeq_golombF2 (2 * k ^ 2 + 2 * k + 3)
        (4 * k + 3) (2 * (k : ℤ) + 1) (by omega) (fun r hr => golombF2_odd_block k r hr) ?_ ?_
      · have hEq : 2 * k ^ 2 + 2 * k + 3 - 1 = 2 * (k - 1) ^ 2 + 6 * (k - 1) + 6 := by omega
        exact Or.inr ⟨2 * ((k - 1 : ℕ) : ℤ) + 2, by rw [hEq]; exact golombF2_even_block _, by omega⟩
      · have hEq : 2 * k ^ 2 + 2 * k + 3 + (4 * k + 3) = 2 * k ^ 2 + 6 * k + 6 := by omega
        exact ⟨2 * (k : ℤ) + 2, by rw [hEq]; exact golombF2_even_block k, by omega⟩
    · have hL : (2 * (2 * (k : ℤ) + 1) - 1).toNat = 4 * k + 1 := by omega
      rw [hL]
      refine slowSeq_finite_ncard isSlowSeq_golombG2 (2 * k ^ 2 + 2)
        (4 * k + 1) (2 * (k : ℤ) + 1) (by omega) (fun r hr => golombG2_odd_block k r hr) ?_ ?_
      · have hEq : 2 * k ^ 2 + 2 - 1 = 2 * (k - 1) ^ 2 + 4 * (k - 1) + 3 := by omega
        exact Or.inr ⟨2 * ((k - 1 : ℕ) : ℤ) + 2, by rw [hEq]; exact golombG2_even_block _, by omega⟩
      · have hEq : 2 * k ^ 2 + 2 + (4 * k + 1) = 2 * k ^ 2 + 4 * k + 3 := by omega
        exact ⟨2 * (k : ℤ) + 2, by rw [hEq]; exact golombG2_even_block k, by omega⟩
  · intro i hi heven
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = 2 * (k : ℤ) + 2 := ⟨((i - 2) / 2).toNat, by omega⟩
    constructor
    · refine slowSeq_ncard_one isSlowSeq_golombF2 (by omega) ?_ (golombF2_even_block k) ?_
        (v := 2 * (k : ℤ) + 2) (vp := 2 * (k : ℤ) + 1) (vn := 2 * ((k + 1 : ℕ) : ℤ) + 1)
        (by omega) (by omega)
      · have hEq : 2 * k ^ 2 + 6 * k + 6 - 1 = 2 * k ^ 2 + 2 * k + 3 + (4 * k + 2) := by omega
        rw [hEq]; exact golombF2_odd_block k (4 * k + 2) (by omega)
      · have hEq : 2 * k ^ 2 + 6 * k + 6 + 1 = 2 * (k + 1) ^ 2 + 2 * (k + 1) + 3 + 0 := by ring
        rw [hEq]; exact golombF2_odd_block (k + 1) 0 (by omega)
    · refine slowSeq_ncard_one isSlowSeq_golombG2 (by omega) ?_ (golombG2_even_block k) ?_
        (v := 2 * (k : ℤ) + 2) (vp := 2 * (k : ℤ) + 1) (vn := 2 * ((k + 1 : ℕ) : ℤ) + 1)
        (by omega) (by omega)
      · have hEq : 2 * k ^ 2 + 4 * k + 3 - 1 = 2 * k ^ 2 + 2 + 4 * k := by omega
        rw [hEq]; exact golombG2_odd_block k (4 * k) (by omega)
      · have hEq : 2 * k ^ 2 + 4 * k + 3 + 1 = 2 * (k + 1) ^ 2 + 2 + 0 := by ring
        rw [hEq]; exact golombG2_odd_block (k + 1) 0 (by omega)
  · exact ⟨slowSeq_level_zero_singleton isSlowSeq_golombF2 golombF2_one golombF2_two,
      slowSeq_level_zero_empty isSlowSeq_golombG2 golombG2_one⟩
  · refine ⟨slowSeq_finite_ncard isSlowSeq_golombF2 2 4 1 (by omega)
      (fun r hr => by
        interval_cases r
        · exact golombF2_two
        · exact golombF2_three
        · exact golombF2_four
        · exact golombF2_five)
      (Or.inr ⟨0, golombF2_one, by omega⟩) ⟨2, golombF2_six, by omega⟩,
      slowSeq_ncard_two isSlowSeq_golombG2 le_rfl golombG2_one golombG2_two
        (Or.inl rfl) golombG2_three (by omega)⟩

/-- Linear upper and nonnegativity bounds on `golombF2 n` for `n ≥ 5`: `0 ≤ v` and `v ≤ n - 2`. -/
theorem golombF2_bounds {n : ℕ} (hn : 5 ≤ n) :
    ∃ v : ℤ, golombF2 n = some v ∧ 0 ≤ v ∧ v ≤ (n : ℤ) - 2 := by
  obtain ⟨k, ⟨r, hr, rfl⟩ | rfl⟩ := exists_f2_block n (by omega)
  · have := sq_ge_self k; exact ⟨2 * (k : ℤ) + 1, golombF2_odd_block k r hr, by omega, by omega⟩
  · have := sq_ge_self k; exact ⟨2 * (k : ℤ) + 2, golombF2_even_block k, by omega, by omega⟩

/-- Linear upper and positivity bounds on `golombG2 n` for `n ≥ 5`: `1 ≤ v` and `v ≤ n - 2`. -/
theorem golombG2_bounds {n : ℕ} (hn : 5 ≤ n) :
    ∃ v : ℤ, golombG2 n = some v ∧ 1 ≤ v ∧ v ≤ (n : ℤ) - 2 := by
  obtain ⟨k, ⟨r, hr, rfl⟩ | rfl⟩ := exists_g2_block n (by omega)
  · refine ⟨2 * (k : ℤ) + 1, golombG2_odd_block k r hr, by omega, ?_⟩
    rcases eq_or_ne k 0 with rfl | _
    · omega
    · rcases eq_or_ne k 1 with rfl | _
      · omega
      · have := sq_ge_two_mul (i := k) (by omega); omega
  · have := sq_ge_self k; exact ⟨2 * (k : ℤ) + 2, golombG2_even_block k, by omega, by omega⟩

/-- Both components `(golombF2, golombG2)` grow asymptotically like $\sqrt{2n}$. -/
theorem hasGolombAsymptoticGrowth_fg2 :
    HasGolombAsymptoticGrowth 0 2 golombF2 ∧ HasGolombAsymptoticGrowth 0 2 golombG2 := by
  constructor
  · refine hasGolombAsymptoticGrowth_of_quad_bounds (by omega) isSlowSeq_golombF2 3 0 3 ?_
    intro n hn; obtain ⟨k, ⟨r, hr, rfl⟩ | rfl⟩ := exists_f2_block n hn
    · have hrZ : (r : ℤ) ≤ 4 * (k : ℤ) + 2 := by omega
      refine ⟨2 * (k : ℤ) + 1, golombF2_odd_block k r hr, by omega, ?_, ?_⟩ <;>
        push_cast <;> nlinarith
    · refine ⟨2 * (k : ℤ) + 2, golombF2_even_block k, by omega, ?_, ?_⟩ <;> push_cast <;> nlinarith
  · refine hasGolombAsymptoticGrowth_of_quad_bounds (by omega) isSlowSeq_golombG2 4 2 1 ?_
    intro n hn; obtain ⟨k, ⟨r, hr, rfl⟩ | rfl⟩ := exists_g2_block n (by omega)
    · have hk1 : 1 ≤ (k : ℤ) := by have : 1 ≤ k := (by nlinarith); omega
      have hrZ : (r : ℤ) ≤ 4 * (k : ℤ) := by omega
      refine ⟨2 * (k : ℤ) + 1, golombG2_odd_block k r hr, by omega, ?_, ?_⟩ <;>
        push_cast <;> nlinarith
    · have hk1 : 1 ≤ (k : ℤ) := by have : 1 ≤ k := (by nlinarith); omega
      refine ⟨2 * (k : ℤ) + 2, golombG2_even_block k, by omega, ?_, ?_⟩ <;> push_cast <;> nlinarith

/-! ### Third Golomb-like system: $(c_f, d_f, c_g, d_g) = (0, 1, 0, 2)$ -/

/-- First component sequence $f(n)$ of the $(0, 1, 0, 2)$ Golomb-like system with initial
conditions `[0, 1, 1]` and `[1, 1, 2]`. -/
def golombF3 : ℕ → Option ℤ := golombIntF 0 1 0 2 [0, 1, 1] [1, 1, 2]
/-- Second component sequence $g(n)$ of the $(0, 1, 0, 2)$ Golomb-like system with initial
conditions `[0, 1, 1]` and `[1, 1, 2]`. -/
def golombG3 : ℕ → Option ℤ := golombIntG 0 1 0 2 [0, 1, 1] [1, 1, 2]
/-- Unfolding identity for `golombF3`. -/
theorem golombF3_def : golombF3 = golombIntF 0 1 0 2 [0, 1, 1] [1, 1, 2] := by rfl
/-- Pointwise unfolding identity for `golombF3`. -/
theorem golombF3_apply (n : ℕ) :
    golombF3 n = golombIntF 0 1 0 2 [0, 1, 1] [1, 1, 2] n := by rfl
/-- Unfolding identity for `golombG3`. -/
theorem golombG3_def : golombG3 = golombIntG 0 1 0 2 [0, 1, 1] [1, 1, 2] := by rfl
/-- Pointwise unfolding identity for `golombG3`. -/
theorem golombG3_apply (n : ℕ) :
    golombG3 n = golombIntG 0 1 0 2 [0, 1, 1] [1, 1, 2] n := by rfl
/-- `golombF3` evaluates to `none` at index `0`. -/
@[simp] theorem golombF3_zero : golombF3 0 = none := by rw [golombF3_apply, golombIntF_zero]
/-- `golombG3` evaluates to `none` at index `0`. -/
@[simp] theorem golombG3_zero : golombG3 0 = none := by rw [golombG3_apply, golombIntG_zero]

/-- Evaluation `golombF3 1 = some 0`. -/
theorem golombF3_one : golombF3 1 = some 0 := by
  rw [golombF3_apply, golombIntF_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombF3 2 = some 1`. -/
theorem golombF3_two : golombF3 2 = some 1 := by
  rw [golombF3_apply, golombIntF_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombF3 3 = some 1`. -/
theorem golombF3_three : golombF3 3 = some 1 := by
  rw [golombF3_apply, golombIntF_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombG3 1 = some 1`. -/
theorem golombG3_one : golombG3 1 = some 1 := by
  rw [golombG3_apply, golombIntG_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombG3 2 = some 1`. -/
theorem golombG3_two : golombG3 2 = some 1 := by
  rw [golombG3_apply, golombIntG_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombG3 3 = some 2`. -/
theorem golombG3_three : golombG3 3 = some 2 := by
  rw [golombG3_apply, golombIntG_of_le_length _ _ _ _ _ _ (by omega) (by simp)]; rfl
/-- Evaluation `golombF3 4 = some 2`. -/
theorem golombF3_four : golombF3 4 = some 2 := by
  rw [golombF3_apply]
  exact stepF0 (m := 2) (q₁ := 2) (by simp) (by omega) (by omega) (by omega) rfl
    golombG3_three golombG3_two (by omega)
/-- Evaluation `golombG3 4 = some 3`. -/
theorem golombG3_four : golombG3 4 = some 3 := by
  rw [golombG3_apply]
  exact stepG0 (m := 2) (q₁ := 2) (by simp) (by omega) (by omega) rfl
    golombF3_four golombF3_two (by omega)
/-- Evaluation `golombF3 5 = some 2`. -/
theorem golombF3_five : golombF3 5 = some 2 := by
  rw [golombF3_apply]
  exact stepF0 (m := 2) (q₁ := 3) (by simp) (by omega) (by omega) (by omega) rfl
    golombG3_four golombG3_two (by omega)
/-- Evaluation `golombG3 5 = some 3`. -/
theorem golombG3_five : golombG3 5 = some 3 := by
  rw [golombG3_apply]
  exact stepG0 (m := 3) (q₁ := 2) (by simp) (by omega) (by omega) rfl
    golombF3_five golombF3_three (by omega)

private lemma golombFG3_blocks_aux :
    ∀ n : ℕ,
      ((∀ k : ℕ, 1 ≤ k → n = 3 * k ^ 2 + k + 2 → golombF3 n = some (3 * (k : ℤ))) ∧
        (∀ k r : ℕ, 1 ≤ k → r < 6 * k + 1 → n = 3 * k ^ 2 + k + 3 + r →
          golombF3 n = some (3 * (k : ℤ) + 1)) ∧
        (∀ k d : ℕ, d < 2 → n = 3 * k ^ 2 + 7 * k + 4 + d →
          golombF3 n = some (3 * (k : ℤ) + 2))) ∧
      ((∀ k r : ℕ, 1 ≤ k → r < 6 * k - 2 → n = 3 * k ^ 2 - 2 * k + 3 + r →
          golombG3 n = some (3 * (k : ℤ))) ∧
        (∀ k d : ℕ, d < 2 → n = 3 * k ^ 2 + 4 * k + 1 + d →
          golombG3 n = some (3 * (k : ℤ) + 1)) ∧
        (∀ k : ℕ, n = 3 * k ^ 2 + 4 * k + 3 → golombG3 n = some (3 * (k : ℤ) + 2))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hF0 : ∀ k : ℕ, 1 ≤ k → n = 3 * k ^ 2 + k + 2 →
        golombF3 n = some (3 * (k : ℤ)) := by
      intro k hk hn
      have := three_sq_ge_two k; have := k_sq_pred hk; rw [golombF3_apply]
      exact stepF0 (q₁ := 3 * k) (by simp; omega) (by omega) (by omega) (by omega) (by omega)
        ((ih (n - 1) (by omega)).2.1 k (3 * k - 2) hk (by omega) (by omega))
        ((ih (3 * (k - 1) ^ 2 + 4 * (k - 1) + 3) (by omega)).2.2.2 (k - 1) rfl) (by omega)
    have hF1 : ∀ k r : ℕ, 1 ≤ k → r < 6 * k + 1 → n = 3 * k ^ 2 + k + 3 + r →
        golombF3 n = some (3 * (k : ℤ) + 1) := by
      intro k r hk hr hn; have := three_sq_ge_two k; rw [golombF3_apply]
      by_cases hr1 : r ≤ 3 * k - 2
      · exact stepF0 (q₁ := 3 * k) (by simp; omega) (by omega) (by omega) (by omega) (by omega)
          ((ih (n - 1) (by omega)).2.1 k (3 * k - 1 + r) hk (by omega) (by omega))
          ((ih (3 * k ^ 2 - 2 * k + 3 + r) (by omega)).2.1 k r hk (by omega) rfl) (by omega)
      · by_cases hr2 : r ≤ 3 * k
        · exact stepF0 (q₁ := 3 * k + 1) (by simp; omega) (by omega) (by omega) (by omega)
            (by omega) ((ih (n - 1) (by omega)).2.2.1 k (r - (3 * k - 1)) (by omega) (by omega))
            ((ih (3 * k ^ 2 - 2 * k + 3 + (r - 1)) (by omega)).2.1 k (r - 1) hk (by omega) rfl)
            (by omega)
        · by_cases hr3 : r = 3 * k + 1
          · exact stepF0 (q₁ := 3 * k + 2) (by simp; omega) (by omega) (by omega) (by omega)
              (by omega) ((ih (n - 1) (by omega)).2.2.2 k (by omega))
              ((ih (3 * k ^ 2 - 2 * k + 3 + (3 * k - 1)) (by omega)).2.1 k (3 * k - 1) hk
                (by omega) rfl) (by omega)
          · have := three_sq_ge_two (k + 1); have := kp1_sq k
            exact stepF0 (q₁ := 3 * k + 3) (by simp; omega) (by omega) (by omega) (by omega)
              (by omega)
              ((ih (n - 1) (by omega)).2.1 (k + 1) (r - (3 * k + 2))
                (by omega) (by omega) (by omega))
              ((ih (3 * k ^ 2 - 2 * k + 3 + (r - 3)) (by omega)).2.1 k (r - 3) hk (by omega) rfl)
              (by omega)
    have hF2 : ∀ k d : ℕ, d < 2 → n = 3 * k ^ 2 + 7 * k + 4 + d →
        golombF3 n = some (3 * (k : ℤ) + 2) := by
      intro k d hd hn
      rcases eq_or_ne k 0 with rfl | hk0
      · interval_cases d <;> subst hn
        · simpa using golombF3_four
        · simpa using golombF3_five
      · have := three_sq_ge_two (k + 1); have := kp1_sq k; rw [golombF3_apply]
        exact stepF0 (q₁ := 3 * k + 3) (by simp; omega) (by omega) (by omega) (by omega) (by omega)
          ((ih (n - 1) (by omega)).2.1 (k + 1) (3 * k - 1 + d) (by omega) (by omega) (by omega))
          ((ih (3 * k ^ 2 + 4 * k + 1 + d) (by omega)).2.2.1 k d hd rfl) (by omega)
    refine ⟨⟨hF0, hF1, hF2⟩, ?_, ?_, ?_⟩
    · intro k r hk hr hn
      rcases eq_or_ne k 1 with rfl | hk2
      · interval_cases r <;> subst hn
        · simpa using golombG3_four
        · simpa using golombG3_five
        · rw [golombG3_apply]
          exact stepG0 (m := 3) (q₁ := 3) (by simp) (by omega) (by omega) rfl
            (hF0 1 le_rfl rfl) golombF3_three (by omega)
        · rw [golombG3_apply]
          exact stepG0 (m := 3) (q₁ := 4) (by simp) (by omega) (by omega) rfl
            (hF1 1 0 le_rfl (by omega) rfl) golombF3_three (by omega)
      · let j := k - 1
        have hj1 : 1 ≤ j := by omega
        have := three_sq_ge_two k; have : k ^ 2 = j ^ 2 + 2 * j + 1 := k_sq_pred hk
        rw [golombG3_apply]
        by_cases hr1 : r ≤ 3 * j - 1
        · exact stepG0 (q₁ := 3 * j + 1) (by simp; omega) (by omega) (by omega) (by omega)
            (hF1 j (3 * j + 1 + r) hj1 (by omega) (by omega))
            ((ih (3 * j ^ 2 + j + 3 + r) (by omega)).1.2.1 j r hj1 (by omega) rfl) (by omega)
        · by_cases hr2 : r ≤ 3 * j + 1
          · exact stepG0 (q₁ := 3 * j + 2) (by simp; omega) (by omega) (by omega) (by omega)
              (hF2 j (r - 3 * j) (by omega) (by omega))
              ((ih (3 * j ^ 2 + j + 3 + (r - 1)) (by omega)).1.2.1 j (r - 1) hj1 (by omega) rfl)
              (by omega)
          · by_cases hr3 : r = 3 * j + 2
            · exact stepG0 (q₁ := 3 * k) (by simp; omega) (by omega) (by omega) (by omega)
                (hF0 k hk (by omega))
                ((ih (3 * j ^ 2 + j + 3 + 3 * j) (by omega)).1.2.1 j (3 * j) hj1 (by omega) rfl)
                (by omega)
            · exact stepG0 (q₁ := 3 * k + 1) (by simp; omega) (by omega) (by omega) (by omega)
                (hF1 k (r - (3 * j + 3)) hk (by omega) (by omega))
                ((ih (3 * j ^ 2 + j + 3 + (r - 3)) (by omega)).1.2.1 j (r - 3) hj1 (by omega) rfl)
                (by omega)
    · intro k d hd hn
      rcases eq_or_ne k 0 with rfl | hk0
      · interval_cases d <;> subst hn
        · simpa using golombG3_one
        · simpa using golombG3_two
      · have hk1 : 1 ≤ k := by omega
        have := k_sq_pred hk1; rw [golombG3_apply]
        exact stepG0 (q₁ := 3 * k + 1) (by simp; omega) (by omega) (by omega) (by omega)
          (hF1 k (3 * k - 2 + d) hk1 (by omega) (by omega))
          ((ih (3 * (k - 1) ^ 2 + 7 * (k - 1) + 4 + d) (by omega)).1.2.2 (k - 1) d hd rfl)
          (by omega)
    · intro k hn
      rcases eq_or_ne k 0 with rfl | hk0
      · subst hn; simpa using golombG3_three
      · have hk1 : 1 ≤ k := by omega
        rw [golombG3_apply]
        exact stepG0 (q₁ := 3 * k + 1) (by simp; omega) (by omega) (by omega) (by omega)
          (hF1 k (3 * k) hk1 (by omega) (by omega))
          ((ih (3 * k ^ 2 + k + 2) (by omega)).1.1 k hk1 rfl) (by omega)

/-- Multiples-of-3 singleton formula for `golombF3`: for `k ≥ 1`,
`golombF3 (3 * k ^ 2 + k + 2) = some (3 * k)`. -/
theorem golombF3_mod0_block (k : ℕ) (hk : 1 ≤ k) :
    golombF3 (3 * k ^ 2 + k + 2) = some (3 * (k : ℤ)) :=
  (golombFG3_blocks_aux (3 * k ^ 2 + k + 2)).1.1 k hk rfl

/-- `1 mod 3` quadratic block formula for `golombF3`: for `k ≥ 1` and `0 ≤ r < 6 * k + 1`,
`golombF3 (3 * k ^ 2 + k + 3 + r) = some (3 * k + 1)`. -/
theorem golombF3_mod1_block (k r : ℕ) (hk : 1 ≤ k) (hr : r < 6 * k + 1) :
    golombF3 (3 * k ^ 2 + k + 3 + r) = some (3 * (k : ℤ) + 1) :=
  (golombFG3_blocks_aux (3 * k ^ 2 + k + 3 + r)).1.2.1 k r hk hr rfl

/-- `2 mod 3` quadratic pair formula for `golombF3`: for all `k : ℕ` and `d < 2`,
`golombF3 (3 * k ^ 2 + 7 * k + 4 + d) = some (3 * k + 2)`. -/
theorem golombF3_mod2_block (k d : ℕ) (hd : d < 2) :
    golombF3 (3 * k ^ 2 + 7 * k + 4 + d) = some (3 * (k : ℤ) + 2) :=
  (golombFG3_blocks_aux (3 * k ^ 2 + 7 * k + 4 + d)).1.2.2 k d hd rfl

/-- Multiples-of-3 quadratic block formula for `golombG3`: for `k ≥ 1` and `0 ≤ r < 6 * k - 2`,
`golombG3 (3 * k ^ 2 - 2 * k + 3 + r) = some (3 * k)`. -/
theorem golombG3_mod0_block (k r : ℕ) (hk : 1 ≤ k) (hr : r < 6 * k - 2) :
    golombG3 (3 * k ^ 2 - 2 * k + 3 + r) = some (3 * (k : ℤ)) :=
  (golombFG3_blocks_aux (3 * k ^ 2 - 2 * k + 3 + r)).2.1 k r hk hr rfl

/-- `1 mod 3` quadratic pair formula for `golombG3`: for all `k : ℕ` and `d < 2`,
`golombG3 (3 * k ^ 2 + 4 * k + 1 + d) = some (3 * k + 1)`. -/
theorem golombG3_mod1_block (k d : ℕ) (hd : d < 2) :
    golombG3 (3 * k ^ 2 + 4 * k + 1 + d) = some (3 * (k : ℤ) + 1) :=
  (golombFG3_blocks_aux (3 * k ^ 2 + 4 * k + 1 + d)).2.2.1 k d hd rfl

/-- `2 mod 3` quadratic singleton formula for `golombG3`: for all `k : ℕ`,
`golombG3 (3 * k ^ 2 + 4 * k + 3) = some (3 * k + 2)`. -/
theorem golombG3_mod2_block (k : ℕ) :
    golombG3 (3 * k ^ 2 + 4 * k + 3) = some (3 * (k : ℤ) + 2) :=
  (golombFG3_blocks_aux (3 * k ^ 2 + 4 * k + 3)).2.2.2 k rfl

private lemma exists_f3_block (n : ℕ) (hn : 6 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ (n = 3 * k ^ 2 + k + 2 ∨
      (∃ r : ℕ, r < 6 * k + 1 ∧ n = 3 * k ^ 2 + k + 3 + r) ∨
      (∃ d : ℕ, d < 2 ∧ n = 3 * k ^ 2 + 7 * k + 4 + d)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => exact ⟨1, le_rfl, Or.inl (by omega)⟩
  | succ m ih =>
    obtain ⟨k, hk, heq | ⟨r, hr, heq⟩ | ⟨d, hd, heq⟩⟩ := ih (by omega)
    · exact ⟨k, hk, Or.inr (Or.inl ⟨0, by omega, by omega⟩)⟩
    · by_cases hr1 : r + 1 < 6 * k + 1
      · exact ⟨k, hk, Or.inr (Or.inl ⟨r + 1, hr1, by omega⟩)⟩
      · exact ⟨k, hk, Or.inr (Or.inr ⟨0, by omega, by omega⟩)⟩
    · by_cases hd1 : d = 0
      · exact ⟨k, hk, Or.inr (Or.inr ⟨1, by omega, by omega⟩)⟩
      · have := kp1_sq k; exact ⟨k + 1, by omega, Or.inl (by omega)⟩

private lemma exists_g3_block (n : ℕ) (hn : 4 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ ((∃ r : ℕ, r < 6 * k - 2 ∧ n = 3 * k ^ 2 - 2 * k + 3 + r) ∨
      (∃ d : ℕ, d < 2 ∧ n = 3 * k ^ 2 + 4 * k + 1 + d) ∨ n = 3 * k ^ 2 + 4 * k + 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => exact ⟨1, le_rfl, Or.inl ⟨0, by omega, by omega⟩⟩
  | succ m ih =>
    obtain ⟨k, hk, ⟨r, hr, heq⟩ | ⟨d, hd, heq⟩ | heq⟩ := ih (by omega)
    · by_cases hr1 : r + 1 < 6 * k - 2
      · exact ⟨k, hk, Or.inl ⟨r + 1, hr1, by omega⟩⟩
      · have := three_sq_ge_two k; exact ⟨k, hk, Or.inr (Or.inl ⟨0, by omega, by omega⟩)⟩
    · by_cases hd1 : d = 0
      · exact ⟨k, hk, Or.inr (Or.inl ⟨1, by omega, by omega⟩)⟩
      · exact ⟨k, hk, Or.inr (Or.inr (by omega))⟩
    · have := three_sq_ge_two (k + 1); have := kp1_sq k
      exact ⟨k + 1, by omega, Or.inl ⟨0, by omega, by omega⟩⟩

/-- `golombF3` is a slow sequence. -/
theorem isSlowSeq_golombF3 : IsSlowSeq golombF3 := by
  refine isSlowSeq_of_step ?_ fun M => by
    let k : ℕ := M.toNat + 1
    exact ⟨3 * k ^ 2 + k + 2, by omega, 3 * (k : ℤ), golombF3_mod0_block k (by omega), by omega⟩
  intro n hn; by_cases hn6 : 6 ≤ n
  · obtain ⟨k, hk, rfl | ⟨r, hr, rfl⟩ | ⟨d, hd, rfl⟩⟩ := exists_f3_block n hn6
    · have hEq : 3 * k ^ 2 + k + 2 + 1 = 3 * k ^ 2 + k + 3 + 0 := by omega
      exact ⟨3 * (k : ℤ), 3 * (k : ℤ) + 1, golombF3_mod0_block k hk,
        by rw [hEq]; exact golombF3_mod1_block k 0 hk (by omega), Or.inr rfl⟩
    · by_cases hr1 : r + 1 < 6 * k + 1
      · exact ⟨3 * (k : ℤ) + 1, 3 * (k : ℤ) + 1, golombF3_mod1_block k r hk hr,
          eq_some_shift_one (golombF3_mod1_block k (r + 1) hk hr1), Or.inl rfl⟩
      · have hEq : 3 * k ^ 2 + k + 3 + r + 1 = 3 * k ^ 2 + 7 * k + 4 + 0 := by omega
        exact ⟨3 * (k : ℤ) + 1, 3 * (k : ℤ) + 2, golombF3_mod1_block k r hk hr,
          by rw [hEq]; exact golombF3_mod2_block k 0 (by omega), Or.inr (by omega)⟩
    · by_cases hd0 : d = 0
      · subst hd0; exact ⟨3 * (k : ℤ) + 2, 3 * (k : ℤ) + 2, golombF3_mod2_block k 0 hd,
          eq_some_shift_one (golombF3_mod2_block k 1 (by omega)), Or.inl rfl⟩
      · obtain rfl : d = 1 := by omega
        have hEq : 3 * k ^ 2 + 7 * k + 4 + 1 + 1 = 3 * (k + 1) ^ 2 + (k + 1) + 2 := by ring
        exact ⟨3 * (k : ℤ) + 2, 3 * ((k + 1 : ℕ) : ℤ), golombF3_mod2_block k 1 hd,
          by rw [hEq]; exact golombF3_mod0_block (k + 1) (by omega), Or.inr (by omega)⟩
  · interval_cases n
    · exact ⟨0, 1, golombF3_one, golombF3_two, Or.inr rfl⟩
    · exact ⟨1, 1, golombF3_two, golombF3_three, Or.inl rfl⟩
    · exact ⟨1, 2, golombF3_three, golombF3_four, Or.inr rfl⟩
    · exact ⟨2, 2, golombF3_four, golombF3_five, Or.inl rfl⟩
    · exact ⟨2, 3, golombF3_five, golombF3_mod0_block 1 le_rfl, Or.inr rfl⟩

/-- `golombG3` is a slow sequence. -/
theorem isSlowSeq_golombG3 : IsSlowSeq golombG3 := by
  refine isSlowSeq_of_step ?_ fun M =>
    ⟨3 * M.toNat ^ 2 + 4 * M.toNat + 3, by omega, 3 * (M.toNat : ℤ) + 2,
      golombG3_mod2_block M.toNat, by omega⟩
  intro n hn; by_cases hn4 : 4 ≤ n
  · obtain ⟨k, hk, ⟨r, hr, rfl⟩ | ⟨d, hd, rfl⟩ | rfl⟩ := exists_g3_block n hn4
    · by_cases hr1 : r + 1 < 6 * k - 2
      · exact ⟨3 * (k : ℤ), 3 * (k : ℤ), golombG3_mod0_block k r hk hr,
          eq_some_shift_one (golombG3_mod0_block k (r + 1) hk hr1), Or.inl rfl⟩
      · have := three_sq_ge_two k
        have hEq : 3 * k ^ 2 - 2 * k + 3 + r + 1 = 3 * k ^ 2 + 4 * k + 1 + 0 := by omega
        exact ⟨3 * (k : ℤ), 3 * (k : ℤ) + 1, golombG3_mod0_block k r hk hr,
          by rw [hEq]; exact golombG3_mod1_block k 0 (by omega), Or.inr rfl⟩
    · by_cases hd0 : d = 0
      · subst hd0; exact ⟨3 * (k : ℤ) + 1, 3 * (k : ℤ) + 1, golombG3_mod1_block k 0 hd,
          eq_some_shift_one (golombG3_mod1_block k 1 (by omega)), Or.inl rfl⟩
      · obtain rfl : d = 1 := by omega
        have hEq : 3 * k ^ 2 + 4 * k + 1 + 1 + 1 = 3 * k ^ 2 + 4 * k + 3 := by omega
        exact ⟨3 * (k : ℤ) + 1, 3 * (k : ℤ) + 2, golombG3_mod1_block k 1 hd,
          by rw [hEq]; exact golombG3_mod2_block k, Or.inr (by omega)⟩
    · have := three_sq_ge_two (k + 1); have := kp1_sq k
      have hEq : 3 * k ^ 2 + 4 * k + 3 + 1 = 3 * (k + 1) ^ 2 - 2 * (k + 1) + 3 + 0 := by omega
      exact ⟨3 * (k : ℤ) + 2, 3 * ((k + 1 : ℕ) : ℤ), golombG3_mod2_block k,
        by rw [hEq]; exact golombG3_mod0_block (k + 1) 0 (by omega) (by omega), Or.inr (by omega)⟩
  · interval_cases n
    · exact ⟨1, 1, golombG3_one, golombG3_two, Or.inl rfl⟩
    · exact ⟨1, 2, golombG3_two, golombG3_three, Or.inr rfl⟩
    · exact ⟨2, 3, golombG3_three, golombG3_four, Or.inr rfl⟩

/-- `(golombF3, golombG3)` is an infinite solution to the `(0, 1, 0, 2)` Golomb-like system. -/
theorem isGolombLikeSolution_fg12 : IsGolombLikeSolution 0 1 0 2 golombF3 golombG3 := by
  rw [isGolombLikeSolution_iff]
  exact ⟨by omega, (isSlowSeq_iff _).1 isSlowSeq_golombF3 |>.1,
    (isSlowSeq_iff _).1 isSlowSeq_golombG3 |>.1,
    [0, 1, 1], [1, 1, 2], golombF3_def, golombG3_def⟩

/-- Slow-solution and multiplicity theorem for the `(0, 1, 0, 2)` Golomb-like system:
both `golombF3` and `golombG3` are slow, `(golombF3, golombG3)` solves the system, each `i ≥ 3`
with `i % 3 = 0` appears once in `golombF3` and `2 * i - 2` times in `golombG3`, each `i ≥ 4`
with `i % 3 = 1` appears `2 * i - 1` times in `golombF3` and twice in `golombG3`, each `i ≥ 1`
with `i % 3 = 2` appears twice in `golombF3` and once in `golombG3`, `0` appears only at
`golombF3 1`, and `1` appears twice in each sequence. -/
theorem prop_fg12 :
    IsSlowSeq golombF3 ∧
    IsSlowSeq golombG3 ∧
    IsGolombLikeSolution 0 1 0 2 golombF3 golombG3 ∧
    (∀ i : ℤ, 3 ≤ i → i % 3 = 0 →
      ({n : ℕ | 1 ≤ n ∧ golombF3 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombF3 n = some i}.ncard = 1) ∧
      ({n : ℕ | 1 ≤ n ∧ golombG3 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombG3 n = some i}.ncard = (2 * i - 2).toNat)) ∧
    (∀ i : ℤ, 4 ≤ i → i % 3 = 1 →
      ({n : ℕ | 1 ≤ n ∧ golombF3 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombF3 n = some i}.ncard = (2 * i - 1).toNat) ∧
      ({n : ℕ | 1 ≤ n ∧ golombG3 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombG3 n = some i}.ncard = 2)) ∧
    (∀ i : ℤ, 1 ≤ i → i % 3 = 2 →
      ({n : ℕ | 1 ≤ n ∧ golombF3 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombF3 n = some i}.ncard = 2) ∧
      ({n : ℕ | 1 ≤ n ∧ golombG3 n = some i}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombG3 n = some i}.ncard = 1)) ∧
    ({n : ℕ | 1 ≤ n ∧ golombF3 n = some 0} = {1} ∧
      {n : ℕ | 1 ≤ n ∧ golombG3 n = some 0} = ∅) ∧
    (({n : ℕ | 1 ≤ n ∧ golombF3 n = some 1}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombF3 n = some 1}.ncard = 2) ∧
      ({n : ℕ | 1 ≤ n ∧ golombG3 n = some 1}.Finite ∧
        {n : ℕ | 1 ≤ n ∧ golombG3 n = some 1}.ncard = 2)) := by
  refine ⟨isSlowSeq_golombF3, isSlowSeq_golombG3, isGolombLikeSolution_fg12,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hmod
    obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ i = 3 * (k : ℤ) :=
      ⟨(i / 3).toNat, by omega, by omega⟩
    have := three_sq_ge_two k; have := k_sq_pred hk1
    constructor
    · refine slowSeq_ncard_one isSlowSeq_golombF3 (by omega) ?_ (golombF3_mod0_block k hk1) ?_
        (v := 3 * (k : ℤ)) (vp := 3 * ((k - 1 : ℕ) : ℤ) + 2) (vn := 3 * (k : ℤ) + 1)
        (by omega) (by omega)
      · have hEq : 3 * k ^ 2 + k + 2 - 1 = 3 * (k - 1) ^ 2 + 7 * (k - 1) + 4 + 1 := by omega
        rw [hEq]; exact golombF3_mod2_block _ 1 (by omega)
      · have hEq : 3 * k ^ 2 + k + 2 + 1 = 3 * k ^ 2 + k + 3 + 0 := by omega
        rw [hEq]; exact golombF3_mod1_block k 0 hk1 (by omega)
    · have hL : (2 * (3 * (k : ℤ)) - 2).toNat = 6 * k - 2 := by omega
      rw [hL]
      refine slowSeq_finite_ncard isSlowSeq_golombG3 (3 * k ^ 2 - 2 * k + 3)
        (6 * k - 2) (3 * (k : ℤ)) (by omega) (fun r hr => golombG3_mod0_block k r hk1 hr) ?_ ?_
      · have hEq : 3 * k ^ 2 - 2 * k + 3 - 1 = 3 * (k - 1) ^ 2 + 4 * (k - 1) + 3 := by omega
        exact Or.inr ⟨3 * ((k - 1 : ℕ) : ℤ) + 2,
          by rw [hEq]; exact golombG3_mod2_block _, by omega⟩
      · have hEq : 3 * k ^ 2 - 2 * k + 3 + (6 * k - 2) = 3 * k ^ 2 + 4 * k + 1 + 0 := by omega
        exact ⟨3 * (k : ℤ) + 1, by rw [hEq]; exact golombG3_mod1_block k 0 (by omega), by omega⟩
  · intro i hi hmod
    obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ i = 3 * (k : ℤ) + 1 :=
      ⟨((i - 1) / 3).toNat, by omega, by omega⟩
    have := three_sq_ge_two k
    constructor
    · have hL : (2 * (3 * (k : ℤ) + 1) - 1).toNat = 6 * k + 1 := by omega
      rw [hL]
      refine slowSeq_finite_ncard isSlowSeq_golombF3 (3 * k ^ 2 + k + 3)
        (6 * k + 1) (3 * (k : ℤ) + 1) (by omega)
        (fun r hr => golombF3_mod1_block k r hk1 hr) ?_ ?_
      · have hEq : 3 * k ^ 2 + k + 3 - 1 = 3 * k ^ 2 + k + 2 := by omega
        exact Or.inr ⟨3 * (k : ℤ), by rw [hEq]; exact golombF3_mod0_block k hk1, by omega⟩
      · have hEq : 3 * k ^ 2 + k + 3 + (6 * k + 1) = 3 * k ^ 2 + 7 * k + 4 + 0 := by omega
        exact ⟨3 * (k : ℤ) + 2, by rw [hEq]; exact golombF3_mod2_block k 0 (by omega), by omega⟩
    · refine slowSeq_ncard_two isSlowSeq_golombG3 (a := 3 * k ^ 2 + 4 * k + 1)
        (v := 3 * (k : ℤ) + 1) (vn := 3 * (k : ℤ) + 2) (by omega)
        (golombG3_mod1_block k 0 (by omega)) (golombG3_mod1_block k 1 (by omega))
        (Or.inr ⟨3 * (k : ℤ), ?_, by omega⟩) (golombG3_mod2_block k) (by omega)
      have hEq : 3 * k ^ 2 + 4 * k + 1 - 1 = 3 * k ^ 2 - 2 * k + 3 + (6 * k - 3) := by omega
      rw [hEq]; exact golombG3_mod0_block k (6 * k - 3) hk1 (by omega)
  · intro i hi hmod
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = 3 * (k : ℤ) + 2 := ⟨((i - 2) / 3).toNat, by omega⟩
    constructor
    · refine slowSeq_ncard_two isSlowSeq_golombF3 (a := 3 * k ^ 2 + 7 * k + 4)
        (v := 3 * (k : ℤ) + 2) (vn := 3 * ((k + 1 : ℕ) : ℤ)) (by omega)
        (golombF3_mod2_block k 0 (by omega)) (golombF3_mod2_block k 1 (by omega)) ?_ ?_ (by omega)
      · rcases eq_or_ne k 0 with rfl | _
        · exact Or.inr ⟨1, golombF3_three, by omega⟩
        · have hEq : 3 * k ^ 2 + 7 * k + 4 - 1 = 3 * k ^ 2 + k + 3 + 6 * k := by omega
          exact Or.inr ⟨3 * (k : ℤ) + 1,
            by rw [hEq]; exact golombF3_mod1_block k (6 * k) (by omega) (by omega), by omega⟩
      · have hEq : 3 * k ^ 2 + 7 * k + 4 + 2 = 3 * (k + 1) ^ 2 + (k + 1) + 2 := by ring
        rw [hEq]; exact golombF3_mod0_block (k + 1) (by omega)
    · refine slowSeq_ncard_one isSlowSeq_golombG3 (by omega) ?_ (golombG3_mod2_block k) ?_
        (v := 3 * (k : ℤ) + 2) (vp := 3 * (k : ℤ) + 1) (vn := 3 * ((k + 1 : ℕ) : ℤ))
        (by omega) (by omega)
      · exact golombG3_mod1_block k 1 (by omega)
      · have := three_sq_ge_two (k + 1); have := kp1_sq k
        have hEq : 3 * k ^ 2 + 4 * k + 3 + 1 = 3 * (k + 1) ^ 2 - 2 * (k + 1) + 3 + 0 := by omega
        rw [hEq]; exact golombG3_mod0_block (k + 1) 0 (by omega) (by omega)
  · exact ⟨slowSeq_level_zero_singleton isSlowSeq_golombF3 golombF3_one golombF3_two,
      slowSeq_level_zero_empty isSlowSeq_golombG3 golombG3_one⟩
  · exact ⟨slowSeq_ncard_two isSlowSeq_golombF3 (by omega) golombF3_two golombF3_three
      (Or.inr ⟨0, golombF3_one, by omega⟩) golombF3_four (by omega),
      slowSeq_ncard_two isSlowSeq_golombG3 le_rfl golombG3_one golombG3_two
        (Or.inl rfl) golombG3_three (by omega)⟩

private lemma golombF3_tight_bounds {m : ℕ} (hm : 6 ≤ m) :
    ∃ v : ℤ, golombF3 m = some v ∧ 0 ≤ v ∧ v ≤ (m : ℤ) - 3 := by
  obtain ⟨k, hk, rfl | ⟨r, hr, rfl⟩ | ⟨d, hd, rfl⟩⟩ := exists_f3_block m hm
  · have := sq_ge_self k; exact ⟨3 * (k : ℤ), golombF3_mod0_block k hk, by omega, by omega⟩
  · have := sq_ge_self k; exact ⟨3 * (k : ℤ) + 1, golombF3_mod1_block k r hk hr, by omega, by omega⟩
  · have := sq_ge_self k; exact ⟨3 * (k : ℤ) + 2, golombF3_mod2_block k d hd, by omega, by omega⟩

/-- Linear upper and nonnegativity bounds on `golombF3 (n - 1)` for `n ≥ 6`:
`0 ≤ v` and `v ≤ n - 4`. -/
theorem golombF3_prev_bounds {n : ℕ} (hn : 6 ≤ n) :
    ∃ v : ℤ, golombF3 (n - 1) = some v ∧ 0 ≤ v ∧ v ≤ (n : ℤ) - 4 := by
  rcases eq_or_ne n 6 with rfl | _
  · exact ⟨2, golombF3_five, by omega, by omega⟩
  · obtain ⟨v, hv, h0, hle⟩ := golombF3_tight_bounds (m := n - 1) (by omega)
    exact ⟨v, hv, h0, by omega⟩

/-- Linear upper and nonnegativity bounds on `golombF3 n` for `n ≥ 6`: `0 ≤ v` and `v ≤ n - 1`. -/
theorem golombF3_bounds {n : ℕ} (hn : 6 ≤ n) :
    ∃ v : ℤ, golombF3 n = some v ∧ 0 ≤ v ∧ v ≤ (n : ℤ) - 1 := by
  obtain ⟨v, hv, h0, hle⟩ := golombF3_tight_bounds hn; exact ⟨v, hv, h0, by omega⟩

/-- Linear upper and positivity bounds on `golombG3 (n - 1)` for `n ≥ 6`:
`1 ≤ v` and `v ≤ n - 3`. -/
theorem golombG3_prev_bounds {n : ℕ} (hn : 6 ≤ n) :
    ∃ v : ℤ, golombG3 (n - 1) = some v ∧ 1 ≤ v ∧ v ≤ (n : ℤ) - 3 := by
  obtain ⟨k, hk, ⟨r, hr, hEq⟩ | ⟨d, hd, hEq⟩ | hEq⟩ := exists_g3_block (n - 1) (by omega)
  · rw [hEq]; refine ⟨3 * (k : ℤ), golombG3_mod0_block k r hk hr, by omega, ?_⟩
    rcases eq_or_ne k 1 with rfl | _
    · omega
    · have hk2 : 2 ≤ k := by omega
      have : 5 * k ≤ 3 * k ^ 2 := by nlinarith
      omega
  · rw [hEq]; have := sq_ge_self k
    exact ⟨3 * (k : ℤ) + 1, golombG3_mod1_block k d hd, by omega, by omega⟩
  · rw [hEq]; have := sq_ge_self k
    exact ⟨3 * (k : ℤ) + 2, golombG3_mod2_block k, by omega, by omega⟩

/-- Both components `(golombF3, golombG3)` grow asymptotically like $\sqrt{3n}$. -/
theorem hasGolombAsymptoticGrowth_fg12 :
    HasGolombAsymptoticGrowth 1 2 golombF3 ∧ HasGolombAsymptoticGrowth 1 2 golombG3 := by
  constructor
  · refine hasGolombAsymptoticGrowth_of_quad_bounds (by omega) isSlowSeq_golombF3 6 1 3 ?_
    intro n hn; obtain ⟨k, hk, rfl | ⟨r, hr, rfl⟩ | ⟨d, hd, rfl⟩⟩ := exists_f3_block n hn
    · refine ⟨3 * (k : ℤ), golombF3_mod0_block k hk, by omega, ?_, ?_⟩ <;> push_cast <;> nlinarith
    · have hrZ : (r : ℤ) ≤ 6 * (k : ℤ) := by omega
      refine ⟨3 * (k : ℤ) + 1, golombF3_mod1_block k r hk hr, by omega, ?_, ?_⟩ <;>
        push_cast <;> nlinarith
    · have hdZ : (d : ℤ) ≤ 1 := by omega
      refine ⟨3 * (k : ℤ) + 2, golombF3_mod2_block k d hd, by omega, ?_, ?_⟩ <;>
        push_cast <;> nlinarith
  · refine hasGolombAsymptoticGrowth_of_quad_bounds (by omega) isSlowSeq_golombG3 4 1 2 ?_
    intro n hn; obtain ⟨k, hk, ⟨r, hr, rfl⟩ | ⟨d, hd, rfl⟩ | rfl⟩ := exists_g3_block n hn
    · have hk_sq := three_sq_ge_two k
      have hcast : ((3 * k ^ 2 - 2 * k + 3 + r : ℕ) : ℤ) =
          3 * (k : ℤ) ^ 2 - 2 * (k : ℤ) + 3 + (r : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hk_sq]; push_cast; ring
      have hrZ : (r : ℤ) ≤ 6 * (k : ℤ) - 3 := by omega
      refine ⟨3 * (k : ℤ), golombG3_mod0_block k r hk hr, by omega, ?_, ?_⟩ <;>
        rw [hcast] <;> nlinarith
    · have hdZ : (d : ℤ) ≤ 1 := by omega
      refine ⟨3 * (k : ℤ) + 1, golombG3_mod1_block k d hd, by omega, ?_, ?_⟩ <;>
        push_cast <;> nlinarith
    · refine ⟨3 * (k : ℤ) + 2, golombG3_mod2_block k, by omega, ?_, ?_⟩ <;> push_cast <;> nlinarith

end Papers.arxiv_2002_03396
end
